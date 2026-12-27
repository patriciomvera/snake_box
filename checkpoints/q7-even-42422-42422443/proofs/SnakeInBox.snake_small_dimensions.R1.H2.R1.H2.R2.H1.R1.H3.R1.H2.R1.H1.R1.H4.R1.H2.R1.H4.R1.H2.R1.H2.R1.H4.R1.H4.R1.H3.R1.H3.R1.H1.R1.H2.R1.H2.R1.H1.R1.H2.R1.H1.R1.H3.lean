import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s35597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 8560118003799113007142) (lf 90117)) (node (lf 12013854883) (lf 1135030259721961479) (lf 12013854883) (lf 12013854883)) (node (lf 8486466154191170060422) (lf 9372080995515052818484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404841) (lf 1044959922079203408) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1253509) (lf 3539315) (lf 8117540273311982485564) (lf 1253509)) (node (lf 33538124849165) (lf 963883580558852174) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192777) (lf 1008908577555513402) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040714415) (lf 82472901722126) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 136347495268357) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740197) (lf 1026922976333217836) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 1144040757645852756) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 8117414150532183326740) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 16643981319) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 8265105211006091182126) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709890961569) (lf 1022407285298987028) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211529) (lf 118757591285786) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597573) (lf 3375445) (lf 7969840213335401267248) (lf 1597573)) (node (lf 1368103) (lf 1144046255673950320) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 131955220676686) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 5903624713299868942348) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 3359103) (lf 13154107460) (lf 10403029131)) (node (lf 97318524510351) (lf 1117010365936238678) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206673) (lf 9371972912422530613306) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919587504) (lf 7674674275065304383502) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1220629) (lf 1080959577141149742) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1080987063388209196) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 9372026971011221946454) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496542763149099064) (lf 5903651740395191353366) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6241345549) (lf 1080966174210916410) (lf 6241345549) (lf 6241345549)) (node (lf 12819341497) (lf 102266661453876) (lf 12819341497) (lf 12819341497)) (node (lf 1876069) (lf 1022418280818081818) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 7969822190140798730272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 565253) (lf 3408225) (lf 127555160834096) (lf 565253)) (node (lf 7046766631) (lf 136350046027820) (lf 7046766631) (lf 7046766631)) (node (lf 14832672909) (lf 136353804124246) (lf 14832672909) (lf 14832672909)) (node (lf 1941613) (lf 7674566187574735667212) (lf 1941613) (lf 1941613))) (node (node (lf 113809185431691) (lf 1294469) (lf 127557845188696) (lf 113809185431691)) (node (lf 62125695672361) (lf 1135043456143425656) (lf 62125695672361) (lf 62125695672361)) (node (lf 51133264076821) (lf 9150548944137946316878) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 936826794127523854) (lf 2023669) (lf 2023669))) (node (node (lf 118208171532435) (lf 1116991671687872517) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622809) (lf 9297969756748374245422) (lf 16711622809) (lf 16711622809)) (node (lf 1720474) (lf 9298240002412830916708) (lf 1720474) (lf 1720474)) (node (lf 2072701) (lf 846759199626461206) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615255) (lf 123154228576340) (lf 88521357615255) (lf 88521357615255)) (node (lf 4765294659) (lf 8855364995867386429492) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022438072430329888) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309863) (lf 107762877497376) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335879) (lf 3228009) (lf 7969849227131725791292) (lf 335879)) (node (lf 15637881001) (lf 12483543098) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929432590) (lf 138553901154406) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 103363488743436) (lf 7584211023) (lf 7584211023))) (node (node (lf 3288473615) (lf 138549069316101) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 1135006070465789996) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 9372081009808703979598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566565) (lf 8117288049742616723476) (lf 8389566565) (lf 8389566565))) (node (node (lf 5973155865) (lf 1089620) (lf 5973155865) (lf 5973155865)) (node (lf 855787295844155546) (lf 8855274920576303972398) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 1022420478901846028) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529118) (lf 738675007592628250) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6509830169) (lf 139647037456468) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 8412724202890844700724) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1022420481317765168) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506485) (lf 101166076067876) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286727) (lf 3293509) (lf 103365233573926) (lf 286727)) (node (lf 29140078338083) (lf 1080989263820882020) (lf 29140078338083) (lf 29140078338083)) (node (lf 4899528773) (lf 123157785346106) (lf 4899528773) (lf 4899528773)) (node (lf 132506789388489) (lf 14496325720) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1384593) (lf 3424633) (lf 120958896275516) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 1117005967889727566) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12396716473473078722576) (lf 1144016568389894202) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 7674566188674247294990) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 810743599364210734) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 963883575726948396) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1135043453861691476) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 855765299369590804) (lf 17114800375) (lf 17114800375))) (node (node (lf 12550660251) (lf 17046683653) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705583) (lf 9298122879135705120814) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013430876934635680) (lf 1022431474555158548) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326217) (lf 6493992592248802672672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3408215) (lf 7305793455477668479024) (lf 1597575)) (node (lf 96218610196643) (lf 1144050653720461432) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012101) (lf 14362001492) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 666609716973174796) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3473791) (lf 118760544075846) (lf 11476885643)) (node (lf 131403519221903) (lf 1080987066475348064) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906933904) (lf 9372062984415078187066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085497268139327664) (lf 7674692289463813898254) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 810731505810817156) (lf 1144009971790233646) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279119913) (lf 1144039658134208556) (lf 66524279119913) (lf 66524279119913)) (node (lf 136904298930329) (lf 8486529217773582450784) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 87970996813846) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6241394709) (lf 1144016568860000314) (lf 6241394709) (lf 6241394709)) (node (lf 12819308705) (lf 126455917625396) (lf 12819308705) (lf 12819308705)) (node (lf 107598678076771388835266596) (lf 1022435873004388378) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326231) (lf 7010609512704666730528) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1613957) (lf 3375461) (lf 103366441533496) (lf 1613957)) (node (lf 3825606697) (lf 927837191353778222) (lf 3825606697) (lf 3825606697)) (node (lf 120960239304844) (lf 126458870415456) (lf 120960239304844) (lf 120960239304844)) (node (lf 8389501029) (lf 8560009903114404757516) (lf 8389501029) (lf 8389501029))) (node (node (lf 96217938911371) (lf 102265185689658) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124826914660876304) (lf 1008901980485435436) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762089264516544363790356) (lf 8855446074954330406990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023651) (lf 9530228750) (lf 2023651) (lf 2023651))) (node (node (lf 963857191877664902) (lf 1144013270325116980) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 94905178124558541550665770) (lf 117659421818926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402717) (lf 9372081021903331885156) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 936831192174034966) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014166282391) (lf 125353386082388) (lf 105014166282391) (lf 105014166282391)) (node (lf 14161600707) (lf 963869282075836468) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 15235022880) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440941) (lf 108862389141536) (lf 3440941) (lf 3440941)))) (node (node (node (lf 204817) (lf 3457387) (lf 7969876248729490063420) (lf 204817)) (node (lf 3959808043) (lf 15033679968) (lf 3959808043) (lf 3959808043)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449927727) (lf 108861046964236) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 139648581034110) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 688172) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 119311441748119) (lf 1135024762163740756) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564533) (lf 738671709057744916) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877015) (lf 14362001415) (lf 14563877015) (lf 14563877015)) (node (lf 33539064504365) (lf 8265069182209072152622) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018385) (lf 1022438071088152588) (lf 53332690018385) (lf 53332690018385)) (node (lf 115457101795695841518534718) (lf 7969822186842263846938) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123705863954585) (lf 1035945571099918422) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217821732469624815622) (lf 8855464075059188760628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738633) (lf 1022431477239513148) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227961) (lf 104464611000356) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 118758396592166) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1144039658604183652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 136351925076026) (lf 5436416069) (lf 5436416069)) (node (lf 136905372803273) (lf 15571116136) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1646761) (lf 3219847) (lf 114361960628286) (lf 1646761)) (node (lf 34637904994343) (lf 123155906297940) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448465) (lf 9150548933142830039098) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 6936723447322287325198) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 837765192095219717) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 131948912214060) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 8855446079352376918102) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 108861583835156) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214813717) (lf 927843783054671877) (lf 2214813717) (lf 2214813717)) (node (lf 17114325179) (lf 8855446057362144362542) (lf 17114325179) (lf 17114325179)) (node (lf 1013430876934635680) (lf 1044959918052671508) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244303) (lf 6789149504627947126816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3277145) (lf 8560181059691454447664) (lf 1335443)) (node (lf 8486285992611741450374) (lf 98966650126380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302214723) (lf 16107044948) (lf 5302214723) (lf 5302214723)) (node (lf 109412288176133264657432618) (lf 82472767504396) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 8926167047) (lf 127556637229126) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 1080989265498603620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839151123) (lf 1035941170838667342) (lf 5839151123) (lf 5839151123)) (node (lf 958515) (lf 103363622961166) (lf 958515) (lf 958515))) (node (node (lf 98966248267908) (lf 837768495663366196) (lf 98966248267908) (lf 98966248267908)) (node (lf 1405189058262794264) (lf 1144046255204073516) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1117012018962432152) (lf 9371981940512506298464) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 91269531746326) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093812749) (lf 963883579015348302) (lf 4093812749) (lf 4093812749)) (node (lf 12685025441) (lf 7600896326860307644468) (lf 12685025441) (lf 12685025441)) (node (lf 134706081079461) (lf 15234973722) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244321) (lf 846764697184600096) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3506533) (lf 114361557975096) (lf 319495)) (node (lf 11879653543) (lf 1080959578684653614) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298741900) (lf 139653010145376) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 16980517101) (lf 96766418878476) (lf 16980517101) (lf 16980517101))) (node (node (lf 6420178585566483398790) (lf 117658348077061) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686377) (lf 1144009971319816236) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400518164) (lf 9298185947122674466894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 12483338298) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 131953073193006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 9372063008604333998182) (lf 2072797) (lf 2072797)) (node (lf 139104597410012) (lf 120956346138646) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 105014032031887) (lf 136347495596037) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042054213) (lf 1116991671688134708) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1022420480512458788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178801) (lf 118757993938976) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598057) (lf 3441009) (lf 7674737350748855124028) (lf 598057)) (node (lf 12550758563) (lf 16644292728) (lf 12550758563) (lf 12550758563)) (node (lf 130855844044942) (lf 927843783457488954) (lf 130855844044942) (lf 130855844044942)) (node (lf 17114734831) (lf 120955675049996) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 98965106622508) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 15435874348) (lf 33538930286613) (lf 33538930286613)) (node (lf 118211661586583) (lf 1080987063388209236) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 6936768486617095995412) (lf 16712114357) (lf 16712114357))) (node (node (lf 12416458905) (lf 15033171975) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860077) (lf 9298086850338686091310) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555800609) (lf 1022399588314824718) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114710206) (lf 846761398649716762) (lf 17114710206) (lf 17114710206))) (node (node (lf 15100813465) (lf 1135024762902249558) (lf 15100813465) (lf 15100813465)) (node (lf 127007486189767) (lf 9150620987438333214772) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 15235268670) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 120957285662756) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 8560118009296671146032) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 1135033558256893957) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047094345) (lf 117661569302606) (lf 7047094345) (lf 7047094345)) (node (lf 8855486620552901755048) (lf 7010402336126691033100) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885787659) (lf 3441021) (lf 108864805060676) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 139648580960340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132505178595473) (lf 9298167921729048674362) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 7674638246268285353998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 963865986829303854) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1117010363385823276) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 8855473100950141190230) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66527500640313) (lf 118757188632596) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111373) (lf 1008908577555300357) (lf 1812111373) (lf 1812111373)) (node (lf 105015911243935) (lf 9298194936729743179822) (lf 105015911243935) (lf 105015911243935)) (node (lf 1876195) (lf 1022435872735952918) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 6936768493214165762080) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3277151) (lf 972874282844225584) (lf 1089541)) (node (lf 1384489) (lf 117658348077100) (lf 1384489) (lf 1384489)) (node (lf 15906611409) (lf 123159664394326) (lf 15906611409) (lf 15906611409)) (node (lf 1958115) (lf 693631314737446924) (lf 1958115) (lf 1958115))) (node (node (lf 9961448974183116652550) (lf 95668115906606) (lf 127557308317776) (lf 9961448974183116652550)) (node (lf 8781505959783715618958) (lf 1144040759793533030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728707) (lf 8265105228598277226574) (lf 1728707) (lf 1728707)) (node (lf 1007667) (lf 8560172033800502018062) (lf 1007667) (lf 1007667))) (node (node (lf 1252047977019793414) (lf 98961684070407) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 16711622837) (lf 98967723868206) (lf 16711622837) (lf 16711622837)) (node (lf 1802450) (lf 9372081019704308629600) (lf 1802450) (lf 1802450)) (node (lf 1121530463204868280) (lf 7010609507207108591638) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10478164998020239933460) (lf 1144027563506122759) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 104466222612640) (lf 9297996781644673400884) (lf 104466222612640) (lf 104466222612640)) (node (lf 8707908163813707907236) (lf 1022424878290599968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3162407) (lf 104464342564896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3424615) (lf 12348801080) (lf 1368199)) (node (lf 12416524453) (lf 98966650388532) (lf 12416524453) (lf 12416524453)) (node (lf 52232238784527) (lf 138553766936676) (lf 52232238784527) (lf 52232238784527)) (node (lf 2072813) (lf 7969840193544191967244) (lf 2072813) (lf 2072813))) (node (node (lf 7600842271574514024582) (lf 131951999623280) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857203) (lf 98961684070444) (lf 3959857203) (lf 3959857203)) (node (lf 52232775720983) (lf 9371981930616901648462) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389599349) (lf 84672327663636) (lf 8389599349) (lf 8389599349))) (node (node (lf 3825410069) (lf 13825515598) (lf 3825410069) (lf 3825410069)) (node (lf 103916399583387) (lf 7600896323561772761134) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701903) (lf 1022401787203895308) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139544861982818492) (lf 6936696432321592819738) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 855771900802187406) (lf 138546787287045) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13490495683) (lf 8486466143189543338036) (lf 13490495683) (lf 13490495683)) (node (lf 9076843046387410583718) (lf 1022420480646676518) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309873) (lf 10738188320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3391859) (lf 108864268189756) (lf 1253511)) (node (lf 24741897609229) (lf 1080966175754420282) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 9150512904345811009594) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 8559955861018387841038) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 102263641554988) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 17046683692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068054) (lf 1144039658134208596) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135043461982748852) (lf 101165002326036) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1269787) (lf 15301640199) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1026916379263664174) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517664) (lf 124804099981326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3416479) (lf 891797394923503642) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1035951066443415559) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 9298239976024551850036) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404901) (lf 124807858077766) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522875) (lf 6936768496512700645414) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 101166210285606) (lf 155653)) (node (lf 12013887651) (lf 1144037459580928096) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489772093574) (lf 113262180548666) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835915977) (lf 15235416144) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1384581) (lf 3252619) (lf 972880879913992252) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 1008919576832639054) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192721) (lf 1080966172667183162) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762097385646) (lf 84671925010446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027202705) (lf 138547391594540) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740181) (lf 1080966172666970156) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 1117024657037197396) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800679) (lf 846758100114833428) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671579283) (lf 16912449541) (lf 10671579283) (lf 10671579283)) (node (lf 16980091061) (lf 8486466139891008454702) (lf 16980091061) (lf 16980091061)) (node (lf 123709890896033) (lf 1022418280415428628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227913) (lf 120956614574106) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138823) (lf 3391829) (lf 846773493277622320) (lf 1138823)) (node (lf 10846892702916925472774) (lf 1144046255808168048) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15638012103) (lf 136353267253326) (lf 15638012103) (lf 15638012103)) (node (lf 893027) (lf 6936642381429482881036) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 3383707) (lf 127556503011396) (lf 11476770955)) (node (lf 105015240155303) (lf 1135024764445753430) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948497) (lf 9298239979323086733370) (lf 16174948497) (lf 16174948497)) (node (lf 8892402629997261095088) (lf 8560117990604973473806) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704458261) (lf 1116988373152940037) (lf 5704458261) (lf 5704458261)) (node (lf 9002857884217955877012) (lf 1135030259721961516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 9298276023513268551766) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456473) (lf 84672461881366) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6241624091) (lf 1116994970222804997) (lf 6241624091) (lf 6241624091)) (node (lf 12819341489) (lf 113261777895476) (lf 12819341489) (lf 12819341489)) (node (lf 57731139018789) (lf 1022420479841370138) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 828750298675085344) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1155205) (lf 3440993) (lf 7010609525898806263864) (lf 1155205)) (node (lf 3288670245) (lf 138549069316140) (lf 3288670245) (lf 3288670245)) (node (lf 15906414733) (lf 138552827412566) (lf 15906414733) (lf 15906414733)) (node (lf 7584194661) (lf 7969714092754625363980) (lf 7584194661) (lf 7584194661))) (node (node (lf 96217938927759) (lf 1294343) (lf 14764720220) (lf 96217938927759)) (node (lf 62125695672337) (lf 1144052854421438588) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972254741) (lf 9298122896727891165262) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 114358739402766) (lf 2007267) (lf 2007267))) (node (node (lf 711652314142883974) (lf 1116991671687872519) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1116994424494424216) (lf 102266258800686) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1810525) (lf 9372026978707803340900) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 103364159832086) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357615247) (lf 123151745449991) (lf 88521357615247) (lf 88521357615247)) (node (lf 5033730115) (lf 9150512901047276126260) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798918) (lf 87967574769696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326247) (lf 7674737335355692335136) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598023) (lf 3309929) (lf 855787289602146364) (lf 598023)) (node (lf 1400875) (lf 13825720398) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 139653412798566) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210991) (lf 104463000387596) (lf 7584210991) (lf 7584210991))) (node (node (lf 5435957263) (lf 138549069316103) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 1144013269854748716) (lf 12148170899) (lf 12148170899)) (node (lf 103367511405016791359471638) (lf 1008923970718318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566549) (lf 720657310548230164) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893333) (lf 1106004) (lf 10268893333) (lf 10268893333)) (node (lf 846779546229620890) (lf 9297996778346138517550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690051161) (lf 1022425976460066828) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544902529086) (lf 6789149501329412243482) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830161) (lf 1008923973335646294) (lf 6509830161) (lf 6509830161)) (node (lf 56630687948871) (lf 9298167918430513791028) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 15235153968) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522869) (lf 7010609514903689986084) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 104464745218086) (lf 548871)) (node (lf 55528894275619) (lf 1117018059967332357) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 125356808634426) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 15235481688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1646737) (lf 3449251) (lf 1044938474623057980) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 1135020366399242318) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027448521) (lf 8265105217603160948794) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992432) (lf 87970459942926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 11678031918) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 1144027563506122796) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348761) (lf 1144050653250650196) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 104463537258516) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 17046741118) (lf 12550627475) (lf 12550627475)) (node (lf 174826577149998) (lf 9371909855430677545006) (lf 174826577149998) (lf 174826577149998)) (node (lf 123709823844512) (lf 1022435872601735188) (lf 123709823844512) (lf 123709823844512)) (node (lf 3195149) (lf 6789140497428692369440) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3424599) (lf 8560172052492199690288) (lf 1204363)) (node (lf 127005338443943) (lf 1144050653854679160) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 15033172052) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 8559955859918876213260) (lf 909355) (lf 909355))) (node (node (lf 765696608578928779) (lf 3506559) (lf 990900775981645894) (lf 765696608578928779)) (node (lf 105015105904807) (lf 1117015863494377568) (lf 105015105904807) (lf 105015105904807)) (node (lf 1728595) (lf 9372080998813587701818) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7969840194643703595022) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 1144009971924451374) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279119897) (lf 1117019159478976556) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454570696) (lf 8855464099248444571744) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 90170020102166) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 4093911053) (lf 1144016568994218042) (lf 4093911053) (lf 4093911053)) (node (lf 12819243169) (lf 131953475846196) (lf 12819243169) (lf 12819243169)) (node (lf 130307766132901) (lf 1022438072027676698) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162395) (lf 7674692299359418548256) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3391845) (lf 104465953177656) (lf 1105927)) (node (lf 7046832169) (lf 963865988372807726) (lf 7046832169) (lf 7046832169)) (node (lf 129756332327052) (lf 131956428636256) (lf 129756332327052) (lf 129756332327052)) (node (lf 7315693613) (lf 87970325725196) (lf 7315693613) (lf 7315693613))) (node (node (lf 113810124955787) (lf 113260301500421) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879702697) (lf 1026916379263352876) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 9298167932724164952142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 127552879132686) (lf 2023635) (lf 2023635))) (node (node (lf 963857191810515078) (lf 1144013269854748679) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558541550665754) (lf 123156980039726) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 9298240003512342544486) (lf 8389369941) (lf 8389369941)) (node (lf 114852565098911132447113276) (lf 114359276273686) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282383) (lf 126450682986501) (lf 105014166282383) (lf 105014166282383)) (node (lf 1017928977795809475) (lf 1008905279020630068) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 135805324288167) (lf 1022408385884373028) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457325) (lf 936836689732173856) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335889) (lf 3285391) (lf 8117450201319434911804) (lf 335889)) (node (lf 11745452195) (lf 15302115428) (lf 11745452195) (lf 11745452195)) (node (lf 130855844044998) (lf 138555109113976) (lf 130855844044998) (lf 130855844044998)) (node (lf 8523735119) (lf 936825694615896076) (lf 8523735119) (lf 8523735119))) (node (node (lf 3288604689) (lf 95666437472300) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 14362001452) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1144031961552699476) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805780629) (lf 14362402902) (lf 10805780629) (lf 10805780629)) (node (lf 4094124085) (lf 8486430111093989425198) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018337) (lf 124803965763596) (lf 53332690018337) (lf 53332690018337)) (node (lf 17114775790) (lf 828747000140202010) (lf 17114775790) (lf 17114775790))) (node (node (lf 10805829777) (lf 1117010363385823237) (lf 10805829777) (lf 10805829777)) (node (lf 98531217821735768226848774) (lf 9150611980239078457396) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500738601) (lf 1022435875286089788) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277113) (lf 891802892481642532) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286739) (lf 3260743) (lf 120957419880486) (lf 286739)) (node (lf 99517145063587) (lf 1144039658738401380) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286981) (lf 138550948364346) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803241) (lf 5903597691702104670220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7379454317793767374980) (lf 3375485) (lf 118760007204926) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 131951999451220) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 9371909862027747311674) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074417) (lf 8560036925811680657422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 837765197128482862) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 136347495596076) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 9298167937122211463254) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 936830092662407188) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214813709) (lf 102263507550266) (lf 2214813709) (lf 2214813709)) (node (lf 12819226783) (lf 9371954891426951331886) (lf 12819226783) (lf 12819226783)) (node (lf 827491) (lf 9932922900) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 8560036935707285307424) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3342681) (lf 108863462883376) (lf 1597587)) (node (lf 1035920284480454790) (lf 1294380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214667) (lf 16643981396) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 5903651734897633214476) (lf 1958125) (lf 1958125))) (node (node (lf 9731940491) (lf 136348368306183) (lf 118761215164496) (lf 9731940491)) (node (lf 8781505959783715651750) (lf 1117018062517633124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 1117005965339295822) (lf 1761491) (lf 1761491)) (node (lf 974947) (lf 8560145012202737745934) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 927840484519739397) (lf 1237015) (lf 1237015)) (node (lf 11511308765289616048152) (lf 1135043453861691436) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 9298240000213807661152) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521802424) (lf 96767089967126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6241296397) (lf 1026933971449659399) (lf 6241296397) (lf 6241296397)) (node (lf 12416589985) (lf 837768492375031860) (lf 12416589985) (lf 12416589985)) (node (lf 134705543946405) (lf 1022408385615937568) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195173) (lf 8560136014899087638560) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3539301) (lf 972878680890736696) (lf 581639)) (node (lf 12416524455) (lf 1116988375703683118) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 126459138850916) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 101164465455116) (lf 1974509) (lf 1974509))) (node (node (lf 7600770206283894702214) (lf 117658348478550) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16174686353) (lf 12080021548) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 9371972923417646891086) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 5903651739295679725588) (lf 1728691) (lf 1728691))) (node (node (lf 3825410071) (lf 12482723847) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 136351119769646) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980386013) (lf 9372081023002843512934) (lf 16980386013) (lf 16980386013)) (node (lf 139104597409980) (lf 10067099670) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 105014031999119) (lf 136348368306260) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953868501719538221060) (lf 1135006070466052148) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394310) (lf 1022424878559035428) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211569) (lf 990879885260718112) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 7969885255928744820796) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 16912728188) (lf 12550758539) (lf 12550758539)) (node (lf 1071971074416623758) (lf 7896134307331279798330) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194319) (lf 9396011020) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715087) (lf 360453) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 16107044908) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1135030259721961556) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 792714904586289172) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 15033491552) (lf 14563942553) (lf 14563942553)) (node (lf 8389107771) (lf 9371873826633658515502) (lf 8389107771) (lf 8389107771)) (node (lf 53332555735073) (lf 1022425976594284558) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204243271870) (lf 103364428267546) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 15100813457) (lf 1144031961552699399) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 9298194940028278063156) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 15235317828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 11006623780) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 101166881374256) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1144040757645852679) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047159881) (lf 123159127523406) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 7674485122781442850828) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5033271307) (lf 3473789) (lf 114362363281476) (lf 5033271307)) (node (lf 91277957880799342247591950) (lf 1008923974879150166) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15101206729) (lf 9371954898024021098554) (lf 15101206729) (lf 15101206729)) (node (lf 132507057660081) (lf 8560081961807954444302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 1026916381478387758) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1135024762163740716) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584074776) (lf 9371981935014948159574) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 120956211920916) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4093861909) (lf 1026922976333217797) (lf 4093861909) (lf 4093861909)) (node (lf 140200551866527) (lf 9371981913024715604014) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 124804636852246) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 7674638256163890004000) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3318163) (lf 118759067680816) (lf 106501)) (node (lf 2751782949) (lf 123155906297900) (lf 2751782949) (lf 2751782949)) (node (lf 14832771213) (lf 125358687682646) (lf 14832771213) (lf 14832771213)) (node (lf 1958059) (lf 84671790792716) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 95668115922990) (lf 120960775323736) (lf 9961593089371192508422)) (node (lf 8781505959233624260750) (lf 1117024659587399792) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728659) (lf 8412679181188222074958) (lf 1728659) (lf 1728659)) (node (lf 811059) (lf 107761669537806) (lf 811059) (lf 811059))) (node (node (lf 1252047976952643590) (lf 1026919680013271092) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 136901614280873) (lf 6862999539014284247086) (lf 136901614280873) (lf 136901614280873)) (node (lf 14765670554) (lf 8855473108646722584676) (lf 14765670554) (lf 14765670554)) (node (lf 1024123) (lf 7305757412386998288406) (lf 1024123) (lf 1024123))) (node (node (lf 10478164998020239933452) (lf 1144027564110495822) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 104466222547104) (lf 9371783757939645825076) (lf 104466222547104) (lf 104466222547104)) (node (lf 9003056068993060733092) (lf 1022425977802244128) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211559) (lf 7305793446681575456800) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3457383) (lf 127555697705016) (lf 1630343)) (node (lf 15637749925) (lf 1008905283181477940) (lf 15637749925) (lf 15637749925)) (node (lf 52232104534087) (lf 139653278580836) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 8117414146134136815628) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 131951999639664) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 963869282075574316) (lf 3959840803) (lf 3959840803)) (node (lf 48934106488855) (lf 9298239990318203011150) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972893717) (lf 13825064967) (lf 5972893717) (lf 5972893717)) (node (lf 105015911211163) (lf 837765193840148526) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 1022405085738827788) (lf 69825364418639) (lf 69825364418639)) (node (lf 2089087) (lf 7969714100451206758426) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 138546787287047) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15369543875) (lf 8855401024664405458996) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 1022425978204897318) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326257) (lf 127554087092256) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1384583) (lf 3424627) (lf 936852082894962748) (lf 1384583)) (node (lf 33538393350181) (lf 1135009371282964538) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 9298086856935755857978) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 8926167084) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 102260219002924) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076770979996205891734) (lf 1080990361923141716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 7231970434992514236436) (lf 2023543) (lf 2023543))) (node (node (lf 3959644179) (lf 15436128358) (lf 3959644179) (lf 3959644179)) (node (lf 8389107757) (lf 1080959575597416494) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600452128) (lf 15234875406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3514795) (lf 936833391197290522) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1080987063388209159) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 9372026952319524274228) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835916005) (lf 15235334214) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162431) (lf 8560081975002093977638) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 7010609516003201613862) (lf 90119)) (node (lf 8338730055520019054755) (lf 1144037459110920199) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 12482936890) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 124809066037336) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1646725) (lf 3375481) (lf 118759872987196) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 1026933975342153806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12396644407632502259728) (lf 1116994970223018042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252850316) (lf 139646903238700) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 1116994970222805036) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526426882133) (lf 1135039055815114836) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800663) (lf 8560136008302017871892) (lf 8523800663) (lf 8523800663))) (node (node (lf 102815008776331) (lf 16912523388) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198964) (lf 8855401021365870575662) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709622460577) (lf 1022420479438716948) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260681) (lf 10335535130) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204359) (lf 3424597) (lf 103365904662576) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1135043453861691397) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399365) (lf 138552290541646) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 7231790286609372577804) (lf 893003) (lf 893003))) (node (node (lf 10403045515) (lf 3408255) (lf 114362497499206) (lf 10403045515)) (node (lf 97318524477583) (lf 1144031963700510806) (lf 97318524477583) (lf 97318524477583)) (node (lf 132506252353737) (lf 9372026955618059157562) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919390896) (lf 101164599672846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704687637) (lf 1116988374025961518) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 1144037459110920236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 9372062999808240975958) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775325369) (lf 6789122477532624715798) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214764557) (lf 1116994971095728186) (lf 2214764557) (lf 2214764557)) (node (lf 12819341473) (lf 117659824472116) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076773038304280644) (lf 1022425977399590938) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 8560118000500578123808) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1220741) (lf 3490145) (lf 7969840217733447778360) (lf 1220741)) (node (lf 3825541157) (lf 139648580960300) (lf 3825541157) (lf 3825541157)) (node (lf 15906611341) (lf 139652339056726) (lf 15906611341) (lf 15906611341)) (node (lf 8389533805) (lf 8117288045344570212364) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124972175) (lf 1294471) (lf 127558113624156) (lf 113810124972175)) (node (lf 11215841098488869093392) (lf 11677319212) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995510293) (lf 9371909873022863589454) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 118756785979406) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 1135006071070359604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 9298276031209849946212) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050675347516) (lf 104463671476246) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282395) (lf 123154362794068) (lf 105014166282395) (lf 105014166282395)) (node (lf 13356277955) (lf 9298086853637220974644) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 124805307940896) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 891800693458386976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204805) (lf 3342697) (lf 8560145037491505184828) (lf 204805)) (node (lf 3154485291) (lf 1294420) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 136355548954736) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735143) (lf 107761535320076) (lf 8523735143) (lf 8523735143))) (node (node (lf 2214731789) (lf 138549069406332) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 12482723884) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215052822) (lf 1080981565829988436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566517) (lf 8560009907512451268628) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 14362001413) (lf 10805780631) (lf 10805780631)) (node (lf 855786745484361882) (lf 927837186387722286) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690051153) (lf 1022431474018287628) (lf 53332690051153) (lf 53332690051153)) (node (lf 14093884496544902398014) (lf 792718203121172506) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1297089471455625232) (lf 1026938369496236039) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98530627489893313900199942) (lf 9371954894725486215220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1022420481854636088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 846766896207855652) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 891803991993270310) (lf 155659)) (node (lf 29140078370853) (lf 1117018060839911524) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286983) (lf 126456320278586) (lf 5973286983) (lf 5973286983)) (node (lf 136904835899593) (lf 127558583386206) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1384601) (lf 3473785) (lf 12617236540) (lf 1384601)) (node (lf 1433647) (lf 1144027565653999694) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 8412679170193105797178) (lf 15101206735) (lf 15101206735)) (node (lf 13577312605488510795824) (lf 8560027918612425900046) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 11677319175) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 117653516222508) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 1144052852273938516) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 107762072190996) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627467) (lf 17046683655) (lf 12550627467) (lf 12550627467)) (node (lf 12819325103) (lf 8412724199592309817390) (lf 12819325103) (lf 12819325103)) (node (lf 123709823778976) (lf 1022438071625023508) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162383) (lf 738678306127511584) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3178841) (lf 107763951239216) (lf 1335435)) (node (lf 127005338427555) (lf 1144052852743716988) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 15301640276) (lf 15638077641) (lf 15638077641)) (node (lf 811051) (lf 81373255860236) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 1105925) (lf 120959567364166) (lf 1155085)) (node (lf 96218744414351) (lf 1135030262003892320) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 963883575726997582) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 846754801579950094) (lf 958563) (lf 958563))) (node (node (lf 810731505810817156) (lf 12080021509) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405154423310975000) (lf 1144040757645852716) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1008925627905540248) (lf 9371972933313251541088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 6789149499130388987926) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6241394701) (lf 963883575726948357) (lf 6241394701) (lf 6241394701)) (node (lf 12685090993) (lf 138550545711156) (lf 12685090993) (lf 12685090993)) (node (lf 134705812644037) (lf 124804905287706) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195163) (lf 7969840204539308245024) (lf 3195163) (lf 3195163)))) (node (node (node (lf 122887) (lf 3424613) (lf 891813887597920312) (lf 122887)) (node (lf 7046897705) (lf 1008901984646594606) (lf 7046897705) (lf 7046897705)) (node (lf 129757137731724) (lf 136354475212896) (lf 129757137731724) (lf 129757137731724)) (node (lf 8389500973) (lf 90169349013516) (lf 8389500973) (lf 8389500973))) (node (node (lf 113811198697611) (lf 113260301967438) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 1080959575597105196) (lf 11879702673) (lf 11879702673)) (node (lf 102762974708232082422267924) (lf 8486529207877977800782) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 1144013270459334708) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 125356003328046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843421) (lf 9372026979807314968678) (lf 1843421) (lf 1843421)) (node (lf 14020088509751603462204) (lf 972859989193064470) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 87421577519247) (lf 126452897726548) (lf 87421577519247) (lf 87421577519247)) (node (lf 1613893) (lf 1026919677798547508) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1022413883442593828) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522861) (lf 114359947362336) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3375473) (lf 882808887366418492) (lf 598033)) (node (lf 12550791339) (lf 15436333158) (lf 12550791339) (lf 12550791339)) (node (lf 114363102445710) (lf 139654620758136) (lf 114363102445710) (lf 114363102445710)) (node (lf 8523735087) (lf 114358605185036) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436088337) (lf 95666571690028) (lf 5436088337) (lf 5436088337)) (node (lf 31339638579221) (lf 15033172012) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1026943867054456916) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 6789149498030877360148) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393365) (lf 15033171973) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 8855364992568851546158) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 1044959917515800588) (lf 53332689952801) (lf 53332689952801)) (node (lf 140204243271870) (lf 101165404979226) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 123705863954577) (lf 1117010363385823239) (lf 123705863954577) (lf 123705863954577)) (node (lf 118210990497987) (lf 9371972909123995729972) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642313) (lf 1022438074309378108) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 114360215797796) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 11140841510) (lf 548883)) (node (lf 125906229436579) (lf 1080990363332509798) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 139650460008506) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579048063176) (lf 6493893502061884063756) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1138699) (lf 3391869) (lf 12751454270) (lf 1138699)) (node (lf 34637904994319) (lf 136350046027860) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353743) (lf 8412724206189379584058) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 91268994875406) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 95666437783598) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025301) (lf 138546787287084) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769369) (lf 8486529212276024311894) (lf 66526963769369) (lf 66526963769369)) (node (lf 1144050661371723990) (lf 114359142055956) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 4093911067) (lf 102263641767994) (lf 4093911067) (lf 4093911067)) (node (lf 17114325167) (lf 9371972905825460846638) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 15234924564) (lf 843875) (lf 843875)) (node (lf 3293455) (lf 91270202834976) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3162463) (lf 936845485825196080) (lf 1597603)) (node (lf 1035923583082487942) (lf 102265185058860) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14832771269) (lf 16912449620) (lf 14832771269) (lf 14832771269)) (node (lf 1941731) (lf 6936669403027247153164) (lf 1941731) (lf 1941731))) (node (node (lf 79174300680324) (lf 10604290092) (lf 120960238452816) (lf 79174300680324)) (node (lf 8781442908838841073806) (lf 1144039660281905252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 1135020364117213262) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 104463134605326) (lf 974931) (lf 974931))) (node (node (lf 1252013892092182534) (lf 927840484519739399) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416622761) (lf 1144050653250650156) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454455960) (lf 9372026976508780085344) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9187586568371679461560) (lf 7969822184643240591382) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6241624085) (lf 1117005965339246597) (lf 6241624085) (lf 6241624085)) (node (lf 855787295642878112) (lf 8264979113515059462196) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9003074085041039229124) (lf 1022418281220735008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227941) (lf 103364830920736) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3359079) (lf 118759604551736) (lf 1171591)) (node (lf 15637749927) (lf 1135002774213197870) (lf 15637749927) (lf 15637749927)) (node (lf 52232238784583) (lf 131956697071716) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 7010609501709550452748) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842263877932630150) (lf 123155906617440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1080961229026295952) (lf 837768490630152236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106587207) (lf 9150621001731984375886) (lf 48934106587207) (lf 48934106587207)) (node (lf 1108019663920054450) (lf 6936669407425293664276) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972893719) (lf 12483354682) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559963) (lf 138550143057966) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001999) (lf 9372081028500401651824) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104597278908) (lf 127553416003606) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 720663361889681550) (lf 136347495596039) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11953940559313576148996) (lf 1144013269855010868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 1044959919126413348) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244337) (lf 120957017227296) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1106053) (lf 3482023) (lf 8117459208518689669180) (lf 1106053)) (node (lf 837765199679471754) (lf 17046945918) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130855776862350) (lf 8265069188806141919290) (lf 130855776862350) (lf 130855776862350)) (node (lf 16175194287) (lf 127552744914956) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 1089580) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 16643981356) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068102) (lf 1144037459110920276) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980549813) (lf 96766955749396) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 15301640197) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 963865983540953134) (lf 4094074925) (lf 4094074925)) (node (lf 53332287299617) (lf 1022431474152505358) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 855768597904474138) (lf 3162371) (lf 3162371))) (node (node (lf 1008894837821472912) (lf 1144031962157006934) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 118211393151171) (lf 9371981916323250487348) (lf 118211393151171) (lf 118211393151171)) (node (lf 108807751488355205487591464) (lf 1022431477910601798) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440955) (lf 127554355527716) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 7010609521500759752752) (lf 1204357)) (node (lf 1026919682161262724) (lf 1144040758250029158) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 125358150811726) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 78074720927756) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1812062219) (lf 3506557) (lf 118760409858116) (lf 1812062219)) (node (lf 91277957943849737030778894) (lf 1026938373388664918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 8486529196882861523002) (lf 16174948553) (lf 16174948553)) (node (lf 132506789224625) (lf 96766553096206) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161240211) (lf 1035923580733145134) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1144031961552699436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509769) (lf 9150666042126304673878) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164280) (lf 9932881940) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6241345557) (lf 1026922978548154426) (lf 6241345557) (lf 6241345557)) (node (lf 140200551768223) (lf 9298239972726016966702) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 15234940950) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 792721501656055840) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3342687) (lf 120958090969136) (lf 172037)) (node (lf 3288670247) (lf 125354929586220) (lf 3288670247) (lf 3288670247)) (node (lf 15906513037) (lf 126458199326806) (lf 15906513037) (lf 15906513037)) (node (lf 1859755) (lf 6493974566855176880140) (lf 1859755) (lf 1859755))) (node (node (lf 9961593105863934074886) (lf 98966650806324) (lf 1044953867785846872) (lf 9961593105863934074886)) (node (lf 1450033) (lf 1135039058096914544) (lf 1450033) (lf 1450033)) (node (lf 48933972369477) (lf 8486466157483194499150) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 8560181040999756775438) (lf 679987) (lf 679987))) (node (node (lf 118207768879251) (lf 1026919677798285319) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614280857) (lf 810743596075876398) (lf 136901614280857) (lf 136901614280857)) (node (lf 1802394) (lf 9298194966416557129828) (lf 1802394) (lf 1802394)) (node (lf 1040507) (lf 7674692293861860409366) (lf 1040507) (lf 1040507))) (node (node (lf 10478164998019837231116) (lf 117653516222471) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 104465954111648) (lf 8265069185507607035956) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003074083391570215076) (lf 1022431475360464928) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227943) (lf 882793494203629600) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139271) (lf 3506535) (lf 7231979464182001549372) (lf 139271)) (node (lf 12416589993) (lf 1135006072748081204) (lf 12416589993) (lf 12416589993)) (node (lf 52232104501263) (lf 131956831289446) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 846753702068322316) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973581) (lf 136350046027781) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 1008905279020367916) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 9372026966613175435342) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 6936696429023057936404) (lf 8121131093) (lf 8121131093))) (node (node (lf 3825475609) (lf 13825531982) (lf 3825475609) (lf 3825475609)) (node (lf 855787295844221098) (lf 7896044228741662457902) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1576312652513853518) (lf 1022407284762116108) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 69826975096895) (lf 720660609083113498) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 855771350710796430) (lf 138547525812308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15369576645) (lf 9150548929844295155764) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 1044959919260631078) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 91270471270436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646727) (lf 3473779) (lf 8560226102284798001212) (lf 1646727)) (node (lf 26941055082509) (lf 1144016570537721914) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 9371873833230728282170) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718415) (lf 6124994650483552600078) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 125353251864620) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593222676) (lf 963872580610506796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108004270018969750) (lf 1117019159478976596) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8523817079) (lf 7674692292762348781588) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959644171) (lf 16107217008) (lf 3959644171) (lf 3959644171)) (node (lf 12685107381) (lf 1116988373153251374) (lf 12685107381) (lf 12685107381)) (node (lf 12986944727638820388896) (lf 1022401787740766228) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3383707) (lf 114359544709146) (lf 3383707) (lf 3383707))) (node (node (lf 12013838499) (lf 1080987064931844192) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 9298276004821570879540) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 1022435876628267088) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244351) (lf 96768163708966) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 7969840207837843128358) (lf 155655)) (node (lf 1351717) (lf 1035953267547095140) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 117660227125306) (lf 1646665) (lf 1646665)) (node (lf 136905372803301) (lf 1044959922616074328) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1253521) (lf 3408249) (lf 990895278423507004) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1035941174596911182) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12396716465226540187664) (lf 1135009369000935482) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 62129454063665) (lf 6789122473134578204686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 139647037456428) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 1144016568389681196) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348809) (lf 1144046255204073556) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 103364025614356) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579275) (lf 16912539772) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 9150548926545760272430) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 1022425976996937748) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293449) (lf 127553684439066) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3490133) (lf 104465416306736) (lf 1335431)) (node (lf 10847144904496058220550) (lf 1144050653250650117) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564270277) (lf 139651802185806) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 8117234002149041668108) (lf 892971) (lf 892971))) (node (node (lf 11476787339) (lf 3441023) (lf 972886377472131142) (lf 11476787339)) (node (lf 105015240155279) (lf 1026943870946803808) (lf 105015240155279) (lf 105015240155279)) (node (lf 132506252353681) (lf 9298276008120105762874) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367650955440) (lf 7010609502809062080526) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83418980840614172431630340) (lf 1135002772535476270) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 1080989262411497516) (lf 1515577) (lf 1515577)) (node (lf 136904298930377) (lf 9372081014206750490710) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 7969714098252183502870) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4093911061) (lf 1144016568389681157) (lf 4093911061) (lf 4093911061)) (node (lf 12819308721) (lf 123157382692916) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280612) (lf 1022431474957811738) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 101165807632416) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1351813) (lf 3514795) (lf 846777891324133432) (lf 1351813)) (node (lf 7046766629) (lf 11678236718) (lf 7046766629) (lf 7046766629)) (node (lf 129757137731780) (lf 125359358771296) (lf 129757137731780) (lf 129757137731780)) (node (lf 7584194605) (lf 720652912501719052) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 102265185673274) (lf 15570108510) (lf 113811198713999)) (node (lf 11216124826914795094032) (lf 95663149137964) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974726248130400632900) (lf 8412724217184495861838) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 1144013269854748677) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638576115755) (lf 11677630510) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 9372063007504822370404) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675216444) (lf 108861718052886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521357582479) (lf 125351037140999) (lf 88521357582479) (lf 88521357582479)) (node (lf 14161584323) (lf 9371873829932193398836) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1044959918857977888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3391789) (lf 8560181050895361425440) (lf 3391789) (lf 3391789)))) (node (node (node (lf 335877) (lf 3359083) (lf 104466221613116) (lf 335877)) (node (lf 3959791659) (lf 14362591318) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967695) (lf 138554572243056) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 891789698342109196) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 139648581017726) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 13825065004) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 1117010363385823316) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852564565) (lf 87970862596116) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393367) (lf 14362386518) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 7896134300734210031662) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 1022435872064864268) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544365527102) (lf 96767358402586) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805829785) (lf 1026938371845161046) (lf 10805829785) (lf 10805829785)) (node (lf 98531217785703672605851654) (lf 8486529193584326639668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 15235219512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211577) (lf 103365099356196) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 286731) (lf 3211591) (lf 114360350015526) (lf 286731)) (node (lf 55528894341157) (lf 1117018059967332359) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 131953878499386) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899561) (lf 1859678) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1646745) (lf 3187075) (lf 127555966140476) (lf 1646745)) (node (lf 26941189349415) (lf 117658348077140) (lf 26941189349415) (lf 26941189349415)) (node (lf 16174948559) (lf 8855401027962940342330) (lf 16174948559) (lf 16174948559)) (node (lf 13577312604388730732592) (lf 90169483231246) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 11678048302) (lf 10403094675) (lf 10403094675)) (node (lf 134702859493557) (lf 123151745450028) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426865737) (lf 8412724221582542372950) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 891794096388620308) (lf 17114783975) (lf 17114783975))) (node (node (lf 837756402512576650) (lf 17046757502) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12819325087) (lf 8486511175887282241582) (lf 12819325087) (lf 12819325087)) (node (lf 123709555343520) (lf 124804502634516) (lf 123709555343520) (lf 123709555343520)) (node (lf 3211535) (lf 90170691190816) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3227993) (lf 891809489551409200) (lf 1597579)) (node (lf 783718705347707014) (lf 1144052852877934716) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 15435874388) (lf 15638143177) (lf 15638143177)) (node (lf 614443) (lf 5903633720499123699724) (lf 614443) (lf 614443))) (node (node (lf 3020038157) (lf 1089543) (lf 13288325190) (lf 3020038157)) (node (lf 131403384938639) (lf 1035953269224816740) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839151171) (lf 1008919572671791182) (lf 5839151171) (lf 5839151171)) (node (lf 958547) (lf 8560136005003482988558) (lf 958547) (lf 958547))) (node (node (lf 98966046916740) (lf 12080685108) (lf 98966046916740) (lf 98966046916740)) (node (lf 11511308765289616048152) (lf 1135039055815114796) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1117015867454570648) (lf 8855473106447699329120) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 7305658333195195957270) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6241624097) (lf 963883575726948359) (lf 6241624097) (lf 6241624097)) (node (lf 12685090977) (lf 139650057355316) (lf 12685090977) (lf 12685090977)) (node (lf 128108474179749) (lf 1044959918455324698) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 8117414157129253093408) (lf 3490077) (lf 3490077)))) (node (node (node (lf 188423) (lf 3457381) (lf 936849883871707192) (lf 188423)) (node (lf 11342766245) (lf 1035923582410866734) (lf 11342766245) (lf 11342766245)) (node (lf 129757137633420) (lf 138553498501216) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175177957) (lf 91268860657676) (lf 16175177957) (lf 16175177957))) (node (node (lf 113811198828687) (lf 10604306516) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686383) (lf 1116988373152940076) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726246480931749908) (lf 9150611994532729618510) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859795) (lf 6789077440436839301140) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 12482723845) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 126455514972206) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980386013) (lf 9298276032309361573990) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 118757322850326) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014032031895) (lf 131950455947348) (lf 105014032031895) (lf 105014032031895)) (node (lf 55531042021443) (lf 1080962874132299828) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1022418281489170468) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 972865486751203360) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598041) (lf 3408241) (lf 107764756545596) (lf 598041)) (node (lf 11745452171) (lf 16107421808) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 139654889193596) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16175194343) (lf 118756651761676) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 98964972404780) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 15301640236) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415255) (lf 1035951066443415636) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 91269397528596) (lf 16712114405) (lf 16712114405))) (node (node (lf 14563877013) (lf 15033475168) (lf 14563877013) (lf 14563877013)) (node (lf 4094124077) (lf 9150512897748741242926) (lf 4094124077) (lf 4094124077)) (node (lf 53332555800657) (lf 15234859020) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114775742) (lf 7969840201240773361690) (lf 17114775742) (lf 17114775742))) (node (node (lf 15100813471) (lf 1117010364392734806) (lf 15100813471) (lf 15100813471)) (node (lf 118211393167559) (lf 8855473082258443518004) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 15235252284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326265) (lf 118758262374436) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548899) (lf 3457359) (lf 127554489745446) (lf 548899)) (node (lf 810740302977712260) (lf 1117019160351539302) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352521) (lf 13825114190) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063144) (lf 6789041407241773760524) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3416479) (lf 127556100358206) (lf 1006739467)) (node (lf 34637770711055) (lf 138549069316180) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573265) (lf 8855446063959214129210) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 6936768483318561112078) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 95666572001326) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1080981565829988396) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 9371972927815693402198) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2039929) (lf 972858889681436692) (lf 2039929) (lf 2039929))) (node (node (lf 6241394715) (lf 963872583899070522) (lf 6241394715) (lf 6241394715)) (node (lf 17114325151) (lf 8855473078959908634670) (lf 17114325151) (lf 17114325151)) (node (lf 811075) (lf 1022425977131155478) (lf 811075) (lf 811075)) (node (lf 3326223) (lf 6789194540624220913696) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3244383) (lf 114361021104176) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 113260301500460) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027366541) (lf 17046683732) (lf 14027366541) (lf 14027366541)) (node (lf 1941675) (lf 7969687071156861091852) (lf 1941675) (lf 1941675))) (node (node (lf 1171471) (lf 10604306476) (lf 13959413840) (lf 1171471)) (node (lf 8781505959783715651726) (lf 1117019162029260902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134419) (lf 1144027563506171982) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 7305793436785970806798) (lf 974899) (lf 974899))) (node (node (lf 10256777027746147745798) (lf 98964972666932) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416622745) (lf 1144052852273938476) (lf 12416622745) (lf 12416622745)) (node (lf 14832787611) (lf 9372063005305799114848) (lf 14832787611) (lf 14832787611)) (node (lf 1121531562716496056) (lf 101165136543766) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6241624077) (lf 1144027563976278094) (lf 6241624077) (lf 6241624077)) (node (lf 104466222612656) (lf 8855274923874838855732) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074085041039229092) (lf 1022420480244023328) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309861) (lf 855771896439357472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3408231) (lf 120958627840056) (lf 1237127)) (node (lf 11879653541) (lf 12080889908) (lf 11879653541) (lf 11879653541)) (node (lf 44535523106831) (lf 136354743648356) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941733) (lf 7674692288364302270476) (lf 1941733) (lf 1941733))) (node (node (lf 7600842271574581174406) (lf 126454441500774) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1466419) (lf 927840484519739436) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 9298194954321929224270) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 693635712783958036) (lf 2007157) (lf 2007157))) (node (node (lf 2214797333) (lf 13825064965) (lf 2214797333) (lf 2214797333)) (node (lf 103916399648923) (lf 139649654702126) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701911) (lf 1022398488668962828) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104060407996) (lf 6789122479731647971354) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 855771900802187414) (lf 136348502523988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 97926681115941660810297348) (lf 8265105214304626065460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8781695141208057757862) (lf 15235055652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260721) (lf 1044923081460269088) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187975) (lf 3359091) (lf 891816086621175868) (lf 1187975)) (node (lf 26941055131685) (lf 927843788423544890) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 8855364999165921312826) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 6789068429939049660430) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 102263507337260) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 16912449580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 972895731106496662) (lf 1135032458745249876) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16443547829) (lf 7969822183543728963604) (lf 16443547829) (lf 16443547829))) (node (node (lf 7969822190145161576596) (lf 15301910628) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 68723570810925) (lf 1008901980485746734) (lf 68723570810925) (lf 68723570810925)) (node (lf 12986944728738600517712) (lf 1022435872199081998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 104463939911706) (lf 3195139) (lf 3195139))) (node (node (lf 3422855203) (lf 1026943867054456839) (lf 3422855203) (lf 3422855203)) (node (lf 127007486173379) (lf 9150666023434607001652) (lf 127007486173379) (lf 127007486173379)) (node (lf 108807751488355205353373736) (lf 1022435875957178438) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 6789194543922755797030) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 7231970450385677025328) (lf 1335429)) (node (lf 1026919682362613892) (lf 1135039056553410672) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399367) (lf 126457662455886) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052578913616040) (lf 5682263784414951669772) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3539325) (lf 120959433146436) (lf 9597722763)) (node (lf 97318524510375) (lf 1080981568917209174) (lf 97318524510375) (lf 97318524510375)) (node (lf 16175079633) (lf 9298185936127558189114) (lf 16175079633) (lf 16175079633)) (node (lf 1085498367919587536) (lf 7305739393590442262542) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7748434236364146507923) (lf 1080959577006932014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1035951066443415596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136904298930391) (lf 9298239994716249522262) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466033208) (lf 127553281785876) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4093861901) (lf 1080966174076698682) (lf 4093861901) (lf 4093861901)) (node (lf 1144019321196232862) (lf 9372026949020989390894) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 1022405086678351898) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 96767761055776) (lf 3162391) (lf 3162391)))) (node (node (node (lf 303109) (lf 3375457) (lf 11811930160) (lf 303109)) (node (lf 3825541159) (lf 126454441230380) (lf 3825541159) (lf 3825541159)) (node (lf 15906611397) (lf 131955757547606) (lf 15906611397) (lf 15906611397)) (node (lf 130857723248810) (lf 6936696424625011425292) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 9961593105863866925062) (lf 1294341) (lf 14496284760) (lf 9961593105863866925062)) (node (lf 62125695688749) (lf 1144046257351671920) (lf 62125695688749) (lf 62125695688749)) (node (lf 51133264076869) (lf 8855401038958056620110) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395718072385586) (lf 108861181181966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 118208171548823) (lf 1035926879268028468) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622825) (lf 8855247898978539700270) (lf 16711622825) (lf 16711622825)) (node (lf 14765670554) (lf 9371981942711529554020) (lf 14765670554) (lf 14765670554)) (node (lf 1007675) (lf 7969840199041750106134) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998020239884300) (lf 117656804573268) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 103366442483872) (lf 8486430114392524308532) (lf 103366442483872) (lf 103366442483872)) (node (lf 1892455) (lf 1022435873407041568) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 8560172043696106668064) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204807) (lf 3178857) (lf 7674701321951836094524) (lf 204807)) (node (lf 15637815465) (lf 1144013272002838580) (lf 15637815465) (lf 15637815465)) (node (lf 100949364644900102929465414) (lf 136354877866086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 8560136003903971360780) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214731791) (lf 136350046150776) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 1080962874132037676) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 9298276019115222040654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121131061) (lf 7969714097152671875092) (lf 8121131061) (lf 8121131061))) (node (node (lf 5972959257) (lf 688133) (lf 5972959257) (lf 5972959257)) (node (lf 855787295844221082) (lf 8264979110216524578862) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1576329145255452750) (lf 1022418279878557708) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 69826438225983) (lf 87971265249306) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1318945) (lf 139646903238740) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 9298122882434240004148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 15235072038) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473717) (lf 96768029491236) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187973) (lf 3506547) (lf 114361826410556) (lf 1187973)) (node (lf 33538393350157) (lf 113260301549646) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412305) (lf 963872580610719802) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718383) (lf 7305586271203111387150) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 126450682658821) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447603) (lf 1008908577555300396) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108003719927611542) (lf 1135033558256894036) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147495) (lf 7969840197942238478356) (lf 8121147495) (lf 8121147495))) (node (node (lf 1270046982567772170) (lf 16644087928) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091067) (lf 1135002771931168814) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961617) (lf 1022405086275698708) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178761) (lf 972862188216320026) (lf 3178761) (lf 3178761))) (node (node (lf 11476983971) (lf 1117015860944044039) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 9372062981116543303732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 124808529166416) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc445188930e96150c228922680eb01d437882df23fd01d60249201245e25dc497890b11ea1924107826506ee48d4142890b00ea020c00f822f008e48cc1488fdca46b1cec3e68801113e436a919c0471fd148c637086490e8b1cec3a2522f871e23027b1c59b1ec548b6384920c8f8b164c42487c50b4e0a142ee82bd0d411f7e3ef87cb90ea1f2a915cfe71e0e0bcc82444518086012424f8450a45306646cf44738ce6125423952278a9225ba3a3c73b0e8d435e13490d6a44b3b9c0cc8e4a9ec717f438592069ddb3d8c77681911f21488e11082bd0531488672581991ebd487e1078fe6a43b19cc24a86a4a43717f490cc66f0d41451e3a288a1a28e228282ed05d20c9205e43a8816a0bb168c82e4f599c6a38fc0cc8f589c6b06440d28e348efb1df43f8521789ce1b528ffc045008e47fa90ac2e90da9213e42788750fbd484e142884d11161f22908c63b0d49483e1078dd09bbb08ec6ee520d8ce21db2905c8a30fe20d22904c671072e1db2903c66f0ba94816386851f0e5d480e33a82cf0d4148062cc86ef0c0e16d28ffc339064147f643a884e8177013405d51fb8cca170a3c1c8830f0601ca8e5d1cb00e547e637086490b260c8418f820706ce169c3a291f7909a222c44c51f582ce024a8f9c4ed03b5476e0f291db0a3547c68eb91d50e6547be416879f911e1e7a8f6c529012547560b891d490f3225c43c86bea3b347643d1479991221e628f5c36d15fd47a6571836d160d1e563ec883b0f29479e0848136a3cb05a40a151e38a5247862538092a3a7304c8e98c6ea3bf0b645d651dd8dd221ee445887b0d7d20be441882e8f1b223c3c651db905e476644187b08fef216c3fb478b91221e2a8ebc17323ab03fc04951d387122d52477c37106da23ba8e8c42b0e5d473e0808092a397472c3c151cd905e472e441881aa3930eb435051c780aa0aea3dac8830f69284e5088a130125471607b8092a38705d404951c185a60b4404951bf84ce0dc41a651bd8cea0ada8ddc4b307920ff28dcc67d0ee646de3658538a36b1c3c33b876ca33346643b6482b911620aa40cc847103146ce0ba825d2363040c04947f990021fe242dc87510b546be2a18538914322843f887638e7a1d8c35b8348a35b43fc44951ab8a821b2c3b950f386fe43ca8d4c897108145362ca914ca34f1c0c3328760a34b03d406951a38d9e14fa8d0c3e30b85467e247846ea19710a404950c9a192432a879c7550eae1b1c87947ab911e1eaa3c2c78500e54326138827321911fa644187e88fdb20ec3f6519d8b9a186a8cdc6530d3d4666366835ca32f197c3b048698cea1a92318c8690c614656338876aa3271b1429c51918e221daa8c7c3e3215d463625c8036a3171b8c5e847798ef222523bec77d11261d128c4c26d071a0d828c3c0cf08e146160c690fb23051d9e39e8766a30709cc0c68362a303022c04781f4a2ff19ac3b348458ce21dc23bdc77b108945060399141066545c608a814a8a5f19348b887608a5714ac047852ea2fb062430b517b8e2245e61c8876e89fb0624869422984520aea27bc4fd0d9613da8bbc73d0e86453c8bac73d0e0619943b145c78b2a171a8b9c59b0cf20fec38985da8e9b1b8c3a65171a29e1d228b7c255049e16da433c77d10ce18c28b6c2cf077545ae2ef85c4a2d3216445351678b3a167c01b5165871e0d928b1c7050ab61d828b0c55322bf19643ab515d8d16456e44a889710dd4566866886ca2af197c8aac73d0ec5454e7dc8f0b034a398a8a8c201046d453e8a388a090b3222c42c514d87c6171a8a5c4ad09bd1d8639e8760a29312cc27f51479146224a3e7c8750f9d4516117867b0465450e198807322831fac3c2c86b0f0944fe1e283fe864b011c12781f904350c6e18d86c7064944f6259853a8223044c08886d4a2770b7c1ae5139808a1bc409851378d9a1b4c27a4fc3881a105c7e15135808a05b404951338b9a108c8934fc78b36173c31f4fbf83f208627ddcfbb1f8e10247df4fbb881e10547dd42ab85560d6c0ff8274a26319e431f512780b2449a897c05904a6024a094c10f025144b6124832ca257043c0b681288fa7090c007800104f608443e982c4a253022c0448077224f08cc01a8400a24b016c2118092a2473f6c3438fcca2430474021812aa23f166c38786d4a23b0d540c740b5808602d23e9c7d30f6722443d9511980b2446288dc24f00b207e411942a38546445a88cc233003e024a88bc05904a208d2002c011000a000403983e50efe2036447880ca22b1c2488851138936024a888c67f072a1db2887c6550de61d4a886c33f0682024a885c42d01254426086812ea20f021c2965105895a140c26f51038d0211d2880c183030e00da87fc8a30fe143f68708576a1f71b4c2a050f986ca43de13882730c2f185c2a050f58e7a0e2433682690ece43641a650d58b261ba432590d4a1e718dc1ae50f185be0c8a877c1d7054e0752876c5030aed43ae2cc85b48eb318dc3ac50e98f46220c3c850e78d8a14fa872c339063d438e213872ea1c3433441f50df87b600da86ec4b30a71436e372864d06ee1d1286cc8a50fe7225c3f950d785b20d2286ac20f0b51434e2598540a1a30e5c3b850cf878a107437783dea19b228c45050cb8a7e1b4c1b150c98a7e185e25c84bb006d185630a80910c2d) (ReplayFast.packedGroup 6 0x142485f5257820207d2876c54521d949562a68538a493097c30c52478066050a8fdc115028547e636e850d0e350b263c087d9059112de27b84f5096e050a8f3c6ef0c31478e324874aa3ab142438d435184d20d428dfc25f0c39468638488a2a23b03d406b50d7a0b21c6485f4e35878a1002451c67d0ed5225e0ae91429123141438d488f8e7647e2297c73b0a5d222e02a9248911312948f145b58b3216d2441c707234122062ca924690ff069c71a487d8e7e435a43ac04f23cd21ce2ca91fa90d709748ea48618e7e46fa114c26b04512156050911c869b1cfc1a645a58b2616922e1c5950b85084601f821087ab01041ea43d380820f4a1ebc04107ad02c601d80b0826f013c09b413b809e04ea09cc04f027104d60278134824f00f409340b9809a02e205fc04d017d02f602680bc844b0144112422780a2089a111c05104450f9e02983e687d3014c1f443e580a60f921f5c05307d51d9639e87648b8b16542e247c7912e1f1a411c8971045212e44b884a8f0f228c3c3484791462152403c86b100d1efe43587be8faf21ac3eb479390d61e4a40ec86b1039204e43588129023220c4304805910620123dec8830f791e8e44187a28f37220c3cd4801910620423f1c8010fc51f3640087cc904f211c41347af908e1eba318c8750c61219643a8872909b222c44447dd91161f72412c88b104920f6445884c8fff1ffc41e480b8ffe202a431c7ff10c920ce3ff8832903f1ffc40f48158ffe205241dc83b10c51f6641d87d88f8320ec3e047b790761eda00cc8910031200e44888028f5b22443d64775911e1dd241ac88f10691fee44787fa8f73223c3dc46bf91021afa43bc87f0d7d1e2643e86be8f0f21dc35f40738f1201ca3c0c78700e51dfe3c080728eef1dfc03940198eee00628b5c65d0b2a45aa8bfc73d22fd0d2639f834886a31cfc1a8434b8e7e0d2a1a7c73f069d1d0e39d87428e971cec3a547498e761d223b4c73d0ed1169e2c985a68b53164c2d452278b3a489a8f2c05723c947fe37891fea34b01548d252078b36481a929c48f0fe111463298450a377016c8dd515180b245428a2c0592289494607d80b4a2df16648b7513f80b644fa8b8c05722e1458e33591629f7f093c7df42ab81520aaa895c045225544ce12a9132825301140945201814202d2117c059045d08c602c823084670164119423780b208da200c05b0801101602d840487ff016c1ff43fd80b60ff2201c05b080508d602c82348433011c10c42058b3e08121e5c59d079504be022812e8257011409540d580aa035206cc05501b1176e2cd85daa2130114884414580ae05120a3c057028d052e02b814a8293015c0a440d780aa035a068c05501a1034e02a80d2825b0114096414380ae050a098c045026116de2cc85b68b7716642dd45d98b3617622ebc59b0bad17562cd85d48ba7166c2e94217808e085a10fc047043d086e023821a843b011c10e43df80920f7a86dc73b21b516e62cc85b88b7b16642de50cf8c9e4802726c049219d09fe13f827b1c991dd63ba8018a4930344053863e9e4310042ce83c90da938be7178ecd03323c8208fc6d5023e4922927c63d04e609c436a924d896a12dc01b524b9f6a41fc2ba9084a49318f40559166a48f19942e252458d861b2439752438dde181c39752418c96083c14247398e7248fe02d84f6a1c7164c2ca8d3c9a273ad4149900a9997332c2ac85571985332e665855b1a2516d637790e30b6948f67b3923b8326394291acef903223db2919c70d09f21b1439947398e1a13dc27c83c907fd1cde39b86c10e71489e2108427079547b629391eca41705a40b387328fe319cc23847c59f1a3b8c1798fa288a319cc24786a480eb02140418047008a01fc040898500ea480c2fe84510f8a0d9c91a833906351f1603a82cf0cea1a9490185fd130a012490087c50de20ce48ff82d70d9a1b4c39988f512ee193403f80830102021488c873b0fe2099c90586e10efb1cec3be520b869e25260bc85409263152c4ef47f1810a020c03f808108a20b3c33a87f105720ef42c281f5038615023f8c393118d1f1603a89850092480447a897700fe020c04092030bfa021488c82cf0cea11442ee911512620acc1318951131624bc37085930c9a1cec10782d90b4e1f1442688a312f6222c3f888770e0622641a786bf0e9605e4255893f8a8614fa498c6e10c9a480c2fe8675222a1cec1c38393118e099c4988949127e19948a3493184ce083c16c920b0f891146167867504da0e3488c82b280eb26140249201008a011c03a84510de20ce48ff831b05ae0d9c4988387245a254491c890a92631cec47a864d12a2099c1a487f11146224c4bb873b0dc21d2c48dc54b12c111464c280750092480491a8451245a246c484893b1262252432486e11fd309a4919491b88a248b44c28075246a012490086e5244e19347f4891b133a28441329233871248ca7f4c98500ea48d42289227121648b491d8047041e3fa2913d227121546a62be8895a3522252913d22d00ea489c91dc95124730e244c5523783de0ef2228c98500ea48d4228522780ea489a91ac8ef12620ddc47b52338cda451e39d9146a45f05648a1445180ea1142913c6e50e76012490088eb11ee23f486b86490ef9114649783870e76012490086e512a225dc48590d70c92)) (q (ReplayFast.packedGroup 6 0xdcc3718b5aa81b1b3418e54018c8a50041b387490e8a152c372837d16795006322940d0a86152ca0087450dae1b9459e82df16f2245c48a90c90316460c32b940f042a437ca09540f85be503aa09d183089e111c07e80b4a803152ca0054118316503e878831d02da04aaa06c6450e921d0c1bd86e3158d4e2e9c588a6a817179c2d2484b9096221aa04c657088e113c87580fd0c1e183404954078a920dcc3a454058d961cd2a01c64527f215243a4940186f62b1a9ffc6e506da1d12870d0e10ec145668ac8760a7fb12cc36a53fb8a8643729fcc5450dc61d0a9fbc61300ea024a9fac1010b0a07d29bec7270e461b5209ec031005604f49be53f382224f5a9f8c29704454fbe200913107f94fb60a393eb8232045c36a53e9813e03c405a53e787ca1e5e40a8796a7cb19ec15953e38062071c97953e1831e4c3406853df89864f760848126a7b718cc22553258c324c9430f53d9888a18fa9ebc16b02551f0e0b3825306850fae2e0822507d620543e153d5807603a43bb53d38aa20e1234bc6970d2218fa9e8c6f70b794f3e40a87a8a79b15d485f53cb810e14ca9e4c0fd09514f1e09a801304454f1612f8736a787108c20153c18cfa11c29dfc67f073a1dc258cc63308992c3658c850d0a122c3258ccb130a062c629dec4dd1e9d4eee0b98532a7731a1c86353b78122022425453b58bbe0f529d9c11523c94ec69b5812b0a6a1bc408853918c8a4e429d7c40f0f054eb619a83b4a75710f431f53a988ca03529d3c5af07bd4e9608d86d4a74707f410d53a1849e08ba9cfc4ed028d4e76269852ca737043c09553998f2620e29cbc09f01e2034a3b1d0cd21fe1d8a35dc6b30d764e568aa9393a1b20d229c8d15d0e854e3e37185450e8d432e02490caa71b12cc27c538b909a1c729c4c62122a94e1e3808c42a3ef47dc2d24f9b81c2037c7cd5385813a02ea9c1c0ed01c63a12700c4171c014e063c0883b0bed4dfe32686e30e894df692684f8a5671b94959537b8e0645d48b48872a6f31b3436984f89c6b107471a5377909a229a9bad0eb07ba38d29b9c6e122ed4dc63b390e10af54dbe1bd936d8c9a1d229b5c16f02614da60b9852d011607d29b3d14f0e914d96281812526c712b4265536182ca05229afd067075241229aec0f301ad4d6e3cc87a0a6b319b43b453578fba0be29aac12505f14d4e1238784a4ff1b643a34d1d86f6340e371927e99cb340c672850d1a39340e28485031a054d4608a8144a69f18ec1b2534d8cf21c4c1fd85d2a697083c37485a6a6930db443e53478dc61d1a97cc39106fe4bdc97c8752a68b1bfc43d534381fe07d29a0c6f507061d4a99fc6270e954cf6324864d164d493e16f924f22754cee1ab86d4a673208c45253378a3e4c8299ac7130da94cce24692d78cf24b5a998c657265f1bdc875516f8dde45ba989c6e50c9a4c4a414c82310514cb6384876ea65719343a153298a121c7a993c39106fa1dc431d913aa64b1c2c2ed52af8dde4aba991c70b26314c361c6930ca6431c3498c52a18dca4a8298fc70926314c7628284e0a637141426353198de20ce4399531782c6050a98ac2df06c54c4e1bb874aa6230b7c1af530f84e60d8221fc43f0c7d4c3613692cea6170de43728746a613188c3a153078f0e224a982c091011a14d2872c6f121c94c0e0b48148a60303e422552ffa5fe2fe41b58ca2a5ff0de41b98bb6a5fb094c11a52fb811202340fa52f98c6618dc8cc52f78d821b1c3b6863b06b92cbe97b837906ea2cba97bcbf906f62b7a97ac2df063d4bce0b28142a5e3195c1ef52ef84ce0d32976c6810c7d4bae332837b0a5d4ba616f86d4a5cf1b8c2818747112a15e2176c825109a21ec26582ed0e3d4b9620c824d25c7472c24352e1914a1de43a152df8c921b843a152dd814602d296dc17101254b66246854d0b1945be385916ea5af0fec23552d58cf21b1436083fb0ba61c9c27a52d38dc61c1428192d1a58a15e2967c37d22754b362fd872ea5971c3c33b876aa50b0e3494252c986721cc2963c80110354b16420883f25871de486692c18e8618843b052bf8bba1cba956c5dd07c2174a8b7c5fb0ba61764319867b22de4ab411752bd8bba4aee280871aa573453c3a252b78cf6174a95ac1fd042d4ace0928379099e1d2c958c82711394abe38585fb0e5e1cc4280833f09be0f842e985d90c664514956c1f90b6d4aae1e283fca4eb154c93a52a98a4e180c39752a784861f62952c255045d4a8e1f0846aa5430de43a5480b87a6202c039529f8caa1bcc3a8529d91064a6e38d8847110916d630685b487bb195c1ee90eaa4f3195493c5299814a034294bc779110d4a560b38142a52700cc1ff529182ea14d2947c1f322194a361308618a5171b6c2f0871ca5130adc15c826b04654a1e0b6812ca50b09b41ae52839fb63f4438c8fa68fb31e043ec82c6a503154c2c650d7a1ae431a93fc64d0e9549f609b927b8f3e1dda93cc6f321d5479e386808d0a4a1cdc8f38732a4ef1bcc32a854f0ea149d632c8750a34b02948d25273814a034a938c115031d49be246846aa4db1c243b552698e0e22a493488a6a4d70b341658092a4d3216c415887309be17742808736a4cf0e54932c67f0ee1498e32c85510ea1498613483730e9646b41a6525f81ee035a92ec6590ea5496e33e9190a4b3) (q (ReplayFast.packedGroup 6 0x352a44c1ab1aad521e6c585751b1152163d28136a907115426b8caca90305ac098547b826e47bc28b5475821e04ba5fbc5df17ed51be06e87849a5f1e3405c49c78b32167c4e34d2b9a5634a42f38d2e9a5717842f28d2aa73f054409b51db81d60b228e8ce111c161c646f3519d818a11c2894c59b0b3e08ca10dc5990b3e096c10d4e839be6130c7054db99b72130c6df4e058b3216741ef4d9b9c16380c2ba8dc89b1b05b40984d698b32166c03e807b0c31283e5078d69034a3632507c1a9035a355a4ffc6110d3d27de36486c3085a47424f6c55b150527560c3818322cd271e12c821a938737e470284db1b3526062cc859b1273023c0468618916710b434e88b1820612a2403c65f0dfa455218cc04f06323a023cec7810fda44b2394c6330c6e0ada2e7c2f3025a39ea2d9c169273d0c6645980531d7e173c2768ec513020c6473d87291d7639341e289bd0dee16b42d98eca8e530c6473d898100a63afc2e784ed1d8a3b2426988b300a23a5426188b10f3a24e440389430b420c9474785a305e63b2c75287290f85201e02b856b0ad23a2c76181650202024c897824f1d4a0bcc747479d8986002c003805f00c60bac093879d100e0f4a18cc98100a63afc2e784ed1d8a22cc0288e9522120c6418a86f10dee3a3c75289bd1d76270c76582552339270e38c85a3141d26f61e283de9303014c75f85cf09da3b1476484d31166014474a809107e6108c20f841d223608cc7658ec31d763a3c01885690b46250c2618e7b22124f5c37b858f13ed250e005805f00c6145c1eb893d900e20c22e7c8b300a23a540298ebf22663b2c49e8ec51286023c048841d0292051c75d8031022a04341198e831cf6173c26189d5137a14244e181ef03223a2a4a1c93d1d8a014c75f80511d2a44cc7658943028e05940b181671cf63a9439b871913aa27b426184c10a063aec76389ff086a163a4a1c8b300a63afc0198031021a100473d85cf0b661bdc1ef8ebb098627544e387190b463a941898e8e8b6722cc0288e950f863a9438c89d51286130c1798ebb1d1e16cc1ef45cf80a63afc0288e950b9e1b043788e4d0dde51bc75d8e8f0986168c4e3493d80a63afc0288e9522663b2c45981690842051c298810d0de2393439586ef1cf63aec75283251d1e0bcc2d1893c9167014474a80531d7e35ec459816909da10840a3803327d6174420048b380a23a54459825304aa1cdc7528ec51d961c644c048b39af6014c75f80511d2a476c745816511663a94894814700624fac2e88232a253014474a816500a63afc6bd84f328e64fac100814304660704a3a8e830f860ebc1818eb1033639ea459d1db1d1605940288e9500a63afc6bd88b3225213cc9f581eb028544a60a391290ba24faa459d1db1d1605940288e9500a63afc6bd88b3046600c41009473028d22ce76280511d2a014c75f80571af617342e894751d964fac38c814711660fcc049547389e213cc36a51db83be014474a80531d7e35eca3d84f109e61b549f5820123b608cc11b808d04a2094c0a183930779476e0298ebf1af613cc27886d509a63b14a3980511d2a1734a3a8ecb23b61c6475287c305fe0c0c75881a71cf5476e02e805f00c6476aa3ec82f28fd51ee76280511d2a014c75f947b0b7e17342e8947528fa3b2aa3fc7b103c951f66bd93eb28e6014474a80531d7e017402f806300c251f4752871913aa051c04781631cf6079426187b11d7620441e285f30b420f7aa3ec1670f86051c17181190da951ee76280511d2a014c75f8e351d7651ec88d91331d1e16ec76585a3138e27942828a0ea8f744cca3d81670e6d51ee0a3913300621cdca3cc253046551de0868163028d51d62e685d10e5d51ce2b58ec8a8e307e410b4ff9852e3fe22ecc25104be1762a37c21b064a096c2ea546d85ca09c41ae546b82d604b2a34c5db254a174aa33c5bd04b643aaa32c14309fa051aa31c65707b616f2a30c18d261d517e0b78128a8171b6ca05545d8202040c1dd545b9cba3f9413e9022a603040498054598ca6128c07c844c87b3194c24e83d90895438628686fd21c215e2a2bc0f32531515634d86950c7d292652485591499514e02b805503b943e60c490fb21f146368c68538a8a3153429e50f9831243e2a27c3911089513635383b30e6d512e88680930c261cda96bc48f25ad512612c821ea88f1c4c92754458cde17f434f54278ce2509aa21d2b90ec11aa68e086a78d5218cc35354418ca6127c34f48838b2a220aa1fc743252e1c6aa1ec7110edd50ee018822ea8731bb4931543787c211dc235529d8cc216542f2929ca86b211c4495433913621943445431810e050aa17c4b309e950b61fd871309e950ae2f3871aa85306241af51318b3644c2a13c3910ed950960bc90d29097212c2d35423a2aa18ac1a454218e3a507e4268870a83b1c4c2e9541b8bf219bc34f541983d214842c754178ce24642a0ad37722a9504e12d821ea81317ec39a540387c6458c2ad88a9102e117a3aac3830ea95006133834896f319649a04b3d8bba0af43454ac7891a111a48bc645122e48c4370837b0e86152c5634917a8061914a0094130a86152c5bc8b7716b60dcc9ff8745167a1b5c36c8b7d282a245448b8339282e14a4a0487310c1e432c25081f30b19505e98c94158d964952a09c7490e86) (ReplayFast.packedGroup 6 0x51259ec67b05662cf42ea55a18bba1a2aacfc26d22755676062846cab3704340a245a78c921b842d35599897214e2889c4a122254e2e2f3938b100d565e384876cab2b12cc92a55938c661b043b6542187760ee415e832728421a2aac8c37704ca0afc86d92412b1f1f3444f52b9a57245528f0c4a523c14d269ff91ad269155b60f783930775500616c836928014fde30893f6927b104c49e431588120c52a83c1532a0d0c0e0b6830287d7103c1f5529d8e0e4a72973c54525cd3c8602d8f20aad7021c9cd556382c255aaab0c4172ac5552620d9560aa33107caa4455f813a157aa01c6fd2a3104f6040813ca62f043498b53758cd6500a35dc65726e918a631486baa3cf023c8f35565881a55b28e7c057239d53de07194f6a937039ca4d54ad81c652b2a58c0e3296152760aa949ca7eb05ac9fa53df82aa4f7a954c70b25514a2e37f928aa9df096ca774759884655921c0c3810eb1531e0b994c6a9d70954a75540b8c86502a441c6671105506e327941a9a3b152c68e558d84ae08627cdc0e31f354e0e0779382a67b191499e48818e06220243ac14f10e921ce38188729a5f038416387d19a5e1f42068c0f101a1562e0b5939aa21703d48854319809a0c624dec41d1379522e078948aab13109c70252ab883a4aaa89fc41d227d3efe0238fbeab0f1a0406782baaa8f0b8caa355858e124652ac1c60907b955feabf8ced161e193467995818de6498a8ccc391233155fe3258b0eaafb10bc29a557b8d9614fa8e1c25d238555e612f861e9bcb05b46f25577aa060f7aabac41701de1ddaab9c42b0a6153be21494ee9bcb379418940d1813e4e5c34080d0aae30734939956f8d024a62939c1cd24e555b626b845507c955ae38c8330a65f085c9978218aad31bbc2db556781ea442c31f55658b9a0ffaab1c56908b21212ab0c24d02c21e0aaafd4ed0255557600583d2aab703ec900555981ea4a62aabc63b08e9552645983fb2a9155561c982b0aaa700a41ef54fb82de53ec09555518e1a13faaa7c0f701a9387e12f8e1eaa9b02a431f554b8206097c34e82d4aa931a748df554785c200daaa2c03504314e860fc93a0aa8719ccaa0c6530c7d54fe30b953d831600da8e7c165239d24f649e83d2aa7719fc1ce876caa73194c929888b854203d44455537a2b61a32376c6ed24e954d636286cb0e6554ce2ce859b0d9e1b2427a9531883e0ffaa97c0df28fd53c69c2810b29e14f2e3c6879f0176003409a42b981164f2a158c2b90c760ac25b5c67d0cfe19dc5b54759a2761bd43ac551daa225474548951d2a2254b62a58aacaa570b7c1be90e4897712ec29c52f1a5e21132a94c449089a195c4de5527a2ce39341e286d505ca00daa92c89b23fa16a2a8ec5472a39548e0799272aa3b1524a8e552182d604ac9cd81130a7d5476a888a96aa2f03e49005511aa22545c2a5951caa3f1c1c282929caa3b07bc615551b8c8a4ffaa8cc6d92885545e0f78c4eaa2b332c69c5513816a1122a88c5470a9230d2a87c6cb0d8a1cbaa65c41107821154a65550d8f0a20c428d550b88da38d433c8470aa13193c2db5507865e535409a550587fa52dc20053a5823a4e92a81c6570b6d53761e094dcaa0315942ae54ff882a1e12a7ec04108221e12a7dc025003a05bc2158092a9f3108404954f7813a52b2a7ac7250e560442a79c58102e614d2a78d0e9026953be2d7861aa9db00ac05a493d927a145aa75c5cd046553a69cf91d903c9539e21483dea9cb108c20054e382ea1cb42178530a9c303e405a5399884e14b22afc0e308b2159405d93990abd537e3888772a9bb102c1f254db84c2024aa6cc153049a535e09a833129ab1fb43d3535183824d42a69c09701ba02eaa68c6070c9e1a82a67c42107f9533608a8146a99713741f248e984b64492473c8e911ce024aa64c67d0ee1531e21585850a6553160879492a75f014c9d754c3803a009404954c183fa0ba2a5fc01b0046024a89cd13902550c4e088812a86030c4c18086d4a97b102c22a8484a977021c0458534a27344e408854b98e1a1c2c200431580a60f044054303825a0c0c18a86d4a96f19e42ea54b5861a44aaa59c0a30c7d52c622c80baa74f10a49d354af852e02e2a38c24f28e152b622b80baa9570a4c05c54a983a24a62a53c16926a1529602180f90125528e20483c107ca0f4c401880e8ee719f43b954a18db21d12a4fc4690c7d0a8615082a90c7d527626d8136a93709f4058428b811a023c2e6861c85070a0c313828aa9330144a4bc7810fda0cb2a4ac02f01a9524e0b7812aa20f022c88354918ca6113a885c0a70542035270fc1032215383602084130f09379618a8d8c90ff21fc70f81951c4535866b081ab032a35626eece070ad638326eac0a522cd373e6d485751b4d0bbe1778dcf1bca0bd46c14beb829e042409a4be98b32166c5f3cbe717d617945f44dcb9b9637746ea4d8581e2027c0684d619b46064c6b04d818f0a1c643f5833297ef05bc29a4bf182c6043409542f197ee2fc2177c2f11b0a0bbc6c042f185e20bcc6e84dcb848e09046e54dd3808200fc6e9548fa91e069c0ca8d7ca91f36140c88da2a91303940768d64a907520c6b081a51b09520e0d394889b731b2436784f50c7211ac6bf8dbd1b7636fc6dc94831b89271e18889c6a91b1b0c3a9548b813e)))) (q (q (ReplayFast.packedGroup 6 0xd9c1c18aed2cea2e9a4b8c2ed109f15448af46bf85da1afc328934118121b745d38c4915da0b641b48125109e25b6ac08c46909f1784325884e8d7f46d46288c0905da1b74b3e8c39095a15443289341174e25b44b886852ca64a7c1b38c470d7e2bb2b36c13f03ce58fab01c031031d382606796948ff305a4abe479d8aa2464c931475f89665a1486942edacda302436e87f905da313c61c8701108a312cb0182da85db1c5c3fc852b0e7e1b74627897112da30e462884ad0a0a1c041c48b4b14d20b6c44d889911262194415884d219a56ec4489163049a306c8c380cf08ee440c1f084df09c61d7c099848f02a6076c625951d1c123b1432285ed0d1a0bb4070879c8ff3313ca1e86dd0e2e1fe44b7897318a2312c37e83890c8a197c5a58a690a961d0c44d889310b6219486691972d3631242f285c30d1211dc22a918718355a6e389867b2c3e5a4c1fc9699a202434a3fcc6dd0e2e25bc4b98c510dfa0e245a58a690ff23124869817913aa0dcc16d889b1126433487f91a707122d2c33a8a6912da25c439f954104c62bb41a7864d0446591c60d519b891e466ab4bd3eb02955a561fd9102ac3f09acb0f47f98cea166cb4983f90cea550486980a904d61fe2b49c713096613fc27a85d32d1304fcabe566d8e2e5a24a1e966cad135a24604968f189d5a460bc913cad1f1b74628837305b61bf444990cd21fe4554315942506995a36158825525115a2e0b38146ad131c5cb36c52b2cda30e2b01c89b1132216c4269603236a3122b01c6dd0bca197444885c30e3630e41f085012c05582636e85e72c115a1e133837126fe46b41a456858e260feca1693b309fd5a0e2f285c2ad031bf48cb567f904e132aad2c48f2b4959f62a890dcacf7166c30a8e10acf30b6417d5677864e0ef2af6c7f52bda0d3ab3ac12505b2213e107934b109e0beab39c5051dfd59761678868ac2f141425686dd104a2134b0b84cca72b0e2433682692729585eb0b88908ff3060c01b47e3aa9a063a3c4c81d0fd51afe16c82670dfa1cf42c9864b041e1e2435f91fd0f961f8c3fc934b24820a2417b83490bd617a4073832b07121f62b29c6510ead212687f88488f770dc4b298d0288630b3c1584347819e076a16ec64f21d50b6e2a5965c844719942ca838910b60d1c16e82db0c6210cc218845b0032171c43987bb0482088ab38c899104a132a9c4d3890e8559bea4581d8acdb141484943db87b60f2ab35c6dd0a220cac38f5669870a0ed295ed34d257a50b2b33c5e12695171e33285c6ab970de4ae5566585b2578ab31d30509f15986134834e9a53179c694565f84921e72b2ec3730e8d4ab63808505095a20ac42684df255a22429bfc37126fd4ffe16c930727fd596e07980d2acb3094416a5657a10a423c38c9048acab1c4436a5653a35a2182b28c3050da9593e02380450645566e0b1959aac9b033c158564b9e3642ec261909eac931c5c26985050a564152314c73d0c51591e0679252ac8b19b48aa5607832e581a4f6c9ed1535590e32f86452571508e2f3940b097e1c6a314c6290d7e21ec3fc88a7284518a63168628ac83197c95c563f83b6075c05280d4ac7b421483784c31e0d58ee04b80dd016158e62138534ac6f13e427b84b507fd54e6a9c8450ac6b06340c59166abef5534afb56339faa3c6c0d28e70a3570e6c0c491aaac630d6431f562f8bf21a8ab16c48f089558aeb158aea9c6706c4719562b946658a4562461faafa10bc30f56298e2254eab13c049008e16f2aefc4ad2bbd4c76256931cac4b153422656238e3612fc2d253458b2a4d12b10d617098d227e3f1889eabb71134aed844eaa1b106ca8655e78a9a579aaf1c6e30e7612b4af1561f845a2cf2b0ec5a307a9569e37795a6a80b1b14a02561b88321e0ab0cc68108e1585e2ee83cd21d558562469186ac272ca42ef8b2cac231c2c2e9560f82b2132ab06c5dd2c17195cab456098e3612f4a0556078322132a2edc05900b6176a3dfc2230f7e1e92b02c65d0bca1bfc2e256038e2250bab00c65721d557fe01e8041099d57f632b85b8abf7198434555e38b2a578aafcc111025d48560198035242957de9d2818eabeb223442d8882abe7192c2d255f1904e21daaf7c03507b6569a448c6dd112156ee36e95baa63712b498d55ed82f214f2af5c81b297957a6340846a91231c04448461f811a187aaf3d4512b324402af2cbf103ad578e383887aabc319dc38785d4abbf141426555dd805e00cc0c7531d8e024c72aedc49b07bd5766246844cabaf08b438992069f5f4fa40ec4e5b9e02396c0d28faeabab06c40d98faeaba705b49cd55d1a1ee43ec1b150df8dee437a6a0cd410bc2352a6a7c5e71a9d573e2988588a3570d9431d91aaab9b1b2c2a04443888618faae5c1251e0138ae0d381ab1c55572621383deab8f198c34555c58bf6570e38585d4a1bf195c87590df0b6d5706039881f090956fe10395bd8dde17eca8155bb8e02141438f55b980b60fe401b55b781fa4802adac5df1aa556ce900844cab63179469f55af80ae01540ed55ad824a2feaad5d13723ca13faa33d4670c3a43aaa8fc6dd2a3d56a687b90fb06c9437e10a90deab4f16f4a338216ab4b194c339925308d64fa44de844aa30f1a048c355a384da0e641b252238cde1a8c9119206a81b1b04a06414582ce) (ReplayFast.packedGroup 6 0xdf4363835f0dee06245354c9d87ea13fa22dc28f0eda5ce437b845b1a7e327437e866d071234ec8aa445b8dee302c37b845b051e316a22dc76d2e720e2469d9174851f1b043b586f70de219c430a865b0d82228c3b697390dae1b1462a91af18a619143a1889b10b61cec2ca86ff0bca431ca1a9391051e3074318845b0b854bde2bc857702ba03b4a4b4ccd86fa0d7a3b6c76d2e852c061c8837d25ed1db66668b010dee316c360867f0ed9333637b8b01072a316a580d73f05da5d0ca1083872e721bdc666930d0dae32742a591770c9a2c02666d7390dee333469dc8a50ef20b6a666c6fd100e45d48aa8d3b0cd6333424a9187155d508637b8c532e72152cba1973f05da1bdc53597390dee07bca108c552ada5d2e1879748a843199437e86d70c8a17949c89421057a0c3c1de5749859e48dab9fd73f2e871bdc5a6573fae7e5d0c36b97390a8a1434ba086ff0dee316c33297450ec24b142bb88a7114a11dc426877923f21d0c2ee864118aa19d4ba3c2cf0d455d1637b855914d63154b238c1cae871bdc629573f8dee1b04b9f57418dfe19142f2943eae7f44445a654358c8a5814a1a8742ae7b0e3c1be9428ae771fac19657398dee1bd462c57378cc2198c5b94d458bca177c6a257358c0e1a9aa11c6fd28455cce2a286e30a1a1bf496857318cfa11aa938c0a524e15cbe235972d884210028d9c7d90492092c38e45b58c9e181ca6892430b6a1a7c8d98730a9b710b4a6d572b8cfa4342b94c52b217d5c9e2ab8705232d5c9623e86450aee22543a15723872e4cb2b90c6fd0ec15c7eb8d843904d709ac976571d82e6024c2108497885611b2114c0cf21a65c6c34091872206076c1358229083e125c09f91192b0d5c6e067910107ea440a9e3c6790d821754898829f84a207fc14f822e8f7b1e8c3de93c6ae33025c05c57178a6e1b52b8ac14902861c349f55713884e012402a80f523855c4639584e90da95c3e81d8ef5098640b2b86cfc11fa2130c773567f82d604a23f0d67f0fc15c2e13692ecadeb194cb7a56678c96599ab3dc5992cf50b6e37182daac3b1054b0e55d5834a5752af7c6572bdd5c2624a87f0aac3038cab05563849a558a09ec079027958be327962ead531c14b5445c78e06171ab16c6532c594d2e325934a8ca319449a05707a24a024c02a846caa4f016ca935499807e5262b77c3352ddd5c1632986a0973317846a14b8997122e641f18b70ae0758fc07a81daad0b153cb4286332e0346dc3b556ff828e00ac06a56fd872e2112b7dc6c1232945b61c9916cadf3127c22656f784565a8ab7ac49f0d495bce9f48e352c595bc6247846aaddf096c18d56ed82d258fab24c369166d56ceb24849f03e656cab75c70f11455b8e43d96e2add3095c1df56e787064582b72c1991cdd5b8e44c82da8eab1bd43aa56e180a6013c27156d9adb24b7ab6fc5e72db55ad633c96b4adb31784b6c56dd819e440a8afc6f705c2457aa0fc6430bce50aca0f96db8cc211f434446558caa4d02b6cd29723f15b5e1cb91b4adab1c4436a84ff226e05a49f58142ada71c44b68c3970edd5b3e23b858eac4358848fc56ad8e265ab2b5ad6b50ebd33a62848ce8ad9b031408256cb8aae42fab64c47d0d195b1e32f8688ac5f19bcb1756c5a58a15da9c4c887110a1de48669388ad8711dc2bb56c18ce618faa3dc15528f550ae36d942aad7f12ac2a056bd8a8e15e2b5dc39316f55ae68338e6303623c2a870c66b0ab2438256fc36f06d62b7ab5bc5090aed5ad61fd9692ad670e4c91b56b18bca220ab57d4b301695ab61fd84fea33719cc8cd56ab8ab211f42bb56a98cd6156c3b456a78726075ab24c54d2c915a961b58b40ad471c4c33d85d4ad4302240438342abdb0234af6569f833e392ab4ec68b0d1255d438d568f893e1a9a2ebc66f0bad59b6a0c858f0a3a47021f9c5ff0e2619bc1f985d2ac93127c2c6556d859e55b2a3fc1d503ae0e4ca45529f8d8a49524b6c71309f11fd625987132d2a4a7c27a4629810e59b2176c6dd05da0e1cb4e83670c520dfc1c18c0915da2e9ca00812505b21fd43ee82fb041e25b2314c2ed2d3e313c176969d07420e8c1d28367070e1b7438b8c510dfa5a84604968f0a5630e425685052c9218a47e8903b05b205740758249065a1fa4a3f56a186ce0e1c1c68b4b15da19b432692b8ad3b213c176969d2d3f0e5c534569d989e314437e82ed070e5a741c68b4b0cda455445287791a3a2bb2b4ecc4f0e2e3024b47852b187214141b99084ad1f302462782ed070e5a3ab04c84d0dba164cb04569b82420c6ab04d60910f55a562cd915ea83b19eca0e5685a3261d4217cc12506d60be2b3ac6732a71508e36e9422aca75734451518d869246b43a54ac984d22b224b8c66f25590bb6b298c4f0aa20bb4b298c4f06fe51b44b7897328c225c48c6565385da1b74b298ba70a960de4092874711322094aef8c3909fa29a2aefc6dd2bbd594e1be82df06be062453456178c8a1d0aaf6c08705a9504616f9410ab03175c27b8714a6af164c98392dea66b0fd41e5497185ce062c1af46bf8d7e4a82379c17103e91afe9ab889885db302417686bf188e25c41b3838315da2e9c13382d9024a195437985512cfa57b4b0b8c38a53f0b8487d83f92201457e25993348d7f1afc6258c0905da1b7432185e712e2)) (q (ReplayFast.packedGroup 6 0x2264426889b0f9647f4b998621051e0bac36b9429090e33c45bb9647195d121e2439328a853469cb9986210de21b14a148c2f25ae30a2ba5d73d18095d1e14480e70509121e3d9848700de017c032851525ed1ece2f582450b4d121e324832d0fca1f9c3f587ed0ff61ecc401881d0716121c38d85a70b4a144c01f83d30016005c3c0821106e25d1c2bd80eb01ca0a1aba3c0ef01d20a1a243c5e90e3215dc2bc80ed090d5cce3b395e9051e192437e82eb0dae5d1cb4087610cd64a7c176938927f21514b998899258a15dc42680ed0e3e1c6c0ae85e90bd60cb43c48486ae8f0a3c3b395e9114a1de432486c52e8b4fe4ba1d25505d957a647095e92e861bd48bb8c24ae8757a43b386fd051e1bd4360866b253e0bb49c48761114e22ac426877b23f217742f0974318c225c462157438dea43742a1857708ee3184b5ac6530d861b0433792072a820a7c35155e98ece0a3c37a929f27121fbc633430f83de0c3c91b55718dea1b1cb9e8c12a8835cf464354298ece1bf43b0866b182d4e2628682eca6ef1bd462146218ece1884532933fa53e0bb28c9c54323254ab63379440a4472e149868c8e9fd346bc96f4c5f8ef245b2558c3f508d52a16335866d16b129061b78af691c71bd453948e18dea30d23f7c6fd2d024ddca1546218ece1bf4310828f0dea229c45288ab0ef21dec520936311c1188647187670dfa1bd43b086210cda299454287ef27f12a1653d930d14a9290654b854925bd238e3b386fd1482229c45288ab0ef21dec14788e10c92501a470c84d0ece0a3c37a82eb0dae2a5c47088e30a1a47e438f85e90bd6151c97b4a418dea29cc3b386fd0ec21884a0387ef8ece0bac36b889d0ef6226442686fd14ca22fc461850d23f21fbc38f4767a67e488c9c483731482317c54296470ecd2a1654292232ae20a3c2a492df112643348b18ab098bf317c7f49223051e55c42a48a8525be224c87f90cd0de2308c33585590ec21adc9564fe98dae4e24911828f0c922a141b98fe914821bc4b238b52a7131bc49c4942914e1317e3788c408ecf488c1479571150a48c444990cd0de21b142b08b530cda0e243b391750ab2155c62f8c2325ae3102a34d14f0ecd4d8e32493f8a2d7140c9b14a85a2d62a12963c54d088d45de37b95a4936707bc4d9516badf62902411c82310812ade2568ab6a0bb41747f14ac18d8a1b0427f4ab78a06131a520c6f118661bc4b5a8c230d8a49543788a411899294ea6e92c7297929065208ac10cbe0a3c91194690d8a14e42a192df1136219442d92550c921bc436b85572e862a8455d8ab70bbe1c0c8bb916b27221a24439829108ee0f84af48a52ae8751a452085570de23104362854114822b0414792230a72150c96f889b24aa19243788abb18be177cab657398bbe2adab5aca4128d21564ab8c6c50de24954626556d8cbe1b14360885b10ca21cc34483e108ee11ac27f846d2b3a55c2691c5031a4551a6911828f22da2904560865f0de2224c86687610e0a31045208ac10cbe224c86687610d6e43fca34430f861e0eeaa34d2ad267d4e263788c10a67f1bc453852ad8de213f48698c1102f20dcc1a7826715e9488e37886f518d545b62a592de95831bc46324abb8de25ad2558c6f118452aae32f8766948329045428ab10de21b044518a8894832b045428ab10de22aec37886c524aa2aac1478649152a151496f889b10ca11f4330868d0d82444452982bf148130b623e93f9112a43b2560cab10dea1bc45604b278a0640ea565c3f728d12ac64f28a858de231b24f2c6c12da126ce1c9974b22d9189e3f98779267e0d32147c6f10dee315c14786f718590a7633a954085331b04888428fae721bdc378828f2ada4a7c17685450a1a0a6432293f911262274866877b2e4e5aac61d96b518390a6614c9739253e0bb42a286f70dae0a749958acb2e7255b494f82ed053a4fe43108641051e1bdc62a866f2e8a1bf428685450dae1d849628577114e11dc42691f90bba5d1a14ec29d0c4d1fbe126850d0a8a15dc20c92f68c4f0a64ba1429d8dae55b437e9739253e0bb42868899109a1c7c8fc824d0a8a20943b6889d0ef6224c866828f0dee315433785bf0de21b04ba297330ec215dc956815d0cd603b420c85f110c601cc4d996b513c90a66b9c956d253e0bb433686fd0fde4554452877927f219143208627271e151436b932b11561dec453882511521f3c28693890e3e47e414786d72e7215143b6824d0bba1bdc3608b272446481c23b82210afa0a6414e815d01d601341648415034e13423f7d56d0cda4a7c176850d2e72151437e828f0b7e0bac36b8389150a5ccc3b092c5114e22942bb884d0ef247e438f93f9049a10640ae86450be20cb443187ee950b55b4b9c929f05da0a3c37b86c70ab2155c54288870ef24fe4322974f15612a1694f82ed2ada155c2ac86fd051e1bdc3638a852e9f5cf46054a85950a2a7495ec6d70d8a4af2ba6c6452e7f152c3a1556d851e4b2cab656898c8a4fe296bd34d285a5a24b564ab1953a2a1496b8ab0aadb1bdc62d54298d8e5cf2a10c6990c7d2286336826907120dcc45082da947b014c02885c68edb00f402084d088b70e3ca14428fae720a3c3b6866d0dfa50841c39155114a1de468e942108b60e3c37b8a3c851f116ca10838f051e1bdc55a542188b6) (q (ReplayFast.packedGroup 6 0x258e4b187f89573194c55c496392c61b5c14785d30ca619241b39231113647f42d283cd1573127c9634963851e174c1b392311132213436186f704521d9c17691f90dfe55043378ab88def0a3c2e987f90c921d9c94f82ed27f2226c8fe85a70dae4e2444c884d0e421514412871b0d6a132c0ac85a507a209143b6889d0ef6258c11486f705d60cb43f58c5f2b4a309a62fc98d0f0a11fc0f1857c96c30df41c783b892c708a44b18c6896b322648b64963a53e258c14787f90c92174c11487670de21b5c36282ed27124fe42a2889b2e822194b6d8c6325ae309a4b1c96312e308a4622496384521bd463786c50dea0a3c3b382290ba62244443877912c6190cba24963a57a35523c4d02d0b463f7a2e9c28f0ece17841148c630ece0a3c2f382290d8217743c485d30cde31a23c4c767051e179c1148c690bba5ad436085dd240e194c7e381ff0f1208a44c583f900b608a4b4c8a748f131b142a087f90452258c54c82290f122a924b1c6c50bba1bdc4de86c1240e194c7e389630a860a3c3fc822912e21d9a4d9cfd1035639ba4b8c48f093a0ff4017805b004207fc8be84a3093e0f84155827504560ab404981e725be076c44c8133105630dc9c48c450e0212b427149638946194c29f9201089d1fe611486f518dd1fbe0e195228f130a3c3c48c5f110d1e263b387010a0a08a414786c1112250ac2ee8c692d6a4ab424782ed184e4d8c2aa89711131175694b94a0890f179c33182bf27210fee33c83fb2d5a073423a430fa61a3034116cc070ff2300a114d2bb12c6121c3b386c528521b143b38963090e4ca41148c19253e08b436382292e7a258c243876705da1564601422d845a015c1148963090e1d9c37e828f0de21bd417586d7253e0bb42ac8c2512b219242a293f90f125b6444c8c21183e2134337969323f20fe4187422d8d8e08a4b9e8963090e1d9c37e828f0dae1b1436084f909fe14041f0929b0fde08b46068c1f0ab20b6c45082ed11322d3c42689b328563172116c28f0452121c36086c509f2140427f805b0dae1d9c3f786490842258c37e86f105d60fe42ea822d05da14d42ac854527f202043c488991842213438d830f8bba434c88088a12bae2d12116c7670baa1b0436284ff07f213e4280805b0dae0a3c3f7842112c61bf40f7852111420c3c16d8899109a50ac11696a716a108b6a15871b12fa2d442ee9101045a5a8a187c28f0ece1bf44b188a10c921b5c4d9890b168a47043358373061e0e1c95c45d58d8e121c36086c509f2140436b828f0ece1fbcb9e89630dfa45b444c8893109a433438f83270baa0a34336915518060e1c8bb45d58ece1bf424386c10d8a13e4280828f12c61b1cb9e84ff00b61b5c3f7916d11322134a15871b0bba224c86683f90842134c2ea8b612446267c1c996a30ab208b4176910103de075a2eac7670dae1bf4280871f064e1c6c2ee86c72e7a258c24386f10d8219bc2ea8b59045a0e4c4d98535010205cc88081d696b31bf45429155070e2d648bbc55905da07bcb8192368fdf258c24387670dea1b14a148c2484531d9c37e828f0de21bd436286c10a8250b48bb94410ff21fbc6338c610452190c2f3956d09f22234280942a8fdf1b1437894410ff250b48bb87670a72150c22989630dfa0a3c17586d70f12317445096d916a2585417642298d8a15040e081cf00ae1bc43fc876712c61bf414786f518ce261463086430bce1fbcab68389111a2d54a158229271151068bb86c50a72150c2298963090e1d9c14786f505d61b5c3629329187e1e24621542d8d8a14e42a1845312c61d9c14782eb0dae55c43c4942d28821b1414785390a8655c496f8899109a1b1cb9e89630ece1bf48fc96d90bba303424796b4a8831b144b197430ecd50b6363973d12c6121c3b386c5285a4ca46474789a5be2264426889b10ca47f437e85e723f21e22a16c28f0d8a14e42a1957125be226c32485410d8e5cf43b386f10ff230342f0956d181d1fe69a6942d26661fe4b5652bb890e4aec4b187670d8a5104531875f2652299aa20c76712c6121c36294298ab25d0a9bdca670ab6298a52ac38914a94ca62ab9742a577258c3b386fd051e1bd43628a7314da4aec95ed3632e854aee2f08899109a47e4ba147ef8ece0a3c2f086fd0dae1b1436087eea5371bf494d4b5996b24af45ae52238ece1bf491192bd18ed3fa63d9832c8f13192437e865f0bce502c34586892856169c38e83d1048603bc28884850f120cb24b1c4872576155c2ac86c712c629947f4973d0d8a1b0c4ca8b5b132631c49bd8c7e9fd31b1c37a896314ca4ca4a204963890e4aec2ab85591fd2299461486c50d86305c5a3896312c24dee2a091872e3e14e27f4c767051e1bd43628c350dfa19b47f4838922a94a6e2f0929b10e54ca63b386fd051e1b1c362866d1fd245541c4974a9fd322943bc8fe8a5771b1492a8c2aa35f0a3c1b992308fdf4dec8ba83e1114e13d442692ba8c4319cc23544878d8a4954b9987672bd2188437e828f0d8e121c3358761114a1de496f91af2e7a1fba8d7c7672bd20a3c243866b0c920dcca0147ef8a923202243d7330ece57a41478649090e5a0432f85e70fde22a445288650ef21a2496f856f1855121eaf4828f090e464c96f44878d8a46bc3b386fd2bd2224c86687610cda18ac3b2889d0ef6) (ReplayFast.packedGroup 6 0x39b47be81991e29464ea1c8534a2fb19acb9051778e2e14d28b6c5df18194536acc91010a79451e2fe9610a2230de43fc489f86f24c2c44f82fa91d3011c47450f7884216cc276803307f941ae1bf9160a0d3015c02d84fe9fd32a7c2ab8aa89a6f34dc5374eff8d9a56aa69bcc0f031234dca29897d21f134de1c78c0e999b4e3c6414cb1891a317eaec93e908d92e5e9f4950a96d7048c3c14b65831243ec8d54b5b89ae136c7a94b5980b653e2580c2df19992bee12491da8ebf073c9d943fb89660fec3af4abb86de4bba50dd06b1e02130c84049f3914e1f7445487cb23fa192c13382d906d21ba4107934b050a0bdcba382fb0b521054125922e93cb0dc41338389137319b443049718cfa11d2471c41f0801238615e82b08edb1c1c3b648718e061da23bec77d069d219e2cd85990c3521868a388610d624e4a430d1550d56451a3fcc6450e891ede32293488f6b096c10c47b385ca09c41b2477583ee503a3b6c66722991d9e16f973c8e431c0ca2146f78dd6049417d46f58ce24662378c0a1006d19a632493728bd74e2469b85031a4917a60eb80a503b50c3e0fb8047008a0c82147c491233908a60fb82df2c9e511a108d3cf026907de10881f7259607dc36292550ece0c3c1768229051e1bd436088a30ded08461478767061e08442f482eb0dae4cfc116c555045917a611488e285333bfc2629068845b12b438085050c924d8c2a2889b113222748fe8825105621343bd83d10eda5b8444895bb0bd64bda114c9e503ed0846390828f0ece0c3c94f82ed0cd24d8c44d886512c6192414c81f70de21b141088229181a505c11696df14dd0846390828f0ece0c3c94f82ed0cd2258c0fb8211070e46d45364211851e1d9c187929f05da19a4324829904221b5ca1285e88e430a3c3b3830f253e19a410881f70dae1b0490482ed0a8a258cb6b8c5d090e2bc2334c767061e4a7c9c482ed03ee0a3c37a86c10e42309453992092dae319c334941e8e430a6492d81f68cd31bfc630429985325bec0fb4299987e4ddc108830f0ece0a3c36b929f05da15142438aea8423084414c8b49282e07da108c211187e0c3c0fb8767051e1b0494f82ed222219a44b18677172d0846108866983ee1bd4360911116a908461478767061e179c3218211253e0bb4334936284234a7c3b3828f061e07dc36082ed12c62dac45191911831002612182c50faa1ed43c18009042117a62a2926087a30f442f485a48cef19dc8c846f79516258c543430f94ca0c3c0fb86c1241230c2334d15b2db50c3e36081f7222223843b3828f0bce4a7c3248669061e198437b889b10ca5b6c3458b77057e2c3a37bd1af11c10c3e94f86f7061e32ba37bc66903ee1b1436087730a7215042a186f6861f19a44708767051e179c0fb86d70d8a1b0429c85410a864b7c44d889923fa216c426940b097a528c37b8773236a2d941878cb08def0a3c47092df112643fc0bc838710c22ba2334c8e10ece0a3c2f3929f0c9208a436b8c8116b6198c334868b057e2bea334c5e710e221bc4268779097a4b7c9fd8c7e8ba746b49184299853207da2e2c35b21ed08a658081f783ee08a461b44bd8e024752187c6ff0cd2170a13bc6530d4a112c051925083ef1bd411486f7051e45b43fc91770ece07dc35b85c5051e174c36b8899109a224444990ff04ee18ac33086630e42317c25e836712e21bc411486c521a62aec0bc8b9b069e0c3a390c971045245f425ec6610452309a13bc767113621942e9828f0c9209dcb6d82ed1132213444882292b2a311213bc76703ee1ad42e98899109a209444d886523fa08a414782eb0dae464c25e898d0c921a2c34480ef0b4e090c2d283d1007e1e0c40d84850a1a09dc39044bd8a22583c39042778c921a2c34480ef0b4e090c3db85a483ef171414786490ba61b5c44d91fd0b4a0f3c1e885a7007e1d9c44c884d11222194449873b0452164c17596230e361c748fc93890a2212f43d9935703ee2d648fb93910d1203bc4338277090a1dd440d89f30f0509de38d85112712224439d82772b2a27ca433c6490d121ecc00387b7a9fa1fac7f44775890a26e440d933314361e0a13bc68901de00fcb4e87810eea1edc219821104ee219a4dcc4851372472a5acc7671132213436b85d30e364e2444887f904522d628fbc7f90ba61b5c2e287671132213438d9389112208a48bb8661184e31148bed33318c545de1148c688b8b0a3c2e987671132213444887f90452258c17685c50cba2d622e2c6d7051e1d9c44c884d0ba6226c8fe86490dfe588c2d2871b0a22258c17683d1112221943fc82290b8a1a245acd5951a4117163b386ff0ba6226c42d85c51132213436b828f23fa4a2c3d985a704520baca4c80ef272231a24b1c6ff0a8a5b6237bc6f7158522360fd82748ff308a437a86f715861d9c44683cd15720bb414787f90dee174c11486d70d8a192462f93f91132224c42690ff23f21adc1b382630a8205e41ac834f14f922362e98767051e1b5c44682ed12c619248fb93f892c71bdc11486f5158522362e982290ece0a3c37a86d72b2a258c6938891111a2cdc8fe95f292c7174c14786d716b11fe64b185d30ece0a3c36b929f0ff2317e9c482ed0c924fe42a2889b113247f4412884d0b4e47e439082070d6a0c9cb4d84ca96b319242d2883d16b1))))) (q (q (q (ReplayFast.packedGroup 6 0x86c6508d4690af166c631859918b6086c36486c30bba1784424c73118d908ee42483870b36167c42b823704762d5a42bc21b10920e1c36486390c7a18d436182b314561cc43508d469093166462d821b0d921b0c6a18de10e621774596885707060dfc57c8baf1092305242bcd431bc22cb41b3821b0d921b0c39987310b36318c4c5898f0b32316c31c863518de19243708deb0d4a184c4448c511be2215c3bc8c370a8a1d2a6f8c5dd131e123c2518c2727ee220c2928c449bd716646a18de1165a0d9c36486c304361cc4399842f0e2e166c4c4898d0c6a16746348619047237ac6f88e0118a2539c9634e019bc6379c6e48e0301d6057424091429be3166c631865d0b32316c32485dd08ee50cc9184deb9a86378459683a51be12cb636486c304361cc4399842f131e166462d86d10c6a166c3a983bf18de05cc6f58b2d0c3137ae31c86350d4a04049fb4de19a86166462d821b0c721b4431a86c31bc21d4c6378d470d421a949b98b2d84b60c7457c8b2d175d37862cd8c630b32316c63685e12cf637c41d28c6d1a8618e431a86852ae21a9451593730472096c6f083670b32316c36d859b18c617844c4898d0436378c6f38dd71bbe372470580eb02ba354463786492462226c8fe85a50826526410782c89aa316646a88c5a9bc30d9c2cd8c630dfe166462d86db0bc214046eb871b110e1de49188c6f1aa30e0c57c820f175d350e6a182ef9316263c10d86c90da216642cf86c31aa21cc43998ca104be18441698093043205bc18e82ef175d354636186350ea631bc2cc821b0da2167c6f78d4705a22be410c8377063a2eba6a3c59b18c6166462d941f18d9350e1d18df099431b242cc859b0d86503c3984b9f8b36167c128823287332e7c02c86390c7a0e648e38b9f8da247c25cdc0450b3e1674052810f006d2e6632286491a852e56133918c9457166c2cf8255046528768f48cab2c92300217bc6352919086e10d8e11043618e431a8b9505ee1a8463442f7972a2874634825d145605d41a186d1173e18f41d3835d057a1b0c31a875304360c9c31c85990d3e0b4c03a842b2382284c51789072bae0bda50ec25d173e28ac0ba821b0c721b442cc86350b361b0c19c964f17321a7c169842b238228745094b95973e34e43428d4706722e6c5ca8e070d8618d43a98d511bd52e6e6a383392a4616643618635173e1d4c6f5863d0da2166c5cd83a706ba37841b6916d194137865cf8dee9aa347a46f74b9b9aa22e6c1bb8de0973f086c7088d3924ea0e841d6821b23922e5411dcddf047637c25cdc2bf1aa12e562cc859b17362e7c2ef8b949457086c36486c30e5e28ac70052758c7218f41d683a10565381e31c863d0da24a141c683ad056528ae2cf8599043618d431c86a105a208648e486c30d3e1b243978dd71c2228ac6f782811ade316c21b8dd89c032e647084db38d8649d2696cd2d0bbe34d26a6cdb31b752e666a385990b3631945cc8d4c9bfb380420d84191bf938067008e069b6736cc2e08dc6aadb55b470855258c921b84a9292de9a73166c2cf947899eb568c67a854b1a71568e2a485471a1955b66ef85c11bf547c66e995a29bd716642cd956c9bd30c346c64dd99c2237cc2d18dd69ba706040c2916684770a446f1421b8b32316c11d833904362ebc6eb820f15f1374613086c90b32166c361928d23e256d211dc59b0b32185413093730c36023caec83430ca210bc20386852b62167c11986390c7a1b4431a86a50f6a0ecc1d38d9b06ba08ec6e88b3706e62c1a6e8c36f06f632aa11dcdd31b6e37ac6f48dd11bb2057c0768051047601cc40f8488929b1f341444849a6962124a0042f7929a0bdc4d5560fa97e02d2914d2291afb06940c98d7cabd309849b94b2984be219a515c5990b3628ac5945297a52e1d2aaecc6390c6a0eb435251c98c7218d48e451e9a3d2575e1bb8371177556c62cc859b04c256c2adac6390c6a1a92ad8c4290c353a0e7418d94a52f4a5c94545d58baa1c72ad6c255046148a69148d7eab571b8493055718c7218d4350520f8d921b0c3994b2d86ee483a515cb350bc22cb250eca1d0bc228aaab6d5b51a91548e2cc859b2a454c962179324aa472fb42ef8bf4aa1719743308cd8a9f3375c6f1827d1add511e6eb8de705e6365208fc6c90d9e1b4436181c9038a047aa20c5990b3650b604580890c31351e2cd8d469aa316642cd96129a8f351c2f385df1aa1351e2cc859b2b62351aa14c6871bc51f7e2cc859f2b190bde16c86e904ce083c92087df05ed507e2f0967aa81f1ccc21792489bab04546ea540b885e18629fcd4bb272710ac2545377ab5a341a9b9c42d10cd4d5e31b863b0d41493e0fb964f249d4cfe99f8f5f0342392a99fc197035a38ea96bd2d71dce06b471652d783524b5a999c42b23c214d28e2c42b23894ca67f9903f04fa39ca97bcf8f1c9609f47cf52ef85da313296bc1b31c954af62ac91a6a5773f5485a856d21854ab67ea90bb0aea42d294fc63308e14a6e6b78d95034a37224e0c2ed138149ee0f7963e928b0dd44a2522f882a49ea911c5730ae242ca8fcc5dd2a0547de30886130125476e7ea81a503263c6c9cd8f82a3ab1b043629068a3973b0c22e90a4a35f1b64ba051ada16e42bc22b8ec8a3571c3429a519f80f201f4296519d8ce6016c02a919ea333) (ReplayFast.packedGroup 6 0x14041f084d712ce256427b8dcf0285381632f8e018c8a510a6ffc9851bfb19642a880430092113a1fdc3fb21a537ee2ac917c9bf315643359442940f179450345d58db20bd417985d49bef164c8ee4a098c8219243229627141137ce3228748985b191461640758ca601d26f8d267131537b67118edd03263b526edc15d1ded373e06795572b0d3736388938c9b973e04b728f18985b15546164dc787c6452a47ec6490c9a23f25cac64d172936ee1ff84fe9b5f4e24ba04da991a6156c4664da7878201cc40a939d07c9369607a96589b43095421185cd0c31364607b841f08ca52541ff4d8b80760134a374d8988ca36ecb7b92aa86274dac0fb83129b0f11341e68e829b073c842354d5f9abe13fa6b6c44d079a18d42254d6782d607d26b2d3cf273d207e034806d103d357e2328d5d8b361674a984b09885a2c2240fc81f026d34e61e083e48f7f1efc09a481f8f4a204c1f247c98472092c12387c8889b37ccac48df30b321674a73844c8f9316642cf82191b9916968748bea889b113411c8d5f0b32167c10c85a4854f03d415345a59a72372a226cd5f1be611342d287c9103e11040b68da91acd207e3e48df3089a362c2208dcf1acd1f263e4881f1be6113421a85a50aea11046e78d64903f16943e485751abe37cc2268435290e11040b68da7032635923e4c44d1be610d46fe8d5f1ada1f242d2881f1aba35bc0c98d831b0e574c6d24d83886a360c0b6939b1b61360e6c484551b1d35762208df2903f11346f98dcf088235ba3e4c7c90b4a057c1938df3086a3814047844129123574039881f090a35940c981a51b4d357601e803f007635746ab47c99a721f226b6cdff1be5357e6f9844d1b06357c2208d6c9abf37cc2268d830d921b0c39a85a5086a11046b38d651abe1c642ba8dda9b07360c2d28df3034a064c6c88e011b5d360e2d28df31b8e06940c98d831c0236826e3cdc70b4a1b2436187351be611346e78ded1b1638140478da9a736064c6d44ded8e32376e2a68c4c9b4f36249cd8da69b8f16946f9844d086a371ca438dcf834a16926e3c5a51be6113421a8e05011e4e6c0c98dce889b37cc8b6844c9b7b128ca204dab84c2432a6aecd5d138e357a226c635089a37cc3678e050a7e022c9004da39b46065c0ca8dec9b4736ac0d78da297d3105c24291cd0a2d1f2602980511bb50bc62cd8be905e21f242f38bee9b6b042ca3d45e386de2e822d2c5e31be636d46de95890d9218e43678599137a13d42358dfb1c06382c70784550b4936f66bd93e91b7936fea148e109b7b18d42264dbb88ca44fa178c59b05e22fa2695cd2b189936d68b68df29b5b025c6974d63aada27a2584c5990b361a7492444cf895a133a2f1cdf30d9e2c246b18df11b3e013405b86c90c7216642ce86c31ab600ec91481a101ba067cac48dc11b6e36fc21a8dff1bd23f0c6de846f1b76539c6da873508ae371c0b087190bc5358e5848df30b3216746fb91a32b1210d46ff8dad1ac6539c6fc91c91bde067c6b751c98d921b0c6f483b10e6644a68e88c651c0f3844a148e029ac737cc05b91a31bfe36b470384350c7211bc6b18df3086a56248e481991ace35948948d6aa39337cc21a95891b12363c6c5912988ae1692703cdff2b121b2436784f49ac7358c0cc8d869bff16644de4dad9be6468c21a8da7016e369422b8dac8b4b135c2b485a49b5b36946f984350c7211bc6d395891b521b243678dff09ea36b426b85a49bff15a46d64df98c7218d434f4df79be62c243678df1888214fa6d9d0e910e9366636785409b2f18e42cc86350b36185459486a49613381c3678539016e37cc31c859b086a11c489f8b09197737c46ff84571bf12c266f995890b3644fc36786c909ea1d2c4e184350b4a380c70785691c1516966f984352b12150c65c8db30b49270e65d89c28b4b330c2d2837b161132ee65d84d709b2365a65dcdf709ba36623a5c16526a1169631c85990c6a166c65d8cbd19861924370874b113647f42d285dd0bbe178434f924518c9381e70380b71be61b2431c86cf0b3637146bf912908e236f489f84591b7656246df8d9b09ea135c2c78cb8a38f015c08a86f0a25310d46e08437225145b62128e04a28735fc6e091298366356a66ac17303e9333e07c81f48bc716642cd8cd5199e177c2f192e29c0f37cc700c10f1c0a023c0954df5838207d26f8c45908ba37d26f5c6c90d9e378602b805b09f535462158bf69a8f05bc21585329a5716642cd8d2a973701545cd48e38b3616744714d438a2e4e2428d4b9f8c7218f42cd859f22524bec0e281c3056e08da378c59f0b3a010c3784b2d910e1c6a515c5990b3e1ed2153c2a7295122260e6929885770aec5cf82b690af09549b947c98bc2177c6324365839a0d92177c5dd0e6108ee345915b0ff1086e2cc8c5b04362be4325885704760af431a86c30ea64d041b3837f1aa22ebc60a934b04ce484a10dc23b1316263c10d86d10d8622243ef82d30f922ebc19082ef10931b2436187310e6605bc8fb42ef84760bbc3e48baf0fbe086c36886c30642222416882d3076231b4424869d165210bc6cd858f18a1212631c86350d3e53ec8e847c994562d5c11d8c6f15f209941778367057a166c631859918b6086c36486c3041e49043e4883d0b4e599c2ee8848945708ec16788898476)) (q (ReplayFast.packedGroup 6 0x23bc010c043125e37f401c8045008e0f0c45a91b500ea08c446c8021124e247432288b9124a1bfc78f85d51fe908c602380490b76564c2dc402180ea007c0418039008622d48da823111f6008203ac043116a46d403a801f0092020c04286190c3a565c31995a691f7425c14b901691b3010c45a91b5078601d450388b9142e177c50648b9916a4cb40214021916a006c03f803900420354759801f010600e402188b5236a08c400d807f004203544978045008e3a4c7468e7905220bd41798e9b1d5e0eb475148b580860e5c460468fa65a31921e1c07512f9010e010892f00ea37f4262807f010a28b451089b70dca0f0c50184a908fa37f42628a2d0c8a00e449486630086012422485432c2e226c432868f0d190f0e2628dfd145a277c2a5854d098a01d451088b51136219446c88b91452020403f80470092020c04283c31426427c2d18ff091b337f42628a2d0c8a00e4494866300860124344854d08ee112245cc4c50bba179c47d8a10916b131403a8a211bfa28b449788098dca4442010c4c500ea0084510892f101224146fe84c5145a191401c89290cc6436cac8889b1422219434585dd11f52026262803912521a3e15f8904804320245b2803911721a3c01082bf11692026b95801d0036063cb29468f80ea5cac46c402180ea25f46ff8021125e00e4347839711711a3e322838726920e444a84021808e01243b986c10e12021403a80830e1e18742dd802129be10046ff8a09125e1b9433e91b90a8611ac3a18477113621944be80390d1a1a3c3318a07124901d6262898b289e01d46fe838480eb20246fe8074901325fc497808115720214a0b8531120601144b08967101259ca481cdfd06f225144814ab9898a262a50ad0251ca20a047ef4a07942a281a475c03904d2099c4754a158bce178450a49d38ce61254235499d86d624224c2c1991ecd24de02380492c4e16ec32095a0922b07dc87844c59bfa1312484c2d927291316262898491f7011c02495fc8e830db449d44c58072242c4ce803911de23d4262890906ee23ec32b8936898b25843a0868511de23d415f89d300fe00e404182d50cbe011402380490dc62ae448a8ef1203e195c2dc84c50bba4e4255cc37b11e9274e477836711f6195c47a89378072242c48ac741125e56444bb48fb80722ae448a88fb126e1b944e94ab980721b8c47a890b13a71d043fc889b0f96197c023804904ca0afc497891b272249042ee85b912ed270636c86e313a526e601c890a933b25443a0864506e624ea4b7c1252bbd24ee1c4893a91ef1c1447b49598cde451a49dc269137121861b888608e831d044b048f78aae1d823a0c97d11ee1d0403a48f791ee25fc02180492c5a25646fd8ab925dd23de4bf8043009222ac3bd86532c5a256455c92ef2712246c22585592d8523be022804703ee0df4878471d86fa23da287d19706cb453cb0b40399bfe25842a5896100720204022804300921534224964b1ce216148ed40399bfe25843718df10e3a585c44990ff219a0d940228047007247fc986833906360b5c1b388f50a1e2544133883ba84a0d3a01cc96100722026092892e807300e438ecdff0e820d9403a897c807300e447a450f92ce5c9c4b743c38dde1c7201cc03911dd09e6a328384807337c46ff865f0c9a258437183650e2e1cf40228043007201247168f0d1b260a0413e82791e0e1fe477a889b075a0ec442d88650c623be4773850f078609140ae80e50b461054b0e8809100620ec3bf8a3d0be523be02280471dd522be0fb92c88e3b011c02486570b79143e32f868a87a3064c0c88e2c86cb25841b28dff11ea19346f8897f0db21bf41468039115e143c4a8837126fe226c44c889323fa1f2c42690cd07a223bc49d897d0cbe179ca11942b0e3a4e440b08e829277010c024962d12b237ec55c89c091df0f4442682670dfa1cf416c820f248259acb0497472365143e1b288f51bfe25fc136930d125e436c44d91fd2cce4d2c4bd85e70b3619ecaa0897c86cb25dc04180810a1e0d0c4ce889321fe2264426889b10ca24ec6ff88f50c9a37c44bf86d90dfa1d041b2834512c224bc4bd9401070e230447785dd0bf21c6c4be93890cbe1a2c0f782bd2cd123be47a836504ce143c6ff88ef133a224c87f892f05b20d3c0bc8047009216ec362854086cb011c02495fd133a22644268df11bfe25fc36c86fd0bba1c6c1b2850512c10d964ce8899109a37fc4bf86d91be21bf42ee871b0a02226c432893b11ea1934040801f12a225ec4b3826d071a19ec2fc871312fa197c3458b3d057a53ac15b913709ee0d9425b450f933a2264426889b10ca37fc47a864d1be225fc36c86fd008e012417581f712ee4f442dd864f0bba1c7438d816100722584457897d0a1e197c3458e838586597a49dcdff11ea19346f8897f0db21bf402280471d06229c452884d0ef2436c3a2836706e224ec7e1871d064e0c6c4974e839d0626766ff897f0db223d4326837b0e8924ee49d930d13393a0e4bf8e831f8625da741c899109a226c432885b1be237fc4bf9175070e469c33288f50c9a1b6437e871d10e63a0c193855908aa23044e086892e9225f27e1c047009217742f285b91def193c4be4e839132213444d885b1be237fc4bf9175070e469c03f8083010202142df91190db21bf400e871b10e6) (q (ReplayFast.packedGroup 6 0x214c3e6864b12011bb601f803d06da59e2325c553144a00ec01f90db1282192c1bd82888c97099c13289a3261a248a2a9c03b007e010437692771416154c3aa916112820d9c1bf890121aa268c325885304ce25323a2c7450f3a28623a2c8ff0c9a0dec01d91130e8a22743d78899104a00f489281bd02f2272cb5f95fea24b152c4e55119807e01042d4c6e10b51444e37189caa223054c09a94d52259212611a8237012200d41ff401b80362122886c01b2389375600d8dd48733006c1cc4dd38036374a08fc01b023d374600d8dd0a203006c99950f9803647da5acc01b16b143c600d95a8a1d3006c8a650df80365a622e2c01b0b89432600d971a8b6b006c2da46a980361aa284fc01b2e39407e00d97068feb006c3fa4ff1803659b27e1c01b2ba13bfe00d91009def006caf34eb3803656e2757c01b21bd3a8e00d90f89d37006c8894e9380364782746c01b239d3a0e00d95469cf3006ca9f4e1f8036549a6ffc01b1c3d37f600d944a93ab006c4ea4df5803649326f8c01b24d5369600d928e9b27006c8f64d398036475a435c01b10d532c600d91c0967b006c8644ab98036459a30bc01b0c2d2a5600d912e951f006c8924037803600da049c01b012528b60fb83a50752562c872831b0d9a0b8439886070f6928a62048da69443398413e8fe6942f2d4c1c48c1094271b848f14a118a3e161a506c6cf0d961b14b4b4a09897212cc2024a07a8d21fe2501c01b085646c209ac153026908b636e822c84ef18ec13b49df8e1a5c42021c41700851ba60b986e893830b7c92749b98da63bfa243c6d9090d24761768c2a91eb151c48e40a9815223d24dbc1651be926a636e931a934b1b64a1a42f98dd60be249bc6db126d24c62ab8930933f102469c401f8842007a4c9c2a51b49262e25a933492ff197cb9b497d81ba5c624bdc1f725e925de0fb92e8863b07dc18e432383ee0c8a18fc1f7063d1be60fb86f892cf013c7a949618386515a35cc16d02de1cda111c6b90445254632996f8911f07dc447494583ee504217cc2d905f124fe3759354926f1bf49c5431580820c521f5c24107d524c62a292d2925f152c95949298b3e457a493c01b085e097c8eb4925829e042426e80112909010e2b48042923f562c785491d8dd64d9248dc05b00ae12cc38684fa9227057c0ae871e9217016c02b890589665542481d25528a2565495591bb083e108422495170b110346246926f08da034458c48fd9c6a58b247dd689229e5c9a47ac01b04e254f2237d19b091e19cc2ce859b089a53941e6846f27d258b2477c01b2336114412f848f0ce6494c235953901ea108c89286c30d9e1b244338525241613e2475c16f17ee23ac386852c91d705bc9d848d9822a50c494c432183ee0c82463c8c7271231342818aa0918f2a445478509152923063298f630b36486ca22829f28a922e63009218916b006c88647c781ae034c25480a705391c7600d94da8dd3460429940118f26204c05d801107c91756321864518b1174e0ac82f30659134601d80dd0eed132604580890c39131600d86cb0e5e54d413092da87871b64372918a869300f401d8e20862705bc189430f803658d49fe42fb8cae32c2177c23f05870cc4142d4d502710a0e3238265057e0a12137c0af05860a0a118c36904ce0b6410786e90c96226c44c88930f961f7487f828905f606641a741fd9e0e069473040cd81ee4ea205fc01b0d9a1b4c8349335006d02ae01f9352810b07dc17183228107055409b408184de0334055407f89a21abc26440758036024c8e1825f0e61012600d81031c3e470c39840478cf65714a3895bc808b193c30395688087056c26c8d4323de21d201cc29727e2003c05f40218036015c8fa401f89da16cc0198400803b07dc1d3831b063e095c0fe8218803713144c58dff1236012400d802112fe007416b830f03ee593c1d091b512f60c9c1b38dff0dc2192494b401d80ea37fc1b9801d064e01246ff84c524622264426801f251625ec965898a803f006c4bf401d8042006c6ff80490dc2010c2628039008a011c18d830f0d9a00744d48913134a1c7400f8487133e4824463401f808637fc2a58992803b0084023804506360d9c6ff804911d6007401c890b00420c3c36692392da2230200ec5d30691006e03a80211bfe01243708649098a00e40228047067247fc18d82d706ce23ac00d801d1251006e010833923fe1b3400d8685009216840fb8083010a1cc49658618803701d42628039003e24a448f88eb0035007e0418039003e008411781f7098a0ce48ff86cd0e6201fc7b192cb144101fe02485a10106021430c80470042011419c831b06ce47fc16b807504d237fc02486e10c92131400d801da47224c48c6401b808e0084022833906360d9c8ff86d30d9a0b5c03a8dff00921b843248043003a006c9169209070e063c49f918c80eb010c4a84049808625440108047009201d49e8897680eb23d403a89b904d237fc010837100fe47fc16b80810cc60afc118886f0fe61de43e3834f0e9206841434231804247fc366833903ee0bbc345407f9bfe0dc44dc8039003e020c117823110de01fc040cef712ed01fe01081f7098a020403f8083010a1a1433182bf0d1624dc2ee8a13141a578450342319bfe1de44e0874480eb37fc0108047009219049e888fc8087) (ReplayFast.packedGroup 6 0x3b3a9a9c05501e2024a7cdcf9b27063a62694c5e51a514d4612b825d0641385607280df1c294d262178532a68b15cc81b423b8c8a1b6411d533985c20b8c7418eb3079519ee33d85daa66b0384744533380b610740494b2b8bce177c595531b84fa2bba73fc04d1cfd4c3e07080e71c254bd6a9d80d4a5df059ca6647e780820ccc3f387eb100655743c24d8188363602974c169028d44460859110a5cb1bbc87552e3a4060b3c394501982d214ca405c041101540060b9939890e30cd44384ffb88ae53dc3cb899e9eb7073c98b4e439c86067c7ad430983ee0c2436a4ff79ff63fdc125823d20013fde7fd8ff7048240627fdc23f049a09247fd4fa5a00608f480d4f91848209347c84f939f2608fc7d252db849a586a96cc2a525a7094411752b3829e2fac94bd4d506594a3e987803690ff37b40d5887e9eb3066c0cf8e209bdb3d646f6400f8526003a492c45d124947268e48f8485df054c177528588161154492520988ba482293bce9d08ae40ca93ad1ad08b2115475f4a21848a09247ef4a15942a09fe13f8a20930b2614728526f8db21424b92526b827e46e2934c9a30779493e30a8423227e519a926c6cd0d8e1cc4306860f0125492619c83b8a4830f2c01b52399faa06dc725522d9faa067477352198a3e163a2dac6ef0b69484e0b881010e3921861338860a41707dcb2849e58c9a2792886c0552219482606e892490030f044008805276a0f9a8ffc1fb042d36d608584171b6a4e2447951f7849a00f40ac93aea3eb056c0af81611db5359626d8d652ac947c62d78fbe828b04540a251ed82e614b28f4c73b27fd478e47a92b126150cc636e83308fc30b6409287e10ded4786018802b04e947762a39727267245aa8edc2bd0779476628197270aae43f28ebc5291be25aca8e7c877104e23d2477c8ef15c93c86100823285d33c841748400a3933df42b68f5e9417282c79451c585b22eba8e1c7030e0a30f28e0c2d9181146e60f38176a36703d404951b19dce3b640c98e2ca3173df48b6c1911e2945a67d390550aea41428b3c5af2825457e07980f5077945361c48b46a28f514c0ee81d701e6024a89bc05904aa024a897cf1d03223f62892c3451a6d087e10f9413067e1cda88cc63300aa016c23a5113a79a42da86dc19f1ce5435619c940d06360c4c98c4e5d9cba3c0c0d28fb09f0f0a0474dc5a315dd37f60d58e3a9bef0424a6c4da58116024416a4c5f89b223ca5dbd45b04fe40fa563cf671efa1a1c7c34a81811626dc2a04a27819e1ca2512cec312fa39b250cc56d0ad642ca505c56d1e9523be4778af893db31446048389169527ae53089d1871229d24e5d471043e0b2c15949c193da15642ab8a8085d300cc01a82e8936b0754b5380d4934f0244046852c8b975aa42e58c3c91df0e24562446f91de11bcb3a49a383ce07ac87c499b85c208624ccc1f303e2266487c85270b0a1aa24ccc1f303e237f487c84a528992646101863e81b312ccb2a40d781b2035c0168089045d0d361348389069922562bd88950e912596384953a92bf177c9a544d58e02216442693450b86135438d494d84320cd4b74418185ce06041af437f86fe213a4a0c25b04c20c8248dc20706410d961b2972692230b646fb47d38bf20b723e8c30b042d10a621483c707bd09ee13d80e104860a5416287d30fa1240618e82e1045d23fe0f291d9026923ce0aa851b23de020a46ec0ed0e3e1c6c48992e48f7f166437786d48f7b0df44e040b9807a055c0758776801f08f43de87910172003400787be91a305bc9cc48ad88b202f244fc38926b121c61db885384ae0c7215bc26d071a0ada428c70b0bf61eae37787308e8b0dd45db45cb8cca21c21cdc121064e0c7a062c0c503d6076a198c50d2c410bf62e5911a837b07ac0f3809280cf0afcae34065abde00da000c11128720d9c1cd837d1306000432688f280030d1449686e5000600040328067007600fc01e92a1113222743ee87af05fa06f419887e50f5605fa1cdc39b0e8920f6372889e8b5323d437585a8873750e41b38983073623ca3edc64526ce5c9a1cdc041089a00fc1cd82630c56099c1328999122244544d387030a5e54942ac899b1322195c976439b8c9a00ec01f839b0e911bb637286ec8b5312b4af84553807e010432485a8899f02840c7439bab1e0a220f6c39b108907a60f481ed0125126e441916922c50bee07d82d48223154c4c182fb022222fcb9189888223126c0888975099e255a3e6c1ef25b1192e371974c899f195c2a68ac72b2a38d4246854d18bd044624d89750e8a0bec08883e30ab6458c4af86ef0cca1c0c454885b0b86177445688a71056209437184ad2bfe452c93485430a020f743e644cd90c61f6a088c9650a3e246c28f870d266e1bbc399872f0c1a0d0419f80931b4a0104226803b007a163c07e8e2d02224a1a17dc2fb2b2a27aa17dc553144a010401e89d10dc60bec4da84cd144e458c4538825099d133692a86cb2da2237217dc49b1416123432b84d30a9a4b1c71a82fa8937154c3258983008200f432486e122322144413895f0936140426684ab8956495224dc6490dc2446442888270a9a010401e883d093616440f7959511a2133e2a584ce907b22b43e6953524a91f361a0833f1b4a3a6c2c847558a02162a325c553144a192488c883d1132)))) (q (q (ReplayFast.packedGroup 6 0x4b2c71994c7283e1ba42c090b4805349b43198685078e46849e480f902e6507c0fa85810a4e111c01480b52c1e00bc30795c8805305cc1e380f9283e07d434291a1279249b42c0932d0e120ea4319844725961c5c0888f3d24ce361473f85270ac24bd43988e41251e5234377948907be08e401451ada4ea472c8d6541f878e51341cb93bf2992522c0ed5411a822507c773541183525042a4cd32d0a555136b91944ca79310ac2c293c8a92b038c942548d9c823b0c8528f4b216e40dc0708924a91349d4ae0943181c603bc74e42b9857203f42c650b5a5ea42d40ce8ac6878f50c41e394878a9a14aaa18c3c7281a05cca6394310a61521601783dea89b07bc2954e2ba4ce38ac72d82d4a8474d9c97a81b3216946de8db876e96572cac5774a8795162a248d78a86a753039c0749036889f113c3b74e3d81ce38f29a7c1fd1f693d66a11912289030f449d48ed8889f1dc4366934e878f120419c926d090207dc1e3870923424b2c342831b0e62096c21786190b5e113a1e3c70924da18e424091a10d0a113c19c83c706421b4c92a91a1265a50e41cb8f58878f482c1e387aaa22b0424a834fdd9c6206947684b19848a08fc7ee4481a342120499683a70d0a49b422784270c6644543848b19116210d4acc95db0f561bbcaa585b696331204342926d222a2c642a684a1934e441c16a44818d0a4684936844f084e1204a2683bf02ea14b4996839707225214250854d1631521621381750a5a0cfca6194bf031e5142987d43907091eaeae493a70f55113e319844f089615fca374e15a61e3852a37d10727251206319946f220e4004240546f8b02161458c54698356069c716545b870a0efa84cc415081e4262a2bc5810a715136a1c932d07220e12a25cf831e3606647384b1f95de177c58f544593221b52a1ad1ff0c7d50c62138448a85339d47ed8f1f834a3c7aa11d367034a4bd2a0fc1af1e0d50460da8fb4a81f037c0728e1c971b2e3c2ef8b8ca81b4b5cb195401834a39429ffcf9f1d163ca40078f94a7ef0b9401b53f1aab60ef29e8c0a106ae063a9e6cfcd245b39b40d28f14805300a46c9509b8d0e426a910d22d24423c6c0cb8ed8a75f1a1c76553838322069c7b9528f829e056479b516da2462b1c8b68191251d4c3e075930e9dab488476a9382a45b48840c881a91f0548869168f5ea36346c49d79220a76306640cd8e60a75f46c40c893a9834a38ea9d1c15102ba3cda9cecf551e661a1c7a550318d0e425a227c633089d3e6e7cd9030a01f40dc80790511e964e347614f319fba3bbc8018f3105e64aca9ccc0e1001d4e360708fb2a7170ce418e5383a11206547c1537f81f601d2782c19503223c129b3ce511cea1a1c736536580fa01e429952f59dea3c7c3438f14a18b07dc1868730a16b42d481e868721891e263c49040a5e31a142cd85992816381a974c0f500e94a3e77a86871e3d48a6428911aa317462c7e65209a3523e7a8b6cac722da448a8d4cef5228306447b35123a2463e7a83ecff710fd3b560d481af032e3b52838c30525693fde96e93d89e4300ac7904f998892109c7cc4fb382a6003a7d5c1cf294d10feac4843e9f33112401792f09f271ca42254f5994d229cc5318a67185a2992790d2e903a9392688d8f21064135f66be8e489dcb28cc15f8a469dc318d4223499b93360c7a713ce271f653b76a368181251d266e4cd831a857718f415d4ed39d060c7a767c6d9253939fe0278e7e9c5702447154e5f85c20c8272dc08b010e14c2719c42f0c3a38ae046853089034e4c225447b88f612045414ded82ea0d0a43fc87f1bda3d647198ed29afb38ac72f81a51e0935661b583791825260e4c18d290c8a46a43a44d57a452356c6be8d57032235626e0cdc11b6e068c6cf4e4582ba450271fca6d0bbe29aa713cf990d0e3eaa710ce271c7e391471081b71dc12cb636f88791659389e72d81ab034e06bc7134e5b9cb606a40d68e229c8b06d4aea8e449c7f38fcaea8edc9c933ecc77281b11c912ace7678ab29e7b10842014edb820a52fa766d4cd03b53aa62c985951a7d212e0fd821c8db7190c36d884b2855395e32f950a9a9f11f46114d459dfa41c483e8f3d20f63aa472b840f241134f60b494cc929f1914a19894e930735146a78d3c929f1b943fc492d9306253c376892c9c4b00f4020803b1c492ea610b93a3175139fe0298e7e95673e4c76681531db52abe11c82351fed293697a8ab30bca2aba51dca4d14b62ab4ac88a3aa5eb179cb9c52158b3a485204fc0f1013e4bd49cb535989ba042c40f4e7d809e39f299ac201006d3cbe0278f2e9f3703ac7cd5031a0623e6a750c0ed01be3a82767c1571d9d3e2e12182491f1540c60779334a057085c01a81f92a0940a6814902b081240c2814c415081e40a25d4c59f0da917062e08ba89e5f014c0288f2e9cfb01440268e7ca6ab016412880928ee71b2c3b951138ada15d481c4a199432444a6c0c24d1b01376e8fa8ddaa36719ec6f84d299a5231327c9c15902ae053c7924f919f223e4a6f1cde30da93a6602a91b29d1301640494e858216541a720ce412172103c8524e418832102c8584e3d81ba03a474c4e1b84ae097418d4e159c2a3a1406e8e3c9c27386c72080e901c6384a720ce4101ba3a2270dc0e501da037c70d421384260c82767c15d02a2) (ReplayFast.packedGroup 6 0x1e5e3cb82c117e23d64514c1c121a51e5e160801317e252ec66a8f588f174294858868720650b0616080130f151e3e9f4920103b91e2ea5d83e9a402434a160c01307d243749b3939d09a60b04a798421084e434ca6281c325ea38f48d68875291a1e5c3d286870f26534c74e42c185824d9a1f4d36729763354160d41f298a3d62009d0dd0e1a149400982c124ae0ebc1d2873103ee475475193d28583004c51484e9058255740e08540858328a4276801307aa46b4720846d0e1a431497a93670582410474e84ed20664ea48d694d3130a1e440e091f72a4e406a160d3a906320fa401e94d30f221e3c0cc878b158e58ec0e082c116d629fa514ca2900261c3427f86c514a70ebc3984a29a73a437400983d50e1a431497a85250a46134c02d9399029e013c01e8a29206e410474e84592862106443a87a50f261e14a698239294a4d9a514c14f009e00f41f480e127de21d49b38ff50f490fa69d78ec287ab149407981f5044b070c86940138a4a1c3429190dd09a6004c2768225218a448c21d843507aa38547dd83491dce3f6c7cf8fd91f923f04745824b08ba0fa409194a287ab448c88682390d0a4e4c22983491c963b9c7cf8fc91f82528c073812307a90fa6029877f00e6200c40a83e887ab014c51440058f2e00147289033205a0f5474e47979cea42c485183d51d95001671290990496200400281571c5a3c3473d83d5933e025c3cb80ba800b0c643c180050eee1e4440680bb133e3aea112d0dd044a10ec009870d218a0f5424049df9cca069478643e987824ed41f448019e22069473443d589d21c341ea872b13be4cec17f93d287ab1d7c1de4225802613b486e870d218a149429184d31c824bd40ab803d27323d642208eb9044a40dc9dc9041206603b42b688012bd508969cc80eb044a42e4858856d08aa294a112ce4104961a1c85280531b4e4fa48d64013a1ba1c3486284d30026448c794843b086a02ae1a4804f1c963b9c7ed8f9f1f82053c43a824b01ce48ba009c0ab21ba10ec38690c520b6004c058d4011de9004e21c843525ca1c3486284d30876004c78f8e74802703ac0a8804f087610d4712824b289238b478684150f021dfc3bb87c10f16200c3cf8137001a004c00a80b129360f5415f8eeb0bbe3efc1128eeea89305440278875034a1e94a7f8e64a0b743147ee40ab8e1a431497a803d273a054402784d310ea1e943cf905b206e410407684190eee02ac120824d1fbe3ff480d830b28e1416e9ce84d321ba1c3486292f510ea1e9401e815101d63d649ce804f1feb563c85c8441088a4b9485194fd0492090c82d8ff506165122ac7c24b0f0a10542208eb8a18b43149b5541fa83e448aabdc10b273d55ce8f9846ca697190c5398749113647f45358a571c7e4d2c519557194c6156453a5565a9764802aaec0f919a9215642a83bcaaa331341768a90940f1b649c841cb8cbe281a00ec3a30039047e0e5811ea19343248695335a5fa4cd26edc1571bb547168e28c1480031c5c00048ad81c622b2033c64700cd240e2a68902aa8f1914b6d44d1809a13422e9c2450ba54f760a793dca7a3046c9e842bb8c720aeaa9fc16b199d54f633996f08fa309643e848d9839a2362a9dc6cb0625375602a8dd484471adc111404988560122004c03f001144e60b791389b5f1b746d746bf8dca1afa3fac1f70fe954e6774827d1c513fce739827d1fe540c61aa83bc954f40c48484a3b94762a9aa93c72b2a4b1494b8a54a39f92528c7e0491d923a0752a91c7490dc659c2a6dc6ef0c1e1cc23cac70d29b61cc430784290f2912d6ae489bd096a13faa85c1010951541e0e883bca9cf11f4a7355059f2e44dc9cc54e788b227b475a491d827e13b424b85348f2b26f427f42c5923a313205ec0e1017a1e5416254db8e1a1b1472684fea9ab073c1de54cd8b9a21229c9c0f72725530e31c8470a96f10841ff548989de076aa43c3571ba61b529f7c8750f421e943c587932c760afc4be509b9f3e3a2c07093fe9d73428c84d902c83ff4fbc0ff95049d6f3ae42078eb6a77340dc22a9032a73342dc9dc903e9f2f3d4c78e8ec9207e40540a793989f173d4c78e90591bee431a2f9c4190be53e267c58f89048a3e5aa2bc2492565285e50b8c6ca89b16742cd86392e5d0ace319863705654cfe7eb8f9d0d0e3f2a760c0ed01be3b02811d02321161a1c83d5335a74208dc170831ca607556c7105159887a5aba719c05b296e0fdc99a4b8da2b21a32321c6430c8e2bba58fcb8d057e2c7a715c0f72531027e99f8fd51ce2064c7c1401f8d0a027c715809f003e05bc7198e5b2abd38ce04f801f02de55cc34292cb1c664d9c9819123298a507e0c98ac6a607027c00f816f0d0a4b2c71995731c0e14ac2c0958b2af60c4a1e3c42f28ce185204fd26d0c721c24189801e80530ce41df401fa59600a404f94c92606007c0e98970813f00a498183c70052027c014816900ae1d2c0a38031279300ac30b409f872e49949818d3d2cdd00a6014809f290d42d64d382d4950f10bc8df42b9a35a2a1a014c3c7013e00a415c92010052488204fd1a1078e1c2404f92cb1e7a507c85a843b251f46b453152758166472e7418384a16b0f1c996941f072214f40508d858976063a014c02907564cb4a0f86e907561dbc365945680530f1ca8b86850052)) (q (ReplayFast.packedGroup 6 0x1c3429280750acb07dc1c2400f84f2003c2b9842f0a46001430e8005075a0ec41d1915f21a6556c0e694c52c7e0a940c4838505d615922b9c005001e15cc30ed1a521a515ce0028279075a0ec41d1800f2216457c02a868521a6556c0e694c52c7e0aa46f88525031218fc1c2865705d655e41528565858a4f3423d8fa71e523b9c7c892b288f715b478e81a51ce5111695d82b91f9a159c85b42b98aca15cc7ec400f84f2003c2918427085e108403e800507460ec4342850121a6556c22485430966489c22586571b4a1be4a0e82b92912061c0c491cb27f9003e00283a307620eb413c82bd06ce134ca1e844503b6434c86e94c52ab6150c5598e130c3a0a34007847b0a4a242c6f8447b88f60c64aa8847d15162a344658a890c8a197c50394030bde282c2b6877727963a2a30ec00507620e8c0ed8a63000a0ec41d1943d03b609e486984b30d0a46b427595ed12fe556ca6283b1075a0af429a85ad06fa4cec3778a3b08fa4f322d6c367070a07dc3988a730bba1206322915d1be5111600283a3075a09e415e805709d213bc0b484ed1be2434c29a91fb21ba150c8698179287a25fc02b8367030e06241c281f70e621b542ee8e8307b6190c8d6868b10de1fcc3bc8df316e233841a68c7a80931c342928048878f1914a9b8df284f359f413c800521a610ac1d183b1078e02340b7852521ba556c34288b107f618743cb810307ab076c06782d4878f437421585350d0a0014215854304f20e8c1d6810326aa22c48b983b106ce1c348a4805b08ca47cc5ac807529b607dc9a54279885605a48c9800502d210ac8698115020614d40b4805709de01d40fb8278800b00141ea83c71c0e437421d85990b36167ca1c8383043a3844a7c8b2a87ab437400286c9078e381c21583d5087636fc2cc859b0d86150c1b385011c2235bc222898314a63722222c1a51b290f568628bf6878f1a1400295890d8618d42cd83c7130210bca208d6901261b24368943921a653144a0830f07090bce3fb8872820b0bcc7ef40139a260a4414a8e94801f3c545128db31e95001686e800f000a05ccabe90d30e1a1c9c89c872d085e134ca1c83a507aa12cc9fe93a52676041497d8ccf018200b4240838505d65c544dc94eb056216b400984451e620a4452345ada0362c642de41058e1a50e4259933b274a242c9fe83a50ede1a1426981c103d6061c27f9137249a024c08289bd056208e42d69505201e3cc4a73920127b611c41c282eb0b7a11141488b448b7b406c79992b31de916b621c8991276d11167858eb51e8a4fbc73142ef9e16398c0cc8f768157261477a400f801e434cab280aa85834ce4b4a40aba1a60014007957d02ea0ef41aa8685085e023430e871302d2187c32b80ab09660fec27f93f90b92112c2d695f6815743740078005085e434c342957d011a18740ba83bd0c3e0d540b487132292060c0c38eb312524f4a007c0ab001e001439694d521a5041690594c0802709247d2400fa1ba003c869800501561c9c292842f0d0a29fc0ed835500261114220870d28725b4c1c9914927fa242c16085bd020a024c30c83f924e9041604486050d065aba009d0d3015629fc0ed835521ba003c21d844101420014393870d131611b402d84e70daa3a0c987400f800a02ac8698105298a134c0078012820b1cb4a83400fa1ba0414002872d21a653140558727016203ac7ee843508722acc386871709a60ef41c9914903a2060c0c393fd1322533417781a51c9e003c70e499188c6264405f4795834a394a082c0050e5a02ac86994c509a62934002842f0a4a1cb405590d3298a1e543938a7f03b604141aa91371fba1c3438b84d3229212cc54782390c0a0ffc90a82eb05de069488a8e5285df3be41778eee94ff0014869872d2a0e02aa526cf9f1dce392c79483bd27de07447454795ad9a407c3ca93db2a0e11c2482cfc11ff63f22160c25b20e102ae00287270e1a10bc86e868501560b0421c8a4d0c3229fc060954d0b92241253fc2c121ba10ec53f4a4da1ba1c340028727058210e434293b721a60304aa68463120b4ecc48242c1800a1c9c292870d085e293416090d294ff1c3489c91b0949b00143939525000a1c343938a4d21a602840604a4d8e1a001439391390c0a02ac2178a4d2362030425a802f27b611c448e4a4d8e1a001439391392362029406042c18182028416040ab8e1a001439380ab0c1e10bc292960f016603048694481a7fa482c95a40ab800a1c9ca9280050e4e10bc2fd80ab09021c348d880c1005e24761ff914889031c3489c42c18182029476d40c1a74a063c1ab93fc8157001430785250156124454789048157001430790d30e4e1494386842f203e4e9403b81050182063c1ab830e80273e7c7738e4b1e524fbc745400580264374160842b17ee1a1421d84d327f253cc29a8169086a2934240891d03b60d5453f80ab2cfa1a14215843b29e638549fc8435131610e429a807908a62fdc26986f9000a12cc86f84eb08c6511253fd27926620e12240c0130582293486e842b086a14d40b4817529e62fdc21d84d32a0e1202055c0ab1e51120624080ab1c5d293686e82c10d0a10ac009853502d202349fc94f317ee10ec3cbc43508724d343cb93310b725804360914908c650d23cbca4d28510b0600982c10f2e52ec27492010a81) (q (ReplayFast.packedGroup 6 0x2716695967a932318f43688dd322c9261678e8e73034a3f62109c2e10425260e7c28e7303323c724c0cf852186065c7ec497f92fe3b8c72381991eb925fe4bf8ed7032638a24bfc1a5032238e2494c6390c6a365c34f491d92762dda3e3c0f70f8d242675b841508123af246ac64d04ce1df2465c67308e9227e0b796388dbb10bc21586a68d23328c5fc890917390c3e36f86dd17a50aee3298690809350e402486d10d860aec386890b061e434a3ddc39f07790aee1c2833900921b44361870d21a65314131c32114561cc2024d4390092098c292852305761eec46a8cb08f770aec024800515510aee02482630a4a148c00282bb19e234cc27e8c970a9633c4699890b07464cb46f88d3517222c84869838902f21eea3fbc05500b611b2024c04904c61494291890b196112d69ed869e8093012400291248093012413183a328790126a1c804904c6149429184b50fee32c4167895511ca22dc4f288ba8fef12d402482630a4a148c16982d111cd1f4617082752d8112d602482630a4a148c15dc3b1074656bc6584049a872098c15d85250a4600143e8804909691f4646d8df080930d9c002826305760ec41d1890b157a31a49c78893219a01242b2ca7907122942024c5230fa245d402488b125aa317215dc2630a4a148c00282bb096b341c6828c83139e37c45bd89e516210aee131890b0a4a1c34291800506ce0ec41d18df10aca22c4b8184ed057631a49c78893219a12d48d38c5d0bb23a640ec91ad02f231dc87a8b6c8fa342547dc856d21210aee6aa82bb0fed15961d183b10aca1f423fbccdb0ab242523e8d5af0a4a1c342918279009255ca3cbc54926151c863728bca8d234f6c35246698676024a2d6c6650e4112d66348c4b06a71564610426384c645ecb69925b0e1a148c869943d259657743af891c85e70a546d64263a1ba16b417986a70946194c1a98263096a19a490d85250e1a148c2a184fd24ae0d9c34886d70e561d1c1de8893070e43348ba8c2e8d231cc446788b48cd313f4a1c8a96896b43742d682f30d4e128c23b8653240619a490d845104c60d4c38683130a4a148c1b385010a8610d421d84b309fa433c92b925f0f2a22743bd84b50d220ef446a88b4896b0d9c25a85770afa0e8497e8a49002602c23cac54b1a3a284c57746698a4614942d6826305e61a9c251870d096613f492b86690e560ef4348c3550a8119a6a1c873111ca22d2179c2630e4e1c34259933b0a81098e1a985ad0a4a1c3429186532436098c98781f706721cc4309860705e61a44b2e84a3221a43e489b82b1138a27344e483870a9219a2348c2f306a6098c6028b4713ca2ba230ed0d9113d098e2d686530a4a1c34291836705e61b8c98781f706721cc430986070a96187433a965d0946443487c913705620ad44aa838704c61e5c3ca461d85e6152c2d6870d261e07dc19c87310c0e1b8c32983530a4a148c1b3861d0d4a196c34889ed18121e5c5ca8ac90f291e5e16b93fc8f2b2e543a7918c8d23152c329921b08a214049c78893113a43343bd8691070e0ef40ef85790ab21e544508b448f2b25544d18a768d2345d48aa8c0d0d6e2284b438ac48c3b184c251869121f252fc01382752a8112d69c78893113a43343bd857d0aee077c2ac83bd070e45d460f42f3a8722bdc2d6870d28720e140fb83390e620d4c30e86530946597438687310c0e14941799715073e0ef425a930085e7194c90d807728721774228870d13460ef41c390d302f2073c8a483e1189e0bcc3ca885b10e63182179cc7b19ae0bcc55d47958ab222a48bf461d8a4a1e5a1a9c61d06a613f454c43538b5a50e430e87950e1a148c1a986a709461fdc02286ef0e6222d401387d08fef0df4a1c8cf506ce140427e8a450dc6347444c88250fba2ad452f8125041e132c35e86f686a716b430e85230a4a1cb43fb861311ce14042d6861d06fa50e467a87950e5a1fdc39386070bba194c3868353079a29143718d1d113622648fe882511950d4e98083bd06a64ff2465d5f300fe04945f647f7871e242c934479589fa2b0a30ecc370a4a16b430e930f287233d453a870d03ee0ce43988607182a1e543cbc90b21f11e5632984a303d659741de8387284a1eec5928ad10dc6003c930874f8c922bba30fc02d2c051876a1c8c6e8b5b001489285ad287200141b38501261e187430f81df2a3a34dc6188c4b271e22743bd85790afa156423b8a6f15e630844f2918716a1187e19c83bd181e187c5888a9313ca5aea30fcc4b077a0e1c9c78893219a45d462e8851267a24ec537839316a11876002943918cd16b60028c688ae7181caa990f88577328c1c48b9c801f15143dd4005800a003c34283ad07620e8c65082bb0b32166c3428dc92cf6380c694856d1c1d0aee3428ca108561b24367853502d215cc6af82ba80eb1e5477c400f801e00141d8838326d601d4007874f24c509e602a92e880eb01d4a0640c188f648b203ad55b2441003e002800f04f201d42d683ad0746457c8699559014a0b2c34082a108d6195c2758b590182149437c45ad80ea003c13c90dd2c32001434285430966434c238846d2ab6196c9ed84ed09d612d42d683570f7e15ca2d6c005075a0af434285ad0ae501d6007800507460ec41d682790d0a55ccad7918722be13f403a85739b4a57b429a40758a46) (ReplayFast.packedGroup 6 0x18fc32b93252a52150cb8b8c4b05ae26145878643991634cc64d4279818a0d7c664842f0e461c9c13c843f9d9a0762062c43f23360312224c27105ca0812062c35f2b5e3a8c21f8cc906be03140b483472bd9031621f8cc906be56bca1c80c503ae07640a3947701ea033c06581171b4a024c05a9351070a21fa062c43f19920d7c69e8347018a42d221fccc906be112421f81751a5a03d432182cf2dfe58fa321c35f1992112421f81751a160d7c6648449087e0ce469687250e5603d4b8995af2872029456e8ea306be56bc4ea86e6889356bc215810311620b3cb768cb0887f0d7c21f81d702d2340a21fc35f07720d9c6918cc91a7a076c07a970324020a9416582cf0552442c2f482bd2b5e50e438b8ea303060e140fb87310e16112474c816f0a7234f42a1843f2c02190a224d439070a07dc398870b1e7a1b341b38d231a7a1c5c2139241298a081410a86430a861122321cf8b189654543218e571be6226c432868b1a3a344a664c35f19920ce41dd94392b5e3a8c1c24d2d83b24bbc0ed4d0b83ae340e0a381190a8133261af83bc992b34f4b1f46e7999205e4b0095130a865c5c16b8643161e322c64d8c951902326463a865f0e0a156c3739442961f313c6f9889321fe0d3c1338aec86bf0d7c295497393aa15021afc35f03d60ecc58786dd12e622d2587c17303d60d7c19f8b5906720ecca1c83a9075e1cac396872523da3634215919f1d460da4625902325e24bd45ce93ed273a238e26e907886bf0d7c295478ba0f6408c83b8d0b1d590d7e1af81c523da10bc694435f99d20d7a354c63911c611d21afc78b108a1e2c587818902e6514c1af89a326910d7e0b986a70d520ec476e8d3506bd2c3e295878b03d62c3c0e1874b1a0625cc4d14d03a8721a9c97183b115fe48044f6906520be410c8318f391d4e395420c824d02a6038c22c93cb09a12c3e3c581eb02e6514c87c8d288fef514c878478ba932333c295878b1a461fdc0f585410386269c84f478b9a5a062429594390e2e34b43a5878b02e64e6c5878be506d2422c8238f411bee3c0a5f2c1f7063e2ef63668730961f47b421094392a22400469681732736467c0bc878b03be54540c1818715fe348c92080351da62bb45878d03113a1ebc0dc8b9d024a2ef42ad8be49a6b1b4c9134b9d973a338a699c55b18e9347660d855b187134469f681470b3e4f22664cd351a2234cc6648c9719e234ec8b1478b9a5a06241d88d2d03861d2c3c591ed134e400421081c30e96312ca8b93db2c224d9c7c98e3d1a391e2e9dd8421235a32e4664939d273213743c54d319a6a34442ad8cc89a5b14ac694c5411a471b1436587308c17182c80e4d1d846a27b48138f451d6a412c7d9900a90d31ca44344d139a5a34c2685c457199133a621591ec955b2ab48de4aa7954e409a667c42f23d9332e656850d198130be06e94f094573f445158f8097db08fc1248ffc97c7503c06e8e8a8517108c145913697af2f5c2868d2297af33a46844bcd807a00ec7114ba1996614246564b97811e021c2544b91990a142463f4a19972228645484b9194323f42305d05d1fc64c6c72a46098c16182404941fb83f656325bec69b0d2a222a5b5cf5f0ad63e125b1c46b2ade11b259ec0e701c23862556c6370c761a8a548cfd90ad23f3252dcbd30a062f7a515c1931cdd0dde33982cf05a64a6423842998ae22c8c2b88299167a0ddc515818d0316566401b82e50a7255443658a5b263251d252dd0e5155a2a44ae58a5a86ef0a642b8837685330a6429e4a1ba1f60c7a14cc571143643a40c1829905c22dac29c8b7d0589247667a854b123a320214cc57115fe05e4a3a8b63161e0a645c892ab172e4204780907509ae2e760928bd6972f33d42a58cca972351d471095b7172d286e2b88a6885330a6450d4b63a10e3ec4a3a81a91e052c8ea1c82c495bb2d8c1bc837b15b92bfe591837b06e62bfa591cb2306de32625c3c6030e160fc495b4b7d8d9654d498c834102592dde0d68fb496db057c7a74b6ba1ca0b125b1cb2306ea2f8a1bbca2b2a5a2a421b4cb6306d20ddc8f54b6397c62ed41b88adc86d32c8c1b48c9885330a6425f84c11df52c3e6408b0f04ce55fc6408cf317962d8c37282d90ef92d8e6798c8106da2f2a592c15516492cae07e9158964b05847924b2182ba054479a4499a1763d4426d90ac8927124c24c9134962351c48ff958686a30e241a84a978a92151c54b44918922122c45a4b03a47206ac0d78e7095bf50447ea81a71e351d1656f874516052b566ac8ba08c6315242a38b7e8acb470c3b0409b8aca2afa04cc09b013218c2564cd0d0a06349a55ac1611b012a4e0a98f26921340a4149890894ff29fc2868503170d29fe5be850916e929e637186e10dca2f32101c88d04ea080c18e4a77816a10dc016932e94bf4c6436690e494ab1bf428696c494a7109420f83ca8e9f19343a74a5186f62b5215ac2b5073d293652a8a7a94935a945b14a3b8e0a30e2515c1891679244639f89109047208c2bb45eb8bd633ac4e6c5090a06342a2b7c56f255915c62b889cc923b55fc48e4669867a19a2512d0f90e5d128e251849d012527367ea90bb0ad6430a4e4c24b0f0915be9118fd10ade3f322b8c9c91fb215c485f45738c2215ca4e4c5630ace3f42109c33504250b060fb84b30581)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x313438082ed2afe33c4b6b8cef0cba1794b5885c30d1232bc1f084772e610e762cb84af10f5006e1ce867b00364c7a1cec67b06d225cc627839d17960bb4b918c4c873b1c848e089b5073a25948da8c4d05da33c467787f90cba135444c49b598961c843fc8899072e5c8c8da8c4d136a0bb426a8cee936b198c32e8b8e92e71cec39f8c9889ab1b7c2f284d5187103161c480c4929b1b343994399873209b414e467b8cf624761c787f691c70e1c3fbc1890fed21f68428f4309b2423233dcb230cf521ce32992532de654f23c4c2cf0eda220c11085dd0566480a33dc67b0f12326c6458c9910e632042a58aff268e224c86691632c8e31d2439c7891936322c3828c9916be3204371854b15fe1d1c44990cd13da59123c4cc4f0f1231423c5c675059e53423c4c78907261e2a3c4c67b00361e2c3c482c510e64c8c1624873859e19d419c8737077a1844309968d03ce071c0e191468f1321cc3c4889905b630aa439ca3b0cf61e2c33a82c51ec61c2c02c8c3918562e9c16d84ad113224442da8c468f172d2c1b9893b114255fa33dc67b18a11a2e2f2823a8cf719ec1c3868b192e322c64c865f0e0a455445287790f16585c3718c808d17313c1b9867b07261a2a3e8c6450db2197c3fc94431136226442d884d0bca21cc26b871a8cf719ec162478b8a9632023b4c6e523d119ee57f8c4f0cf6314235dc73b0dc612b4b71467b989619ec2ee868b10fa1f4233dc67b0d161e2c0fb887d0fa21da462496dd0bbe1aec623487d8dc630aa3c5c7210ff222643c48c8b19022ed460691c12bc51e2661c8ba71892599461547698cbe191451d8d1d28851a2e3458c4a8e9b50b430c8a8f085a11b2390c6e30e4119ee3b4874d1896313c6288339008e197c51d864506720da419f83410e1619ec00d878b0fa2510c43e85dd1a3a4adc0678b87162239341c28aed1a5a52946f88c4704fe1e2243ed2bf0fa11d3657f8c4b0ed2313c00d874d11c621f462848e38dc61b84676487d8cbe28ec322870b0cf61fe43e894431136177468e8865256e5014b0f83f71dfe15023e8c65f147619143fc94431a3a226c432868908ee461a3c5c6e50dc22f823b4caff1896313c345c9ed123a1a2a3a6c70b0dde5022393c65f129d110e59593d908861c8e32984468037006c29543d187a24892373c393068d190e1c78b008c4f523c6db461d9e0e3ed40c88f728b970e2430e887c8b4348f47cf44a184564f921afc3730c8a1d321a6c15103c90d2e7308b772111006eb91801a857737146c781a51ad50a8e7e28f0f034a399a13cd12f1f0909063678972818b591486c834c814f504456f908880370d7c0628393071e09e405383a707460b4c8cf8241054621fc468816f26d604ac00d90cf21aa00c44a642a3a7d23c849284241a8722bfca6282d324023eac153817907460e9c1c38e211cba150c92988c11e7a190ca8a82a30482007453c84a084833cbc7108ab3179a1a1438b85a10c0e433c6be84351c26351420c9381048209347ff40a784f20d7c36e834b233e441c29688b502d205bc2e581d51aae150469184510c0e26d421480a70d2e0aea2e5c45128fd0d2e1af82790dba467c88388b5077e0d9c062838f07260e1ca1c85cb0696441c90094c5233e061cacc90e91d060c8410a95c929210d2e0fb94c5134e467c0bc85430a6e060c0c389d508a2194c4608f3d0dce0b849be97170d423abc37d865b189e189c44990cd06961ac42508c9b0c861da2373c1791dfe0f6c10c832105ae0d2c4498c4f0c4f1e545098cec8b97031413c835f0dba467c88388b5077e0e3c98744a18c4e2294373926109422e045c9855b0b951b9e3248c4689432da4ad58cc68697433487f834b1916326cb548c7484f303141c984a104f1125e07d960e84f303141c78393070e0d7c13c842f0e5a0efc883852d02d205bc24b81d527d246c2345cdf3112643343458c50892f0d9ca1c81791896480462792d7092d1a2e51d9156892f191415487490d621adc44990cd22ae2e4c9308c9a84f303141c78393070e0d7c13c84970d1600a49b5468ba8721a2c87d90e48d170da443f8ed518961a2c21d8e2703223c1477886871df9125e13c80c5074234a213cd4c5018a074413c835f0dce0efc0ba833f220e14b45ac84968dcf50e40628393071e05e40e88fab070e0d7c1b383a11566441c4d38c4b0d1607dc39892010e1638547ac8235281a50a49ff8439086a02c49728b1e8d17312c627868b0c8a1ac435b964123891a2e627891d18961914154c749112643fc1a58c0884f351bc13c81751a5251bc13c816f010e0d7c9008f59189509e6062835f04f21c9439583a106720aa49b5887f22da51fc4fe8d10855303141c78279074250e419c8369067e4bbc0e8912b220e2d643c58d31273a4bd44718b9c84f30d7c13c82a928fe312c1eacac72246064c9b342a9818a0e3ca1c835f03a20efc1c281f70e621c2c79e91ad183509e6062835f0ebe51dc8b68c4a818b50e41af95af199203143938723085e1cb41dc8279059e1a742fe86990d2632c40b481d70bd25c0ca2682a906b25b02154c3850fa2360a13cc0c506be1cb4664825f085e1c8c3939439194209e4043816905520f5445842a986be05a40b7808704be0f541af81d727e2076c1dc836704be56bcb81910b05520a947518179085e) (ReplayFast.packedGroup 6 0x23d46448cf91a021c1c488492f8dd6473a48bc7210ec1240e04580b491fb4fa4929487b840e47e243bc70718c51c86382872090df1b64b0b486d808e345a41acae3106a2ffa428c37906f62b6a41ac6d926551fe6103960c8c47227437292a10c4621da3e8d54b0e6d1f3648e81108f6f30041ba8b368ed32f7c1ba8b1a8e8f5034a2f809e8c8f191c15f8265050d1b6eb7e8c208bcf179c36d41118f3a0442390c6fd18811abe14896448cff3ed473081931ee5192e738908903623c6a316d4e508d9180e1b5836f15c10fc633c83f10c0658422fdceff0c2d17b611586052b85170e36c871a8a2354f4ad2925328364fa447e411180361f3408844ab8dfe19742f296050b8608841f08dce8937224c87f9660847722844ce8bce8223044411d801a86bf45f4137d14f24fd08ee329854d2b665142088c01b02225c8c0f790d1072e5b44111867f0d96396c64a8540844707bc091c54d0b1504461378c4504de310c13781230036126c0888c8f18e630346488e570c8a1b642f2835f2c2e152c63f4111987e0dcc72b8c3d0476088c673854b0221088e32286d90bca0d7c3fc41118e0616541b986451be6226c449885b219a28f48d3917506be1794088822319cd0d7e44990cd234e226c432885b0e06170c22a96c6847719141b98cc1135e26b465685e52806152c1af823b0aba46bc4d2889b106a144411e88652aea5b1a24dcc07187a30fc38b8111183230a432287030cca16541b986e305b6510c95c889b12d2088e11184ab0bd909be24d8c6f0036126c13745ed8e761b8c2a5930706bd09be1378c2689ab41dc83984d91e7509be61b854b04dd126e00d8123093613522e5c2d916591356612855b0bda318224dc5cb024617ec69b8c0d1806126c2f284d48bf70dcc2fd8c651842156c8b188a50ef249fc16d85432b3210148c78cfa8bf70dcc3828e570c8a17ec2ad91632806510c45286e30ef237cc2a19599080a463c67e45fb86e61c1460f87d11845172e00d81230b963034601855b0bdb0f8c0f785ed215d172e091801b0b9630842ad81ef0bda30c42a58c5d07c6153485545ed9e7a10142018a0914a6163a2e5ce5706e607bc2e5855b22c63f6445287791be6150c0d4858b1302531478e45cb83de19141b987050b960e4cad78c1f182e16542a584ad0ed22e8c19c83bd057a0b2c16683c71b265b3a2e5c3730c8a24ec5a241238036048c6228c43187e301c32283731276197c614854b06be226c5a4896b10ca0e4c92a8ef70d96587a091c123003509be2a6890328a242b486184dd08ba3d440e68ec68247172c63785cb182a172c1378393070e2d5c63485ed175e19141c98b5704d20e1c09181f706e6166c3858339264621443988313186e316c2ee86e30a96223c16b918c8bdb1edc63445cb84de0e4c1c385cb182630945aa855b148243d40bc94508b97172c54285ed06f62b922f6cc0f0e0a191495c86e31809172e382859716a22284618459786e619148ab893b114a1de448b44d598ca31e43229163114a1de4642830f8dc65cfa137c4d504de0c3c63781ef18d630942ad9163114e20ac4268c67130e30d498e8891026617742f381d70bd231640c18eae861f09bc637826f061e304a1e1c36b0b950c3e382873d04de13540f78c6b184a2eb48ef8c35061e156c8b1836b095a141445388a510f620943f9862d1b86581c1a7426f89aa0f0c2cb8c1518d2048e322837303ee0bac636898d131230dc380854b095a0d7c282889b1132548c3e58825109a048c4d495bb285622441e68c5b0bba17bc2f685bb292e09bc57c45978b2e303c6019163114a1de43258c048b2f165c6109163114a1de4436459786e61c14322865f0bf6156c2cb45fba886500c3718c328b2f19141b981f705d6305c4ad89571846152c256835f0a0a226c44c95230f9620944268123135256ec448942b079a17742f785ed183a16eca4b8ae704df081c13743c389aa0f0c2cb8bbb1912329465483790d5d165e26a83c30b2e341c9bb8c650a960b6c95895de8b2f0dcc3228c6d175e17ec61b43c387861c843a3837925fe165c5d9864522c6152c97047478e0a0f0c43791630cd6156c45294430ef219143a3854b190521be5d88c7118ee1abc63c472186e61c141e1872122c619ac2ad88a528861de4322886d85b630c2390cc21182e2e8c61186af8c8a17ee2a584ad024a1414a9144d589aa1abc35a84ad0bf51aee1b98bb28bf730d460b8c37180a30c4335855b06e638022cbc37906e62ec226ac70b03de13542cb8c6f18ce304c4c387050cbe156c8b190951152229c1c4886510562d5495785d52c3e3bda2cbc70b0b2e07dc924833926464aa4398836710a20ef4294933d2366177415e85fb2bf631a4607893b16a117ee437886d0ef24334918916318b5165e2fd867b0b2e31a46078c311756315438282d90b261aea33dc37315a917ee38586ef22de17ecade88512552096481545978cc2191453c87f91132224c3ee90cd22c630dc8e28baf18b6152c497893f0dee168c19391db272113566128c27180630844ae8c170e0a0dcc450854b06be2d1444c84d5174607dc19c93232552475a26ac7dd182e0b6448886f72b7e307200dc2c52872006a257d62d1c6a54f200dc67b2dfa19ec5b2867b003631341768c8119e2338c67983730db21fe444d885b10ca)) (q (ReplayFast.packedGroup 6 0x660ff87cd008e00646129163114e209447a8c34808f31bc00cc04503fe1f3439d85490dca0de402387050aae0d9496287971132224c3ee884d219a43fc8b191a70ec21d94315866d041e308c28484bd0e3e15e42bb83290656078c20c8c0305b21bb41a7839d02f605f40c8883d12b601cc3bf88630032082c2f8420f8dca1e5c44c884d1842226c8fe8549068a083c28484bd0e3e15e42bb832906560e2c0f184190ffa20442f8855312b61e0a107c39916dd011e3e687971132209447a8c36808b011c6218047008a24740ff87cd06f21e5c44990cd1832156433587610df6083c2b28f630bfa25643378059255616d41c2947120de3f9c84785a31875083e0ff87cd008a24740238c0718321c5c61f879711321f74376866b0ab222743bd889b10ca0de42a4864508fa551cb558895078e106c0f1824b185225a444b82f8808f07fc3e6891d008a083c2ab87050e7a0d4433584c505b20f0c02388c10ca608ec25785a917121e2c871423b99fe2dfc1f1832507260b3c33a92032cba2174b46847710321442023cc670f9a5c9c453882511ea011cb9388a910ca216c40b847d0cd6155c67f823b07c64dd43b6839308c2189411080b711c21a32023c7cd008e1312288c0b708c1011eb9388a7104a23d438b823b13b2276c58a804713e633da262c7cd0aae1c142628ca30b2630341f185108b2725641f08511895e321a262c7cd2e4e229c41288f5190d0d460ff87cd123a011410785570e0a1cf463d82d907862dc42fc8cdb059e19d4a688cd10b2608c62d48cb4841f1e5c44c882511ea224c8669163182d01160ff87cd008a349c2a48cc5123a324c50e82311a360d446908c9305b2349c37289f5143a33ac0928385163a19349958b950d7e22641c383270fba0edc1dc86f705a206f4107860d1a2d0d4633382d908fa253c2ee85df1a2e1bbc675880911321f7437b82072a0508c62a489f50e160d44690866f0b6a345c1188b1c86a3202444c87dd113621943e582d919d61bdc58e84c5041e21b45c5432587261e22022c91d143a1f340228351064a354c2ca8910864b28bc385866f1ec616d41928d49070a487c59b435183fe011467087cd1aaa11f42aa85ec808b247450e87cd0a22183c1a88c3705b21b942a4873b0a0612b447a87e1104a209c10388990c46011450987071a7d0d46385866f0bb616d461b83510f29183e2a48c8911ea209444c9313160d144628887cd186e1b942a48c2d11ea2cc441288992655144648e81ff18fa0b6439d8a1d0f9a144466e860f19b2165438385a9196d183e4dd85490e1619bc2da8cd3161608c61188a128a2324740ff8c7d0f9a1444a8d4605857e0f1a2fcd727114e209447a8cb48bdb158467a8d0d159216de41188f48a23226441288f5196d143e2a4835e895f23d4414910483ff5cac0ff44918a1246ba0ffc79d03fd0a3e2868c2884ff1bf436c850e83ff07fc47e8673123a194c24792532c8e35b425795a50c7e032c44685f92c5e4f1c2db41ff923a0e140ff8491051e183c3e68561211a14ac8428ce517ae158c58685690cbe42241e3907f057a0afc21d8a7f04fe0e4ca38964c851f1f342b0891d0bd60a3a248c79d09221f342ab891d070a144484686030b8f0dcc5284511923a0e143e685571ab24232248c1ff0f9a24744e6879d051f158429583f1070a42120ffc28f0ca6123c8ce87f12a7a569406585990dde560caf786070bf652e40ff428f851e14445d29439188650e448e83850c1e1f342a4930b11361f2c42d88650c0a5b748c383e100b6107c23b8491187e0e4c340865f078e0af4b2683b5044206f42e385ed1879181648e94390c0a19143188741169118c657e8b5d2b22019c14187f919191446a1c87cd051e155c48e8385211a2cbc6ac86030c8a144211dc23b0c6229241bc8373167518c631887050d621a445a08b7f024a1bac8ee46b18fb62cfc8f18b7a86a34ac447a423b8aae1c143368761114e229445588250fe61de43bd87690e6a08ec97f86bb17a62ee452d8579032a069c1a886b122d51aeeb4486ba8ed3151c2a48bd3133a321a11dc7050aae19b43b088ab0ef6229c412873504762f4c5dc8a5b095a43d49ca85790d62581a11dc7050aae19b43b088a50ef21f6c11d8ccc8e6b1c142ab866d0ec222943bc88a7104a267447a930b190d183e42887688c0735643018bb88c0b2c5c5c28d1f13ca323a288d727114a1de42a487db280e2942262d5910506019c3fc8d1687e31edc1bd837915c50a3e1f8828f18890fc6247851085d332c41db428fa872247450e83850f9a1584174818728ea0a3c4c788770c1a0fc426283bf24a24d3a1f8c561067e0d0424881bd0c1d0a3e2b0867907e21c2c2ed828f240222d49a784c5838a47b40de93c5076d0ba63e685612872247450e83850436150429e86c50d9657e4302898f10ee0ba4306834109221314307c52d24951836377860c85d30ba4306c60d07b90ba6a1c838505d2183c43f93e9087611b2307d1ed037a183c39a46058d9619e41f885db051e22d483e86cb0d8a47b40de86050e6924be26b84dd1e7d0416082901a898b1b140f591ed098924466868d53095a1c1c49748778ac233d443b84ad186d21de75491c510ee2444497889917321d22497ccab1802343439f82d9125d24464888c0117aa578c5fa4911904a) (q (ReplayFast.packedGroup 6 0x3ed4846856d20fd1bde884813128ea43bcaf646eda81e2f8c72546eba0923ac47a18e611e0e037404b88750f4e1e943f687930ba652bc7f3947120111b7e83f8e6d033e3df236dd095212615a484846bb883e286235ac1a51e311ac60ca8ed8808f1e74023435386a631a2348c1c521a51a362b486878d0e4302341cf1b1f06066c844467b8c0640da335ca19087615c2333c43b244118a677a86239f3e06a481e460f9ebe241474544fb8e263642231c4630d05139e9c6901088f3183c2f6847903820ee43ce8189070911e63118478896b016c0f581e7151e06f420f86a688f3183c2f68019096a199c02d84eb09ce108427d82d1059e0b4c6588d3908f218a41dc81db0ce611941c289292c62521c32786f88ccf183c27d82cf05a6199c4e9927a8ccf13ec2f682cf0c1e199c0e1953d2e05199e30781db096a13ec1d885ed2ab6517c0f380190966247427f84b10e1a42347588f431e0e398483c853501ba101c49244fb8c1e0ef400c83b709f612d491b81e70dba14d2318c013204e3ff414b8e9c896b006430784f70bda51d48dc863103d6016c329804705a24ccc54784a32a2e12d2023c5ed0312183c023463180b60ef4167970307de32c2315d4bb1431183e3078623acfa0062307c38f0c1e12c42f6955b07460714311934e8c4b242c23c4623a8ea17b2307c5ed071e0714a2d460d809248ca301d0331d3a40b47fd8f66846f08dc11745f98c6e484227dc1ef0e1a0124a9a84fb0e6e016c4d145bd8ce64a7c35241058b7a041477a45f18b1615c416245eda1a600622efca19058908de45c82368bb73d448099057207a4e3476345cd8a6e13e22e3c5cd2b59170e3d18082825f04c4097808729d90bce12482f285871c6416145b98e1a04f22dbc71929b116d6884936b28d64a4c27b45a9a1163f948368bb71d350fc614883f0898b0924262459389ee13e438983fe8acb442443f42a9989e4cf41544553a21251d40ea451b806e37d464e45118d821b1427c450b88b24e121ccc0f7039a0e62283c2ed19e11396275921687330e6427b44df81ee0e62264d3051bd90a2e14585cd0991131611e8eec897b385c73b81a51d0d11fe6ed91f508fd08d611b8235005a022406a44b18cf6180a257c15f164910ce7d684331edd124623e8c26873311941cc447f9f4205640ae8ede873b105c24291cd0739116e22d902088f31494291809286d70dac1ba8ae488c335846db445ba08a3cfc755938d200d10ce0c98e5887e30a5474843c38b921a0a09ec131025e4dac09e439d882e146a1ccc41f09510d969828b5886a3420c26d8f4086573fe474b43259df23db40cc8e5285f308847b9423b82ca4fb2118d41304b6195ca1a4221a7623c1a107c1750a5907fe3838dc680ff15542b0972880cb155423e96b6808b140c5d040198f3a1f3400c804500ca2f7c2a4807e82fb1794b0b915b2a8d01feb6b8bd9072e1584b7e932d17b62f746d78bc880cb011400c81ff0f9a0194b6b8bc517e60f8c2aa83972dfa4cb45fc8bfd003e14242f290a7278642f2032c04500321f3403296d72e4601fc0be420b8bba57d425e417d8aaa15245b296fd25fe31945f7927f0e0214241f188991056452c5e7407f8aaa1524616926f17a101960ff87cd0a92011400c96d7177e0e5cb7e932d178212445e14045808a310c00c81ff008a01943e6807f072e05f4b7e8c3e82fb0de4330847d129e46d461e85e5188101feb91801880cb1f3466185492e4633041cb96fd236a32fc65e8ccb235d011600c804500ca5c8cb6b807f0f9a1554b7e8d4b0e0e0f8c2578d0480ff1f342aa847d00fe151c28185b680ff1f3468486df0a124a7467f40658f9a00640228b650f2e226441288f5113a1dec426882b0fba226c42d83790dca15241cb85552dfa4cb48da806518ca1c0428485770af21c7c67d847908fe078419483e30eda137c2728051096204d43d2892d0f0901968da88650a921554330864508fa551cb92868d2d6e2254283850b0496078c67e82bd10b6205c1f1876d00ca118402882210f2202dc14987830562248a032c85b102e0f8c3b6845f08c210cca554045803207fc02287cd072e2d948da932d18f6335c66f873f05b2165437f8230808b00640ff86db0f9a0e5c99691b50f2e226441288f50a9232cc28491af183d006600c8ba500322eb400c81ff0f9a011403f80650a92458c45287790cd61c142aa85c702f901968b188a50ef219ac3828555071e152496f81890f6605f41b3837b0302116ca308aef11e21b1c032417d8a5e4e3c56c407f83fe1f3400c804500fe2ffc2a488350aaa1b642a485090e02251c4a58899113a21343bd84bd0e3e15dc2bc8419049a11fc0f0949680ff1f34022807f17f615542a488c115c60fc45fa936d0e0e0f8c44c882b220a2f52022c549178e24cc49a87050aae01145e0817d17861b6428492c50aee15e446e8887258622120bec54911822b5c9758bbe808b1524022417b86e61f6a03fcc2d17a901163ed837b15ad006600c8c4303fe011400c891d00fe1f343cb8893219a30642ac817a80ff1f3464982d902fa194c6928797113221343ee882506f21b942a485610bd633ac09286f7099601fc10386b5079a170c2ee85a30b72345a0beccc50ac2348423e852b0bd633ac8598125172e04c478c417b8cd6245a023c385076d) (ReplayFast.packedGroup 6 0x6215dc02104c61fe40248ce900421fe402482630d921b0c15d8ccf0e610aee31c82630c6a00843fc83b10d4a01242cd859d2e5a167c39694791c0e55b462e42638042098c15d83ff298a11821ffc3ff057610ec2e684f92ab60aec01445cd9b46370227cc02126d6098a15dc02104c605bc1ff842b0ff20124296426384c617b41ff95b70c4d098e2e6943909f20aec6ab83ff0c7249b410d80210ff20124131801b0482155c2ac80550d5226c2131c63924da086c2cd859d00421fe4024972d08561b2436886c3138211d402a80f710120e14334826289f310ec1ffc3ff0d921b0c27c873106721ac21ffc3ff003213e436486c325910ffe01087f90d921b3c2cd859d0fc2012429185ed0c4e471c27f83ff27d2530a3f0c0210ff218e49368819043513e627c86cf0fc2150227cc0210e5a18e436885990c6a166c27c80210c7249b410d87f90fe617b415d8049289a27023f9c0210c7249b410d842f0ff21b2436786c31032012483485250c4e4dfc05087f290335134397c9c11c1d1bc618e825b28151ac69b5802089f300644a0832128161f7c352408b84b60c72010d20f00420ce46c640218d921b0c399802109f2022c03b81011ba2491227cc7f90d921b0c399931900321bca261c2190641008636780210a710f3e2ab8559136100862cc86c90d861cbc2cd8733079e27dc9468261161211446de8020879f35b46cc87f90d921b3c2cd859d0876471c6cd84f900360f3ca729244879f1b3c36491c709f2366c22683cd0c7216646dc846b13864e5c68789e319c632e41e786f11976041c6ba8d791ae635c46b28d76824f130c09345cd8b9a1ac48d148098b3e16740c68e78804354cc6ae802113861b0c3648733116a361c4df47f98d9e49523f9c6390c6a1a94a2080b48c4f189ca478d9f033635fa230cd6108c2356c0cf8d9e8fc31b2436194c52ba61cca3eec115099d1db6012876c8f6f1edc51947d784fa00223dbc36f06f629ea3d9d38917211e5607c955e8f133764a7c8aee8ecb18e431a87650d411dfe03e807b10cd1db603c812a8ed318e431a86a1077a1d96af486a48ea74e8472f822e8ea32884a4b47479f023d3c82a911120751d167bb8fb90326398a3a0d35b27b905f636c817c8e7b1a4ca10473585a2128a395d3a11cbe4a92304c2d30c7618dc65886090d3e109416e4707894617e213ac88d1cbe09d2375c7eb0fae0b1a142c285225901160228cca8d6311341e695b71dc119fe5f68fa486eb0dd452e464b9c623c8c0cc8ed08c3b03fc16a461b96a62d242848b4a8c1729c437e8a748bdb520c6ad8db7036235fa2e6ca0f228516ee1bc837b14610d2e581834a8b731a4c34c954c873318741cc86b11dcd16d687387508a0f319467285068acb545c0da4511a9763352264c02d042d12be35286a70cde186a219c52b05310fc62578b2115263e821f4c005003d0f5607f8d6685f310cc72181ab032a38da178c64b0cfd0ace10e82f0827b03e4379409b8032026c3a2860a808f27ac5234019803204f415981eb008e0cfc86e90d3038218942e642b385f2247400c813d008e0ebc1d483b302e20d0c04882530566363412c82a92da6285447796b885670acc15881c70a210be648e82f8830b3b740c2803686570fc419542f9808e04f40b8834304b2094c13082a901220ecc1d483af00325b4c2588a1520ce23bcb2696a3056216d40e182f886a72d6427c42a9803204f407c83e883c71bf4a0a871e827b0f5409e874705520f5409e8047025e0d4c9f486eb03c50f56154854f055204f40238353a8721322154c01906a616e409e851f0092029c1a98047003216e409e851f0092148c395870d02ea242c154937f06c90aa609e83530032147c2dc804906ca006409e83530a3e01241dd8387008e1cac291872d09661c3448e921521a6060c0c3890b15724ff4a6095770b760b5c45a854302f203f435384b11f6a41fc154856d21190d4e00c9595008e132409ec91d003259f42f6813d008e44ac39e413d803217b409e91b122125a9c1a9413d8bda00641ea870d02790f562f691b10bda159400c804722124a1c0b681d709ee00ac1a183a70726098406683d50d4e28646254565808e07640ea83a10ac917b600c80470bda4804aad96a121ba50e42e681cf123a0e141dd41e383c60762343c6872165173638685cc83c70e8476a41e183c6078493e45118eae1d4ca7985108def277c7e0413d803204f48d846ebab6e4a02341c56920a1192e325969f1ebd192e0ca8dfc8c1b3e9c7b681931ca513ee07694fc80eb13ecaad8074836f3e9c82481af20ad06d6325860d036e06d471645538aa61a0c0d181b51db1183673081b31e0d154e7b98f07033a422203ac0751f4d13ee91a8fa688f310ec1b242f1acf6511c1784399a706066c7af4047808e565400c43658e6a4d3a1a9d1090262154c9b5813d283213ec27b4047923a0d4c02383b103d6079c00c85ed03820e64a1c836524b90e661a985ed03860704a40804707620eac38396b90032134c25886ea86cb14441b28ac086a7006402384790dee434c1a981cf07724fc4a06818927a50d4e023801908f21bdc3838735269e0e8c0ed80f50c1a261486996d3058a0e64002930505aa0d1c1a943998732286239ec735070a4d3a39ad4691c9606c477347078032011caad90d28df3)))) (q (q (ReplayFast.packedGroup 6 0xcac833459d8bda1672443d3a11201115e0fb870d06724c64398852521f1004607184570021221626d84d9209921fe36c943e90ef11c423686792e5921b61dc82a7077d219e35394e3077d218e09085ca90c32d5c4e88a7c90bb2ac401b44b7896e107ca9892472c6d1816331860489ab0294aa7435189aa24bc1a84857aca6532492d92cb24ce0e44a548851080225c2428d5dd0bd5212e08a91fb252a479a41ec70d03ee1ccc17f876a906b13645334829a0620efa34bc37d0775008601086968e7b008439e45b9804216e2413c0212a8108c6010823090470084b1844e58042139211dc021047520660108ff688870084221480980422df2184c021061109ae010826a853b008414e47e380421f8a3fcc02127d91fce010920a81b3008406c47e1804243523efc0212e151f1e01087c68f930084a9d4789804223aa189c02106251dfe010888a8ed700849fe476980425c5a3b2c0212da91cbe010954c8de3008497646d58042559a368c0211bc91b3e01095428d9300844bb46c3804252ca150c02105411ac6010949e86030084180430380420c0a354c02129e91a9601094548d470084a39463f80424faa31ec02127e518e6010937c8c6b00849d5462d804218fa313c0210da90a6e19a83371d25089e113829a8903197c240414b8c6e18ec34f414982960524015808701a517b61b9837b16090dd62dd8375148516ee00c85ba8bd700bc01a86168b970df44bd459f86f6167a0c2d46d0309167e1b98a348b3b329c1b78b328b371bfc2ca45998ac21f322cac65d2d0513e605293e088d716542f285ca889b006453743ff8c6e4cba1eac08d27350da62a08471253e12e431d836885cb461417280be879b1b1c4a64369a26218b2197d1c322a908de969823685ef155c92c42f58ac217aa15ac15111fd02b60568be2823f054c08f42a98082369a131c84b139509060f78ff0843b4c0c76a421b8d9a38ca094c64d10c1047e11f832e813711dc50540218d9e14e401086c90d9e026c03e811f0252160483493ba823f026c08f821a8253026c6f580210efe016c02c80570b3604a210dc0210efe016c02c80570d921b3c2cc859b20d24d944e189ef13c6279c4f485e11bba353208fc02101361dfc02d805900ae1b24367859b20d2047c2bf81299386358a08fc09b0d9e1b24834807900fa0084298858e8137047c04d854d0436098c094821d0136153401082a90876189c12042a98c7218d43584263823e0ec408f83ad025208742a68021048347443788c4c8253087408f809b0a9a008431c8b091652108c23581291b36086e12083d482531b2436784f50c721dac10d801b0e5d047e04d811f02d604a210ec09b0a9a008436486cf0a562fdc2108bf109fd04a62f6809a823f047c04d854d004218e431a86a1079a37246a88e0f1c22382c2b58d2a823f166408f80210439047e010859b0b3218543b4811f06fa090401086390b36166430a86350d4a215c364876b0c7a026c367854117360ad208fc0210b36166430a809b0c7218d43529373011a1b3c09485408137047c13186a901361f7c1d883fe84c71aa404d85990b3e563421d83b1023e18e431a869f05e9047e354809b0a9a008459482412301026e13182f704c6047c04d86390c6a1a8417a411f84c618d415485990042166c30a86a90a9a18e4352876526e64bec08f83b68553098c21d82a90c6a18e435180210b32166c7038c651c2237bc6a082b386e634da154c43b0b39098e354854d004218e42cc86350b3e0da4154844d0d42098c9a082b2889b153435480210b3a4dcc12092fa855318d41d780f9087613e466a934105510da6354854d0f120da4010844d00821b2431c86cf0da218d4361876b0d42098c10d8e0f1bc636547088d6f1bce10543e48d2b01ce06640ac85590aae36c45cf8ddf00a21e0c3c287910f4a534c43a8d7b1baa36721b4c6a90a9a00842cc859b0c2a16743b2937304b64bec4c883688f1315341d780f9087613e41208cd48d531aa494d46f19c1e37242b58e0a8d631a7c1e646a98d521b3caad85408d531534354843b25351aa631c86350d4a0f3601089c51c1e380c2b68dc885eb3844010844d079a1b442cc859b1bb20c8c17a8be6843b166c30a8765077d026e36885990b3e026c10e43698da20da2313c9c707fd17b636785cda73615022cec0210c72166431a859b0d4a185204dc09b063d13e601086390b3218d42cd86a50c2a44a2230c37117290ffe22685991bde38446b78f871bad0bd66f78d9505ea375a1b4c3210709012628f8048867701244d3426384c611341e685990f110aee19c836884c71b2436785990d8609641858ba8813711341e686350b3e096499740218ff2008413181730136495c00c86d105760ce487286c90d860ffc39889a3004a4f5a04dc2bb04c61fe436486d10b32167c361833b01360f541d980190e621ed418e409b8c6a18e4352809b06720ffe15d80210d921b442cc859b0d861bc4398409b8676098c3fc80192a7e026a19dc2bb0042098c0b987f90da20cec07f83fe86771b443fc802104c60aec230844d079a18d42cf809b063e0c8c396833b265d026e15d86390c6a1a9413180210ff211341e686c90c7a1b442cc859b0b3e1b0c00c821d25f63354a0592f101e61cc41d4928906ba565c04d446182e603e41ffc1f521ca) (ReplayFast.packedGroup 6 0x104728803b20660c9c11c808d0122005421a902d08120f042688f6702161d7c81f84dd026a207c3d084531006542c1e9861320765c3c9c4813105d63a12309c08d0122269c29a8ac10c261c34398475f8812014c11c80150f0a1e94a4e81372076134c4d344d18c5202ac79981530472070c74e903f01ba134422e93ca85530104728808d03263d9c9cd80b0808340cc314843b088240dc816875f1f3e057407682a900811d7e81983c10c5202ac79981530ebe0104a1881c3207e4d647b3475fa0660aa622a903e8083014c208804104721ddc4068315011a024400a94dd2b820aa45934755a082106420a8739a06e1b1621b902c8c5318a480d467d9ca23e7c05885a1035652d4812466397e23bd2314c335003116663d387ed0c460cb2055c5730b3240dc0808015136e3d9c77a819d015610ec81e43e59dea101c2158425083e40ec816903302b60f0422e84d707ca203c3cc81270c470bac00c460384b641022e1c0490a6916662b98ef50b320ebc80d815902fe3d9c01e816500ae00542e181f5038e40fc18c8e9d286211649c287910fd24b6c820860304b6174c7ef46038126432c547842f0c0640cc26b903a8b8715cc0bf80f9015516960cd8f668b3315cc77a817f1ece066c8124573821a4f5a244c4ef09d20c0a00ac54d035e153400a8f330ae612240e0913c8913122481d80151e6616649d98f668b3315cc2a696908ae70054799854d207a1d2c7b38573033a3bd22b9c01528ee3cca244c4891dea15cc00a8f3303de4c5a2b9c54d0ea9142e21691368913153481e819d1ece122400a817f1e6512262a6862282ff04540e092f282672d64819406fa98a3d9a00ac0150a9a06ba034c1112bba21dca6740158ac2005481b85731ece042c0348581207e40ec26c841728f601bc77a970f03321104728406f80d2160481d903f09b215cc7b3810b01061e943c98561002a40dc0b5806f1ca24ea409980f30a163a72099c41702aa013c26c80830f3e4f543d2881d11e608e4a5e8489206617bc547904080df05ac3ca40698b323bd40b5903d0ae63d9c00a90370ac240fc0d08e5101f201bc03484d327d204cc3e6817e80df40dc22c84c880d3042ca80883710721e8c40e813700de01a424245998ae63d9c0ce903c8ae715cc2c8d58b1de915ce2b9958b1dea005481b85610b0240fc81d84d90b223a7443a87a5103a55822c8d03f2b163bd481b93e90fde394422993a9082e136408484850b86206a2c5c459207d15ce81e81b32a2e394200ac5610b0a160c81f903b207a055426c8573205a12fc209947b002a24f22b9c583207a15cc77a8437036639422b9c583207a562c7b381a1086e39420d7cf9f035b40f40ef8629035e065c0d690251ece3944a5a810f10aa077c314903d032e3d9c0d79025296a406c00c831714420bac0d68e5127d23a7406f901b02ba0cb43f487b12b6e4d140f2455f9052063a2aed3170a774fa4058452982a2055c79993171de913269f48e9c83474f7417584c9016905fe81e8e9d03ea3d9c0d19025075e0e9479990271ece042c80d81350f521ffc3d287930f421eb43d387ed013a40f42b0903f02fe14a481b858520761364ab1855d2082114c22e842d0a7640ca294c55f071222b2253c261151d12962958a18892f39cc725856b1cdd12560f981f10125111e34e85908853147c3868429240a1b146f08737088e1a9c25284a71169111e28f84290e6e097438692050d8a37841a0854d1d261692214c54d0a3e10a430886130bfa28442c58e8d0e7110a624a858683d3127c22386130c2210a424b851f243222540f444978b3210a62a68653093e10a496384970b2203e422381f10ae510a624b84470c0e127c329851f0a524b1c2a684290ae6516429f863901f64f4443345278e120b6490644978a9a2542223c44713325a3c2a6895100f201ec03e8496888f5a3c24f854d12a216442948527088e01ec24b4447ad1e127c2a685910a4e2544329844701f6364c12b956907be00bc92845a58e6e0ecc2c8458da8fa350a28bc4c10a2d14ee8dd853a896f446c0fc91452c2111862d294ae872b10bcb77809286db19f4b8042d9917222ac1d383a3072e0e541d592cb05b21c24ac2926d234229bc4548663003e148c86984b3109622c427f955b227e4f6a16cd2cb112e0e9c1d1839707220eac16c836d08c21c448698a6909660eac091851d0ebe21446dd446194d2048c2a6801f0b1a29bc2528cb102de087216cc897074e0e8c1cb83ab05b20db633e965310da11c423a8103083e215a16cc56125960e5c1d582d914320db43889417172e12da1b6c5610756286445983a714e2435c533855514c50b6616c81f70ac214ac1cb92cb11720af4a0b90dd232212cc3b28a6f150e150c319865b227e43ac5388e3f140d0b661cb92cb117222ac1d383a307560e1c16c836d282e4374537854314e2298c0be8a6c86db158429542d98ac215c450c85431166295c16c86e506da1184b2b8af48cc70af498f87330e6e1b5c2ee88b314d215bc925854306da4e443318b3891730e5c1d1884f14e522ae1cb839114c122a6091851f003d221e1288886912f0e5c46247418e8221d2368c70d0da248ca44ac057247d223600f931e911707dc06c468b8e1a1daa2c4c65d0d1514962a6858888d71bfc23542e98a46012429282e88bdb)) (q (ReplayFast.packedGroup 6 0x3a743c28097295a25f433f9033051a07e42e3406f80863e7c0558f33007200540b9806f2036495c0fa9181206e03cc07c8e9d1ca21e2477a8109026a1e943c9858b29a501be00a803900863e7c0378ef5027a0ebc72881b1204901be9eb86a90a21010e0378f67008640ec01c8529002a06b4a628ef50162069c21d93e9204a40fc81b8e9d08b215b454185bd15520014a538f332a5e1e8c5f5406f808640ec0ef801502f2168403791a8816f227c02488d080df524c01589030f1101369f393848087077c01c903f0086134c26c8f332b364824058814510521f72021c015207e15ac01c8a9b0a02010c799804d0da20b12026c1ad002a04c477a4043835a00e400a855d262e3a74058843b016e40da01cc01500823e7c0218e9d009a3ccc0278151007240ec0788e5100760394037903702663d9c05281ad207e15ac26c813909be033421c84350cea40b43168413055a350c33e88310cfe1e1209cc0392076013481f80411f3e15ac00a84f7003504ce0208f9f01e248ea037c039207601047cf804d1e66005409c403980de01047cf803907a503c602184c8807301047cf80431d3a00e4886816f0a7501be0218e9d007201bc81b910d02de05d477a901b00863a7407b80411f3e03c40728e5124024502078c04d1e66042402082b51f3d01be0208f9f009a3ccc0218e9d007203b40378ef5021240fc15a901b02ea04ec43a87a5103a02c407894bd026504ee00a84d3003501be81f806f02de01047cf923b009a3ccc0218e9d00823e7c01c80f126a62d642139033205a1374a6593cf2af5013633180431d3a07347b3804103223e7a021c0411f3e00540d6804d1e6640fc021903b0ad6006c26980b7206e10ec5f880b0816f15ac0af84171a8620bca97404380863d9c0268f33207e073c0208f9f035a02dc00a8bf1016210ec81b856d08b2006cab98c1a809b00640fb80411f3e06b40218f6701be0054026901b0cfa10ec81b813b2076531477a81a7204a0bfc81f92850ada1da481984eb003504ee0208f9f035a013480d867d087640dc0a880df002a15d420b801b09a61632026c0411f3e054400c82eb035a010c7b380df009a005409d94c5207604e481b843b1ca206ac812831714425cec7068435205904e60a88575082e006c269813923de350a09dc32700823e7c0a881ad1dea02c45f587a50f26066c09d867e833701340d7413b80823e7c0d680b1087640dc00c80390ea60a34456903e820b0c1c31340438082010c0bc80b703a9010e5f881792412010681f80ab1e6600e4021903b02e604147b3810b00823a7402a80f3221a2d6404990372066109c26e902d299620543d4813a8083010c81d80ab1e66005402084d309ba40cc21091ec808302dc0828043207601042158427084219ea020c039037a041405580b703ba3ccc7b3810b00b640cc22e819b0f4a01041d4901a83371e4c40994d329ee267c39c8e50820b16440e18e9d020a40dca188043207602ac7998039250a40cc02d8421037904160e2902703863a74021903b02e600e4080842b1d12024c7fe82b1052e243a021c0ab1e6613640aa8039002a010c7b3810b01061ea441981e707aa40dc080810503360ebc1f24105a03600540558f3300863d9c1ea9037020213640f3810b01061ea441981550072066c08283e58ac6409481e843b033e39421eac4d90ad236d2082c0ab1e66136402181e71ece042c04187a91066055401c801503d60e940cd91470ad216dc81b842d2081010e0558f3303863a74082806b00e2010c0b581711dea406c33f8925049a28848199041055307e4a75410581563ccc26c8105203605c4021d58b0085066e280801b1a86225420380928087071481381c31d3a02ac79984d90a0200e400a8ef50212010c81b810107ca024c74488951ffa0ac414b8918820b02ac79981550b3204e201cc2390c520c9c0cd903b02c20aa401c80ab1e6640fc26c81050586180a01cc0392cee18a201cc2a91dea066c81d80391ece00540e281cf1f3e3ccc81f81ad0263010c09842a980720f547b3419b80723d9c046819b27363bd20cdc08d002a066c0558f330c5208e4048810922ee13420cdc08d0122005429a80391ece3e7ca628ef5033601240d3902483373e7c01c8f67207e06b4a628015003615b4098d037087602c201cc629002a04c41548f9f01563ccc0a9810b09f6006c26981370f5220cc01c903b1b6a350c81b84130d8900e61548f9f0156005427d801b026205e40cd803889f70aa47cf80ab026205e401c84fb207e184c81d819b89d61d541d2902503360c4c77a4755a7d2077227dc13109f640ec81f86138ac615a481e843b206d13ee00a89a689a33ccc0a994d6855304c4154843b03590aa615483d3a06e15b481f42a982f20054869801a835f10ec220903709f640b2098c1790b4218a411c80ab1e66054c0858599026901060558f3302a604dc26e903e8073010401c80ab035d00e602081af0c523ccc0a99033047204c474e82a91ece0714813903f09ba117409c87a70f4a1f043c9881329a600e44cf8e511ffa40b412a84370eaa004481b42a9808240f40bc80152a3a19642da41318082070c29e4041a066014c31482390082394401d82a91f3e02ac7998153026240dc9d4840b0f0a13443d28f67021604d2098c62905523e7c0558f3302a6) (q (ReplayFast.packedGroup 6 0x14f2037c04100b32de400c40578082004c03b805b00aa01f4b4289710951010602088c4809750cca5040418082009c03794528083004c03b807d0952010409e804b1446268450f801311b6016cb6e82171241012e4c3804112aa0dcc025854b0a9230aa025c041002601dc03e84a9027a02fc322812d00320bac013847700b60164025805500ae37cc44d889d10ca1dec3d7813502f211d4ad785290cb6077c2ae81b1078e1a240dc81bb0afa05ec01e80e7035e2ad449589f5067222141488f2c826b009ca29412d80ee01f400984a900b65b7205fc01300ee01f42548041027a009c23b807900b2015403d88e511ce23242cc86450cbe0dcc49d83c711c222ea020c01300ee01f4254805b00aa25c403b807d002612a423b804106ce004c03c807700aa01ec03e837d0032236c53488e511ce22dc32f854902760f1c45d82bd02690106009807700fa12a40138041017e0a5a020c07900ee016c02a81f50082006205fc02700f2016c0128055025a0106aab92ce804f11dc009807700fa009c05f84a90502010214bc479014d0a0609e801900b65b740bc8387031214a45bc81b1802606c451189a11242287c10bc8a1139d06c62ae817b145e26ac49589e119ea1914371926082f706c44df89dd132a15240bd41b18a8e47644cb8919114227c2020c013017e01dc03e84a9004e11dc03c805b004a008c02a805700f6236c0c78a6906aa25c44738041109e122446784f723b2234a037c561031201ba05fc561118a0e3c037d5950221009e2c8802700de160c32c83a50ead01be0138591002601e403b807d03ea542c00c91192681009e2c881df070e11dc009807900ee016c0128023004e015403e806f03ea542c1d48019072e0eac1d28475002a196c29e8543086a06c410b8895017e524c18f42178aba4dc42ab896a8363004c10b8281144501be2c8805b00ae15842c2858309ee1f3447288d30b320f4a021c43b0a75010603c807d0a6a242c2964013802607a4020858b0086016c009805508e636a403788d3119a10c4a6391ac8087004c037804100b6015402b84f708e616148d688cc8083004c0f7806e802701dc03c806f03ea010c1d281b10762016402a80410026243a021c4fb00f201dc03781f500b2015402b8297070e0eac1c78043008225541b9935f1e864e34804429789f601e403b806f03ea514c0d8829706e60dec0c488f8852f016402a890f0086419c14b900880df13ec8ce806f0a92152c2da8c2a80df0f3caca85b7079e1584037858b09f61f3446688d30b4a016c4ac88d707c61db415145b7879e15842c585b70f9a36a22dbd595079f01bc2c5876d0a5226141e7855c8b6b01e403e854d21ba127c0f495ce8b4b237c1af837b116d168638a86c88b17162c4c745918b2223122ccc54b119d164602a805703a9162e44b88448abb006c534453b8eda46c2294c07900b6015c03e890b0a6a13da27dc9870ca2006446244d18a9e16d2264c65f171912660a88b6c891323942a288ce88c31b8c2a28a548863016c02b83e5a17e2d6c85743d5a1fa1d821e9c05b00ae1262149c29300290a0615f8906842f01e403b807b00fa239c1c9892a8363016402a8430835f06bc4eb8509137d06be9c4850313dd06b633096c88317434c0c6818b0ce6193c31687df015209c41fa885d1c56232a0d1c11b27ee063a0cfc65725c9066e4bd827482ab17849458327111d05160fb8e830c4d04f602a805b12e104ee1bd860482735c24339877f243904d634082b681031b0c040413385ae1a2a098c049107903c641187e281b70df416f938a81630b8c18f40ab821a12240a34043808601be03c807d00f601dcb07404380de3a2c70e8079004a010c09680b0808738740378e8b00863a94055830d0163069473d40ab80de3a2c70e81ab1d6101be70e80431d4a0164012806f1cf64a1c188830d1d1e3ac414083b307520054158801311d901be0218ea5075e06c4758404380861db473d80571d0201bc02c887502a63a5411f92968087009c03d82eb01560bac02140ab842e3a3a037c0571d02016c75f84dd1d91010e03c80250b9d00e6a5d8049220d00560218f9f01563ccc037903b02aa013c01c801501623bd40b5953f1ace495c72880db01e640dc01d8e9d082e03c481283af203604c4b3f812d1ece00cc0838c2f026a16dc22992770f4a41043ac867f1b1504c617583170ea103c60218f9f002a00e40588ef51ace54fc728819f2ad63d9a058c0b1204a03c40d88e5081e3010c7cf80b1204a03e490085a48163010c7cf80ab1e660424090803d0072005497d806f20760ebc80d85b7026a231482087a70f421e943f687990ba63f7c058808701e2068c05a970f005e4e9a078c0431f3e0ebc1d280ab1e66042480d81350f4e1fb42e98fdf1ca203c481b813302623a72099c0431f3e02ac79981092036409c09a87a50f26025c06e846112fa3ff414693a0826300e40218f9f002a02ac8c0806f20763ccc3e38465207e13dc41a40f180863e7c1d780ab20363ccc08481350f4e1fb42e98fdf0f4a1e4c037903b0b6e410401e8155009e105c07487850cfe07e40788e9d03323d9c3f78961055a1bc42d58fbe81e3025ca56897d20660a342e340b18f2600e40218f9f002a460497d80ab1e6601bc81d8155009e495c0fa94a5206e036c0798e51082e) (ReplayFast.packedGroup 6 0x10ec0fe419982ca29a40b28c2b05da313402684ed20f213bc27481c900223ed407681990472189423b959d1835072601e803f06123c1a0ccc40b00a657020b2c04d00223ed42b0816520fe163c07684ed20f2014c20581991e0e00f40ab95c1002205942c7851d02d208e402a81c9002205942c793b30d11072600881990d120d940e780fb077506660b280110b1e13bc18941658022048c2bf908901f300440b48fb50cc60a5a06fc16900223ed40ae8157209202ac7834017891a005a026c01117e20a5c008804d08a6423483f858f08aa14ca026c04d01be006c02680111f6a42342b6856b20fe421421580e182d214b206fcbf100223ed48468a690ada0a5c83f404d80223ed4846804d01be42142b58a6881bf0134229908d09da41e422a845d20fe3ac421587c6809b00447da908d009a15ac84284e90d863ac40e68540809b00445f88c2b05da313402686c31d6207341cc404d8e1a3c1c22990852c7a1304844804d137a44fc72692cc809b423483c8455086a41fa00bc0eb01ca037c8128e611d62522c21e82a0802315cc00b8a29009a41fc8468011210a15a4534804d20fe42340708eb108b2004407c858681c33c1c9f480e082834ec47b940f980224214783815b009a41fc8468569002e134c75880e301f23984220963d17d103e678381990d5103869d886a8809b005c07c8f7302ca01340a093d7013a3c1a026c0e10099059607c913d002d045e232907881f3038408089b681c31aa42c19691002f005c9b0404d82ca495a00bc74b1ee60044842908d039251dc7838553002e013483f809d88764ec2039c4352c7901362b4801a802f158400c93110221004600881ef262e4bcc0088581022a154a008c16501f2004400b814124ad005e008842b1d1a05fc7b980f909de13b42698165211a050c0e381c91d62419c361801727ae3c1a00bceb1020210ac83c8121009a00540708017081e423c1ca8018809b41e412e83e31c364d5403c85d9211e402491585c0802f00f4758809d0472014c05d804d0f22005c3c181592092098412e8253211e0cac1f59008802305fc7b980f909da41e4269908d20fe102c22a8073038e05047588ffb002241bc41c950121124f5c220822080e7423407c84ed20f241fc22a840b00a613a427784d302ca479498b8033022e3c1c01e86c50756005407786d120de267c40a83a92092136c0ac80728da3109cae487bf0a691b16846943d14d255c4362846c81f3059407c81468d8b03cc66a40f98e963dcc07c810d04411b0e846845308ba14ce87b907881f30464aae80f9021a045c00c831f150214ca26dd049047e092412682450cd24024812908f1fce136c83746a982fe3dca334d049048a19a47f343099fce0c24884468997e20e6233fc583036919f606f93e91d6119ee2b3856d211210ec83f4669a09208fc126900923e2423a331c19727363dca330c2e3063916ae2d587b489b7136c33083b32091136e1f1908501fe095c0b5810d021e23a405f8f431ee650ec83c907f054a136c7fd8eb08cc30c9c015803309a251c232dc3352dd20c72299c17509f614ca32ac115039a4a522d7c25b0b5e55149d345c38c5216140b985c280f3095c03c4629885616148f6461780425422298c70b0e2614c2309d1ab0a591826269855c8c0b134c4178d4284a3094403c404d88ba0132301c2a52ab106360c681a285d31c340fb833905d21cca111d6d3003e088a2fdc18d006d117e3868661102e117c1f0942e8bd7238c8aa41858216317a0c0c18103091786193886285ef1c5c29582f68ba7152496845cf831a04b22e3c6791595171616f876a8b7b460c25c812c8a9f17e42a793568b6f1c2c398418b85a60f1a009c0130315068e00981a2828b004c0a2439580260e5224ac013092916d600987bc85d3004c17444578026115a2d2c01310b90a6e009829a8b37004c4284599802617aa0c2c0130309165600986088b23004c383458b80261cd22a7c013242510ce00984328a37004c28d453b802617ea0dec0130379124e00984928583004c16045298026289227dc0130cd10a6600982988947004c25144d180263b4a244c013248111e6009899888e7004c4d1446b802636aa054c013015110c60098a0287c7004c49343d380261c721e7c01322010f1e00990f88703004c8784229802608a21aac0130b890a4600990c88503004c84f424180261fd210bc013048106c60098fc2835f004c77f417b80263aba09ec0131d2504d60098e82825b004c73c40bf802637fa049c0131be901f60098df080f7004c6c94079802634e203bc01310d501be0098cb080b7004c30b4057802644d201bc013006d015600980928087004c45a4041a22640d2013c02314e650e4532802314e6496c533801f25f2298453884ad0a0a5bac5388a6d0bca1cfc342846b2182295c32a8614804b1b6432287431136219442d86ff0cba17942ca94370d11008e322925b2342594c1b692cb14ce45c4538854314da1b648d7874316b6226c42d859a8027004c02a805b08da46b44ae4013808259f4021806f0082009c0128023002643cc0c740138026010432c84d08087004c2a78040802701042a8806f002601dc03e80410086234c46d807900f6015c473855d2e4e229c4128027070222f447a88ce808701bc03c807703ea0094011818f0086))))) (q (q (q (ReplayFast.packedGroup 6 0x2c60f783b100ee41ac1ba800c813f412c8498719212d0276258800c80ef02740f881ef076203fc1d983ab110e02c404f939b00ee0c7c4bd8e1b0d9a1b4c17180e32bba0514b7385390b06160406e83770b72481c2028a7314ce167c1a840dd92f60c7c366876f01c1027e0fb809d07620eac04f86510c3a386c43886cd0c79027e0fb81f107620ecc04f806f05a2560c041409f81ba0eac58083b3076207bc058809d03e2158407f82bd01c21c5c03b812b0cc2095c24a807b080e1cdc2ee80bf0b0e150c0728861013e29bc2408a4c81cb3d147bb9095030a424a071c6d30d9a0d4c4dc40e1808e29d4539860b14de165c53040df83ee18f450d40dd875657343b740b1a62e02c4979409f90c2167c526409d813e0ec406e83ab2b3e07bc3db809c81bb027c16581f107620ecc8878082813f0ec48b081ef06ea02761d8800c8107266c09580312b1a198203ccaef06de0dec64f407794be2f94b77807a80e71bf41c4826f2c8901ae9f4806a80e30a9488e406d805a4b62035d44b2a42027a01ec70d00921cca00bc42f226d0036006801103fa3ed2008c00d007a3ac406e8e6101c641fc0368017210a00447a180df1e0e04240a7908d10fa020c3d4883300d610ec844406b8ac6145a01ed3e901be3c1c01e81c3028100f60068e6101ce4094074907f002e421406f80111e863c1c43e867f07664124035814f230220243e383ab09be119ca6484f70efe0b0c5528a9f0cb24acc3938aa2801b005c8428077001a038483f400d801a3ac403b8561002e42140088f4301be3c1c084814f211a21f42b5856301063ed484487a50f520404039843b10661d0473080710a320bac6c5832900321bcc824400d80ee158400b9085211a15a483f809d001a101c20681170f8d003600b908500ee42342b4907f013a03dc2b58fb5002221f47a180df1e0e04240a7803d009e0394229846520f203bc4cf906f00f20032077c017002221f48428f4301be3c1c08488150f52020a072c0df1e0e1fbc9cb8140813b005c8428077211a15a483f80f70ad63ed4008887d1e86037c7838109029e00f402780830f421e943cc80710f0a01e4837862327bd01e621282390cd205c402a4077802201dc00b887c80ef005c84280111e86037c783810900e251ec0388017210a00447a180df1e0e0424260908911e615349c44071802e421406f8417082641fc8378437086a06d200bc01701ca41e200bc07700f2037c846829720fe02740388fb5002e15840088f431e0e04240a7845509ba04dc3d2881d0909039606f807907324d3caad809d002a08f412582432012423c1548fe6813b01dc03c8fb5002e15840088f4301be3c1c0a7803d009e0a5c83f809d0f061ec41a6409d882241bc03c80df269e1104053407980ee160406f85650aa501de04e80111e86037c7838077084e108483c807910ea13748464079a0de41fc0088f430f4a204ca65908c80ef027483f80111e86037c7838109029e03940b991ed0a6a134c38b81370f4e1e943f68077209201e408f900904a20054124833280ef00447a180df1e0e053c01e804f00ee1cb400a908f01de10644e4407985d600447a180df1e0e053c01e804f209248ac03c801501de09243c294fd083241bc8b3908e81cb027483f8fb501da00447a180df1e0e04240a7934f211a19ec2ae84d329d102760728f7301be3c1c04e855281cb10ac06f829702e6040402a81f5038a006470d8335076d03862b4908c81bf000cac580aba7ae044c2a0400d8eee1e7c04140039f6a423400185610ada15ac83f908508561e22001c00d14d2000c61582ed189a006c3868312801b000c0b780111e863ed4846800d09a604aca628313020e3dcc275939f032e41e43d2908905e2204c2bf844120fe41bc22a94dc801b000c006908c809b196c02a400d82de00447a18fb5025653141898033020e003483c84dd0cc60bc49cf908908761e94220907f1026532c837400d884214c4b9640038246004443e90851e863ed4846815114d2006c27b8003001a41fc21a843b20de398420980e50b1900360088f43210a21f40a880ed082e1632001cfb5210a00447a18151009e0d2c0268437083a41fc07684171a8620b4418878d0f3e020c001800d0f0a52c411c86691d6205b49a9404da112421483784bf18550046008804d01be02ac070959b0246006a070c0ab01be013400882970b1e157206fc0111f6a42342b590850ada41fc215804d0ac2038200bc0ed002e41fa055c04d002234f4344404d80223ed48468165015642142b580df20f213cc278804d01f20bb4b1e9109189a04340fb83030e6503e684680111f6a02ac842856b02ca30aa026d08d00223ed405590850ad60594269804d01f2057c0768be905da0e7206fc0111f6a02ac842815f211a15ac0b284d3009a10346a1882d101a267c83780df01f341fc21b84350695037e269804d0156421420680111f6a057c0b2908d0ad6350c418881d01da1212055c4ed20f213a4277816902ca00447da908d0392037c07c856d0ace41fc844842b0a6a06640fe80ab081210d483740ab8e2e014c0b480111f6a02ac847872d017e412400a82490c463912055c1690022088482480ab052d08862ee83270e6207dc00c41fd81ca19f4730419989d24ecc2a040f980221a240cc907f00223ed407c9089298a) (ReplayFast.packedGroup 6 0x4450c416580ae434a0afc7c90a8103362a680570c86194402180cd029f434c29540cd80ae0044066843b029d033602b8011019a053eaf2801107460bc2066c2d3008600449f492dd03b21cf450c83a3074e313457f965680af0044a628043059e0b4c0af8889054e55640529703108a006433981f70a6e015c08383070c4e059450c814f2a96033414f958082cb153402182c480af00442a682d105a6015c2498a190c420fbc2ae415f8a9a010c16295d30022531450c869b0d2a043c0af83b901e2076c0b1858a82bf004450c869b0d2a1cbc16783a3029e0d6c10180190fc505468f087e2801f0eb4167837d04ea0e8c42280430ca20044162800f02a2053a007c1790306003a0a8c37d0746494416782d30022063c0a886cf2c7d0546021852b096605a4277806f07b205120a7c6a51431053602183bc807f434c098803e81fb3fa455f40e18a9a125c53440db8db2229c42688dc807f5b4c3868187030612cc0a29319115e0ce401a94930a465bbc083831b037a073c1c9802909fe146c0cd803f0b560f0c316409d870a0272058c339008602c41df8107145a11e4ac2828d01b60e7c2e582df02d60d8c92b85f881b702c419c810700860efc51684731a5102c619c80b11a46495419c804301621cdc36e813101b61ae429640db80860ce406d80b103ee1cdc09887310e1602dc175871706420384867828d27422abc36e86a708a2194c201814d134e03f20a6c4510dba1a9c1468613134e05340b482191e5e00b4aa78e151c4a053c48487810fda0ccc14984bc829f400c19987eb0f0a426480b40e180860ce405886a71a4610d429c40db8672010c05886a70e6e1b742e140b1ab0a02c406d8a748163010c19c8473077a0e1c30385dd02620df41b3958528721f3406d8c5b182a31bc32486e104d21524509918d113602c416b91fd0d9654d42d383131235036e14685fd01c219b409883390086036c42c88a7029e11cc1de8387065d053e336837d287229845398a33071204a2070c13106fa0ce402195850f9a29a423c87ba81b717f430385dd02620df41b3804301b650e42fe85dd00863184621888308a2309206dc5490e9e005449d8749181a224c3818881219a1aba058c60700865614a1c8a75182a31bc62d84730f9a15243a786e1077a0e1c4a492608107010c1be802880f712e41e540438a4e0b3ca1c8043010601ec058839f070a041a058c07b010650e41c280e080f7020c00c82d101060044169804300f602c406d83a3287229a453985bb0df1036e058801105a60b44021807b0106036c9b5812d943229a206dc2d300220b44021807b08de0e04aad8a692ae22612058c03f008611bc46080b1059e552c21a849d1a461a94201827104e60f2c09640b78d8e2ef2041c2d1008602dc2e5808300220b4c03d82cf2872036c02180b70b96054206dcd230a8205e400740b78086020c01f801105a60b4403d82cf01b602dca7d87d081b7234439b95350c0e18442d7854107be036caee40b78ca60b4c13b844b0e7a1ae4aaf408380220b4c168804300f6020c0a7865302be1e2405b816f29f627fcaaf93da82bf02c401f801105a2010c0a788c116c207dc0a8919b1a461cc4366832102be1a9421a819f03f5057e36683211e7a194c0fb869f02be43ac10a83db088206bc8d8415f843200d401695c924a24f6a0a8c2cf0d3a181c308873d04ee521413a414f80220b4c168804300f600fc00d87370d3a28620a5c6d30b79008eb9580228283434c1b44137802212d2093c01906e902063978080804f5cac013411f806a171a08dc24f096d045e0ad8126822707349384107876e00441dc40fd81fa29da07fc9390e99020e01f804300220b4c168807b01c2041c3f080830e6e181c0fd873c810705bc468808281c3010c00883b9071e0382058c0b105a60b4407f8011008601ec01f811302de2344041936a822702c4008821c820f266c3038be48163041c008940d07460044169804327e202c43498d230a7d003e5308a4714e628cc5328a6913a2003a083c0ff008605bc0c58d23298a14fa07fc01100861cdc34e856f05a60b4403d803f0ab901ee03d854d088e1cda021c2d30086184407f814b06820e9c1d6810728da0d741b086c70d9a1b4c08d8529244e17ea083c339075a038207fc3410b1500fe16882d30e1a189407f80430c22543c01f841f09e900fe38682d305a2189407f83410a521b1c167804307e6445c30883a7075a490c22b821f0852134ca1c801102960d7401f84b1249500fe38b89ed0576417c7d490611fc64014832815f01da00fc12380512a1903fe16882d30c4a115c00887370d261a6407f81070772208c98783b8820f50e400880ff07720b4c22b8385070203fe16982d10c4a1cdc1e382cf246604fc1cf83550e790386a1c809c80ef0dcc2a48c0d180605f460740118762004407080f90766041c07f80771ace0ec44bd80e106ea0042070c37f07660ec408380ff00ee359c070801106d6178c56941078032079c0898b79020d044e0fb83b107660eaca36930d259e0b7c438831d0c3a1654ac64107876203e400840e19c36038207cc0f906e6290207ccae506f6304a077d0db1f0903a65a1837316a903969148fbe81c721c402a4083a19e020a070d10f133503762a58a6481634b742214077816201dc1d891610139)) (q (ReplayFast.packedGroup 6 0x24da04bc691003a041c19c8018803b007402c8f530022005400e801905d60ebc82c84d302a900769fd90d3043a070c1d2801903d601640f781310f1e0bac1d784d30022079c00a8319003a0a341588217012e06ec7188e811e6e00ec07382f312fa00143c884f71e9e55241458f5483770bac0aa8ea51ca625f43c887a310ea562c77c415582a60a1204bc3191d6a412c7318f45167a025c4be82490076054c3c88d2f0fd21e0c00283330a26424a00ed0d30386004400a821d02f20e9400c805903de04c41c1837d075e50f41b381df003a055448f93a102420c843a981b98d9a1b4cb314155a7420bac50b91d311de49fc44e87af037206ec090827d0ea63f8479582392565007600c81f7287a18c45a98b55158a2d5c5a1927f0db2193413386fd0ab2226444e877d168a209442687af0d7a0b5c1fd81b9169e04840aa801d0cae0cc45a342178562085c971421d83de006409882c48433155c2ac8b66842f142c4344093812613d209ec12b0645038ea1c93410685016600c81c103ee150486986cb04750136535801d803a29ac0268c5500b25bf462d405980b230ec0719595188d038e53580e3123a302a071caef14d600642a480591876013462a89e526de2d3444990cd059e0e4c1748c571bf63074045c291144e09aa02cc08b18b201640718c5b0a92155c382897512f204f462b86d90a12072496285770ba6213448980ed0e361c7c5358419049a00641759496827b022c62c805901c6316c2a485570e0a013462a813d18160dcc535801903ee02c419c8b4d15de0e4c297814d0cca11cc2db8c52827b022c62c813d06f62bba09ec00d06fa085a071c04d18aa5bf4535408ba87229ac0458c5b009a5bf462a408b98ae01642b084d305ed016653584d30f99013602c8c47009a316c53596d31876009c60e8555003e0e5c99690bf0a12315a041c01f024501660268c5b044629aa026c21714d6013462380831126022c99b8c5700b2316436c813c80b30134b738c46809b020c4498059009a038a041c08b03ee433442390ff01060e1c10e8c47009a086462b94390e1a31642ea85b51816501c1b98389113622745a6868b21a61dec16b82e102f20d3c148862f183a156423e96ab0a02117a10cc083070e197c37e8dfb183a17ac10c8c0b07122d3210ed5950115086670484ab18a5085e00c8a6a827b585c2a48c472b2a29ac045cc3b0116315c3e69727009a2294a1c877901c731649b78aee8117006461d87cd009a155c13f8b7918b1020e32f8807155645d48aa8c5718a61c1461d83fb183a1564623851f04820062026c549003b016462c400f8ece0b7c007831f052e00441d4854f2275003e007808d273606c2007c00f02d604f492b400f843a048c247800f03ee0134041821d053206c429b843b0b4210d400e87d30d2e0efc1aa83110042022c2d480e103563f62045c9c1142a2912037c337066a0152026c2df0722509c37a9311020e21c4a2e86cb066e015452980a8801f003c026806f02020b7c1b1939b052d01be16f804d06c601bc19a865b2b1625ea037c00f05be01341b1913b071e47ec10e8055083e13da026c00f05be07dc13982710126013408182170b2a015410c8a53063a0c8c01b83a7021e4c42026c2df0c7618dc007806f01c6013408083a900aa022c9ab404d8c76003c31b80e30946022402640e3885a1a82026c2df001e0132037c00f01c604f403792570775038e037800f01124eb40fa829b020d01be1c7827304e2024c0c08a5305be003c037810101c501be1c7827304e2024c0c08a53001e01bc1dd400f843a0cdc2e5816b001e0efa041c21f067a25ec0b58082843f0ce410f821d078e1cda10fc1010105087616f821d21ca0b7c10e831f02ea0c8c12c83ce843b05bc10f83cf05be08749fa865a843f08749fa8082843b0e3c0c49310842f097442942038246286400d4171878e1a9a093c171024d07f634080f083f71b242cd814483e3151437189310e0a458c0d088a522d61de40d3938e8393226445392c08343208441290cd11324b020cec685172d066e00880148333168c2fb41978c461d020c5c1a1033a38b2093c18b075e049c006418b875e0064a1c834322c24bea0b6c3af001905960528d8482b308bc8a282b682a3435c9cc8c64829f41543419058819b3ca40a9909a80af194c2254043a8da187a001c00f0006010c3e485388087010c00180112819010eaad80030a790076007800305a2004410e816f00de10c42138722801f000c02180110be1000e00e8003002246c402b80190006061c066814f0ac2003a0a7c057030e0b3c021891d0006006406683ad04ea1a94088821705890336008801d00060d9202bc2cf019a0074001801106ca053c34d86951046015a0a7c2cf0022010c0c28551019a55642a68a69000600741b289850746454c0a783ad00ea0c642a183771c2628649e680c10a020d247258e8b1dce1164a69815915122a3451b87910eba193496d887e829f55645618a4d0ab20d6454586a50fe1033600e8003002246c200ec011008610ecaad801d0a9a434c2528a68803b110416992dd27d2556c0018011003207640fb801d0e7a0b7202bc69502a21a92001c551002203340938057000602741d18380819b015c0088043019a1534534814f02ca05b421d88c71455061616c884482db) (q (ReplayFast.packedGroup 6 0x47492a415982e60564080842b00aa0cfc0ac842b277604040b9825d00a9056619d815906521ba20acc127067205641d7817306764d0c19783a9064e291c0fa81e3236a496c97e935d0c61078e4f581e283eb08a498892fd05d1078e0b993430d4e14045538c65157e09bc33686d903c505660fa83af02e60cec9a183a9067a022407982b1013a51b40ac433d83ea05cc19e8091067e14d219ec6251bd907d60b9833b03ea0ce4a5d433b803a0ca4295433383ba522c225432f885e05cc396853486570a7c16243298672049a18fc37111a90496175838128ea04942a68f1a8273194c09c849f2c4a4e5c5319595258e4aac8d64313a1a64b2c425422f8ac208ba187c33b26090c267e78fd3097e3ef2183c5612b2a1f32181c00305a9066620a819885ff29d42ab8a6685ef151437181a109950bb63569308852305f460640d9abbe0e6cadd402380462c4c538802305222b3c00c8767160a228406c8b3482a708fc0a9402394e2008c15f8b5280470bb4179802300320df450b8685002a57b41d6801105ee3ebc3a242f7a7e24e6c8a942f387460052176c00d123a0aa2011cb5305da07b462682710a9204ec0118d4e85db0e5c53842e38ee61502134c269071219b43b14223918e29bc5368a6714c6062c7678a7083db15348db41b38722113c17181b303da088c993844c83670b8c38482ed002206ca176c2e30d9a1c3c38482ed259e0d741b382f3077a062c5388a6d057a000c2c48a6e85e752d4b5092010a9a5032176c63b0ee10b8e38482c507220b8c387870916ca29c40c58a6d0a9246bc4228a6e85c70b8c38485090a0630ca174c3bb12c218c2171c2e30e2215743888a67044607b461f42e380fe0b8ca27870f0e221b042a4936f06f6226c3e5886505d20bb468c92671706121c141806710f63452176c2e905c615249b7889b10ca1584388926705da17946d7806716e90bb6a278711187d0ba6384871118810b8e388829285bb1564287415fa98a057a169c7c902d61732168c339020d0b0e236929f22625cb215dc30d024d037606e944a82eb10bc0ba8054845f1e7411742b78f3a318204ec79d013903e63ce80f8856b1e743db40798f3a01e2154c79d0b390a7e3ce8bd685371e74a8842998f3a4e1a149c79d18850a463ce8b3285171e7450042858f3a2d5213bc79d184909ce3ce8c6e84e31e74635426f8f3a2af2135c79d18cd08ee3ce8384836729c453281b32b2a299a0d9c1b3259629bc536951f0476298a0d9c6712de9062e3ce8a7281bb062c76c81b31c7501fe03f8aed2b2a1f3451940d980fe2bb41118a3280ff031403f871101b2465457940d9818a01fc92d80d8818b28cc3ce8af701ba152406240dd8f3a09cc07c40c58f3a2be406e8aeb04e603141388ae715ee09bc1af889315ea4334135917f15e60e1c174801884e31e7457b90dd07f6150c57880f904e2469a062c79d04e62b9406e8aeb15f215645198ae721a60fec0bc8af101f21c0c00c80c503ee2b1414896dd003a0e4c17086a3068d09ce06e8aeb09fa28ca138d14f04dd0376269827080ff1e7403f8af315ee008c06c407f81ba01fc573972b08dd01fe57585090e2e01fa138c79d15f22bdc575855704e22b9c0f88ae884e32be45758ae90f3a2bdc2a485570e0a1b8c47d8503258a07245798577105619cc23b92a3220909be9b6934715d109ae3ce8af70ab2458c8cb91a715d61aac578854900325c94280824081b32b9c5198ae90f3a00640fb8af70c8a0c3c61688932c562bac87f90d316ca03640bc8ae501f20b5cb30425d803a4bea0a9c04f02a6525a12cc56b0d69094628196bc849b1b34392831e848f424c84a856b1f71090e3758332847b05a43fc416580de041a08fc70b023d0376ac28af481a30b1c26685f4818f20047e44073877a0744052855e808f44840439200804b29d406e802514e21b64322874311264334b40804700e65654ab88a6880e71b643228743112643349bd9680808f29c436c86450e8622644268825008e299c532896f2bbe56ec2f08a56808f29c436c86450e86224c866968111362194aca83fb14d229b42f291af0ad25b1a012ca710db219143a18893219a5a044038899109a20ac41280d114c6011c1fd8a6114da0dcc03980250d02291a023c60b14e2299c2ab855d14ca011c4b795df1122141425695bb14ae04842f792b309c60f8488193e9018e1534a2584bb09f10346b4091630ab2299caca8a6880d31234aca854d0a7a059406880690b0d020eaca8082847715341b6422f952e29a2112c42d02020152110d42f07ea12cc869821f830e0512025c6450095081618592fd0409087677183111f1904160fb810482173f2c7bd821d043e064c98b8e6b1e924fa40858ec10442057c50c42219f960ad46f4904e843f3f2c7bd819520f508767e58f7b03223c4a100c1f705fe189a020c0411f3906ee33591b08303299c1fd8a6c810319e413596dd01020fdc29d413da29a3012088c0050a5503a600e811081c7155c550409798ca30c4634854721c2308200ec01d012e1a440834097844a0ea41938097003a003400881e703d6006419a806f030203a439480e301f103a600c800d01d218c411793a10062080409e4181803a01642da81810d960fb491384f681d30064b6980e91686443c328836f169a2b345678ad111de) (ReplayFast.packedGroup 6 0x71c02180531f8a43dc7e7805100da0a947ce80c3051a002c003805d00c60184046825302ce2a542539333083e3f5c7de8525267e0b1c3ea879b100a023c38b93890f860f5c17585a3022e0872047c05d00c20b1c3ea881100c602bc04d85f4811b259c0e3804300a63f1487b8fcf00a201b41528f9d051a074c0e6805d00c601847d180a9011e023404b9127226616fc7eb871901a2259c0e38fa3015202340298fc500a2023c0e981cd012e449c03682ad1f8e44cc0b182a5055e0a3499f86350cae3efc04f40a992ce071c02180531f8a43dc7e7805100da0a947ce80c3055e0ab4146805d00c60184054850b083e3f5c02a87190456093c6c484031f1a3ef4269862d0b4602bc34284df087215841848942815f017403080ae81533e7414680a904560954127913f1fae4cfc7c68fbd0e3202be16384cd033102a67ce8a8f26663f5c99f8fbd0e320b1c3ea88110bea066404dc5bf22363e32036c06d0086522c4b381c7039a014411a809b21ee00644bf824128ed026e0298f790326399a036c04300a2026c07a806d01a9026e4b3804300a2071ca458e471f3a4e847c6827d00fd0146028901481034fa4733404392ce014c04090d321ba2fc49f4804301ee11942a689b70545010e4b3808121a607349f48bf100a6010c7878b631cce03cc0d28fc48087259c04090d3039a03f404d80bf014a04541fd94df08d20fd427685a501ba02a402193e303f21a8c35883670a4a1b5c32080af01e2259c04090d3039a03f430193e917e22364146810f013d03f604d80bf0102434c0528967022a0734259805100a64034234846509e60fd42d286c901ba02a422486a30d6216c413188d881e30204869865512cd02fe04090d30226259a040c09b12ce51dc04081cd038e033c3fb82e3017e3c247ba81911f6d02fe486895307122632057c9f9140a16b4145409f80ba017c0318e471f3a1f143eb8f8c8137259c0e9808112ce434c46c838d022502068b88a0d0a8100f636383bd079a00f400b407d8746004403e943d030a499ca6480812e06046caf680f52dfd02068da94c9265a50f4111407d80060204078807d00220af41b3809b015e062c5378a7514ce027c322870505721322057c0fd0ace027e0c58a750fb6299a04dc2ff1fb10206001809f010203c41d683a30022076c4c981d72ab603d42f4801905d653144c28075015e095c18180cf27264f34060809b1dce3e5411f92b2815f503403a8ab305d60c8458c86d3026a0cb43f2879f015e137c21a83ca815f26149e680c101362fac773409f80220e8c04081d72ab6076c07883ad1432000c00c8993013e137c17580bf1e5e125c062803b015e04749cd810f892e09644c2408180fa03c41d683a30022043caad81cd000634f42b88a1900320bac0fb80810e2e1cdc1e6873317e20c8417e843508fe125c4c280750dee02b412c8fd12e1a3e54209823f0fcd020669e857100320bac50c81cd2ab6125c18c803b015a10fca3b808f2bda2e5c4c2843904b2047404091be82df43042b590c6823b3e9c7e88ab51fb5043e07883a30022076408781691432027c34a869b0daa03c40088a190d3a466a04fc09f172d043e03e814728ee00ac008816e81e301f42ae409f819e57b204bc13f03ad01f6259854100fa12cc29c8097002205cc04f90d3021e12cc1d194c509ee25b450c8d9103b6000c231843901e1027e0b983a30022027c0eb8a68813f0474626809702e60eb41d1801114d2076c27e80f513da0c0ca62825f013d025e1d1801121a6556c04b8a6909fa27b48a9416fa4a246c204bc173023a00440c781b5060606e49a8407d82e604741d683a300220d9c167816f00fa05dc00282c514de31a4632826b068e0b74610407d82e6004408e82cf02de0b34165955b00fa0b140f9800516b210c453796dd0182025a0f9c6bb09ed05be08e8173021e04ac08782cf002205bc162857114322e5c21c86e703f906d608e823b123a0d1400181f31a6d063e081862a82e712cc2a0800317e24374aad811d058a0eb41d1801102e6044c11d8319031e286424b8435015a06d453781f3804a062a0daca19020604fc12080bf036a015445893510d9a08820daca190122101c20f8e4908fe125c4c286f7018e09641e0970d1f22202a0c7c4b3276652240b48535244e087a0b9c11500220d6448e94652766023caf68a19116210e4378411d89660eb41d18011029a04c43868049007a13d439b86ef0846097c30c8da10b920fe48698231047611242e7411bada60614af6843e805f005c00e802f0092144200bc02f0a5606d40c782d3023a00640f580590236005c017801b002205cc0e1932d0562269c3148b591f2e078e3188219235a2dca0c7c11d03d600bc0c781b5823a00bc00c854123da1b2c21788ae831f070c4d38280831b3e5c5ab8557169105660e283a51435046e0938173074a0e545f24017824e05cc00b81590236093c5ac4159816e0c8208ec02f26d103760c690fa805f00bc0f785810b0a514492a811d031e133c7cc402fab2a1604008858505a600bc06e9599068a06d40ac85ce836b1a9ca118d3682b307cc0b9842f226e125412d8448805f07bc0f9858529c24fa496e802f0586533c947412782b216040f981ef07520ebc093833500de05d421382d3036a4b3ca3683ff122906d62a981b5099e)))) (q (q (ReplayFast.packedGroup 6 0x1ee405d8226831f28fc1fd8a38830b062c32287971136219477281ac815f062c52b8a690f2e224c86691a7025a298c8be8a71000629b404680ae82ef293c1fd8a4a82eb062c37286e314b1017e995807e80871a1402f40338d0a010a005c00b006505ce0f48032827304e4019402b805600ca0b8c6850445059e556803282c712bc019400f801e00ca02bc057006505463428150829b0534019415d842e00ca0a9c17100650526ac280328287185c01940b1816200ca09bc8730065004e0098032825f1e2c019412d88de00ca091c7f10065000e001803280430084019411b8b2200ca08cc5f90065045e11b8032822b04dc019410d8d0a137a085c6852a15041647e80328207211401940ff8d0a03fa07ec29d006503ee251803281eb1b7401940f38d0a493a078c47300650386b9a803281bb4d5c01940d9ae0a00ca06bd6fd006503562eb803281a758bc01940d1acba00ca064d5a5006503163429466817f1b3c01940afa43600ca056d253006502a62288032814f1804019409f8bfe00ca04dc5fd0065025e33a8032812719c4019408f8cde00ca046c6530065022e327803281131a142544085891e00ca040c6850c2901de34f803280eb1a9c019406186ae0182038c1b322f100a6098802880db09840ba406382ba2bea029c04f03c100ce6188063187e29bc019839721a605e4b1491b516ca4cb4632826b00a65cac00c80771116303c5a8938f05ae126a031c07100da018a038ca6f00665cac0298555184101b65378033072e1c04347406380a6140c256826b0a8a1b8c036807100ea2104031857880eb1cec3bc82ed10f101c639d8821104a1e1c44c82ec80db0b5c537826b00a61514371801900da45ac031812104a24b9c4218367109a03648728c6480db29bc019826b104a226416d8b65181d018e53780530a0600cc1cb972b04d61514371916b034e4e3c44c882b184207fc8da8c5c806709ac02985450dc631a401984ad0a06155c498870505ee068496281c902ae2adc876882b0822452c27083c1021207c40d3938f112643348d3821107cd00ce01982b304d500ce61f80530ac229bc8698179123a31a4135938f11261b8c607826916a20e4c006807d01160314610864d11aa1adc6fc40298066011c014406185ce1c3425989b9230a387c172405fa65a0e448d08709062612cc6e692cb09fe166ca5b405daa560df419c81b12b16014602883be80a729bc1838c4a80831b4c92a807d008e041c00c86d30d9a000c023833906021dbc0204051820e011e1d18011008e0e64178805300a204ba029c3a30022011c178805d000600340299189056901761d18011008e0bc400183930032014c028c3a300060b643f08040808f00441d18047024653142a680a6808f01441d1801100be017400680610696011c29c4061a62e5314096843b01c226cc0d58f29106a3f6202ec05f054e01741d1800d074e00441c980190036073c4438061069656dc222406180320bac00d8011298a080c21d84351366125c01d81ab015a3ca47e08f950826054a02fc00307460044a62805f0206018403183930032073c9bc865b05a9018e1d182b50019018600883a70746556c02f800d160653141c78f5b246613dc0708a712a3206ac941405fa98a04b400c93210bbd01761d1800d074e00447d38075036e06540d58f6d1ca60a9c7ad843b298a4e8c8b490510a4a3a8482a81e50aba105c30287b080a7095c17d4051802201f41b2955b0731010e34082d480830044028804121ba10ca020c051058a0104008804301f610ec220805302be177a029c31b064602141cc806f0da60b84050848908422862028c051060e062a028c00d06f601fa021c36505e200345f895d3298a26cc18e854d26f20cac28382c506e60bd43d98c9111f62e42020c775128a19841d38b00806f041c03e83bc806704c4168402b8bf219bc413400b9182100a003c04300a2001c06b8043000e259c0a4800712ce4c5c021939700164bcc0a1808724e625fa005c00712ce4c5c028828d006e002c280804300e24e5c01980310056045408c80d32cb6022407b82330a4a042c3898a690aea027c0a29470806f002c2808043000e259c32a92950056034cb2d80f70a4a042c53485751521001e003800b92ce010c00590f7217d002e02990ae800f259c01b910900a201b4064850112ce00dc08694770082002c003828d039a017402f806305d6018404080091ec206547f2408180c2259c01b947700a201b40648501021a010415293e9176d01864b3803728ee0bac03084f309e20412030c05100da03242808967006e0434a3b804100160a3402e805f00c6014c7f5800904fa0202020d11b03f21c4c7598092806f14040288967038e074c03682a501860324021805300823c3c00c81f7011e446c0fc85d10c7e3acc01b808d07921fcc030408f85d6002c036828d00ba017c0318ee900124fa4a9c408da266259c1298167152a5a2c20f80330232149420285d1028a0d0c0b88a19273227ea020c967039a001c02881c700da030c0d482af008201aa030c2a50769010640c897e801701444b381c703a601b4152800701860734021805d00be018c029902f1eca43dc005806109e213cc1da8041020a4422030d47700830644779400ba072059c54a841f0a4a01040f287b1105e18246a1400792ce) (q (ReplayFast.packedGroup 6 0x15040c381450e4a010605a8037004a015a015c01903ee0b1450c852b02be52ec25990d309fa061c015929100da109c91383dd028a04d437d804102220eb407a40419432140419186f9040e0aa403c92010bce015a015c2c5143214ac86981870966057c00c802b008213441e5844106c9010629590d3096652ec982815f0032044404680412c7204fc27f86cd0e260c84a77807700ea025c1814041a402015a015c2c5143214ac8698187003212cc98281f709d61084272814500a201043f9811128c602340b14027801e079c013939b0155009e0088477008a009c049800f00ea02a401593c303ce07ac04680d102a6006400d81df0e2a028407180db0131028604681eb03ce016400c83a908d6015c199807b014214dc0a240e38ece0bac02c80170022056484a806920723d3482994571e2d036e2aa8559188902666138c190aae036a023c0990a810116049800f003611f400b802708ee038c0238025020e0ca402284912d963062023c477004e024c007801b08fa038c00b802508ee461c00c876703d6079c02c8011004e041c0068015008e039c0e1846d094e03ae346939881cf23bc04540e380321d9c17581eb00b2006c00b8011074a0ebc3c780df230e038c2a0808b2a6a01a43a340e3a30e562c0c381c304ea11b4238929f226238d49ed40df875e006417580590036005c008819b029e092406f80450e8e3d3cac592b31e31037e1d780590032005c99187372786010c60c40db984e011460c82770e42174c49886d9196502961548dcb0a120a3a049c01d001d009e01387110149009e05c84770126036c2a08027058a11f40078c19003e4efc10192cb168a1d2c3f78011038a010c424863081b71b2c052d6d1001d024e06d93c101be02e400f97312e5601c42a095dd014a02740d1809303ee447c3848401058a460450c40dfae5601c438890d30966029404940db8d96228a053c02f014d034e48e800e8087010c1f28f4709b242a2064c1ef001d02ee183800e814f049c083409f814e027c02a40b981ae003a057cf691eae15ac7b540998d96037c04e409383f60272047c2490485022e007808b00c21fdc04e854103ee1b2c31e808f212210ec177408f811e006c84a85692125023e007801d00c1022e030800f03ba01ae14d806a804f05244468026810700640074069942e4e2409e82f4809719742f2804a80cf039c0758e4a80cb3ca47a9856b1e9d01860eb800e80bf164c1fe4047857e0dbc5a14025801e0e3c1c9804700260e1c012801480bb03e40064025804a197c03f82bf168604a4142402580fe0afc5ab4013872e003e0c58013001e07b40388025074a167c0064025804a003c041801280870f845ad93bd07c9009609c800e8027062c0078013004a04e2009c00f2b2a29d40098a65001e062c0b9805d02ea152c52b8a6706f21c14b2183870249004e00782b5031605cc2b08a6514ce1b8c3828e050ab601a4531400f801e004c013c0710139003e0078a748027003c53a92cb0026000c5348a6d0086299c01380a914c5010e00980932321009e0c5814914e21b64049800304160362009c0130086017c030802702e1018602f801314e229a40c5806114c61524437889d0ef601945334061add6010a02fc043002629a433b8a71004e298c0c58a6d21ba150c0be404383160094009c00f0026223453a40138086004c38681f7001e171453e4013801e010c54c81f70d160b5c021818b001e1b8c8698179063e2912007ca69031601840fb800f0026299437188fb011e299c16b90d302f20c7c03f4013801e01845348013068a062c53288c3117e299c15a807f0dc6151438285570a0624c4256938f0c9a279413392c50342131c2bb9523113610440768157034a1f2c14392a70511004e0fb8a65002601340c593631126433432486e3068a1d6c15a807f00be298cab88df9234e019c536405f83161b8c1fd90d314da05e44b1831f026629c2009c18b14ca15141a281f70eb6022c15a807f271e279413388991126291c412884d21fe04bc3058a7106621af441d400f94c201840fb8a6903161d6c16f930d045e299452386e3011e02c45389389001e5a540098a6d2ae2469c452877900bd003e9868a4703ee0b7c04780b114e21d6c305866d117e230c1be82eb0316299c0078557126223dc0268461045a036a047c75b0316009447d868b14cd003e0078003261a034c2d0933502960854224401380260322033c08f00061d6c305809b01b1018604e818b14ae29a43cb8893219a226c43287cb23fa0de43ad80990aae156453180af017606048ba838700c2292c51c813705060afc0339591040e16242ee8a9d2c16038a030c12d09660e040c5802501721c3403087be815f29a404c855914c6155c05780bb87f6299a057ca690132156453187df0316295c3cb889b23fa02bc32b80b980fe29b44af804c815f09b407e40998316295c5348797113a1dec44990cd113621941bc91a7013209b407e828d045e0d140c586e50c8a1f6c70281cb14ce1adc1c587fd0ff61fa453683fb1186298cb55954708fa06b420d95630af6092c05c86be8133062c52b8a690f2e224c86691a7113621943e787cb06f208bc372873b015e191432f87db1c0a09fc359818514c605dc0c7813b0c8e0a0c15f80672b2209942418099041a08242f9885f0f1a) (ReplayFast.packedGroup 6 0x33c0488403013e0374250400b800a002400c864305520032003c01127d2002c00f853d0a860484003805106ce49fc44e87af037e057c515803b02be007c00c8717058a001c028831700220014289851500063e2401b801500ce4bdc0e982c9009e0192003c019003e1c5c162801102be004c0c981ab015e001c17c856b1ee1001e0c98005062e001c2b58a2a800f00ec00180071efe3d847b2851304fa018a009c01f0e2e057c24b82c48017002c1c980368017007c00280d70a7a0a1438b82c50a86434c14f827305260a640058012803f001406b80190c86057c5f8854100c21b2c1c9931904e22d4c6198c6d11423042009c66d0aae0f52008cbf103a900260788736800b02ec01380050012004c1b383e9074a499c96594c9287a008c0088477033a042c20f925700b2010c0124011801e009c0098005075e00241f48071058a053c1d287710c66499c011943d29924b2c008809d03ee0bac02c805501e6010c1498c19187a15240be4013803e004c004401f8012009c00f92650045007e00f800c804b0a4c0258c3c803f0024019802700120b140128277001e007c2aa96d30525007e0138009001e5b4c00f832b217d0096004807106e6300c00491b5004900ceb95800e804b009c0048071058a15241b9829080130094007818900ba00140128033001e562c0c48027002200540f395170012060c0c3801b298e070c0e281c102f2040400c83af007a142c0bd8fbf06420b5c36981350a72294c21a810b037a01ec2298239043645441468057009a4ca202dce6f04fa3fba02bcb0d017a3b1201ec2b10c620632019c00f003a0012012c027058a0024007801903ee001429e90d30a8210eca6386cb0c7a260c6e582f50aae00cc6144009804e0014007800900b2006401281eb0f1e07741628011003a0054175801700ae00f4035800b01b6037c36f403d819600f202bcf531f0a03bc888800d075e053a01ec53d00b6002c01893d7233100260078005038607140e0801905d6009c162803d0012004400e80150db6015c7a58ec3216e42cc03684d91e2a017c0aa82bb029d017e175800d020e09ec1888fec80af005423e8057084603aa01ec00f000a07140534009801e00140e181c1007a00248d684f700af010c03c403d801e00140e2801903d60592004c027058a003c00281c30382006417583af029e00248dd805f2b3200440de805504aa00ae005900e8013009c162800f000a070c94f81c1003207dc175802708e2004433c800909720fd41e28715018a08040408055029d0026002800f003a1002002c00f123a002401382c5007a0014029800b23150016004800f004e0b1404e803d086a10ec17891b1062e00141868497145618345b5816103263f647e08f8f048a00ac0868fc909ae00cc18a806700fa0052019c50d21a63102015c02503b10026007809d004e0b1400481d1006600ac50c80f709aa00dc245806e806700249df80cf018600ac0898027058a00f450c843b021a10e404484f7008610d4150842d1882306400a806701b63f6485f90c7214242bc24c938904960c52004c057007a009c162802b1432002421a8183013a3d6ca3b824100ee08844c586cd09e606bcb6e84752aae00dc19a82050776517401940098012015e01281da801300ac013803d058a286421d810f1d161bb40e782471fa23b9c0ad809d058a015c17584350dee104c03e8037002a0c2c14a8f8f25ee0022036c4d918824e240cb402ba98a00ac013811106c900ae01e8027087600aa01ec03d004e4374295403d8ae20b14013c06d001e006401e86cb0672009c0179318807b00f42a040498d9a012411e407988da306201ec0250079013603c804d0dc20c7c6038557182901e61398557052500f60078019067201b4996807d00f200fc01e83bd00360c8401781c103d6079c0e180e50e6e23a41588f971282089423681e280f301b403e958b296a00941de4077833a04aa036c06d00a20ce4041406d804a0ca40834005800a351a02bc2971431015603a801502a24e7434384d902a9014e0af8a18808b0b14020c00f013a0104559909b0182061c13a8020808307540074029857a01e401280fb003200a426982bd24d614849fd85db057a10d406682c51c4a092437b8fdd008239ec9c68eee808306940848e75082a014a01cc4ef09da01ec02b403588ee000c7cd8e7f016a025417984c5011e34bc3ec840b1d3d009e01280368017009c23b800f003200ac00593210405002e23b8027001e00ac00c80390842010401a83c5001600fc210820f00a100d6a5c80568017108400c8131041e0c3c0c1853702be011401a800b016e067c261400b803216cc21081f70c720c14a31805503b6002c8c3811f01fe048a005c025001501560e88036808310840af802b0032434c2cc8541220e083ca678d2300da050406580408073057c23b8027001e00ac00c8039049a0154220807b0732015e29b821e80ab057c01383650073057c23b8027001e00ac00c8039061e015c220842709f601540b4806d00ee150203ccf5900e901de00c8131003611ec01b81d1018e26147458f29292a3b9a036c6d30d9612e43d5832080af003c23b802700560064098801b061e00e40af81f700f60114365853723920ce4398842f00aa05a40ea93e907a10106015801906720102022c0390032))) (q (ReplayFast.packedGroup 5 0x174002800303ee0bac0008011000e0e841c981d1055615c450c93a1087600840a18e1505e6125c18c803b023a043c006816f086a15ac84e8fef00b63a6a003c013013a00140038335066e03ea003c009000d004e0048a19002900460008009002a017404e801302260014000800f03a2002c0c180030ae22864039853701ee0cdc100806f07a6107c0084015801e02ec02e809d058a04c400d40138012003c02e80050006000400995b7002e0e840e783f11cfa426c03282f3021e00540064017800a000c0079555002e00140018630802f0024002809d00160174000836702f22d0c142854916a649fc36c889321fe0064477864d063e1adc5ab8df9015a2d1200ac56b1d8a139c82a401394320026007800102fe0014001809d038a07bc00e81eb03ce070c081801b011a00241d7815d03064f5c01e87530426045a004c0012b16001404e801d002e002400081c50386079c0f581ef02fe000c00f831b01f200541588012802b00149d0824f01f6005200fc0f902d9002619c8008803300040bc8abb00fd0056002809702ce027cb46401388b617b430d4011800a13dc06a8714801b027418b8001296a001417980530ae2125c85f90591fe610d401d806308264282005c3390299001e05d80368003003c00c800b000a00fc19c8001002e0022000c0072362003c005800d000a00440008007244100062a1800d00160014001843b00ea026c00080190672001c00a814d07261cac01f80b103ee0bac9f487170026110405f93c3003e1b3436983cd00920f2c0a28ab3016600d48c5401f800a002c00c803f000610ec03a80e10672001c006801527d20c843da802d006202d4043814703a900560028011875e00bc004400b8022003400383af005e020c175801501920b14007819b064a372c0f38059001614240aa864a802b007c008c0bb002200549f480050006001c007810503aa0b1403a81bb04f2462c2b6842f203205a487b963909a6183a008c015000e199a006c0bb001e004c0419315000e004400e80170036008c52f80a50019008e008801f801e020c003805903d61e3c1d48158802b001c8d84013801e006400981e7000a000c003811901ba089487d894080270014001800f0032004c19b83350235004e0078019000e46c4007864327d2028c0ec839304e900461cc80078176003c00c8007061a190c02e4007802200643218047000d00460af80070032190c002800901d200740f5805901ae000c17583a501161d1c034816b003207dc00280970022027c38a863c8023001406c400b8032190c0028009003a07ac02c80d70006310400583a503ba022c0218a17022a) (q (ReplayFast.packedGroup 3 0x56dc0078187013a00540028003061e14ac9488435006e0b041c981d105e6392472980410051004e0048013002e069479440138026005e00480bb0002001ca62800d08560174adb800f030e02740028003061e14ac94884350582392401b839303a20bcc77c80450051004e05d80010a86003423b800f030e001c280809d002a01741b38005034a15f4420883f0ef2433404284350a560b042698197271e0adc13992bd04ed00460b490192c7200e2006c00d000200240078183013a005405d80050006014c03a8037088a01cc0e783930e5600aa006c007013a02ec002800306720cdcabe8074800f02740048015001e) (ReplayFast.packedGroup 2 0x698005017200240008007001a56dc001815f2819000e02e8001001a56dc004800f030e001c04e800500060baca6280110e2e002c19c80b1039e0e4c0e88ab304ea385401088af0e162abc179808f1d4a36b47294011800e0034215800f0176027400080110026002405d8001000e5314006842b00ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35597 : (runProg 6 (evenMask 217) (s35597,get4 s35597 0) p35597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h64 h78 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s35597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7586,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4667,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1815,Z5417,Z1815,Z1815⟩,⟨Z2699,Z6666,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z165 68),Z3841,Z7759,(R u68 Z165 68)⟩,⟨Z1093,(R Z5003 u15 15),Z1093,Z1093⟩,⟨Z2047,(R Z5544 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2848 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4177 u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1316,(R Z5109 u86 86),Z1316,Z1316⟩,⟨Z2242,(R Z5782 u106 106),Z2242,Z2242⟩,⟨(R u57 Z3002 57),Z7133,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z637,(R (R Z4359 u27 27) u91 91),Z637,Z637⟩,⟨Z1533,Z5278,Z1533,Z1533⟩,⟨Z2493,Z6114,Z2493,Z2493⟩,⟨Z3352,(R (R Z7391 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,Z7647,(R u65 Z23 65)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨(R u68 Z1853 68),(R (R Z5460 u27 27) u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z6733,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3880,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z206 65)⟩,⟨Z1158,(R Z5026 u15 15),Z1158,Z1158⟩,⟨(R u102 Z2071 102),Z5576,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2907 u128 128),Z6986,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z440,Z4240,Z440,Z440⟩,⟨Z1338,(R Z5174 u86 86),Z1338,Z1338⟩,⟨Z2275,Z5813,Z2275,Z2275⟩,⟨(R Z3078 u64 64),Z7173,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u14 Z661 14),Z4408,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1633 96),(R (R Z5313 u27 27) u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2560,Z6250,Z2560,Z2560⟩,⟨Z3424,Z7439,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3759,(R (R Z7687 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4918 u15 15) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1968 102),(R (R Z5478 u27 27) u91 91),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2753,Z6787,Z2753,Z2753⟩⟩,⟨⟨Z311,(R (R (R Z4062 u15 15) u27 27) u91 91),(R (R Z7848 u64 64) u128 128),Z311⟩,⟨Z1195,(R Z5054 u15 15),Z1195,Z1195⟩,⟨Z2149,Z5722,Z2149,Z2149⟩,⟨(R u121 Z2930 121),(R Z7024 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z532,Z4301,Z532,Z532⟩,⟨(R u96 Z1439 96),Z5206,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),Z5858,(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨Z3158,(R Z7254 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z732,(R Z4562 u106 106),Z732,Z732⟩,⟨(R u1 Z1663 1),Z5369,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6334,Z2623,Z2623⟩,⟨Z3505,(R (R Z7467 u64 64) u128 128),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3795,Z7736,(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4952 u15 15) u27 27) u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2002,(R (R Z5501 u27 27) u91 91),Z2002,Z2002⟩,⟨(R u53 Z2809 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4113 u15 15),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5086 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨(R u57 Z2951 57),Z7078,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1497 u125 125),Z5231,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨(R Z3232 u64 64),(R Z7317 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4588 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1765,Z5397,Z1765,Z1765⟩,⟨Z2668,Z6454,Z2668,Z2668⟩,⟨Z3569,(R (R Z7521 u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R (R Z7596 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z869,Z4678,Z869,Z869⟩,⟨(R u4 Z1822 4),(R (R Z5424 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2704,(R (R Z6685 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u68 Z169 68),Z3860,(R (R Z7765 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1101,(R Z5009 u15 15),Z1101,Z1101⟩,⟨(R Z2056 u38 38),(R Z5550 u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2880 u64 64),Z6940,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4190,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5139 u86 86),Z1322,Z1322⟩,⟨Z2248,(R Z5786 u106 106),Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R Z7142 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4365 u27 27) u91 91),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1568,Z5283,Z1568,Z1568⟩,⟨(R Z2502 u111 111),Z6146,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3359,Z7399,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,Z7660,(R u65 Z27 65)⟩,⟨Z944,Z4726,Z944,Z944⟩,⟨(R u68 Z1860 68),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z6745 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R (R Z7826 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1165,(R Z5038 u15 15),Z1165,Z1165⟩,⟨Z2081,Z5585,Z2081,Z2081⟩,⟨(R Z2911 u128 128),Z6995,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4250,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1409,(R Z5182 u86 86),Z1409,Z1409⟩,⟨Z2287,Z5838,Z2287,Z2287⟩,⟨Z3093,(R (R Z7201 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u14 Z665 14),Z4418,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1638 96),(R (R Z5322 u27 27) u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2585,Z6274,Z2585,Z2585⟩,⟨Z3430,Z7444,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3775,(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R Z4926 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R (R Z5489 u27 27) u91 91),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u53 Z2758 53),Z6791,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z321,(R Z4068 u15 15),Z321,Z321⟩,⟨(R Z1208 u32 32),(R Z5066 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2158,Z5734,Z2158,Z2158⟩,⟨(R u121 Z2936 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4310,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1469,(R (R Z5213 u27 27) u91 91),Z1469,Z1469⟩,⟨(R u14 Z2364 14),Z5862,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3182 u64 64),(R Z7280 u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z737,(R Z4568 u106 106),Z737,Z737⟩,⟨(R u65 Z1700 65),(R Z5373 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,(R (R Z6346 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3530,(R (R Z7473 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,Z7743,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),(R (R (R Z4959 u15 15) u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2022,(R (R Z5505 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u53 Z2819 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4120 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1282 u91 91),(R (R (R (R Z5092 u27 27) u86 86) u91 91) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2219,(R Z5759 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2955 57),(R Z7092 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4335 u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1505,Z5261,Z1505,Z1505⟩,⟨Z2459,Z6014,Z2459,Z2459⟩,⟨Z3237,Z7348,Z3237,Z3237⟩⟩,⟨⟨Z791,Z4604,Z791,Z791⟩,⟨Z1789,Z5404,Z1789,Z1789⟩,⟨Z2680,Z6546,Z2680,Z2680⟩,⟨Z3583,(R (R Z7538 u64 64) u128 128),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R (R Z7626 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z885,Z4690,Z885,Z885⟩,⟨(R u4 Z1831 4),(R (R Z5428 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2709,(R (R Z6710 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z173 68),Z3868,(R (R Z7786 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1134,(R (R Z5014 u15 15) u106 106),Z1134,Z1134⟩,⟨(R u102 Z2060 102),Z5556,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2891,Z6961,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),Z4197,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,(R (R Z5153 u86 86) u106 106),Z1328,Z1328⟩,⟨Z2258,Z5798,Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z653 14),Z4377,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1583 96),Z5294,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2506 u128 128),Z6162,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3729,Z7671,(R u65 Z31 65)⟩,⟨Z966,(R (R Z4905 u15 15) u86 86),Z966,Z966⟩,⟨(R u53 Z1883 53),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2736 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z251 u38 38),(R Z3935 u106 106),(R (R Z7832 u64 64) u128 128),(R Z251 u38 38)⟩,⟨Z1176,(R Z5043 u15 15),Z1176,Z1176⟩,⟨(R u57 Z2099 57),(R Z5712 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2918 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4258,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5189 u86 86),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R Z2292 u106 106),Z5846,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3100 u128 128),(R (R Z7226 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4520,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1646 96),Z5329,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2604,(R (R Z6290 u64 64) u128 128),Z2604,Z2604⟩,⟨Z3471,(R Z7450 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3782,(R (R Z7722 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4933 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 Z1976 102),(R (R Z5493 u27 27) u91 91),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u117 Z2781 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z328,(R Z4085 u15 15),Z328,Z328⟩,⟨(R u96 Z1226 96),(R Z5072 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2162,Z5741,Z2162,Z2162⟩,⟨(R u121 Z2943 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4314 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5218 u27 27) u91 91),Z1473,Z1473⟩,⟨(R u109 (R u102 Z2382 102) 109),Z5867,(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z745,(R Z4577 u106 106),Z745,Z745⟩,⟨Z1726,(R Z5379 u106 106),Z1726,Z1726⟩,⟨Z2659,Z6362,Z2659,Z2659⟩,⟨Z3545,(R (R Z7482 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,Z7748,(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R (R Z4963 u15 15) u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2027 u101 101) u111 111),(R Z5532 u106 106),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u117 Z2834 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4128 u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R (R (R Z5097 u27 27) u86 86) u91 91),Z1300,Z1300⟩,⟨Z2230,(R Z5770 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2976 121),Z7108,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4343 u27 27) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1509,Z5266,Z1509,Z1509⟩,⟨Z2467,Z6034,Z2467,Z2467⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7359 u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4616,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1797,Z5409,Z1797,Z1797⟩,⟨Z2689,(R (R Z6598 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3589,(R (R Z7563 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,Z7641,(R u1 Z18 1)⟩,⟨(R Z913 u86 86),Z4701,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1837 4),(R (R Z5455 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2715,Z6722,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z181 1),Z3876,(R (R Z7802 u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1151,(R (R Z5020 u15 15) u106 106),Z1151,Z1151⟩,⟨Z2066,Z5570,Z2066,Z2066⟩,⟨Z2898,Z6976,Z2898,Z2898⟩⟩,⟨⟨(R u65 Z428 65),Z4220,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,(R Z5162 u86 86),Z1334,Z1334⟩,⟨Z2266,Z5807,Z2266,Z2266⟩,⟨Z3072,(R (R Z7166 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u14 Z657 14),Z4393,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1593,Z5305,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6214,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,Z7424,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3754,(R Z7679 u111 111),Z35⟩,⟨Z970,(R (R Z4912 u15 15) u86 86),Z970,Z970⟩,⟨(R u102 Z1964 102),(R (R Z5474 u27 27) u91 91),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u117 Z2742 117),(R Z6776 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4054 u15 15),(R (R Z7842 u64 64) u128 128),(R Z302 u15 15)⟩,⟨Z1180,(R Z5050 u15 15),Z1180,Z1180⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5718,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2925 57),Z7014,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4275 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 Z1433 96),(R (R Z5193 u27 27) u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),Z5852,(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R Z3104 u128 128),Z7248,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z675 14),Z4551,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5338,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2609,Z6318,Z2609,Z2609⟩,⟨Z3498,(R (R Z7460 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4942 u15 15) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1986,(R (R Z5497 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6843,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨Z333,(R Z4106 u15 15),Z333,Z333⟩,⟨(R u57 Z1242 57),(R (R Z5078 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2196,Z5746,Z2196,Z2196⟩,⟨(R u57 Z2947 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4326 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1481,Z5224,Z1481,Z1481⟩,⟨Z2409,Z5966,Z2409,Z2409⟩,⟨(R Z3209 u125 125),Z7297,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R Z755 u111 111),(R Z4581 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u102 Z1739 102),Z5385,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2663,Z6410,Z2663,Z2663⟩,⟨Z3550,(R (R (R Z7487 u64 64) u111 111) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3835,(R (R Z7753 u64 64) u128 128),(R u68 Z161 68)⟩,⟨Z1082,(R Z4975 u15 15),Z1082,Z1082⟩,⟨Z2035,Z5539,Z2035,Z2035⟩,⟨(R u117 Z2844 117),Z6899,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4136 u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R (R (R Z5101 u27 27) u86 86) u91 91),Z1311,Z1311⟩,⟨(R Z2238 u111 111),(R Z5778 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z2998 u106 106),(R (R Z7127 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z599,(R (R Z4347 u27 27) u91 91),Z599,Z599⟩,⟨(R u14 Z1519 14),(R Z5271 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R Z2477 u64 64),(R Z6090 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3331,(R Z7380 u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4655,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5413,Z1805,Z1805⟩,⟨Z2693,(R Z6642 u111 111),Z2693,Z2693⟩,⟨Z3596,Z7568,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R (R Z7587 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4670,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1816,(R (R Z5420 u27 27) u91 91),Z1816,Z1816⟩,⟨Z2700,(R (R Z6670 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z166 68),Z3854,(R Z7760 u111 111),(R u68 Z166 68)⟩,⟨Z1097,(R Z5005 u15 15),Z1097,Z1097⟩,⟨Z2050,(R Z5547 u106 106),Z2050,Z2050⟩,⟨Z2857,(R (R Z6931 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z379 68),(R Z4182 u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1317,(R Z5111 u86 86),Z1317,Z1317⟩,⟨Z2243,(R Z5783 u106 106),Z2243,Z2243⟩,⟨(R u57 Z3010 57),(R Z7134 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4361 u27 27) u91 91),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1539 96),Z5280,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2495,Z6126,Z2495,Z2495⟩,⟨Z3353,(R (R Z7394 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3708,(R Z7649 u111 111),(R u65 Z24 65)⟩,⟨(R Z938 u27 27),Z4720,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1854 68),(R (R Z5461 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2722 53),Z6738,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3881,(R (R Z7817 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1160,(R Z5027 u15 15),Z1160,Z1160⟩,⟨(R u102 Z2072 102),Z5582,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2908,Z6990,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z453 14),Z4241,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1339,(R Z5176 u86 86),Z1339,Z1339⟩,⟨Z2276,Z5814,Z2276,Z2276⟩,⟨Z3086,(R (R Z7187 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u14 Z662 14),Z4409,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1634 96),(R (R Z5316 u27 27) u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2576,Z6254,Z2576,Z2576⟩,⟨Z3425,(R Z7441 u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3760,Z7688,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4919 u15 15) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1969 102),(R (R Z5479 u27 27) u91 91),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2754 53),Z6788,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z315,(R (R (R Z4063 u15 15) u27 27) u91 91),(R (R (R Z7850 u64 64) u111 111) u128 128),Z315⟩,⟨Z1198,(R Z5056 u15 15),Z1198,Z1198⟩,⟨Z2151,Z5723,Z2151,Z2151⟩,⟨(R u121 Z2932 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4303,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1444 u91 91),(R (R Z5208 u27 27) u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2348,Z5859,Z2348,Z2348⟩,⟨(R Z3179 u64 64),(R (R Z7256 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z733,(R Z4563 u106 106),Z733,Z733⟩,⟨(R u1 Z1666 1),Z5370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2634,(R Z6337 u111 111),Z2634,Z2634⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3799,(R Z7738 u111 111),(R u4 Z147 4)⟩,⟨Z1023,(R (R (R Z4955 u15 15) u27 27) u91 91),Z1023,Z1023⟩,⟨Z2009,(R (R Z5502 u27 27) u91 91),Z2009,Z2009⟩,⟨(R u53 Z2810 53),(R (R Z6855 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4115 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z5087 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2213,(R Z5754 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2952 57),(R Z7079 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4332 u27 27) u91 91) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1498 u125 125),Z5233,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2455,Z6002,Z2455,Z2455⟩,⟨(R Z3233 u64 64),Z7321,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z773 14),Z4596,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1782,Z5401,Z1782,Z1782⟩,⟨Z2670,(R (R Z6490 u64 64) u128 128),Z2670,Z2670⟩,⟨Z3570,Z7522,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R (R Z7604 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z873,Z4681,Z873,Z873⟩,⟨(R u4 Z1825 4),(R (R Z5425 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2705,(R (R Z6686 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u68 Z170 68),Z3861,(R Z7766 u111 111),(R u68 Z170 68)⟩,⟨Z1102,(R Z5010 u15 15),Z1102,Z1102⟩,⟨(R u102 Z2057 102),Z5552,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2881 u64 64),(R (R Z6945 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4194 u27 27) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R Z5147 u86 86),Z1325,Z1325⟩,⟨Z2249,(R Z5787 u106 106),Z2249,Z2249⟩,⟨(R u121 Z3027 121),(R (R Z7144 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4366 u27 27) u91 91),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),Z5284,(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6150,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3373,Z7400,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,Z7665,(R u65 Z28 65)⟩,⟨Z950,Z4728,Z950,Z950⟩,⟨(R u68 Z1862 68),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6746,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z225 u101 101),Z3885,(R Z7827 u111 111),(R Z225 u101 101)⟩,⟨Z1166,(R Z5039 u15 15),Z1166,Z1166⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z6996,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4252,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1410,(R Z5184 u86 86),Z1410,Z1410⟩,⟨(R Z2289 u106 106),Z5839,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,(R (R Z7214 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u14 Z666 14),Z4420,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1640 96),(R (R Z5323 u27 27) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2599,Z6278,Z2599,Z2599⟩,⟨Z3441,Z7447,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R (R Z7704 u64 64) u128 128),Z88⟩,⟨(R u4 Z989 4),(R Z4928 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 (R Z1973 u101 101) 102),(R (R Z5490 u27 27) u91 91),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u53 Z2760 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z322,(R Z4077 u15 15),Z322,Z322⟩,⟨(R u96 Z1213 96),(R Z5067 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2159,Z5736,Z2159,Z2159⟩,⟨(R u121 Z2937 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4311,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1470,(R (R Z5215 u27 27) u91 91),Z1470,Z1470⟩,⟨(R u14 Z2367 14),Z5864,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3183,(R (R Z7282 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z739,(R Z4569 u106 106),Z739,Z739⟩,⟨(R Z1706 u101 101),(R Z5375 u106 106),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2648,Z6350,Z2648,Z2648⟩,⟨Z3531,(R Z7476 u111 111),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3823,Z7744,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4960 u15 15) u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R Z5506 u27 27) u91 91),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u53 Z2820 53),(R Z6871 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4122 u86 86),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1288,(R (R (R Z5093 u27 27) u86 86) u91 91),Z1288,Z1288⟩,⟨Z2223,(R Z5760 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2956 57),(R (R Z7094 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4336 u27 27) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u14 Z1506 14),Z5263,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2461,(R Z6018 u111 111),Z2461,Z2461⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7350 u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z792 96),Z4609,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1790,Z5405,Z1790,Z1790⟩,⟨Z2681,Z6550,Z2681,Z2681⟩,⟨Z3585,(R Z7549 u111 111),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R (R Z7629 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z892,Z4692,Z892,Z892⟩,⟨(R u4 Z1833 4),(R (R Z5429 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2710,Z6716,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z174 68),Z3873,(R (R Z7790 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1135,(R (R Z5017 u15 15) u106 106),Z1135,Z1135⟩,⟨Z2062,Z5558,Z2062,Z2062⟩,⟨Z2892,Z6969,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),Z4198,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,(R (R Z5154 u86 86) u106 106),Z1329,Z1329⟩,⟨Z2259,Z5800,Z2259,Z2259⟩,⟨(R u121 Z3039 121),(R Z7160 u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4382 u106 106),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1587 96),Z5297,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6165 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,Z7421,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,(R (R Z7672 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R (R (R Z4906 u15 15) u27 27) u86 86) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1887 53),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),Z6764,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u102 Z258 102),Z3963,(R (R Z7836 u64 64) u128 128),(R u102 Z258 102)⟩,⟨Z1177,(R Z5044 u15 15),Z1177,Z1177⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5714 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2920 57),Z7007,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4269,Z493,Z493⟩,⟨(R Z1420 u32 32),(R Z5190 u86 86),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2293,Z5848,Z2293,Z2293⟩,⟨(R Z3101 u128 128),(R (R Z7237 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u14 Z670 14),Z4531,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1649 96),(R Z5330 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2606,Z6298,Z2606,Z2606⟩,⟨Z3489,Z7451,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3783,(R Z7724 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4934 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,(R (R Z5494 u27 27) u91 91),Z1977,Z1977⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨Z329,(R Z4088 u15 15),Z329,Z329⟩,⟨(R u96 Z1228 96),(R (R (R Z5073 u27 27) u86 86) u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7053,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4315 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R (R Z5219 u27 27) u91 91),Z1474,Z1474⟩,⟨(R u102 Z2388 102),Z5868,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R (R Z7291 u64 64) u111 111) u128 128),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z748,(R Z4578 u106 106),Z748,Z748⟩,⟨(R Z1734 u38 38),(R Z5380 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2660,Z6370,Z2660,Z2660⟩,⟨Z3546,(R Z7483 u111 111),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,Z7749,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z4964 u15 15) u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2028 u111 111),Z5533,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2835 117),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4129 u27 27) u86 86) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z5098 u27 27) u86 86) u91 91),Z1302,Z1302⟩,⟨Z2235,(R Z5772 u106 106),Z2235,Z2235⟩,⟨(R u121 Z2977 121),(R Z7115 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4344 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1510 14),Z5267,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2469,Z6074,Z2469,Z2469⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7361 u64 64) u128 128),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u96 Z804 96),Z4619,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1799,Z5410,Z1799,Z1799⟩,⟨Z2690,(R (R Z6626 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3591,(R (R (R Z7565 u64 64) u111 111) u128 128),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R (R Z7642 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z914,Z4707,Z914,Z914⟩,⟨(R u4 Z1838 4),(R (R Z5457 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,Z6725,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z182 1),Z3877,(R (R Z7807 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1152,(R Z5022 u15 15),Z1152,Z1152⟩,⟨(R u102 Z2067 102),Z5571,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2901,Z6980,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z430 65),Z4230,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R Z5163 u86 86),Z1335,Z1335⟩,⟨Z2267,Z5810,Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z7169 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4397,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1595,Z5306,Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6222 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,Z7428,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4914 u15 15) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1965 102),(R (R Z5475 u27 27) u91 91),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u117 Z2745 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4056 u15 15),(R (R Z7845 u64 64) u128 128),(R Z303 u15 15)⟩,⟨Z1181,(R Z5051 u15 15),Z1181,Z1181⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5719,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2927 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4290,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1435,Z5194,Z1435,Z1435⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5853,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7250,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4552,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5339,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2610,Z6322,Z2610,Z2610⟩,⟨Z3500,Z7461,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R (R Z7732 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4945 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1988,(R (R Z5498 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2806,Z6844,Z2806,Z2806⟩⟩,⟨⟨Z334,(R Z4108 u15 15),Z334,Z334⟩,⟨(R u57 Z1253 57),(R Z5079 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4327 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1487,(R Z5225 u106 106),Z1487,Z1487⟩,⟨Z2418,Z5970,Z2418,Z2418⟩,⟨Z3211,Z7302,Z3211,Z3211⟩⟩,⟨⟨(R Z756 u111 111),(R Z4583 u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u102 Z1744 102),Z5386,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2665,Z6422,Z2665,Z2665⟩,⟨Z3551,(R (R Z7488 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3837,(R Z7756 u111 111),(R u68 Z162 68)⟩,⟨Z1087,(R Z4977 u15 15),Z1087,Z1087⟩,⟨Z2036,Z5540,Z2036,Z2036⟩,⟨(R u117 Z2845 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4150 u86 86) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R (R Z5105 u86 86) u106 106),Z1313,Z1313⟩,⟨Z2239,(R Z5779 u106 106),Z2239,Z2239⟩,⟨Z2999,Z7129,Z2999,Z2999⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4350 u27 27) u91 91),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u14 Z1520 14),(R Z5273 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2478 u64 64),(R (R Z6098 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3337,(R Z7385 u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),Z4659,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨Z2694,(R (R Z6650 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3606,Z7576,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,Z7588,(R u1 Z8 1)⟩,⟨Z859,Z4671,Z859,Z859⟩,⟨Z1817,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1817,Z1817⟩,⟨Z2701,(R Z6678 u111 111),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z167 68),Z3858,(R (R Z7762 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1098,(R Z5006 u15 15),Z1098,Z1098⟩,⟨(R Z2052 u38 38),(R Z5548 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨Z384,(R Z4186 u86 86),Z384,Z384⟩,⟨Z1319,(R Z5112 u86 86),Z1319,Z1319⟩,⟨Z2245,(R Z5784 u106 106),Z2245,Z2245⟩,⟨(R u57 Z3011 57),Z7135,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z639,(R (R Z4362 u27 27) u91 91),Z639,Z639⟩,⟨(R (R Z1551 u78 78) u86 86),Z5281,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2498,Z6130,Z2498,Z2498⟩,⟨Z3355,(R (R (R Z7396 u64 64) u111 111) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7651 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z940,Z4721,Z940,Z940⟩,⟨(R u68 Z1857 68),(R (R Z5462 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6740,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3882,(R (R Z7822 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1161,(R Z5028 u15 15),Z1161,Z1161⟩,⟨Z2073,Z5583,Z2073,Z2073⟩,⟨(R Z2909 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4242,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1340,(R Z5177 u86 86),Z1340,Z1340⟩,⟨Z2278,Z5815,Z2278,Z2278⟩,⟨Z3088,Z7191,Z3088,Z3088⟩⟩,⟨⟨(R u14 Z663 14),Z4410,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 Z1635 96),(R (R Z5318 u27 27) u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2581,Z6266,Z2581,Z2581⟩,⟨Z3427,Z7442,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,Z7692,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4920 u15 15) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1970 102),(R (R Z5480 u27 27) u91 91),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2755 53),Z6789,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z316,(R (R (R Z4064 u15 15) u27 27) u91 91),(R (R Z7851 u64 64) u128 128),Z316⟩,⟨(R Z1203 u32 32),(R (R (R Z5058 u27 27) u86 86) u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2154,Z5724,Z2154,Z2154⟩,⟨(R u121 Z2933 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z541,Z4306,Z541,Z541⟩,⟨Z1447,(R (R Z5211 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2360,Z5860,Z2360,Z2360⟩,⟨(R Z3180 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z734,(R Z4564 u106 106),Z734,Z734⟩,⟨(R u65 Z1689 65),Z5371,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z6338 u111 111),Z2635,Z2635⟩,⟨Z3527,(R Z7471 u111 111),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3800,Z7739,(R u4 Z149 4)⟩,⟨(R u53 Z1027 53),(R (R (R (R Z4956 u15 15) u27 27) u91 91) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,(R (R Z5503 u27 27) u91 91),Z2010,Z2010⟩,⟨(R u53 Z2817 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4116 u15 15),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z5088 u27 27) u86 86) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2214,(R Z5757 u106 106),Z2214,Z2214⟩,⟨(R u57 Z2953 57),Z7080,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4333 u27 27) u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1499 u125 125),(R Z5258 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2456,Z6006,Z2456,Z2456⟩,⟨(R Z3234 u64 64),(R Z7340 u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4599,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1787,Z5402,Z1787,Z1787⟩,⟨Z2671,Z6494,Z2671,Z2671⟩,⟨Z3581,(R Z7528 u111 111),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z7615 u111 111),(R u1 Z12 1)⟩,⟨Z875,Z4682,Z875,Z875⟩,⟨(R u4 Z1827 4),(R (R Z5426 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2706,(R Z6702 u111 111),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z171 68),Z3862,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u68 Z171 68)⟩,⟨Z1129,(R Z5011 u15 15),Z1129,Z1129⟩,⟨(R u102 Z2058 102),Z5553,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2883 u64 64),Z6957,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4195 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,(R (R Z5148 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2254,(R Z5788 u106 106),Z2254,Z2254⟩,⟨(R u121 Z3028 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u109 Z645 109),(R (R Z4367 u27 27) u91 91),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1581 96),Z5292,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6154,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3382,(R Z7408 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3725,(R (R Z7666 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z956,Z4730,Z956,Z956⟩,⟨(R u68 Z1863 68),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2732 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,(R (R Z3914 u27 27) u91 91),(R (R Z7829 u64 64) u128 128),Z228⟩,⟨Z1167,(R Z5040 u15 15),Z1167,Z1167⟩,⟨(R u57 Z2086 57),(R Z5708 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2916 57),(R Z6998 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4253 u27 27) u91 91),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5186 u86 86),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2290 u106 106),Z5842,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,Z7216,Z3098,Z3098⟩⟩,⟨⟨(R u14 Z667 14),Z4517,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1643 96),(R (R Z5325 u27 27) u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2600,(R Z6282 u111 111),Z2600,Z2600⟩,⟨Z3443,Z7448,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3778,(R Z7715 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R Z4930 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R (R Z5491 u27 27) u91 91),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u53 Z2762 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z323,(R Z4080 u15 15),Z323,Z323⟩,⟨(R u96 Z1216 96),(R Z5069 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2160,Z5738,Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,Z4312,Z546,Z546⟩,⟨Z1471,(R (R Z5216 u27 27) u91 91),Z1471,Z1471⟩,⟨(R u109 (R u102 Z2376 102) 109),Z5865,(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,⟨(R Z3184 u64 64),(R Z7284 u111 111),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z742,(R Z4572 u106 106),Z742,Z742⟩,⟨Z1712,(R Z5376 u106 106),Z1712,Z1712⟩,⟨Z2649,Z6354,Z2649,Z2649⟩,⟨Z3534,(R (R Z7478 u64 64) u128 128),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3826,(R Z7745 u111 111),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4961 u15 15) u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R Z5507 u27 27) u91 91),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u53 Z2821 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4124 u86 86),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1291,(R (R (R Z5095 u27 27) u86 86) u91 91),Z1291,Z1291⟩,⟨Z2224,(R Z5768 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2973 121),Z7096,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4341 u27 27) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1507,Z5264,Z1507,Z1507⟩,⟨Z2463,Z6022,Z2463,Z2463⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z793,Z4611,Z793,Z793⟩,⟨Z1793,Z5407,Z1793,Z1793⟩,⟨Z2683,Z6554,Z2683,Z2683⟩,⟨Z3586,(R (R Z7556 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R (R (R Z7631 u64 64) u111 111) u128 128),(R u1 Z16 1)⟩,⟨Z899,Z4694,Z899,Z899⟩,⟨(R u4 Z1834 4),(R (R Z5430 u27 27) u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2713,Z6719,Z2713,Z2713⟩⟩,⟨⟨Z175,Z3874,(R (R (R Z7795 u64 64) u111 111) u128 128),Z175⟩,⟨Z1137,(R (R Z5018 u15 15) u106 106),Z1137,Z1137⟩,⟨Z2064,Z5566,Z2064,Z2064⟩,⟨Z2895,(R (R Z6970 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1330,(R (R Z5155 u86 86) u106 106),Z1330,Z1330⟩,⟨Z2261,Z5802,Z2261,Z2261⟩,⟨(R Z3050 u91 91),(R (R Z7162 u64 64) u128 128),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4384 u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1588 96),Z5302,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6166 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3388,(R (R Z7422 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R Z7675 u111 111),(R u65 Z33 65)⟩,⟨(R Z968 u91 91),(R (R Z4907 u15 15) u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u102 Z1961 102),(R (R (R Z5471 u27 27) u91 91) u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u117 Z2738 117),Z6769,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z4050 u15 15) u86 86),(R (R Z7839 u64 64) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1178,(R Z5046 u15 15),Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R Z5715 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2921 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4271,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 Z1431 96),(R Z5191 u86 86),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2294 u106 106),Z5849,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3102,Z7243,Z3102,Z3102⟩⟩,⟨⟨(R u14 Z671 14),Z4541,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1653 96),Z5333,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2607,Z6306,Z2607,Z2607⟩,⟨Z3491,(R (R Z7452 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3784,(R (R Z7726 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4935 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1982,(R (R Z5495 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u117 Z2784 117),Z6839,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z330,(R Z4096 u15 15),Z330,Z330⟩,⟨(R Z1231 u86 86),(R Z5074 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2191,Z5744,Z2191,Z2191⟩,⟨(R (R u121 Z2945 121) u125 125),Z7058,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4316 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1476,(R (R Z5220 u27 27) u91 91),Z1476,Z1476⟩,⟨Z2406,Z5871,Z2406,Z2406⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7292 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4579 u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1735 u38 38),(R Z5381 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,Z6394,Z2661,Z2661⟩,⟨Z3547,(R (R Z7485 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,Z7750,(R u68 Z159 68)⟩,⟨(R Z1070 u86 86),(R (R (R Z4965 u15 15) u27 27) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5535,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R u117 Z2836 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4130 u27 27) u86 86) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R (R Z5099 u27 27) u86 86) u91 91),Z1305,Z1305⟩,⟨(R Z2236 u111 111),(R Z5773 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4345 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1517 14),(R Z5268 u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2472,Z6078,Z2472,Z2472⟩,⟨Z3317,(R Z7367 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z806 u78 78),Z4620,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1802,Z5411,Z1802,Z1802⟩,⟨Z2691,Z6630,Z2691,Z2691⟩,⟨Z3593,(R (R Z7566 u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,Z7643,(R u65 Z21 65)⟩,⟨(R Z915 u86 86),Z4708,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z5458 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2717,(R (R Z6730 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R u1 Z186 1),Z3878,(R (R Z7811 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1155,(R Z5023 u15 15),Z1155,Z1155⟩,⟨(R u102 Z2068 102),Z5572,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2904,(R (R Z6981 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u65 Z431 65),Z4234,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R Z5164 u86 86),Z1336,Z1336⟩,⟨Z2273,Z5811,Z2273,Z2273⟩,⟨(R Z3074 u64 64),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u14 Z659 14),Z4398,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1599,Z5308,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6230 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R Z7431 u111 111),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3757,(R (R Z7684 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4915 u15 15) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1966 102),(R (R Z5476 u27 27) u91 91),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2748 117),Z6781,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4060 u15 15),(R Z7846 u111 111),(R Z306 u15 15)⟩,⟨Z1182,(R Z5052 u15 15),Z1182,Z1182⟩,⟨Z2138,Z5720,Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z7020,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z523,Z4291,Z523,Z523⟩,⟨Z1436,(R Z5198 u106 106),Z1436,Z1436⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),Z5855,(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7251,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4555 u106 106),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5366,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2611,Z6326,Z2611,Z2611⟩,⟨Z3501,(R Z7465 u111 111),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3791,Z7733,(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R Z4950 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1995,(R (R Z5499 u27 27) u91 91),Z1995,Z1995⟩,⟨(R u53 Z2807 53),(R Z6845 u111 111),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4109 u15 15),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),(R Z5081 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z5749,Z2207,Z2207⟩,⟨(R u57 Z2949 57),Z7072,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4328 u27 27) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1495 u125 125),Z5226,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2423 u15 15) u45 45),Z5974,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3230,(R Z7304 u111 111),Z3230,Z3230⟩⟩,⟨⟨(R Z757 u111 111),(R Z4584 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u102 Z1750 102),Z5387,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2666,Z6442,Z2666,Z2666⟩,⟨Z3566,(R (R Z7500 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3839,Z7757,(R u68 Z163 68)⟩,⟨Z1088,(R Z4978 u15 15),Z1088,Z1088⟩,⟨Z2038,Z5541,Z2038,Z2038⟩,⟨(R u117 Z2846 117),Z6904,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4166 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1314,(R Z5106 u86 86),Z1314,Z1314⟩,⟨(R Z2240 u111 111),(R Z5780 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3000 57),Z7131,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z4354 u27 27) u91 91),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 Z1527 96),(R Z5274 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2480 u64 64),Z6106,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3341,(R (R Z7387 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z845 65),Z4660,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨Z2697,Z6654,Z2697,Z2697⟩,⟨Z3609,(R (R Z7577 u64 64) u128 128),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7592,(R u1 Z9 1)⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1818,(R (R Z5422 u27 27) u91 91),Z1818,Z1818⟩,⟨Z2703,Z6682,Z2703,Z2703⟩⟩,⟨⟨(R u68 Z168 68),Z3859,(R Z7763 u111 111),(R u68 Z168 68)⟩,⟨Z1100,(R Z5007 u15 15),Z1100,Z1100⟩,⟨(R Z2053 u38 38),(R Z5549 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2878,Z6935,Z2878,Z2878⟩⟩,⟨⟨Z387,(R Z4188 u86 86),Z387,Z387⟩,⟨Z1320,(R Z5114 u86 86),Z1320,Z1320⟩,⟨Z2247,(R Z5785 u106 106),Z2247,Z2247⟩,⟨(R u57 Z3013 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u109 Z640 109),(R (R Z4364 u27 27) u91 91),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1553,Z5282,Z1553,Z1553⟩,⟨(R (R Z2501 u111 111) u128 128),Z6142,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3357,(R (R Z7397 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R (R Z7659 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z941 u27 27),Z4725,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1859 68),(R (R Z5463 u27 27) u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6744,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3883,(R Z7824 u111 111),(R u65 Z213 65)⟩,⟨Z1163,(R Z5036 u15 15),Z1163,Z1163⟩,⟨Z2076,Z5584,Z2076,Z2076⟩,⟨(R Z2910 u128 128),Z6992,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z464,Z4246,Z464,Z464⟩,⟨Z1394,(R Z5179 u86 86),Z1394,Z1394⟩,⟨Z2285,Z5816,Z2285,Z2285⟩,⟨Z3092,Z7197,Z3092,Z3092⟩⟩,⟨⟨(R u14 Z664 14),Z4417,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1637 96),(R (R Z5320 u27 27) u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2582,Z6270,Z2582,Z2582⟩,⟨Z3428,(R (R Z7443 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3763,(R Z7694 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4922 u15 15) u27 27) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R (R Z5488 u27 27) u91 91),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u53 Z2757 53),(R Z6790 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,(R Z4066 u15 15),(R (R (R Z7852 u64 64) u111 111) u128 128),Z317⟩,⟨(R Z1207 u32 32),(R (R Z5063 u86 86) u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2157,Z5732,Z2157,Z2157⟩,⟨(R u121 Z2934 121),(R (R Z7033 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4309,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1458,(R (R (R Z5212 u27 27) u91 91) u106 106),Z1458,Z1458⟩,⟨(R u14 Z2361 14),Z5861,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3181 u64 64),(R (R Z7277 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z736,(R Z4567 u106 106),Z736,Z736⟩,⟨(R u65 Z1694 65),Z5372,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6342,Z2639,Z2639⟩,⟨Z3528,Z7472,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3801,(R (R Z7740 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z4957 u15 15) u27 27) u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2013,(R (R Z5504 u27 27) u91 91),Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R Z6866 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4118 u15 15),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5091 u27 27) u86 86) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2217,(R Z5758 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2954 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4334 u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨Z2458,Z6010,Z2458,Z2458⟩,⟨(R Z3235 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u96 Z790 96),Z4600,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1788,Z5403,Z1788,Z1788⟩,⟨Z2677,(R (R Z6530 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3582,(R (R Z7530 u64 64) u128 128),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R (R Z7622 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z882,Z4683,Z882,Z882⟩,⟨(R u4 Z1828 4),(R (R Z5427 u27 27) u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2707,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z172 68),Z3866,(R (R Z7768 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1130,(R (R Z5012 u15 15) u106 106),Z1130,Z1130⟩,⟨(R u102 Z2059 102),Z5555,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2885 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4196 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1327,(R (R Z5150 u86 86) u106 106),Z1327,Z1327⟩,⟨Z2256,Z5796,Z2256,Z2256⟩,⟨(R u121 Z3036 121),(R Z7155 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4368 u27 27) u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1582 96),Z5293,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6158 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3384,(R (R Z7410 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3727,(R Z7670 u111 111),(R u65 Z30 65)⟩,⟨(R Z964 u91 91),Z4732,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2735 53),Z6749,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z242 14),(R (R Z3915 u27 27) u91 91),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u14 Z242 14)⟩,⟨Z1174,(R Z5042 u15 15),Z1174,Z1174⟩,⟨(R u57 Z2097 57),(R Z5710 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2917 57),Z6999,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4254 u27 27) u91 91),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1418 u27 27),(R Z5188 u86 86),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2291 u106 106),Z5843,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3099 u128 128),Z7220,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4519,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1644 96),(R (R Z5326 u27 27) u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2602,Z6286,Z2602,Z2602⟩,⟨Z3456,Z7449,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3780,(R Z7720 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R Z4932 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z5492 u27 27) u91 91),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u117 Z2780 117),(R (R Z6817 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z327,(R (R Z4084 u15 15) u106 106),Z327,Z327⟩,⟨(R u96 Z1217 96),(R Z5070 u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2161,Z5740,Z2161,Z2161⟩,⟨(R u121 Z2942 121),Z7042,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4313 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R (R Z5217 u27 27) u91 91),Z1472,Z1472⟩,⟨(R u109 Z2377 109),Z5866,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3203,(R (R Z7286 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨Z743,(R Z4576 u106 106),Z743,Z743⟩,⟨Z1720,(R Z5378 u106 106),Z1720,Z1720⟩,⟨Z2658,Z6358,Z2658,Z2658⟩,⟨Z3540,(R Z7480 u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3827,(R (R Z7747 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4962 u15 15) u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2026 u101 101),(R (R Z5508 u27 27) u91 91),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u117 Z2833 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4126 u86 86),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R (R Z5096 u27 27) u86 86) u91 91),Z1299,Z1299⟩,⟨Z2225,(R Z5769 u106 106),Z2225,Z2225⟩,⟨(R u121 Z2974 121),(R (R Z7106 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4342 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1508 14),Z5265,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2465,(R (R Z6026 u64 64) u128 128),Z2465,Z2465⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7357,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u96 Z794 96),Z4612,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1796,Z5408,Z1796,Z1796⟩,⟨Z2684,(R (R Z6566 u64 64) u128 128),Z2684,Z2684⟩,⟨Z3587,(R (R Z7560 u64 64) u128 128),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3684,(R (R Z7632 u64 64) u128 128),(R u1 Z17 1)⟩,⟨(R Z911 u86 86),Z4698,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1836 4),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2714,Z6720,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z176 1),Z3875,(R (R Z7796 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1146,(R (R Z5019 u15 15) u106 106),Z1146,Z1146⟩,⟨Z2065,Z5568,Z2065,Z2065⟩,⟨Z2897,Z6972,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R Z4216 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,(R Z5161 u86 86),Z1331,Z1331⟩,⟨Z2264,Z5806,Z2264,Z2264⟩,⟨Z3052,(R Z7164 u111 111),Z3052,Z3052⟩⟩,⟨⟨(R u14 Z656 14),Z4388,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1589 96),Z5303,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6206,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3390,Z7423,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3753,(R (R Z7677 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R (R Z4910 u15 15) u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u102 Z1963 102),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2741 117),Z6774,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z281,(R (R Z4052 u15 15) u86 86),(R (R (R Z7841 u64 64) u111 111) u128 128),Z281⟩,⟨Z1179,(R Z5048 u15 15),Z1179,Z1179⟩,⟨(R u121 Z2125 121),(R Z5716 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2922 57),Z7009,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4274 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1432 96),(R Z5192 u86 86),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u109 Z2328 109),Z5851,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3103 u128 128),(R (R Z7247 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u14 Z672 14),Z4550,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5336,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2608,Z6310,Z2608,Z2608⟩,⟨Z3495,(R Z7458 u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3786,(R (R Z7729 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4937 u15 15) u27 27) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1984,(R (R Z5496 u27 27) u91 91),Z1984,Z1984⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6842,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z332,(R Z4104 u15 15),Z332,Z332⟩,⟨Z1235,(R Z5077 u86 86),Z1235,Z1235⟩,⟨Z2194,Z5745,Z2194,Z2194⟩,⟨Z2946,(R Z7065 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4325 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1479,(R (R Z5221 u27 27) u91 91),Z1479,Z1479⟩,⟨Z2407,Z5958,Z2407,Z2407⟩,⟨(R (R Z3208 u125 125) u128 128),Z7296,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z754 u111 111),(R Z4580 u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1736,Z5383,Z1736,Z1736⟩,⟨Z2662,(R (R Z6398 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3548,(R Z7486 u111 111),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3833,(R Z7751 u111 111),(R u68 Z160 68)⟩,⟨Z1077,(R Z4968 u15 15),Z1077,Z1077⟩,⟨Z2030,Z5538,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6890,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4134 u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R (R (R Z5100 u27 27) u86 86) u91 91),Z1310,Z1310⟩,⟨(R Z2237 u111 111),(R Z5777 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2981 121),Z7123,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z595,(R (R Z4346 u27 27) u91 91),Z595,Z595⟩,⟨Z1518,(R Z5270 u106 106),Z1518,Z1518⟩,⟨(R Z2475 u64 64),Z6082,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3319,(R (R Z7369 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z819 1),Z4651,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1803,Z5412,Z1803,Z1803⟩,⟨Z2692,Z6634,Z2692,Z2692⟩,⟨Z3594,Z7567,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,Z7644,(R u65 Z22 65)⟩,⟨(R Z916 u86 86),Z4716,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1851 68),(R (R Z5459 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2718,Z6732,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z202 65),Z3879,(R (R Z7814 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1156,(R Z5025 u15 15),Z1156,Z1156⟩,⟨(R u102 Z2070 102),Z5575,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2906 u128 128),Z6985,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z436,Z4238,Z436,Z436⟩,⟨Z1337,(R Z5173 u86 86),Z1337,Z1337⟩,⟨Z2274,Z5812,Z2274,Z2274⟩,⟨(R Z3075 u64 64),(R (R Z7172 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),Z4406,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R Z1605 u91 91),Z5309,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6234,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R (R Z7433 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3758,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4916 u15 15) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1967 102),(R (R Z5477 u27 27) u91 91),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z6783,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩⟩,⟨⟨(R Z307 u15 15),(R (R (R Z4061 u15 15) u27 27) u91 91),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z307 u15 15)⟩,⟨Z1186,(R Z5053 u15 15),Z1186,Z1186⟩,⟨Z2147,Z5721,Z2147,Z2147⟩,⟨(R u57 Z2929 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z526,Z4294,Z526,Z526⟩,⟨(R u96 Z1438 96),Z5204,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),Z5856,(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7252,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4556 u106 106),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5368,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2613,Z6330,Z2613,Z2613⟩,⟨Z3503,Z7466,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3793,Z7735,(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R Z4951 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1998,(R (R Z5500 u27 27) u91 91),Z1998,Z1998⟩,⟨(R u53 Z2808 53),Z6846,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4112 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5084 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5750,Z2210,Z2210⟩,⟨(R u57 Z2950 57),Z7077,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4329 u27 27) u91 91) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1496 u125 125),Z5228,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2425 u15 15) u45 45),Z5986,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3231,(R (R Z7306 u64 64) u128 128),Z3231,Z3231⟩⟩,⟨⟨Z758,(R Z4586 u106 106),Z758,Z758⟩,⟨(R Z1762 u106 106),Z5388,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2667,(R (R Z6446 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3568,(R (R Z7511 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3840,(R (R Z7758 u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1090,(R (R Z5002 u15 15) u106 106),Z1090,Z1090⟩,⟨Z2039,(R Z5542 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2847 117),Z6910,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4169 u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1315,(R Z5108 u86 86),Z1315,Z1315⟩,⟨(R Z2241 u111 111),(R Z5781 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3001 57),Z7132,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z625 u15 15) u45 45),(R (R Z4358 u27 27) u91 91),(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R u96 Z1530 96),(R Z5275 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2491,Z6110,Z2491,Z2491⟩,⟨Z3351,(R Z7389 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z849 65),Z4663,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5416,Z1814,Z1814⟩,⟨Z2698,(R Z6662 u111 111),Z2698,Z2698⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35597 ok35597)
