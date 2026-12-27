import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31445 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440973) (lf 140751985098774) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14564270279) (lf 8043600170231632674868) (lf 14564270279) (lf 14564270279)) (node (lf 9224444023323630321834) (lf 8855473108646722584676) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885804043) (lf 3424633) (lf 8560118002699601379364) (lf 2885804043)) (node (lf 11068532859376786292772) (lf 113260301566030) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 131406606508239) (lf 8412553067204515938358) (lf 131406606508239) (lf 131406606508239)) (node (lf 974947) (lf 1022413883442593828) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 13825531982) (lf 1153030368606601272) (lf 12013756563)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 1135009369000935482) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 127558584336488) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269909) (lf 1080976069815566412) (lf 1269909) (lf 1269909)) (node (lf 8523341879) (lf 125356808634426) (lf 8523341879) (lf 8523341879)) (node (lf 65427989127239) (lf 9371927887421373104206) (lf 65427989127239) (lf 65427989127239)) (node (lf 3326229) (lf 120960775733262) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3490133) (lf 1153043560733065242) (lf 1335435)) (node (lf 10847144912192639614982) (lf 12215107638) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 7600977391653600460852) (lf 13893214411) (lf 13893214411)) (node (lf 16980484325) (lf 1022398488668962828) (lf 16980484325) (lf 16980484325))) (node (node (lf 112711552835723) (lf 3408255) (lf 990893084231794726) (lf 112711552835723)) (node (lf 15906218149) (lf 10604183638) (lf 15906218149) (lf 15906218149)) (node (lf 5436465169) (lf 100061330178102) (lf 5436465169) (lf 5436465169)) (node (lf 1859763) (lf 1022431476434206768) (lf 1859763) (lf 1859763))) (node (node (lf 100615985504407) (lf 16912523388) (lf 990900782423916606) (lf 100615985504407)) (node (lf 101717107859607) (lf 9371873825534146887724) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 9298239979323086733370) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 7674521151578461880332) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88521357615247) (lf 1135020364117164039) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926021586976) (lf 13825130574) (lf 175926021586976) (lf 175926021586976)) (node (lf 66528037642343) (lf 138546787303508) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 1153009475469443092) (lf 3260709) (lf 3260709)))) (node (node (node (lf 122887) (lf 3440993) (lf 7674674284960909033504) (lf 122887)) (node (lf 3825541157) (lf 927840489888661556) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531337228) (lf 981883680853753908) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17114718439) (lf 1022431474152505358) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 102265185689658) (lf 8560118009296671146032) (lf 1140973581)) (node (lf 131953274978448) (lf 1144046257351671920) (lf 131953274978448) (lf 131953274978448)) (node (lf 1080978823225868432) (lf 981884782378696758) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16443547829) (lf 1022424880303865918) (lf 16443547829) (lf 16443547829))) (node (node (lf 12416393367) (lf 1144013269854748677) (lf 1153035867104346182) (lf 12416393367)) (node (lf 94300641405253634983526424) (lf 9372026947921477763116) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610177917086) (lf 1135019264605601868) (lf 122610177917086) (lf 122610177917086)) (node (lf 141304291885296) (lf 1153029266142167052) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 122606218043535) (lf 139646903238740) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926090784102505085681668) (lf 14630469718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388457) (lf 138546787582036) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391797) (lf 1153035863748902932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646727) (lf 3457387) (lf 972891879459389472) (lf 1646727)) (node (lf 1400875) (lf 1135007172259708982) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 9371927873127721943092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419347153) (lf 1022421579353014298) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11879587985) (lf 94567060373548) (lf 140751985311792) (lf 11879587985)) (node (lf 12550824099) (lf 139649520484396) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 8412634134196832010298) (lf 52232641372183) (lf 52232641372183)) (node (lf 139654554501302) (lf 124809066971216) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 14698143899) (lf 1144014369970962486) (lf 122060556402782) (lf 14698143899)) (node (lf 12819325083) (lf 112162400469046) (lf 12819325083) (lf 12819325083)) (node (lf 1892579) (lf 113255469711438) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 8191075022739054264334) (lf 3326217) (lf 3326217))) (node (node (lf 2886000675) (lf 1144034161180262490) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 139653278580836) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007659) (lf 131949449314390) (lf 1007659) (lf 1007659)) (node (lf 3375425) (lf 7674674279463350894614) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3408207) (lf 972865490777276442) (lf 286731)) (node (lf 125906229469349) (lf 1144046255808168048) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 819754096281436212) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 1135032458745413732) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3539321) (lf 1153035864822644772) (lf 13624254603)) (node (lf 11068532859376786243596) (lf 1080977170870698062) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 131405532684431) (lf 918834385179476022) (lf 131405532684431) (lf 131405532684431)) (node (lf 679987) (lf 124809066610724) (lf 679987) (lf 679987))) (node (node (lf 46732801122323) (lf 1106006) (lf 1153035866164822072) (lf 46732801122323)) (node (lf 34638441930775) (lf 837764094462738476) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510733439179) (lf 1080966172667199546) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756268) (lf 140753059471464) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1810587) (lf 1144026463994478599) (lf 1810587) (lf 1810587)) (node (lf 140200551866527) (lf 138550948364346) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 8855473096552094679118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277079) (lf 140752253468686) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3424599) (lf 1153011675298037792) (lf 1597603)) (node (lf 127005875298467) (lf 1294420) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 8855355988668131672116) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 1022407284762116108) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 3539327) (lf 990896382766727206) (lf 1171471)) (node (lf 3288703017) (lf 1035947771666677850) (lf 3288703017) (lf 3288703017)) (node (lf 101553901283135817486237712) (lf 100063611879478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 140752723509296) (lf 8389599349) (lf 8389599349))) (node (node (lf 819738705199775878) (lf 819754097153851444) (lf 1153035866567475262) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 981879282807259180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054863) (lf 927853679196356684) (lf 6376054863) (lf 6376054863)) (node (lf 141304358887647) (lf 7674566187574735667212) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014166282391) (lf 1144027564110495822) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 131955220676686) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 119854821228628) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227943) (lf 972874286467776532) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171591) (lf 3391845) (lf 1153022670414479392) (lf 1171591)) (node (lf 7046897705) (lf 1035926880945750068) (lf 7046897705) (lf 7046897705)) (node (lf 121509793849541) (lf 98964100251700) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454063665) (lf 1022424877485293588) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731789) (lf 119857371734106) (lf 990896383437815856) (lf 2214731789)) (node (lf 3959857203) (lf 98967589650476) (lf 3959857203) (lf 3959857203)) (node (lf 5704933395) (lf 1026920778652483638) (lf 5704933395) (lf 5704933395)) (node (lf 8121147495) (lf 140752723623998) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 918834388602028086) (lf 140751985492038) (lf 12416458905)) (node (lf 101717040857256) (lf 100067638165556) (lf 101717040857256) (lf 101717040857256)) (node (lf 6376005665) (lf 9298140910026889052236) (lf 6376005665) (lf 6376005665)) (node (lf 3195139) (lf 140751985016844) (lf 3195139) (lf 3195139))) (node (node (lf 8191075032088930599054) (lf 126452897726550) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 918844288368394372) (lf 983126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 1035947767908483158) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522869) (lf 140752253517844) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646725) (lf 3441009) (lf 140751985180704) (lf 1646725)) (node (lf 3959775267) (lf 102265185288250) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 9371972909123995729972) (lf 1695823) (lf 1695823)) (node (lf 132506789224625) (lf 1022408385615937568) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 1144008871808172037) (lf 1153043562209460272) (lf 1204243)) (node (lf 31339638464533) (lf 810742496564248620) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 9371864826031473524794) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1693419988264583224) (lf 140751447810128) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14698111115) (lf 102263641784378) (lf 140753059381352) (lf 14698111115)) (node (lf 16980074677) (lf 119858981978166) (lf 16980074677) (lf 16980074677)) (node (lf 59930430971941) (lf 1135020364117213262) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 1153018271159943182) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 1080989263955099748) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 139653412798566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941731) (lf 1144052852273938518) (lf 1941731) (lf 1941731)) (node (lf 3547567) (lf 1153022669743390742) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 990893083426488346) (lf 1204357)) (node (lf 8412526037914533249156) (lf 1144052852273938439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 837768492375031860) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 9372026979807314968678) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476885643) (lf 3391869) (lf 999920074561929252) (lf 11476885643)) (node (lf 95119232770189) (lf 119857371365460) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 918834387595395126) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007267) (lf 1022413883576811558) (lf 2007267) (lf 2007267))) (node (node (lf 10182981059645284720644) (lf 15301927012) (lf 140751985377336) (lf 10182981059645284720644)) (node (lf 34638307581975) (lf 9371783753541599313964) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029609626) (lf 8412697184591615311930) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 972855594232954892) (lf 17249050861) (lf 17249050861))) (node (node (lf 1319053) (lf 113258758045774) (lf 1319053) (lf 1319053)) (node (lf 139650796044446) (lf 13690912844) (lf 139650796044446) (lf 139650796044446)) (node (lf 9076870068535266394310) (lf 1080977168320561230) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195163) (lf 972859992816402452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 172037) (lf 3391835) (lf 8560036935707285307424) (lf 172037)) (node (lf 1035927981128999046) (lf 15436333158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698504331) (lf 927840485056823348) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 1022425976460066828) (lf 8523751535) (lf 8523751535))) (node (node (lf 87420906365067) (lf 1294341) (lf 1153035864956862502) (lf 87420906365067)) (node (lf 7583703057) (lf 1144034162723766362) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 1035927976699150390) (lf 132505178595473) (lf 132505178595473)) (node (lf 8389566565) (lf 118759604641848) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910037) (lf 927840488345157684) (lf 999920076306759742) (lf 1677910037)) (node (lf 1515577) (lf 8412697176895033917484) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 927853681478058060) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106302) (lf 972867688861040652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122608365609119) (lf 125353251864660) (lf 122608365609119) (lf 122608365609119)) (node (lf 14161600707) (lf 704596) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738601) (lf 125352379449428) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375405) (lf 8191183112428646236180) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204817) (lf 3539301) (lf 1153025968949411872) (lf 204817)) (node (lf 15637749927) (lf 1144013272002838580) (lf 15637749927) (lf 15637749927)) (node (lf 114912724033677) (lf 1080962874132316212) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 1022405086409916438) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5436088337) (lf 131951999451143) (lf 8560181059691454447664) (lf 5436088337)) (node (lf 3691405347) (lf 113261241024556) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 9298194941127789690934) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 124809335308356) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 100064618528822) (lf 120960776274000) (lf 1269787)) (node (lf 101716906541208) (lf 12080283700) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520355377184) (lf 9371972922318135263308) (lf 193520355377184) (lf 193520355377184)) (node (lf 3514795) (lf 7674512145478718750734) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 139646433148935) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026932878649892996) (lf 131956025983066) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 893027) (lf 1144034160575987798) (lf 893027) (lf 893027)) (node (lf 3178809) (lf 972865490508840982) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384601) (lf 3359091) (lf 1153049058693939232) (lf 1384601)) (node (lf 12550774955) (lf 1135009371282964538) (lf 12550774955) (lf 12550774955)) (node (lf 52232104501263) (lf 1080962874669400116) (lf 52232104501263) (lf 52232104501263)) (node (lf 8892402629997261095088) (lf 1022431475360464928) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812127763) (lf 12080701492) (lf 990896383974686776) (lf 1812127763)) (node (lf 12416622771) (lf 9297969755648862617644) (lf 12416622771) (lf 12416622771)) (node (lf 1777816) (lf 8855364999165921312826) (lf 1777816) (lf 1777816)) (node (lf 1040507) (lf 15235514584) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776331) (lf 102263507845178) (lf 1153049062854688862) (lf 102815008776331)) (node (lf 1482925) (lf 12214796342) (lf 1482925) (lf 1482925)) (node (lf 107598678076771388835266596) (lf 1080977167783477326) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211535) (lf 7674674275065304383502) (lf 3211535) (lf 3211535))) (node (node (lf 1351717) (lf 1144039658738401380) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 16912449656) (lf 4899528773) (lf 4899528773)) (node (lf 2056431) (lf 9298194960918998990938) (lf 2056431) (lf 2056431)) (node (lf 3260741) (lf 8191210135125922136086) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 999917874867585050) (lf 1204359)) (node (lf 10846928731713944436742) (lf 981879287370694700) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6107553867) (lf 8855274923874838855732) (lf 6107553867) (lf 6107553867)) (node (lf 16175177957) (lf 1135039055815180400) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 6789194543922755797030) (lf 9887797105876965343236)) (node (lf 11879686285) (lf 138549069316180) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 927841584568451126) (lf 5436465229) (lf 5436465229)) (node (lf 2023635) (lf 124809066627110) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 16107217008) (lf 8560289150480558047288) (lf 47832447000599)) (node (lf 105015777091763) (lf 927836087010312236) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 9371927876426256826426) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 6789068428839538032652) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832279693) (lf 1080977169192976462) (lf 14832279693) (lf 14832279693)) (node (lf 4228259873) (lf 13691191372) (lf 4228259873) (lf 4228259873)) (node (lf 9076870067985174806694) (lf 9372081009808703979598) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424547) (lf 6493974571253223391252) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1220741) (lf 3539291) (lf 990888685782564896) (lf 1220741)) (node (lf 3288670247) (lf 17046945918) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 8855364995867386429492) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735119) (lf 1022439170599796748) (lf 8523735119) (lf 8523735119))) (node (node (lf 7600770206283894702214) (lf 98966650126341) (lf 1153043561538371622) (lf 7600770206283894702214)) (node (lf 97318323159184) (lf 126454441377894) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 1144014369366655030) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852564533) (lf 124809335210040) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410069) (lf 1035926879402246196) (lf 999917877686157380) (lf 3825410069)) (node (lf 3825639449) (lf 9371927868729675431980) (lf 3825639449) (lf 3825639449)) (node (lf 122610245034143) (lf 1144026463994544204) (lf 122610245034143) (lf 122610245034143)) (node (lf 141304359002353) (lf 972878683977482252) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 105014032031887) (lf 8926462036) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042021443) (lf 16107044948) (lf 55531042021443) (lf 55531042021443)) (node (lf 132506789404901) (lf 1144040757645852756) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506477) (lf 1153025968144105492) (lf 3506477) (lf 3506477)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 7674737335355692335136) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 981884784928833590) (lf 12416589993) (lf 12416589993)) (node (lf 121509793800333) (lf 8486484157588052852788) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419363537) (lf 1022431474689376278) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 11879456911) (lf 138549069406332) (lf 1153035865627951152) (lf 11879456911)) (node (lf 12550840499) (lf 125355869110316) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 1135007169977974838) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986667575) (lf 124809066889286) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574753816586) (lf 100064484589622) (lf 999920077514719312) (lf 1270064574753816586)) (node (lf 11585104751532957909018) (lf 12080578612) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843875) (lf 9372026965513663807564) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 7305631307199385174030) (lf 3211529) (lf 3211529))) (node (node (lf 10805829785) (lf 1035947770123173978) (lf 10805829785) (lf 10805829785)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 1144039658134208598) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 7305658333195195957270) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3539315) (lf 6789194542823244169252) (lf 1138699)) (node (lf 837764100167843978) (lf 1080976071359070284) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609573945547) (lf 9372080995515052818484) (lf 122609573945547) (lf 122609573945547)) (node (lf 974965) (lf 1044959918857977888) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 12483354682) (lf 7674737348549831868472) (lf 14161191059)) (node (lf 12416622741) (lf 819749695819005996) (lf 12416622741) (lf 12416622741)) (node (lf 1794139) (lf 102260353433658) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 17181638755) (lf 2089211) (lf 2089211))) (node (node (lf 10805797013) (lf 112159112200268) (lf 10805797013) (lf 10805797013)) (node (lf 138550948823212) (lf 113262180548666) (lf 138550948823212) (lf 138550948823212)) (node (lf 8707908163813707907236) (lf 8486484171881704013902) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195157) (lf 1153029266276384782) (lf 3195157) (lf 3195157))) (node (node (lf 55528894308389) (lf 126452897874022) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 7527091336166825705524) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 9372026973210245202010) (lf 1859755) (lf 1859755)) (node (lf 3227975) (lf 1153035863883120662) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 999920073622405142) (lf 155655)) (node (lf 95119098552483) (lf 1135039056553410672) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012103) (lf 8412535051706494795828) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1035953266674679908) (lf 1941613) (lf 1941613))) (node (node (lf 5033385995) (lf 3449251) (lf 1153025969217847332) (lf 5033385995)) (node (lf 90673421184014633310388236) (lf 981897979068366926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609573945487) (lf 8855274924974350483510) (lf 122609573945487) (lf 122609573945487)) (node (lf 974931) (lf 1022418281489170468) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1089620) (lf 972891881070002232) (lf 14161240211)) (node (lf 34638441930803) (lf 7527109346167288709164) (lf 34638441930803) (lf 34638441930803)) (node (lf 104576584825607806998102042) (lf 1144016568389894202) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1711436586065756268) (lf 17181925596) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832328853) (lf 112159246712908) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 126456320278586) (lf 69823216705591) (lf 69823216705591)) (node (lf 65427989127207) (lf 8486529207877977800782) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162391) (lf 999917874062278670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597579) (lf 3539285) (lf 6789140497428692369440) (lf 1597579)) (node (lf 100616656707747) (lf 12483543098) (lf 100616656707747) (lf 100616656707747)) (node (lf 13758980291) (lf 918833285802065972) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 1022399588180606988) (lf 15906676941) (lf 15906676941))) (node (node (lf 13758505101) (lf 3441023) (lf 8560118003799113007142) (lf 13758505101)) (node (lf 130303739076749) (lf 138549069316182) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 981884780365381686) (lf 7583965261) (lf 7583965261)) (node (lf 1728691) (lf 124809066709040) (lf 1728691) (lf 1728691))) (node (node (lf 100615985488019) (lf 16912539772) (lf 8191246185913173721150) (lf 100615985488019)) (node (lf 105015642742935) (lf 94566053740588) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087639) (lf 1135009369001230394) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953199) (lf 8191048000041778364428) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 105014166282395) (lf 1135020364855738446) (lf 105014166282395) (lf 105014166282395)) (node (lf 175925618933792) (lf 119860592590926) (lf 175925618933792) (lf 175925618933792)) (node (lf 62129454243913) (lf 139646433149012) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309861) (lf 6493992585651732906004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 188423) (lf 3490145) (lf 972878685319659552) (lf 188423)) (node (lf 7046766629) (lf 98966650388532) (lf 7046766629) (lf 7046766629)) (node (lf 114912724082885) (lf 1026919677798547508) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911055) (lf 124809334865934) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731791) (lf 112160790339660) (lf 1153022671488221232) (lf 2214731791)) (node (lf 1080961228892078224) (lf 138549069316216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1728595) (lf 9298140897932261146678) (lf 1728595) (lf 1728595)) (node (lf 138554908639412) (lf 118760007295038) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14563877015) (lf 1144013269854748679) (lf 120960776192070) (lf 14563877015)) (node (lf 101717107974313) (lf 1135001672419835948) (lf 101717107974313) (lf 101717107974313)) (node (lf 139652943790238) (lf 8486484170782192386124) (lf 139652943790238) (lf 139652943790238)) (node (lf 17249059056) (lf 1153030365653811212) (lf 17249059056) (lf 17249059056))) (node (node (lf 122608365592727) (lf 139647037456468) (lf 122608365592727) (lf 122608365592727)) (node (lf 97926681079912863791333380) (lf 15301640278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461640) (lf 139646433427540) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424565) (lf 120960775782420) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187973) (lf 3285391) (lf 8191291205416773091360) (lf 1187973)) (node (lf 3020251171) (lf 918836589168787514) (lf 3020251171) (lf 3020251171)) (node (lf 8707854109071898132620) (lf 8486529193584326639668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057660081) (lf 1022424877887946778) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14027071633) (lf 981879285827190828) (lf 999920075367235632) (lf 14027071633)) (node (lf 12550824083) (lf 6715425585324827770924) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 8855355991966666555450) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440295481) (lf 124809335406672) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 918836587625283642) (lf 127558114541672) (lf 12550627475)) (node (lf 105015911276715) (lf 113261912113206) (lf 105015911276715) (lf 105015911276715)) (node (lf 1859779) (lf 981897974504915022) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 1153009475066789902) (lf 3178765) (lf 3178765))) (node (node (lf 87650737709102135901454371) (lf 1035953267547095140) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 127007486173379) (lf 131956831289446) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 1144046255204073558) (lf 614443) (lf 614443)) (node (lf 3408193) (lf 972878684648570902) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 972867689800564762) (lf 286739)) (node (lf 125906229502117) (lf 138547525812344) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 9297978767246163886132) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 1144039658134372452) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403045515) (lf 3187075) (lf 120960775913508) (lf 10403045515)) (node (lf 11879686315) (lf 113260301844558) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092566125297862) (lf 8043699250522946633782) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 124809335046180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801155093) (lf 14630821978) (lf 120960776077368) (lf 46732801155093)) (node (lf 65425170178103) (lf 8043618180232095678508) (lf 65425170178103) (lf 65425170178103)) (node (lf 122610245066907) (lf 102262635151418) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304224719069) (lf 5903597691702104670220) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805747853) (lf 1144026464598868044) (lf 10805747853) (lf 10805747853)) (node (lf 140200551833759) (lf 139650460008506) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563297027211302) (lf 1035941172046774350) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293463) (lf 1153043559927758862) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 6789149504627947126816) (lf 7158066364012550996100)) (node (lf 819747502366670982) (lf 1294422) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14698537163) (lf 918833288083767348) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 1022418279878557708) (lf 15906480301) (lf 15906480301))) (node (node (lf 1215980696489771014) (lf 1089543) (lf 8191210143922015158310) (lf 1215980696489771014)) (node (lf 3288702993) (lf 1080983767940464730) (lf 3288702993) (lf 3288702993)) (node (lf 132505178595533) (lf 1135007169977679926) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131109) (lf 1022421581366280248) (lf 8121131109) (lf 8121131109))) (node (node (lf 819742003801809030) (lf 819754097288069172) (lf 120960776126526) (lf 819742003801809030)) (node (lf 9076626847213796245654) (lf 1080958476085805100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604055) (lf 8043708269816829296716) (lf 8523604055) (lf 8523604055)) (node (lf 141304358756543) (lf 972865489837752332) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606352326807) (lf 8926183508) (lf 122606352326807) (lf 122606352326807)) (node (lf 13624713411) (lf 13825409102) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 1135026961187029076) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260711) (lf 7231952420594004721684) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1237127) (lf 3424613) (lf 7674701306558673305632) (lf 1237127)) (node (lf 11342766245) (lf 1080962877219536948) (lf 11342766245) (lf 11342766245)) (node (lf 121509793849485) (lf 1135006070466052148) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577312605488510992464) (lf 124809066479636) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473613) (lf 125354929856612) (lf 1153025970023153712) (lf 3288473613)) (node (lf 3557187619) (lf 100067101294636) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 9371972910223507357750) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1022425980218163268) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 927841587856785462) (lf 999920076843630662) (lf 14563942553)) (node (lf 101717040857240) (lf 102266661453876) (lf 101717040857240) (lf 101717040857240)) (node (lf 23623090256) (lf 9371927886321861476428) (lf 23623090256) (lf 23623090256)) (node (lf 3227907) (lf 140752253452300) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627843104918) (lf 131950455947350) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 16912449622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110232232) (lf 1080983764853276758) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3359031) (lf 5903651740395191353366) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253521) (lf 3457393) (lf 999920074293493792) (lf 1253521)) (node (lf 3959775243) (lf 1026922980225876026) (lf 3959775243) (lf 3959775243)) (node (lf 52232238784583) (lf 8855473082258443518004) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419117745) (lf 1022413883174158368) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1543675923) (lf 1144008871808172039) (lf 7305766438277950718008) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 810742496698466348) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 927843783457488954) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1693419988264484920) (lf 140752723771472) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 14698373275) (lf 981886982408585274) (lf 1044957174105440350) (lf 14698373275)) (node (lf 1532077) (lf 125356540198966) (lf 1532077) (lf 1532077)) (node (lf 57731139018789) (lf 1144027563506171982) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 7010591488410552565774) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 125353386246244) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177416278150) (lf 16107110512) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941707) (lf 1026940569861783642) (lf 1941707) (lf 1941707)) (node (lf 3359043) (lf 7674701301061115166742) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8191291202118238208026) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1144052852877934716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302231115) (lf 837768492509249588) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 1135033558257041510) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 140752253648932) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 126454441230420) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125265038) (lf 9298077847537477845046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007251) (lf 1022424878693253158) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 15436128358) (lf 999920075904106552) (lf 12147925139)) (node (lf 65425170161703) (lf 918828890037256236) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224362949183415074970) (lf 8855419042361449857082) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249050845) (lf 1152999579327774732) (lf 17249050845) (lf 17249050845))) (node (node (lf 14832377997) (lf 113258758062158) (lf 14832377997) (lf 14832377997)) (node (lf 139650796011678) (lf 119860458373196) (lf 139650796011678) (lf 139650796011678)) (node (lf 9076870068535266394278) (lf 9298239990318203011150) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244315) (lf 1153003977911222292) (lf 3244315) (lf 3244315)))) (node (node (node (lf 303109) (lf 3440987) (lf 1153012774809681952) (lf 303109)) (node (lf 1035927981061849222) (lf 16107421808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 8043708256622689763380) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 1022431474018287628) (lf 7584211023) (lf 7584211023))) (node (node (lf 113810124972175) (lf 1294469) (lf 999917875672891430) (lf 113810124972175)) (node (lf 11216124826914660876304) (lf 1035953269224816740) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178579145) (lf 1080963973643943990) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566549) (lf 124809066774584) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 98965106884660) (lf 140752253861950) (lf 2214797335)) (node (lf 3825655861) (lf 8855419034664868462636) (lf 3825655861) (lf 3825655861)) (node (lf 69825364451407) (lf 9298086866831360507980) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445881521099733975230) (lf 8191093036038052151308) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 87421577519247) (lf 126452897726548) (lf 87421577519247) (lf 87421577519247)) (node (lf 14161633475) (lf 14630469716) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 1135032458745249876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 1153022669609173012) (lf 3391789) (lf 3391789)))) (node (node (node (lf 598033) (lf 3359079) (lf 7305793446681575456800) (lf 598033)) (node (lf 11879653541) (lf 918834390145531958) (lf 11879653541) (lf 11879653541)) (node (lf 130306960662733) (lf 98964100268084) (lf 130306960662733) (lf 130306960662733)) (node (lf 13577312604388730732592) (lf 1022408384944848918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5436219409) (lf 131951999639664) (lf 1153030368069730352) (lf 5436219409)) (node (lf 3959840803) (lf 11543412780) (lf 3959840803) (lf 3959840803)) (node (lf 119860928987282) (lf 9371981917422762115126) (lf 119860928987282) (lf 119860928987282)) (node (lf 8523800631) (lf 1044959921273897028) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738707987) (lf 981884783385329718) (lf 999917878491463760) (lf 50031738707987)) (node (lf 1531963) (lf 12080300084) (lf 1531963) (lf 1531963)) (node (lf 23622975520) (lf 1035940072535146572) (lf 23622975520) (lf 23622975520)) (node (lf 3547567) (lf 1153002877996924942) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 139647037456470) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 14630715482) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 1035953265466703958) (lf 893003) (lf 893003)) (node (lf 3359035) (lf 990879889018322966) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646745) (lf 3391859) (lf 7674593222366639472676) (lf 1646745)) (node (lf 11611234443) (lf 981896879556739148) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 9372026952319524274228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107209818288) (lf 124809066577952) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 3422740499) (lf 12214902838) (lf 8191210153817619808312) (lf 3422740499)) (node (lf 101716973740197) (lf 9371756731943835041836) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564262040) (lf 927843785873408058) (lf 14564262040) (lf 14564262040)) (node (lf 1007707) (lf 122060287008862) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820747) (lf 102263642062906) (lf 120407194820747) (lf 120407194820747)) (node (lf 16980025517) (lf 138550679928886) (lf 16980025517) (lf 16980025517)) (node (lf 128108474179749) (lf 113257751429198) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244303) (lf 990893082621181966) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338083) (lf 1080990363332509798) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416071) (lf 17046683768) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 9371981937213971415130) (lf 1958091) (lf 1958091)) (node (lf 3342661) (lf 1153025968278323222) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 140751985131546) (lf 1335431)) (node (lf 10847144904496058220550) (lf 1026915283644481580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 837768494790950964) (lf 5302214667) (lf 5302214667)) (node (lf 16980517101) (lf 9372081028500401651824) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 8560081975002093977638) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 119857371365462) (lf 15906250925) (lf 15906250925)) (node (lf 62127843434573) (lf 8043708257722201391158) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 1044959919260631078) (lf 2023603) (lf 2023603))) (node (node (lf 47832446984211) (lf 16107233392) (lf 1153043562746331192) (lf 47832446984211)) (node (lf 105015777091751) (lf 8855364991469339918380) (lf 105015777091751) (lf 105015777091751)) (node (lf 16980353243) (lf 8855464078357723643962) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 7231790286609372577804) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1810581) (lf 1080977169327194190) (lf 1810581) (lf 1810581)) (node (lf 3825606689) (lf 138552156323916) (lf 3825606689) (lf 3825606689)) (node (lf 1908841) (lf 119852807929940) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7305631310497920057364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1351813) (lf 3318163) (lf 8191147090228696973344) (lf 1351813)) (node (lf 3825541159) (lf 819754098831573044) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386436) (lf 927840487338524724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194343) (lf 140752723214348) (lf 16175194343) (lf 16175194343))) (node (node (lf 927820697673220230) (lf 98966650126343) (lf 7674674293757002055728) (lf 927820697673220230)) (node (lf 131953275011240) (lf 1135033560538775654) (lf 131953275011240) (lf 131953275011240)) (node (lf 8855378520966094717072) (lf 8412697182392592056374) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7852433461) (lf 120958628094008) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825475609) (lf 1080962875676033076) (lf 140751985475652) (lf 3825475609)) (node (lf 8120639541) (lf 9371972904725949218860) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 981896874993303628) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304291885296) (lf 990893082486964236) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 122606218076303) (lf 9060679764) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734412161093) (lf 983124) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404873) (lf 131949449314388) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522861) (lf 7674728321559367811092) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3178857) (lf 972886381901168672) (lf 1187975)) (node (lf 15637815465) (lf 1035927980457377846) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629901) (lf 8855419039062914973748) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363505) (lf 124809066496022) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14026940559) (lf 11543814188) (lf 120960776011824) (lf 14026940559)) (node (lf 12148170915) (lf 131952938975276) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 1144014369366933558) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 1022439174492110918) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579283) (lf 100064618807350) (lf 140752254009424) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 138550545711156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 811075) (lf 1135019264605880396) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 7674566188674247294990) (lf 3227913) (lf 3227913))) (node (node (lf 10805829777) (lf 1080983766396960858) (lf 10805829777) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 131956697071716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1080990361923141718) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 7674593214670058078230) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 972874287541518372) (lf 1006739467)) (node (lf 1417261) (lf 112160790216780) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 837769591886659638) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 140752723378208) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 13691297868) (lf 972886383511781432) (lf 10403111059)) (node (lf 101716973625493) (lf 819749695953223724) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765696389844703002698) (lf 981886979388637242) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056411) (lf 17181728984) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 112159246417996) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 12482936890) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 8855419053356566134862) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227925) (lf 1153030365788028942) (lf 3227925) (lf 3227925))) (node (node (lf 55528894341157) (lf 1135033558995271782) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 7600878312461798129716) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1135026961187274842) (lf 2056395) (lf 2056395)) (node (lf 3260743) (lf 120960775798806) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548871) (lf 3490125) (lf 140752253534230) (lf 548871)) (node (lf 99517145063587) (lf 1144046255204073477) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399365) (lf 8486322028001467220020) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 9371981942711529554020) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3473785) (lf 7674728330355460833316) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 1026933975342153806) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 113813078204559) (lf 9297996782744185028662) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 1022424878559035428) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 1106004) (lf 990906279579484216) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 7600896322462261133356) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610379350227) (lf 981886979388653626) (lf 122610379350227) (lf 122610379350227)) (node (lf 208915598884980) (lf 140752723886174) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1269901) (lf 1135019265344110668) (lf 1269901) (lf 1269901)) (node (lf 105015911309471) (lf 131953878499386) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731273252903) (lf 8855464089352839921742) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211543) (lf 140751985033230) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3359063) (lf 7674584212968361459744) (lf 1335443)) (node (lf 127004935774371) (lf 13691502668) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698520779) (lf 8043699249423435006004) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 1022401787203895308) (lf 15906676909) (lf 15906676909))) (node (node (lf 13758734477) (lf 3473791) (lf 1153022670817132582) (lf 13758734477)) (node (lf 8707655931444491223180) (lf 139648580960342) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448785) (lf 1035927976699134006) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056518695862450) (lf 124809335144496) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6715326495144419672198) (lf 17046741118) (lf 1153030369009254462) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 1135001672419541036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087631) (lf 1144016568390189114) (lf 6376087631) (lf 6376087631)) (node (lf 141304358953183) (lf 1153006176397639692) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 122606352326811) (lf 1144027563506122757) (lf 122606352326811) (lf 122606352326811)) (node (lf 4765294659) (lf 125358150811726) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755017) (lf 1035947767908483156) (lf 66527500755017) (lf 66527500755017)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 319495) (lf 3514795) (lf 990893083829141536) (lf 319495)) (node (lf 3825606697) (lf 98966650404916) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301387) (lf 1035926877187506228) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718415) (lf 140752723230734) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473615) (lf 113260301967438) (lf 7674701315354766327856) (lf 3288473615)) (node (lf 1466419) (lf 139648580960376) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 8486529194683838267446) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 124809066823742) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 1144013270459334708) (lf 999917877820375110) (lf 12416393365)) (node (lf 101717107974297) (lf 1144008871808794668) (lf 101717107974297) (lf 101717107974297)) (node (lf 1144036915530023070) (lf 8855419052257054507084) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 17249042672) (lf 1153035863212032012) (lf 17249042672) (lf 17249042672))) (node (node (lf 122608365592719) (lf 119855827861590) (lf 122608365592719) (lf 122608365592719)) (node (lf 125907840311491) (lf 15435874390) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992019110461608) (lf 1144052852273938516) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473717) (lf 999917874464931860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253509) (lf 3375473) (lf 1153035864554209312) (lf 1253509)) (node (lf 3959791659) (lf 927843788423544890) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 8855464075059188760628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419314385) (lf 124809066528794) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14027202705) (lf 1035922481355735084) (lf 1044956071641022512) (lf 14027202705)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 918836586618650682) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1693419988264583272) (lf 1022439175163199568) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14698111123) (lf 927843786880041018) (lf 17181671640) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 12214501430) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 1035941170838667342) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 7305658328797149446158) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 15436021862) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288176133264657432618) (lf 138546787582038) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440961) (lf 990893083158052886) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 972874286870429722) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 139646433427463) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 9371765743541136310324) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 9372081021903331885156) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3219847) (lf 999917875538673700) (lf 11476787339)) (node (lf 97318390292621) (lf 1135020366399242318) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 8486421108292781178934) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023669) (lf 1044959919126413348) (lf 2023669) (lf 2023669))) (node (node (lf 10182836929063844724740) (lf 14630838362) (lf 999917876880851000) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8412553061706957799468) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 1135009369000951866) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050869) (lf 6493893502061884063756) (lf 17249050869) (lf 17249050869))) (node (node (lf 1319061) (lf 113255335444485) (lf 1319061) (lf 1319061)) (node (lf 105015844192414) (lf 113263388508236) (lf 105015844192414) (lf 105015844192414)) (node (lf 135805324288167) (lf 9298194954321929224270) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326231) (lf 1153049057485979662) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7305658338692754096160) (lf 1089541)) (node (lf 1035920284480454790) (lf 14631026778) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 9371864822732938641460) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 1022421578413490188) (lf 1957999) (lf 1957999))) (node (node (lf 9961593089371192508422) (lf 125353386082309) (lf 1153025969352065062) (lf 9961593089371192508422)) (node (lf 7583703085) (lf 119857371611226) (lf 7583703085) (lf 7583703085)) (node (lf 114912858316945) (lf 981884780365398070) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131093) (lf 1022424879901212728) (lf 8121131093) (lf 8121131093))) (node (node (lf 819742003734659206) (lf 837768495663366196) (lf 999917877283504190) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 94566053756972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523604047) (lf 8486430127586663841868) (lf 8523604047) (lf 8523604047)) (node (lf 140204310257855) (lf 1153009474932572172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 105014166282383) (lf 9060401236) (lf 105014166282383) (lf 105014166282383)) (node (lf 14161584323) (lf 138552290541646) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 1035953265466703956) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309863) (lf 972878684514353172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3457381) (lf 972881983854592032) (lf 1368199)) (node (lf 11879653543) (lf 98966650683444) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301381) (lf 1144013269855010868) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510992432) (lf 1044959918052671508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957261) (lf 126454441500774) (lf 7305793455477668479024) (lf 5435957261)) (node (lf 3557187603) (lf 102266124582956) (lf 3557187603) (lf 3557187603)) (node (lf 6107586627) (lf 8855473083357955145782) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 1022431477776384068) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139161) (lf 100061195714565) (lf 1153043563685855302) (lf 14564139161)) (node (lf 833265998702641304) (lf 112162266251316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 23623090208) (lf 8855464088253328293964) (lf 23623090208) (lf 23623090208)) (node (lf 3260675) (lf 1153049057351761932) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104910) (lf 9060679766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026930679425286276) (lf 17046683734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992018976014504) (lf 119854821228630) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3408183) (lf 7674539171474529533974) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384593) (lf 3482023) (lf 140752253616160) (lf 1384593)) (node (lf 10994520700901422022666) (lf 1080966175754420282) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523106831) (lf 1035926878395613236) (lf 44535523106831) (lf 44535523106831)) (node (lf 9445818464107210014928) (lf 1022424878290599968) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1812111379) (lf 1144008872412823596) (lf 7674701319752812838968) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 8043591158634331406380) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1777864) (lf 927843783591706682) (lf 1777864) (lf 1777864)) (node (lf 1693419988130267192) (lf 140754334384208) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 102815008776339) (lf 1080966174076698682) (lf 140752388325470) (lf 102815008776339)) (node (lf 16980074669) (lf 126456051843126) (lf 16980074669) (lf 16980074669)) (node (lf 107598678076773038304280644) (lf 981897974504931406) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 7231952417295469838350) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 1135032459483644004) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177349128326) (lf 138554572243056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941675) (lf 9371972930014716657754) (lf 1941675) (lf 1941675)) (node (lf 3195205) (lf 972881983183503382) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1153035864151556122) (lf 1597573)) (node (lf 8412526040113757855876) (lf 11544018988) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107537483) (lf 8043618184630142189620) (lf 6107537483) (lf 6107537483)) (node (lf 8389500973) (lf 1144040757646000230) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3441021) (lf 1153043561404153892) (lf 1155085)) (node (lf 11879686309) (lf 131951999451220) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092016033906830) (lf 9371864823832450269238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007219) (lf 1022425978204897318) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 15435874311) (lf 1044956072177893432) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 9298077842039919706156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956382669815962) (lf 981886981401952314) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 5903624713299868942348) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1810593) (lf 981897977524863054) (lf 1810593) (lf 1810593)) (node (lf 4228325425) (lf 125358016593996) (lf 4228325425) (lf 4228325425)) (node (lf 8781695141208057757862) (lf 1135020364117508174) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3277083) (lf 8191048004439824875540) (lf 3277083) (lf 3277083)))) (node (node (node (lf 565253) (lf 3473755) (lf 7674638256163890004000) (lf 565253)) (node (lf 1384489) (lf 1294456) (lf 1384489) (lf 1384489)) (node (lf 44535388921925) (lf 8412643138097551884340) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 124809066414092) (lf 8523735143) (lf 8523735143))) (node (node (lf 113810124955787) (lf 1294343) (lf 140751985229862) (lf 113810124955787)) (node (lf 132503030833321) (lf 125354929750116) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 100063611895862) (lf 132505178579089) (lf 132505178579089)) (node (lf 8389566517) (lf 118759604838456) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 981883683873701940) (lf 1153043563148984382) (lf 3825410071)) (node (lf 66524279136309) (lf 981879284820557868) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364418639) (lf 112158239785036) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099197104318) (lf 7674638245168773726220) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031895) (lf 131950321729620) (lf 105014032031895) (lf 105014032031895)) (node (lf 8338874188302428700867) (lf 15301640276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642281) (lf 1144039658134208596) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440941) (lf 972881983049285652) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598041) (lf 3408231) (lf 972885282389524512) (lf 598041)) (node (lf 12416524453) (lf 927841589400289334) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 1144013269855027252) (lf 121510062301325) (lf 121510062301325)) (node (lf 141303419363561) (lf 1022424877619511318) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731956877) (lf 10604306552) (lf 972891880533131312) (lf 9731956877)) (node (lf 3959840787) (lf 11543429164) (lf 3959840787) (lf 3959840787)) (node (lf 1531287650685304900) (lf 9298239977124063477814) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 7986798679) (lf 140752723673156) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 1035927978913873974) (lf 1044953874765250640) (lf 50031738707979)) (node (lf 32439015923739) (lf 119858847760436) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 9298194953222417596492) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 1153003977508569102) (lf 3383707) (lf 3383707))) (node (node (lf 270361) (lf 1026940570734198874) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 138553095848026) (lf 47834058006599) (lf 47834058006599)) (node (lf 892971) (lf 1080989262411497558) (lf 892971) (lf 892971)) (node (lf 3391803) (lf 1153009475603660822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 3424627) (lf 8560036937906308562980) (lf 1646761)) (node (lf 12550758563) (lf 1026932875830526028) (lf 12550758563) (lf 12550758563)) (node (lf 100948774286038799349235726) (lf 1135006070466347060) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9445818464106941382832) (lf 124809335013408) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10134659219) (lf 12214919222) (lf 1153025970560024632) (lf 10134659219)) (node (lf 12148170901) (lf 6863008545114027376684) (lf 12148170901) (lf 12148170901)) (node (lf 14564262040) (lf 9298086856935755857978) (lf 14564262040) (lf 14564262040)) (node (lf 1007675) (lf 124809469689950) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 1144016568994218042) (lf 120409073901723) (lf 120409073901723)) (node (lf 2072757) (lf 139650191573046) (lf 2072757) (lf 2072757)) (node (lf 9003074085041039229124) (lf 1135020364117229646) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260687) (lf 8191183109130111352846) (lf 3260687) (lf 3260687))) (node (node (lf 55528894275619) (lf 1080990363466727526) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047028807) (lf 139654889193596) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1080983765390327898) (lf 1958059) (lf 1958059)) (node (lf 3162439) (lf 972886381230080022) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 140752253567002) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 94568604172332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521091) (lf 9297996781644673400884) (lf 6107521091) (lf 6107521091)) (node (lf 16175177933) (lf 1144052852273938552) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 7674674288259443916838) (lf 9887797121270329483268)) (node (lf 130304007577741) (lf 125354929586262) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465225) (lf 927841586850152502) (lf 5436465225) (lf 5436465225)) (node (lf 2056419) (lf 140752723427366) (lf 2056419) (lf 2056419))) (node (node (lf 10256632912558071889926) (lf 1089656) (lf 1153049060304551992) (lf 10256632912558071889926)) (node (lf 105015777091735) (lf 927836089292013612) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353229) (lf 1026922977675739194) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 8191020978444014092300) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1810573) (lf 113258758340686) (lf 1810573) (lf 1810573)) (node (lf 175926021652528) (lf 139651667968076) (lf 175926021652528) (lf 175926021652528)) (node (lf 62129454243941) (lf 131948912230484) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 972865490374623252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1613957) (lf 3375457) (lf 1153018272367902752) (lf 1613957)) (node (lf 7046766631) (lf 837768497341087796) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386380) (lf 9371873829932193398836) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114734831) (lf 1022405085873045518) (lf 17114734831) (lf 17114734831))) (node (node (lf 927828394321764486) (lf 98966650806324) (lf 972878686393401392) (lf 927828394321764486)) (node (lf 1080961228892078224) (lf 131951999516784) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080978823360118928) (lf 8486484158687564480566) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980549861) (lf 1044959920468590648) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 98964972961844) (lf 972891882009526342) (lf 10268893333)) (node (lf 8120639529) (lf 1035922480349102124) (lf 8120639529) (lf 8120639529)) (node (lf 140202699514015) (lf 1080976068271849548) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304291885296) (lf 8191183108030599725068) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 122608365592731) (lf 138546787287047) (lf 122608365592731) (lf 122608365592731)) (node (lf 55531042054213) (lf 16912449620) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789404841) (lf 1135039055815114836) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309873) (lf 1153029266679037972) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253511) (lf 3359083) (lf 8191246169420499304480) (lf 1253511)) (node (lf 15637881001) (lf 1080963976731164726) (lf 15637881001) (lf 15637881001)) (node (lf 8707854109071898132676) (lf 981883682867068980) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 1022407285701640218) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456909) (lf 11543830572) (lf 999917876343980080) (lf 11879456909)) (node (lf 12148170899) (lf 11543707692) (lf 12148170899) (lf 12148170899)) (node (lf 1531287650685190164) (lf 9372080996614564446262) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17114783927) (lf 1044959921408114758) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579275) (lf 1135007170716205110) (lf 1153043564356943952) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 139650057355316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 811043) (lf 1144026463994839116) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 972865489971970062) (lf 3260681) (lf 3260681))) (node (node (lf 88521290481808) (lf 119855828107354) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217785703672605851654) (lf 15301804132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 126451891093590) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 990883187553255446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 990888686051000356) (lf 1812045835)) (node (lf 26941055082509) (lf 1135019266887614540) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945543) (lf 837769592020877366) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 140754333990944) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 13691314252) (lf 990900782021263416) (lf 12013723795)) (node (lf 16443154597) (lf 8043600165833586163756) (lf 16443154597) (lf 16443154597)) (node (lf 12765696389844703002650) (lf 1080966172667183162) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056379) (lf 17181638779) (lf 2056379) (lf 2056379))) (node (node (lf 1319067) (lf 112159112216652) (lf 1319067) (lf 1319067)) (node (lf 4228341815) (lf 12482953274) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 981897976518230094) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277077) (lf 8560226076996030562318) (lf 3277077) (lf 3277077))) (node (node (lf 88253503491431971867082756) (lf 1144040757645852677) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512069) (lf 819754093865517108) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 1144034160576233562) (lf 2056363) (lf 2056363)) (node (lf 3342663) (lf 999917874599149590) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 1153049058022850582) (lf 155659)) (node (lf 125906229436579) (lf 1144046255204073479) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270277) (lf 8855256909476329340980) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 9372026978707803340900) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 3506553) (lf 1153030367264423972) (lf 11476770955)) (node (lf 11068532857727317475340) (lf 1035941174596911182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 122609439662223) (lf 7600977392753112088630) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 1022431475628900388) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 1089622) (lf 8191291218610912624696) (lf 1220629)) (node (lf 34638441930791) (lf 837764094328520748) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610379350171) (lf 1026922976333447226) (lf 122610379350171) (lf 122610379350171)) (node (lf 208915598884972) (lf 140754334498910) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14832328845) (lf 1144026463994478597) (lf 14832328845) (lf 14832328845)) (node (lf 140200551866551) (lf 12483231802) (lf 140200551866551) (lf 140200551866551)) (node (lf 108203214782563847118798918) (lf 9371972923417646891086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227927) (lf 999920073085534222) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3408215) (lf 972867690203217952) (lf 1597587)) (node (lf 127005875314855) (lf 13825720398) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 8412634130898297126964) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1022405085738827788) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7674701309857208188966) (lf 7527046280383705464964)) (node (lf 1450033) (lf 1026940572411920474) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1080963973643927606) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1044959919931719728) (lf 2007157) (lf 2007157))) (node (node (lf 711652314142883974) (lf 17046757502) (lf 972891881472655422) (lf 711652314142883974)) (node (lf 9076653869361651925158) (lf 1144008871808499756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523604059) (lf 9372080998813587701818) (lf 8523604059) (lf 8523604059)) (node (lf 141304358953151) (lf 6493974566855176880140) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88521357582479) (lf 1144027563506122759) (lf 88521357582479) (lf 88521357582479)) (node (lf 97322144410151951708749891) (lf 126457662455886) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 1080983764853276756) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211559) (lf 972867689397911572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 581639) (lf 3375461) (lf 8560118000500578123808) (lf 581639)) (node (lf 7046832169) (lf 1026919681690992692) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 1080962874132299828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 1022418280415428628) (lf 1974385) (lf 1974385))) (node (node (lf 5435957263) (lf 10604306518) (lf 972881984928333872) (lf 5435957263)) (node (lf 3691421747) (lf 1144052854421438588) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 8855464076158700388406) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 1044959920871243838) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 837769595309211702) (lf 1044953874094161990) (lf 14563877013)) (node (lf 833265998702641304) (lf 9372080991117006307372) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139652943691934) (lf 981896877006602316) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162371) (lf 120960775716876) (lf 3162371) (lf 3162371))) (node (node (lf 7010483411371519295630) (lf 125353386082390) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840344261) (lf 16107044950) (lf 125907840344261) (lf 125907840344261)) (node (lf 8855486620552901755048) (lf 1026940568519524438) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3506485) (lf 140751985082388) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384581) (lf 3408241) (lf 120960775880736) (lf 1384581)) (node (lf 3020251147) (lf 102265185271866) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898083468) (lf 1026919679140855860) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 141303419314353) (lf 1022407286104293408) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7674638256168252850316) (lf 1080958477629521964) (lf 140752253747248) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 7600869300864496861228) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104419007622332438) (lf 9298077849736501100602) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 13872496543863466164280) (lf 1044959922079203408) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627467) (lf 102263641767994) (lf 140752388292702) (lf 12550627467)) (node (lf 1532085) (lf 12214517814) (lf 1532085) (lf 1532085)) (node (lf 1876069) (lf 113257751412814) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 7674638246268285353998) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 1080989262411497479) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 138553901154406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 139646433427542) (lf 1958125) (lf 1958125)) (node (lf 3522881) (lf 8191183113528157863958) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 972878684917006362) (lf 1138821)) (node (lf 8412490009117514285188) (lf 139647037456504) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 7600896326860307644468) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 9298240003512342544486) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624270987) (lf 3375485) (lf 140751985213476) (lf 13624270987)) (node (lf 11611234469) (lf 10603905108) (lf 11611234469) (lf 11611234469)) (node (lf 8781587041621250719886) (lf 8855355989767643299894) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056437) (lf 140752723410980) (lf 2056437) (lf 2056437))) (node (node (lf 10182981044251920580612) (lf 15301910628) (lf 1044953873154637880) (lf 10182981044251920580612)) (node (lf 34638307680279) (lf 837764096744439852) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675162) (lf 1144016568389910586) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 6789041407241773760524) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832378005) (lf 113255335444487) (lf 14832378005) (lf 14832378005)) (node (lf 139650796044470) (lf 13690896460) (lf 139650796044470) (lf 139650796044470)) (node (lf 131407143297191) (lf 9371981930616901648462) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162395) (lf 7674521155976508391444) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3359067) (lf 990883188224344096) (lf 106501)) (node (lf 8486322021408760414342) (lf 15302115428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504387) (lf 927840484922605620) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 1022424876948422668) (lf 7584211047) (lf 7584211047))) (node (node (lf 1216014781350232070) (lf 94568604295212) (lf 1153030367398641702) (lf 1216014781350232070)) (node (lf 7583703081) (lf 1135026963469008986) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 1026920777310191670) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121131061) (lf 1022431476971077688) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253401) (lf 927840484519739399) (lf 140751985426494) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1144008871808516140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 8855365009061525962828) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099734106334) (lf 6493992581253686394892) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606352326799) (lf 119855827861588) (lf 122606352326799) (lf 122606352326799)) (node (lf 13624729795) (lf 139651802185806) (lf 13624729795) (lf 13624729795)) (node (lf 66527500738633) (lf 1080989262411497556) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244331) (lf 990893083023835156) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3506533) (lf 990896382364074016) (lf 1630343)) (node (lf 12416524455) (lf 1135006072748081204) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323589) (lf 981883680853770292) (lf 130306155323589) (lf 130306155323589)) (node (lf 13577312605488510795824) (lf 140752723279892) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288604689) (lf 131951999451141) (lf 8560172052492199690288) (lf 3288604689)) (node (lf 3959873587) (lf 112161729380396) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1035927977907241014) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 124809066872900) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 100064618512438) (lf 1153049061244076102) (lf 7969822190145161576596)) (node (lf 101717040758936) (lf 113261777895476) (lf 101717040758936) (lf 101717040758936)) (node (lf 193520355377184) (lf 1026932873280389196) (lf 193520355377184) (lf 193520355377184)) (node (lf 3416479) (lf 5903624714399380570126) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140627843072142) (lf 138547525812310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1026932878448541828) (lf 125358956118106) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909421) (lf 1135026961187029078) (lf 909421) (lf 909421)) (node (lf 3424567) (lf 8191048005539336503318) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646737) (lf 3539313) (lf 1153043561135718432) (lf 1646737)) (node (lf 11611234467) (lf 102265185566778) (lf 11611234467) (lf 11611234467)) (node (lf 52232238784527) (lf 9371981916323250487348) (lf 52232238784527) (lf 52232238784527)) (node (lf 9445818464107210014896) (lf 1022425977802244128) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3422724115) (lf 12080685108) (lf 972881985465204792) (lf 3422724115)) (node (lf 11363716796102272647188) (lf 810742498980167724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564262040) (lf 8043708259921224646714) (lf 14564262040) (lf 14564262040)) (node (lf 1024123) (lf 14765719651) (lf 1024123) (lf 1024123))) (node (node (lf 120407194820755) (lf 1080966174210916410) (lf 140753059414120) (lf 120407194820755)) (node (lf 2072763) (lf 131953610063926) (lf 2072763) (lf 2072763)) (node (lf 107598678076773038304280612) (lf 1035941170838683726) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 7305739393590442262542) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 1144039658134208519) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 8855473103149164445786) (lf 1958115) (lf 1958115)) (node (lf 3227973) (lf 990896381692985366) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 120960775831578) (lf 1138823)) (node (lf 1368103) (lf 810742501530304556) (lf 1368103) (lf 1368103)) (node (lf 5302214723) (lf 8412553066105004310580) (lf 5302214723) (lf 5302214723)) (node (lf 7315497005) (lf 9372081023002843512934) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 3473789) (lf 1153049058962374692) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 10604183636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 927841584434233398) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 1022431475763118118) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 15436144742) (lf 140752253812792) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9371864818334892130348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766861) (lf 9298140900131284402234) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 6051198665889813790732) (lf 2089087) (lf 2089087))) (node (node (lf 1220749) (lf 1035941173053407310) (lf 1220749) (lf 1220749)) (node (lf 4228325409) (lf 126457528238156) (lf 4228325409) (lf 4228325409)) (node (lf 9076843046387410583718) (lf 1144027563506466894) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359011) (lf 6051252713483388846100) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1155205) (lf 3490139) (lf 972874287273082912) (lf 1155205)) (node (lf 2751782949) (lf 16912728188) (lf 2751782949) (lf 2751782949)) (node (lf 59928820162629) (lf 8486430114392524308532) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927759) (lf 124809334849548) (lf 7449927759) (lf 7449927759))) (node (node (lf 711647915559436422) (lf 1294471) (lf 999920074696146982) (lf 711647915559436422)) (node (lf 132503030833297) (lf 1144039660281905252) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118984) (lf 1135007169977696310) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7852564565) (lf 120958627897400) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214797333) (lf 1026919677798285317) (lf 1153035866970128452) (lf 2214797333)) (node (lf 8120639543) (lf 9298140892434703007788) (lf 8120639543) (lf 8120639543)) (node (lf 140202699612367) (lf 1135019264605585484) (lf 140202699612367) (lf 140202699612367)) (node (lf 9408965512754617893054) (lf 7231952416195958210572) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 122606218076311) (lf 131950455947348) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 15435874388) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 1135033558256894036) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457325) (lf 990896381558767636) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3424615) (lf 8560172043696106668064) (lf 598057)) (node (lf 15637749925) (lf 100066162032694) (lf 15637749925) (lf 15637749925)) (node (lf 130306155323533) (lf 8412697181293080428596) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507192074417) (lf 1022425977131155478) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805715087) (lf 138549069389948) (lf 990906279042613296) (lf 10805715087)) (node (lf 12282405043) (lf 119858310889516) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304852) (lf 9372026953419035902006) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986798647) (lf 1022431477910601798) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 1080963975053443126) (lf 140751985573968) (lf 1270046982567772170)) (node (lf 11585104751532957909034) (lf 131953475846196) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 827491) (lf 9371981929517390020684) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 6493974567954688507918) (lf 3178761) (lf 3178761))) (node (node (lf 270353) (lf 1026940570868416602) (lf 270353) (lf 270353)) (node (lf 56630151028807) (lf 139652607492186) (lf 56630151028807) (lf 56630151028807)) (node (lf 909411) (lf 125352379449430) (lf 909411) (lf 909411)) (node (lf 3440955) (lf 7674584207470803320854) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7379454317793767374980) (lf 3506547) (lf 1153012775078117412) (lf 7379454317793767374980)) (node (lf 12550758539) (lf 1035940075085283404) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1144013269855305780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818463007429755056) (lf 1022439171941974048) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12013707411) (lf 12483338298) (lf 7674728341350577111096) (lf 12013707411)) (node (lf 12416622757) (lf 7527091331768779194412) (lf 12416622757) (lf 12416622757)) (node (lf 14564262040) (lf 9371873833230728282170) (lf 14564262040) (lf 14564262040)) (node (lf 2072827) (lf 127558584303720) (lf 2072827) (lf 2072827))) (node (node (lf 8043618172539877081226) (lf 927853682484691020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2072749) (lf 112162668904506) (lf 2072749) (lf 2072749)) (node (lf 9003074085041039229092) (lf 1144027563506188366) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178773) (lf 990896381156114446) (lf 3178773) (lf 3178773))) (node (node (lf 29140078370853) (lf 126451891093511) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416069) (lf 6863008549512073887796) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 9298239996915272777818) (lf 1859787) (lf 1859787)) (node (lf 3211591) (lf 1153030366324899862) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 8560289133987883630618) (lf 1204363)) (node (lf 10847144912192706764806) (lf 12080889908) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107521035) (lf 9371783757939645825076) (lf 6107521035) (lf 6107521035)) (node (lf 16175177901) (lf 1022395190134030348) (lf 16175177901) (lf 16175177901))) (node (node (lf 13758472331) (lf 3383707) (lf 972878685722312742) (lf 13758472331)) (node (lf 11611185293) (lf 131951999451222) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 9298086854736732602422) (lf 7583965263) (lf 7583965263)) (node (lf 1859795) (lf 1022424879364341808) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 1106040) (lf 1153029269497610302) (lf 10256777027746147745798)) (node (lf 135802505339063) (lf 9298086849239174463532) (lf 135802505339063) (lf 135802505339063)) (node (lf 138553297944780) (lf 9371972912422530613306) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093884496544365527102) (lf 1153002877862707212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 990879889287708812) (lf 1135020364117164037) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 175926021652512) (lf 13825114190) (lf 175926021652512) (lf 175926021652512)) (node (lf 66527500755045) (lf 8053768276) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227941) (lf 8191075026037589147668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3408225) (lf 7231952427191074488352) (lf 1105927)) (node (lf 3288670245) (lf 918833290633904180) (lf 3288670245) (lf 3288670245)) (node (lf 12249124496039062568972) (lf 98961818550324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194319) (lf 1022424877082640398) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 100066162434102) (lf 990893084902883376) (lf 1187857)) (node (lf 131953275011216) (lf 1135039058096914544) (lf 131953275011216) (lf 131953275011216)) (node (lf 1080978823360086160) (lf 8855419040162426601526) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16980549813) (lf 140752723574840) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 1135006071204577332) (lf 8560226107782356140102) (lf 10805780631)) (node (lf 8120639513) (lf 9371981911925203976236) (lf 8120639513) (lf 8120639513)) (node (lf 139652943790286) (lf 112158239801420) (lf 139652943790286) (lf 139652943790286)) (node (lf 17249059068) (lf 990896381021896716) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014031999119) (lf 138547525812308) (lf 105014031999119) (lf 105014031999119)) (node (lf 55531042086981) (lf 17046683732) (lf 55531042086981) (lf 55531042086981)) (node (lf 132506789388489) (lf 1144046255204073556) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375413) (lf 972891878654083092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384583) (lf 3391851) (lf 8560181050895361425440) (lf 1384583)) (node (lf 8560118009301034123428) (lf 100066162311222) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8117504253868195217548) (lf 9298140896832749518900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419347177) (lf 1022413882771505178) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14026940557) (lf 810742494416699397) (lf 1044953872617766960) (lf 14026940557)) (node (lf 12550856883) (lf 138550008840236) (lf 12550856883) (lf 12550856883)) (node (lf 65427317907527) (lf 7600977394952135344186) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577781943) (lf 140752723689542) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550660251) (lf 1144014369366392839) (lf 1153049061915164752) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 102266795671606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876195) (lf 9372081008709192351820) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 990879888481452046) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 1135026961925505114) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 138553766936676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 1144040757645852758) (lf 811051) (lf 811051)) (node (lf 3350935) (lf 1153012774138593302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1812062219) (lf 3408249) (lf 8560081973902582349860) (lf 1812062219)) (node (lf 11068262641749675245580) (lf 113260301549646) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912858267791) (lf 8043618185729653817398) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 1022408385884373028) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 13825515598) (lf 8191246182614638837816) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 819749698234925100) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765696389844702937114) (lf 102262635135034) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2072701) (lf 17181925592) (lf 2072701) (lf 2072701))) (node (node (lf 14832378011) (lf 981896878013235276) (lf 14832378011) (lf 14832378011)) (node (lf 8523341883) (lf 119859250413626) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 9298140911126400680014) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1153035863346249742) (lf 3293461) (lf 3293461))) (node (node (lf 88255274378863047984037892) (lf 1144040757645852679) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399367) (lf 819754093999734836) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 9372081016405773746266) (lf 1663147) (lf 1663147)) (node (lf 3375437) (lf 1044953870872936470) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p31445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10648c152c78c7e19ba962c78f02ad1c163778704a5870a2c30051e5870e4a9a44ec4cb0a6213f2381c70323ca2272406c86d10194b061bf88f6a57f14c438c47098e121f4a95ec89b0ea60e7295dc2c905d54ae64549220a56f0bac426c84d10da1f1295ac26524ad4ace42588830f694ac6163833306294abe2fa8672a36746cc34552ad846e3a6a94bd29700b14aae02c929701394aa6031806705714a9e31e8730a07f18ec2c95023807600f481190470ad640fa952d1af0fc120be417889f107a152a42bc8571106202a951c86d10994a8631a85868eb721ec3ad8058a5034a0402c528380b24a0c0fe529f8d6218342ab82ff03e215bc381929d9096220c44a529b828201da3c1c88b0f054a260a4928890e7224c439868a8ebb1d7402c4779911a1de294cc059012e4a5e3b28758a52b03ac08f52938a4614942938d769b034a446e885291b014a46295852d1ad94a3e1f48494a51b0dfc5fa47cf91061f3a945c6b910eb220c43a868a8f83224c3e0476f91161dba8f8c6d509c647c42c34765911a1d92944c0e100ed4a1e0218785023d275e1db84d493ab275c4ea8076a50b01640ff92838f3a1d623aec75d021e218c3be52818eb621ec409527f84b20ae23cfc87b0f3d49f637c927b8dfa0e428c0d181073949e60a68076a4ef09941ad5275826a13928dbd1830d6646da939c35b24d2140a938c6fb0c8a10ac39b86990a19496637d85110a1e17cc92c526fa496144c30084d1099e09cc936c26f005549ae07181dd00e612fa934c7dd0fd220e2933c6f90db6190439852658dea0e0c42151aba35620ba931c0e103b920a64418828a4c31fa43ee485990da216292fc4ed22cd47be37a838323dd227644e87d30e371bc438d868506ad497641f854ca4b746bc44752598d321cda92bc6f506fa47ba92ac4cb0a4613ea929c0e50982494603a82c2a49f224c41f524d8d9e18d438c524b8bee1a7c289524987b2161a923d173248b09641a852438956123a920c42108b948fe2048076a47b125c2cd866c8f1f222c3c751e1a3c201628bdc6fd0bfe09d413b917aa477132c27247558eaa1ec291cc61d0cd9218631887188bcb21842f252378c7a1cba907c61f0856488a171c6fd0d460b84171920f0a2948d637e850f0d460d923a7c74f112148ce24d864ea3ff1bcc20a861323fd48c644f882e8e3f1bc438f522f8c721c7a916c63d0e6948ae44888930fc5201e8d5880690871b4c38e47518ea2210a90ec0fb025913c630a921d0e3113b6276807309e148a637e83890e6d489e05982b8857f096c15c42bb857e01b415d52258f620a12911c63f0c0110a6216842900551c06378870123ea488637886cf0c6a1c6a2c5c5590b1548062109200a43f1acc624521da3ea1c1a90dc7390e614866128824b0aed21763aa885d0bc9485e2b08565045920de3a88836a42b14cc20c86390de219e433e8719097a13ea909c89310614846218920f885e00aa906c427084600aa905c719097b12f44185209855a19328f9d1f31145481e2b18565005514d636885350e31200e4368802a40b05b40b8802aa40722444498866a40318ac8e651ff91421d3c418889d0eaa223c380867d09f547f631891fb8de21c6a8fcc2ad0c9d47de2af86bd0c4215da8fad1e5113947ce441885686970d2c2f251f190b221b441551ef859e0d5a8f6c60723d71bbc38047198de21c623ffc82f113e1ffa42dc14d06a11fd63fa885aa3d3127c32751e7905e479644f888ea3c703d408a422b809a08aa8f0c8630eb9477e1d483e6a3bb00ec12581e50421476e026824d0455476618f834e81ef03e407b86a4a3af0b5c194505ba0b60fcc83051d58072051403b458f8ac2163c30051d383ca083a82fc04f075e10841f25057a39a180437d8176a0a7414c82f83f120ad414e1fa83f920a547460f58278a39f0ff41ff845ca39b1bf41388600a39701341278076a393109430051c7809e100c03b51c5a0e2192483251c38ac21be436d86a4a383103433285ca8f3b22343ce51bd849646f28dfc14903b946f602681e5045d46ee026824d04611fd644587f48e131d544478708a3731bbc3e987db0eaa1d44447883709fa13fc33e91b78ba61c228dac40d00ed17462e88709111e1d543e9887106ae177c34545d18ba217543458357236721d444187d6a36301ac2774173898a138a0b7c16f02e600aa8d7c89f0fa546b68cd854aa357227c41e44bd8e9e228225bc4b700de12f28d4c499082610f28bcd1790a29464e2ab86b90c22464a8d3c82f098e0efc3aa881909a915d62af8574a34b1e1c43d8772a3470a9c14051a1854e0a128cfc6fb084a144a8cec6f10c72106438c868309f51f9e45483a10ea71d4c3f3519ba2fe20f28cac6b50c2a1c0a3eac6f1232a1d54447918f0faa1d3c450871d0e3e19e42e78702a31f0d6433f918ea33322848cbc8930fa9465637887d3113a0d64342871ca32707ec2b851918932152a8c7c35b0baa1c0a8c6c4090b95462e378882f10621d543a7888f11421c042e7871890bf1794450834b9126217a1a4c34b00e20d228c4c6a90c261c0a8c3c6cb230b1abc19d86e8a3071bcc26384faa3031f848bfc89f113945f630a8706a2f7144c8bcc4cf09a200aa8bbc6dd0e6d45d6294841307b211ca8b9c06b00e20b0a2e2c26515b9170e2e180750b89) (ReplayFast.packedGroup 6 0x4d5e1df860f26ab1adc26284d5103e206495188150ada138c9a9c59b26a30f4c2c8534f906e13f29a6d1f523d54d2e40e8898a6930cec888534787520f929a2d2ef09324d0e96c8898a68347ac99fd25b06b14cf630786b7098a4cae1df84d50876200c40f53118d521b2c988918307a620cc9958590a6771aac2659324a673190436d85990b2209442e6533784a208aa99ad21309f54cce35992eea6630f043ef8058a65f188435e8714a65b21ec3728825904a21f2995c7fd0b361b92994c87311414c9e41b8796a5fb188497e5325877e4c22991c08b016d4c863a7887ea63f053427b531d84ba171a98dc6ab0b3e1b9a98cc25d0b954976980925ca62f1ff441953158d524c0443f86e8a6271d643d68218a623132c8c1930f89c620a4419530d85920d62985c59f2437183c90d5309a4de463a983c8a12426463a982c61523d521c6124823b10e14c0e28c845ca603484c3a7888aa5ff0efc26286b709a94bf635e8574a5f7022c05c52f98bd61c5297bc415108946ae8d5854ca5eb15b4979c4d525e3207442752ef8c2647aa976d1e70e0921de24c8876a5431aa430992a125d7479c8f540bd81b602f2973c80d10694b663a8854aa557189c28e8714a543132c94fc41509f54a561e68460a513094c10a527784b6171a939c41909f549be26a92558fe620ca924c6ad0dc91c063098700a4370efc2b651f18c8a1cba405c80b1052138a246c5f30919479685a85852291427e84f858521f546de1d483e8a33b167c372518f882a460a8bec02f255545e6377929ea2eb1bec937489f8dea49ca278c6ef09e1227637785d091270124973442d802e10b2446c55923e1222e37791b691071bec8bc48818dde463a43dc6d5249121e6299919c90ef18dc8ba48718ab24b62436c6f923c921ae021929490c71564950485384b24a22425c6f11139212637a9276908b1bcc92a48438dde45f241dc6f9243520c6378884286b71bd41ad456d8aae15b2086c0310219161e2ac858683ff00cc0ff4201806608020fec03303f90f0e01a83c2878300d41e0409b805e026a04bc02f012d02660178098813b00bc04e411f8086047a08ec043023902ae02080aa815b010405640af808202ba10dc04504350876022821c8433011410c4221808a0882088c0310221087e022821e821f00c408743dd808e0f721edc04707b50f7e02383de8e3b1bc438e45898ab216223d9c8930f65206e449881a905b224c4244761913e1d821d3c89f074d1d7e44f875e904b227c4294815913e20923e5c89f0f950036431800c8fe3218c3f847ab90c61eaa3d0c8630f411da643187688eeb218c3ba47fb90c620523fcc8630ff51d2e43d874a8fdf21ec3f747a990f61ea23c3c87b0f0d1dee43d877a8fd321ec3fc47c98fd21f223ddc7e90f752086422882c903b21144104805908a20122f2c86d0bc9205e436886a83c7220c0f147fd910622023e1c8830f851fce441881c8fdb220c42547df8fbe1fca3f5c7df102d1ef63ef87fc8f5f20ec3de47ad90761eb23d1c83b0f451d2644687488f4b22343f64791911a1e423a3c88b0e8d1e6644587a48d1721e4345479790ee1a2a3b0c8710d150e9e3f583a684db1ebc13641e38f32078a3afc79703c501663b080588eb31d7c02c47578eb201623a6c75700b100363a6800c8e971d2c00647498e920032281c8a1112620c4281522f8de248ba1abc6f506ad0d7e37a835e86b31bd41ac435d8dea0d72383c6ef0e0d462637791888e431bc439044ff8de613fa281c6f30a0513ee37984fa89fb1bcc27e45018de614022b7c5570add15c62ab8570a54f1be4953503f8ac240fa968c4ab25a1224630e8890a45b1be491652378df248da938c53724e14ba6125822aa433157c90c51e38072478a8efc04f23bd4876025921c8a6b18e429a51d38496474a8e0c25d238108b6026822c845f01341174233809a08ca1f4c04f07d10fb602783ec87cf013c1f343e5809e0f921f5c04f07d51cce37c87328e631be439847358df21cd2397c6f90e5d1cde37c8736a2ef1be48bb4231809a08c2107c03b041d144637d85108a1f1bec28743658dfa0d9228ac6fb0a29143637d850c8a271bec28943b58ac60ed205dc049017516662b08598824f012c0934129809604a2096c04b025904ae025812a817b012405e40b7809202da05cc0490171029e01b80a6822b00e408a4125809604922bbc55f0aed15ee2af857a8b2f15842cb45958ac216522c9c5610b2516462b08590841b00ec106421580760852108c03b0421084e01d8212879700f41e543c9807a0f221e7c03d079d0f3601e83cc87a300f41e851958dde46522bcc55f0af115f62af857c8e2b1bdc38a52d78dde4b5a95cc03b2571492e37d924aa42f013490b47478e8e0032973c0b7011a023c30052e580b204343bc8758a5c7168419b911ca5c32fb41568ade87630fa42b183b10d494b7e352810525bb17e42fb8093240d4b6e19381c306554b6631a8588a5af1bcc37a8d16a5ab18440fd8280a237446c1cd906ea51f14b42958d74885b008c216928ea5a710b405a8092a5a318fc2108490a573017c00d8210a49f012c026832e912318fc25586728fbb1f743f492b88e131bbc38447d3a49e2242381c6ef0e051d563aa87d2a59f1ac430691eaa59b0bac14092cb8f8a1ede43687b6a593)) (q (ReplayFast.packedGroup 6 0x50c65e0852517413f067e0928581da504a7bcc7e1073d3d068ae864922e1168e01985a30b3a4a1248ac39b2212152488d47ef80ea01b425f4005a6ca191c06f80051e8201ec03f8f2503123d2a002c0df01b601bc21986471e2602747c48767089a1fbc7bc85cb1f1a0fe48be8005122a16741e14f4181be01bc219804101561dcc3b88765013a3d2c2268f41006a1d6c1fc85cb1e9950be0ff81fd0b3a0ccc10e542d87ea1d6aa15c0e5097e1dfe03a82c088af181c223c6b523d50cb622384570c010c96196869b06491dae3cc821a8633035418c41e98ef61dca080c1010d49015e0f4821080ab0154029805703fa1e8c3bf876b285304340038096a84f15cc1e6542581da043aa11c08d0175508623e83e4a83f001c04c541d81d6043c3bb878310d5505603d9414a8371d943b8541980d612e29efc10d27be047aa0ac0ad282a1dc2a0bc0f102b2047c3c38792a82b1d9404c541380fa025c0ac878f0ec502e604280d501711c6e35086970655179637a86810bca1f64452871a8d031a043439411a3f6503e8cc8356a81b10ac29c8514a52b094c108523f84aa083a8e7c2c706660baa385c7730f0e047a18fc03d247d0c6604280a685e7476431f84ab08420c64248861d239e1804245831f0ce2097420192950b920bcc04691b707d2118401480a504f10d8e26a881b10fd0bce02784210e160d8c1a482f30d821c9c1d852958c7e12ac21083190c3a122c18f867108060f8c2dc9295079a502e0ce845ca8132084443536d8a624db2a01c5271781500635b86b90d5631226d5c4cb098a36aa9ffc6cb0a46138a9fdc5cf23f54fc629190dca7df1d8443e527d859e22728e6c68506ad0c7e31f84ab08420c64248848b239e1874333825901b24fac8ec860127e209bc230831f239a476c393859327f50c7e31f84ab0842122c18f91b6a3b31bdc37c873e8633473c30e84ab0c7e0c6433891d9038a49f28ecc4ab0c7e108424784ab0c7e187418c867104b21cac8e7842123b20c7c9f7834e863f0c7c18d903ea3b3096439584210e7e1bdc30091d900de0ff415c828d08c14766210872b0e7e09649ff91d927df01ac8e6431988421874255863f04ba0c642478403280212ac210863f0632123c201872b0c3a0f8c2dc940327dd5016078811ca7db03140619034a4f7051417c83509f4b01fc056448781a2031c7ab4393806200d40198fa486331cac31f8487038a0c6493d85990dbe0e4a93dc31b07250c660e2872b239e12ac30e84210c7e0c628e7c4210c3a12ac31f85610abe473c12e85c90806123c24581c52809473e2b084ab0c3a108431f867104b249ec8e793eb038a122c8db93eca39f18fc255861d0ac21084247849127d21caca0191cea4f7502434885610842502c248872b0e7e1a8493d804f0d2e1a741d8527b884249ec8e7540b8ac2108406c80b7236e0214230540984b21084247848b27d61cac1b58390a80f3b6474c85851ded5016395825d0b92102422e873f24f7145c2a14319a4f609740e2872b0c02023405b839300de01ac06a831f063217241a884630d821a942828542a4fb036493e8892a80350042e454038a3a1cfa9f8c25927e14ff618e8141069d47ce8f98c770d76370a8f9c6ad0d5e3132385c08d070a02dc06a93fc8dc31b3c91091f310c50bce21083490d8246dc370857d05e61c2c39f540188421cac39f86bd27fe0d248db86e10afa0bcc38553ff863e4ffa8ecc34f23b24ffe18c870aa7fb46dc23053fb84b2108437c872b09224fac8db8461051a021430080b727d20e2c9fcc073069d46de1fe91b6a7ef1ff445151cd871e473415c53f583be07f29f9c297041d4fc614693eaa7df0f3422e470b8dee013c1d891b70e1611729f6c0a508c14fae06c82b8a7d3158c1f453e78e3e466c2a753e5898a135a9f1c13f02554f8608693df8ef21e129eec6430c011b5e16386d6a7974f2c9cb53db848647829ecc6a90e094f5e3599304a78b0b7c1c393c327894ee630793b8a7ab1da43be53d380d60b029e8c415087d4f3e363871ca79b184c38353cb8a9a205441e53c98d06176427d53c799e2126467153c58dba0e1c39853c38bea0d929e0c1fb0d7215ba9dfc6b30e094ef60fd82eaa777131c27e53b9877e15c29dbc6cd276b1aa49d9c3370dd110a62148600a76347ac8fa871ca75f188c9d6c6c10ae94eae2ee84faa753021401553a7827a0492105c20b0aed4e961fd92808daf156436b8874a7471ad438253a18ffa1ba29cfc761111d4e763ad8772a73701d49ccc07109ed13a61e984e8a72f131427253958996131c6ce5393859e0d628dcd1b906b14e463e4868aa71f10842a0538d849e08c29c5c59b0aed4e260a584f700de07729c3c149069d4e161f1802aa70701ac26042a1854218029c0c20b0c4a15f29bfc6b325de479c8c7537d884a4d8a9bdc16b26e94de63fe87d6a6ef131426a5375884a146428942d985b21a929b9c6b30e0a1f4c2a642e78fe61ff443a84d705ce1ba29b8c3fb04924a0694084a8a6df20dc453871ca6db1b1c354918aa6d71ac48f55359898e4d629b4c6b30da24d9e9ae854ca6cb1b6c320872ea6c718ac0528462a317462c27d85d30bb24d868f591f50e314d7e35d8874a6b31acc980918b09f622849ac535d907e20f43a7917f23d6173c38c535ba2fe13ec9acc5d90e31) (ReplayFast.packedGroup 6 0x15849f454ab889a10141e554a9856a09743374e4d9d1a39341748ebca94f10141e654a59d7a0e6c7534eb99d0615ac7564ea59cea3ae41cd8ea481bf037c25c54a384aa0842a50c6b90ad60baaa4fce7b1d7e0e6c754442d816a10b2a4ec24d045948de39c9236a93705a40b2802aa933191429e9176a92f18c436391fa84171b04105548f8a5634127aac043291e3d52a4ad1dd2912524e3128574a9230ea41e6548f808e3dec7c28143080213caa46c42b0921522e127822ea3c704f48f1548983ca08329ffc4cb27fd521e2cc93370b2152162be82570ae9520e251849f171941c63559070a903037407284608cc7198c32e8600a8ff012c02481d0a8fb05d4171817528f60d92171c6a305c551ee2ff827504ee220aa3cc38110620cdc9d088a2a8ef0e1c8bb53dd877e4f72a3ac6d323f540ce819887ca8e710942865471828613daa37c7750f2951b643e86e8a3171b44265918aa2f7132ca354677872e1ba233ac6770bce19d243dc55910f513a608b84e88a1704fc09345058d461414285917b06c951ae8f591e724e551a6322853d2451519e4179272a8cb4c149019208a8c71b2ca30d1eb28bf4c8437245a38486168a825d4410c95410681a904b072a4102a2ec3ff07d54cb631985590b424cb2a2dc1410255516699086e8a8af225c40b864a85c7145421882e2a57f1b4495f54558b521b92a29c8a30ffa1b92a28d261115247ea844c611067607ec844544f8b3a18bc904544d84a60ae2a25d06f0dc951263728825904a161aa23c0e5057151168fd85db06ad510e37394418ffa21a2a1fc2ad050150e619d92baa413182c90454358bbe0d5443954318b7218ec336542f86760b24439887f0dcd4e468e782c7272150ae9518834a7bb15b421d8805109d4e6612b8214a63310241e852e3858e1d82952c37f04ca50428e2c3b7087546c69399171906e22643835135866e0df495a90e9a54a0e7286cc6f90dba434e16b86a4a17309941ab50b586fa43d2416c82d10cd42562d490898ade41bc37350718b5215b2837c82d10fd419607181dca06745fc38c420b8c4a082a7eac6b323d53da6093838b02513d0617481fc8fdf0fa41f2905f27b903f609480ff01fa1a92233c1a7016d117e3f7874c88b7119c2f5845e8897116c2258600922b161410d47ef8f0604723d7c5ed0bfe118a3c6c6190b91124e360857c891b1ef43c64453891a124a159c6410e6d026e3ac87af05650016a18809b20de0014039807508a643a4156911b073244d41a8834f07161dae1b88a1488a7001403a806f0c8e0b02002c09b26ca191c002916708a613d47a0807100d650e2002c09b0c8e001487480e5058201c427a91668b47011401981df0b46086c3cc879b0e9a16ac0ff4005a862026c83781d703aa0abc156911b0c8e4d9498c9171000a1b749c6834921720b9417b8045212a077c0fe85a30ed61e6a229d3990b95026e3f7809b08a650c49b2864720d213d4038814d028608c42e590491faa40cc838830d16e216845b647ef8dba47c4399838b2051026e229809b055a0ac4157943103aa152448a87ef0dba00123f7d4310136114c2a489150736075415682b1055e4d943f74915922a4c7c8ab47ef8fde191c260906500e213d4888938d26323da2832c6470462172c2768f69886645a485a9165008a11542268f4922760fe48be47ef80da01ac27a834f2221001632391f1097e1fbc00284b688a7026ca1884531ed215242769156a053289c2948a2a9ed34714207906888a7114c205807500e6026ca188f690dba0d3c834839b22213da6206840b26ca47c45d3943517551e7e03a93f888a7103403a807326ca14a4515879f0e660e2c229479f80ea01cc36e8453869e4b8a04dc6470136127ca15809b08d24d9432383eb08a612fc07280db21a611c47b444538136127c23494310c8e419486c914103ae11c47bf80d901760b0415d902900f208d412d8253049a096413d8f45012e457c84490b122121e7c3b3409b8c8e026c21984a32856114c86c915727a613ba229d1b108a550ae03780750582436420590e0a36303942604453a1b213048d890e0813750c4323809b08a6152481451e5a3ca45a2814d029285601bc03a840b05824362a15c4ef00e201ac16090e721b211542605029a1c2455c77d902888a740f406e8452a053037437c82bb058250ac14680750c8a0cb4260409ba862191c04d80bf03ae40f4229c2c100ea01c427a9068813750c4323943b2052114c796809b1ec54f4e03893d2a37704740058218813701ec05687710eca026c13d82ba88a740a432385490df246eca0a8e451efe3e142298f88a3771be471d8f451e923d2c229c0e50816130425f844508a6191430084f5051645ca814d4310df2191c15d90291e5a38ec2a48f4505360a2ca15847b0c8a1802814c0d90c8e0b0412c824d04a6096c11a82bb04f650c404e8767237641c4814903320921e7e3cf87a903be50ba8ddc0d90c8e0b04038807503aa15248dd942b287b13bc8ab51bb805e03649b2864723e21b748dd82bb058209ec03a8071046a096c129809d09ea423c3b390b522d2077c3cf804503fe16ac3ad543b89da4382a1cc2c121d14df628c937ca86f100c1f5543189da50c2a1ac5a122d150ce2949166a86306548b252e396ce2f149718bc8974750c429185291745))) (q (q (ReplayFast.packedGroup 6 0xaa8e2d1c50ae95626ac4959307910ff61d583c8875315dc2bd83fd0752188c1e455ad8d961ba2ad5c59b03e215daad1d5a315c15676ace8c770666336aa27c5f30a29209641286e6905b18142ce944f105a4f02ad4c49708b5569e1568ae0ab4b096c16155a3855a2fbaacfd59f072a0e5c81b4ebb9d763adc3b050fba21a3f8c27090faab431684702559fa17a0e64821559d86760cdc606559b898e1402accc04b0092073aacad50d0aea100caca43b38766134a91ad2350bfe14422c6d4890b1a15daacbc5cb0aed5656a4285cb0ae9564eac48075081208342bb55918c160a12ac7c6f3098e21caac6c33b1815486690c918d8aee46342be558ba8821b92a3dc6ad265921560af958685c751ec171836489d71b642ac83d910aa1e5c188882109d556262be94850419561e16f838506c9561636386d11b3d51d61c09474a66b4afc2658531266a2282ac1d20910ba2192ac0c141024d55fe30686b10add55f62128510a4231a8c16e92110a2955eeabc949b0a1e14442688431005555e6267842f0a1950e63669438aaef1a8c28655758d561ac46e0557384ba1732ab8d4bb24d955be0fd956d84ca50faab5d1eb111e46bc1bf86d324ae176c9a65555911e176caaa556988060f92a21d4430c99559e0b08514aacb1eec44d534da69a47eaab1c2c92171558619a86cd0dcd21562ac885490bf1bc442f555b8c0e556a998c3f12661087611e821ca8f31b1ca3c51b18a4a46c2844c6b921110ec602783b0a3df1b4c8f755318d664ddaa47c6072a6150d6293948e8bc31784a1a46818bae1a02aafc52324b94c262639308a64b1adc992555d859e5572a3ac63128e953de09c94f6a953187ca5454158182505248ac23d12293d061208f40a6371b2498d43a78ab60e9a0f1c55d03c51d7e2ae875e852f037414b549384ae524aaa3c4832a8d52660a594dca7eb08dc9fa50718c0a41c243dc63710f550c630c9430a7e7094c9f953ed818e4fb2243c0d3090d21c6367887090d704c443548638d9e218a41dc63d107521b636e886ca9230364a114f5580823d52753c3fd2921035606a8ea6a8a30e2ca4c4407880e52b2159c6db05654e063609380a68f0ff49a352e983ca4ba28efc3fd23bd474e01d91d2a3df0e0ca2891eeaabb09941c1835690bf156442f9220aa7b0b74a9e555ba69a51d2aacc7db106e1402a1cc3370dcd49b63579438878b02942af842522ea1194300816502d20f14936555783b6076403b5555a35e0d5aaa9c4250a321442aa8d50d0b2150462e785d52821553e36f8598a4f3096493c429784a60a5c161554d881a19a412d85ccaa270f24a8983ccaa970dac15c554987fe11f41f554938812524aaa3c1c101794eb610693ad041d551603a806f057107fe0ef81fe8377036c24181bb25f5550e30f8670a647036499155418bea17fc24a553f81b602ea8dac25b236954f616d802aaa77039415e55398052083aa9bc0db09710b6631f84210c3a18020b3c6fd05b1058e0b38163240d54d6209843aaa671ba434184d4aa630ab49829203a406193aa97c3ff07cd46967d280f123492e9e3228641174d54b62a38510aa574a8c2b8532d8daa4cb2a94c61d04b619a418f845caa4f3e0c8a9846d2289549631d8590aa4714ec399552182b21e3c3bb551f834606c4288551d8eca5422a8dc6190aed5466038806d03b9040e1f2942507d104060818100aa2f01ec0608098aa2b01d427b55138c4615da148c2910c01544632384b6a34b469408e54938ae61722a10c3ff2841084610694930421543e20784f2aa1b0ea41fe83c8aa17033421c8098aa1301f404c550780f603040565505829a0d3aa81c6dd0e6554063228734a85b011ca165429801e005c03b541f8eca50a242ac87310aa162a3bdc81310221dec3b2941f02194cc602383a5266153fe12e85c8a84b190c2c94089826e5092043c08701121802a13c409284d522612594888ebb00c43ae54fd8c8a1cdaa7dc38b045553e635491ea89130eb41e74485890a122430054f781da0ba4086428980520f8c116427f84fe1754144421d808a0fd42c287590f5a0872a7ac3eb07da01bc01180ba840308dc0ef8200a9e7097412a8576a83b04c4a0e54f180d601bc27954ef897e12e4a76c61d08c946d607291b4a9d701fc055408b8116481aa74c04b009a1c6aa33c4c728cd539e3248e70a9cb018402e84f6a9c704c4075811ca9c31a5c35081ad034e0cbaa6fc76703aa1d6aa6ec40b09ed536e40b8834a99f157c2b08c6318ce168463252ada99e3b4c1fb8ee69cff39fc9568e8ca9b3199c2e154d7826e392aa6ac085016d534e064929580fa025a638c55f0aca4a520a3c14709ed31b66388c6c9cff090c11e8e7ea9a300d40198e84a99f0fec1fc8ecca507077c941411182221d5aa14c779285104463bc8110a99b11641e754cb806200d472454c981b20b02a63c2fb29453a9e04280ba9d37192404d4e919d223a9c11c8e9a9d23091c11e8e90a98b39cc77085491de94c76334931ca98701b40358350a98301cc03a835098e3167463854bf98ca167c63554bd8abe158412e85c900e60d42a51c55f0aca528aa5dd1af0f7d52e62b58e6c9caf011c0218e56a96f02cc24854b58e561d0aa59c55f0aca095c10852f58c1e0efc97a54b18a4652be26584fca95b157c2b183cca7d3) (ReplayFast.packedGroup 6 0x16a43a283750a3a2e5419d83771a99439698b96309a9b16a450f8ac928a20ab413295a9169e20d4b184d3da412285a57acaf506de2e0257ac3750a3a16a457a8d2f86762e5265dc14b03b92bd628e83750b520ddc15d8ac9055a436c57a90e4972b2e54a60962b2ae6458a598c74506ea14741a48d2f1a7a2cc465d8c010b520cec5ca4b318a3a57146a683771661353619b85a9172934f61a486ad098e34f46a6833b172a16a45b54d4d8d5a0d242638d3d16912e565ca910a9a7b0cdc75b8ace9a5f1d141ba83490a3a0dbc647d62d172f13b48854b95a22a2bd6a87840f2b9929e643e89e78d9a4b8a2d1c74515ea168c4f38d4514f22e546a686bd0c42308c64794511a5e58c44198b9713ad308e26386ad06fa0b3c19b8acf13ae177c2ee87d710660d7c18ac84502a6055418a4b9594f2131c3568557159e323ca288d2f2c6220cc3fe8b95172f0cec1ba8c28972b575c69e4acf8dea0b3c36693ef2765279e57a8b930e8a2e5435e8621159e1b741ba89e710fe2e5c61149e7898e1ab4909881b0f8213541db857d03e258c493689e698471ab437695db0676308a5cbc59b0b4215d4a868b97238b19042c84acf8e8a0ddc5674cc78c1655b2567cb612b8a2b3a5cac7450d5a0dd41bb8b95169a2b3c2b7c33b0add279e6109451147d168e2d18af517a247144f38cb3946651445d44b0d9496514461c49e78e8a279c35e862116de1ab41be82cf0d9a0cdc58689d702a6055441992f7062b131c356837d059e1b349d9887f10fa206cac787cb09b6135c2ad855d062a0c5c022928693cf279c66393250a4632ca4f3c4c70d5a0df416786cd066e4ecc586887f10fa054c0aa92131036563c3e592f709b6135c2ab855b0aba0c5c4f392878e9204c49434ba78a420aca2d1d63515ea168c251874505762b5c1568ba7145a514425b871321ad2e9eae28b688b471ab42518ebb0a4a148c29085a32b8a48245d38b672c7745dcb19c38b1455168e2518ebb0a4a131c3a28a1515a2514456583370b460dd456452098c5e16843649208ac5f1af4310857cabab14f415955cf8d5a57542d4963325461a0c44286e4a7431ff49d94ba5945e51445d245e1a32e1a1c1a545a38bc2168a586c4c727412bd6b1c8b772c721d1457a8d1314da2c34a288cf1238b12642928eba961b344c64183372b9e1af4310962e95eb58e45bf84a32c723aec2928af5144651445bc4af5ac6a58e42639633161a2bd4156874505761c4c1ba83492c5a42fa75dc82f231d2bd63a286210d7a105426384a30c121ab457a86cd066e4714389837510fa0d2475d8ae4961b128c3a28b0d19020ab43898375066e0d2485f910b220a45cca6e563986de1d12b1bc03d007615f2adfc52109f556bead795bea38b1ab44eb86ed10024712b19c6ad2c6558d61bb8744ac670efc97995d4ac631494964562f93ae20cc97b8d08a38b166c8e255cf8d5a346c64183bf0d9a1ba4689887f098e573a4ebc6ad0fe61ff437686e90b361a0c4eb53b38d9a4eca992c4c7264958b619d833717ed58aea60931eac5305845624ebb858e3aeaae0c4c52b81589e2128462ac4b166caed56238fe61352b10c6df064d587eaed961dac02135293ec3bf09a905c61be927c82db1a5c16f83852b0e05c4927816d240d586e0a09244ac3354342ba45d18dde0df416786d90ba1585e2fb86a4913b0b3c359889ca4230b6c90856158c861642b09d53d0d49584626287ce8d0f177c3438356ac1f10ac288489d898a2272b06c7470ec5582e29792c8ac13578485f5607806e00e40cf560587f61d6ab01c6930a2558062cd83b70ae957fe92d9304913b1b6444e55fd809a013c2cc55fb8bfe0a92af7d5ef121d1eae10c87ab0f1149f6366927cabf301d411655f78f0a1e440ab55f586760cdc60355f38d9a4ac2af0d5e1219157c60f2822cabdf18942bc4441806a00bc22055ed872a0e6c82753e1a7c20472af5c0ed0219136e018803509b557a62d086c90dcd579e3118578abcb0b7c1c393c328ed1f3e2ac87cea5e34bc42b855e38dea0b3c95a86d9236557861cb9038abbf04840a7539386fa4e4aaeec63b2a85217631b885cabb71ab4ae855a98c164a8c3db881720e20a1432983b7012a56a2ac5c26505024b2c9365209ab1648222cbc6df0b2d576628085e306b5575e35695acab9718ccae555d5877e41c2ae9c3cd08b5574636586e4ab9f206c26a49d793ae15d2ae6c0710b9942561db849708b915be30581fb0b5242542b78685256d572e24d864aab93166c37650e9a1d2558aae3c26124ad4e86ae395b48f9f1b5443a45a38fae168c92b47cd8c821b6c2c945e186fa4e841ce82b105921ab43e745a386fa4e841ce82b12b921b3416486f50d5a177c2f0868b27221f3443f87c90b45572616486ad06fa4e849c9839d0fae0ac43e7c7c30f9e1ff493685a385da042c2d155c78dea20cc41c887524c2177c1af53a18d9a0cec3f292b18d5a4e822d1c6cd2872168c95855c5855a44d2ae1c0a3013e02daadfc4932b7e15daae0c6cb09c956fe20483c8ab7b108423151c98c3a4722addc07100d60ae2919c633246556e6036806b069d5636ac68c7506663362ac6c3372b1956de1b285f50bfe1cdc34c8514ab6b131cada50958c0a4252adac4150a0156ce2f385f308b90eae1d583ceab6309641a755af840e)) (q (ReplayFast.packedGroup 6 0x5b4e9748592ada3125c255854b0a523662b67d21310894cfe3568873267d5b36023804309cd5b2e3f987fd2c3d5a36b4692ceac6f1884b1b56bd8b525af2b64c3bf2a695b1e44b88032a695b163aa8356a0df167c985906f24915a362cf968caa6b1264a9a56c3902e5af2b60c605288316a4a2a94412d79412e31785a120955afeb0e8832ad7b18cc24f864aad7718bc32556b980fe505ab46d3212491587631086bd0d5a1fcc3fe9232a7bf0edc2cd92fca097412c92447dfa46258c23c0c7df0f02043299fc76110fe2064919d61d24911f2e09887ca95b705840e447cb81d64f7a343c5210a95168e3049232862f4cfc3824315862a0b3c366837d066e5ac443e87cb062e21fc8cb86ad0d0e2b6c2d18357026609aca0b558f8692592218ad6b110fe484c19b86ad0d9a0b3cac7968d0bba0c52343c6ad0d0d5ade94e91eaad6b13b489756b38d5a1ba2b58c6ad27655abeadc91be81cf02cc07356ad8c7e123ab55c67d253d193e25186090c9d4d769ae854aa7f721fc43e874f22fe4feab54c4970a9510a631f8428ad4f149c9d855618d5e5582b52c6cd0dd15a1616786f50a4e131cb4254558d565152b0cc7fd0d0155ae31d9618a7432b7c1b88b5aa4cb49949d08bbd0d9a1aa4ab556a38a4e4a7a932d2650d5e4e841ba8b50a4cb0e0c16786cd0d021ff493283350dd149961ba96a52aba498445492652d464e842938c40ad4b0dd49d0837715d15a8e3668383059e177c26193a106ea557493088a924ca148413d96a30856595ab51cc2f2d462ba28c8c52d23214e8635683830d9a0b3c9d08680ad47099431c91eead4318e42998720a5f3143c288869325f155ae16783832ad55a7e2f585f30cdd5a7631d859485a315741688760ad37027c2138462ad3304f4094561f8d5a587aad7c6190d8256bab4bd41126995a568fa92cead27187c33756778c7659dab48c63b2ccd5a3e35693e4ad1b484c26385010bba563a9cfc557273e4b3a0e3c04b0092071a2c6c68d0b19586630c85b92c315a2e346883aac3358642ca53538826192c9a98472a7572254447887524624eaa275c63709d506ee0b0965e817302e40dd8462ad13050409456778c3259dab43c40d0971556e318955aad0b4994b2288a30bae21d2b41c26527ae496c1ab50718b52512c838530b8d5a4c2a95fc6c710c1212e42584bd257d591637987191146591445056818ac2170c78452b3a5664b52b0ac6df2c29587e262961eacff0b2417754bb859209940fd835d29760bbab3ec63b0dbe599ab00c4c50d5a1fcc3fe960109b121b639c886cac035804aed567b90ea20cc27d525589ae495427d5679a35e211ab3bc5b90cdd59d636e87310e6659ce3228540a8e71464a3956718c3e0a92b37c8950fe6135a9fdd3fb23d551168bf91af288905a60b484310a2959b62cf93c08b1718d42c5566bacce20cab34c64105661484b33c6cb098a20a43fe84e326a6576a8d9d1b32ac5599636e964eab2f0834ac9959689130314a7543ab8756122428a47d586fe1f52b31c6bd0aed597e215965eacc3186c39c8714a1c30e6c870565f8a7214422f2c6170bc95976acf90eeacb709f48e755afac6e56bab2cc7450e5d595e28681890a29593e399964f0e6d4ac695888a28bcb18e420985e4acab0cec87456538a6e53f2b28d1af2ac5593e31e874490bf18d442f5307a60e1c72aa8c3650d361cda2bac63b0ae9482e905918e8aeb16e4aa88574ac9b20dc8c7564b84b24e1ab24c4ed2221591e29992c8ac8b21d490993aaab9b18fc25586708bbf1bc42ef556ba82255aa343c4c50d0d47e630591f88d0f573437a91970d0d14c62989358ac8714c49b7884aac831b7c81f563f82d6554ab1ec6310c0e4d32b1ac6110ae11a2e1bf86c706760b2495886818fae1a022efc5df0d1621d49308681914651122efc5df0d0158b620494aca1cf0e6c87355f5849a0ae242ec55908322172ae6c87f2bad56f629d8cb28eff01bc3bf55b78a6e47c2a91c6dd0716548aad4c02904f155b60c88f38a8cf12cc1e653e1a4560e7a9c9c38b26c71b7439852e38dba0e2c95352878a760e240ba95b68d0f1a1c43951d78a7646ae0b09552a22b187425595bc86c71ab41b193b2a19300343ca4eb7895635362108460972f045c5cb4cbf895610849b14cb3871645da647c40507a1308e382932127652f6e895839921b52e5e19891d695b70cdc1be8adb27652cc60e3872b03912bd629291ab2c612b6e4448753073d275e075813127c1168e9c9937927650a5e3a285a30c4e14741ba8af515b61af41bb836f16620a5c5e8833b13ae20ccb188cb2852f1ab462d84c714962c341c585252c6220cc91887f313ae20f426a854b0a9a0edc24b8397073615f422d829721912cc635683492bea2cc45cb8d13197e2ccc9d9937925692e5e35686f3098e3adc53c8b6e9663316c6038c2318312b6e1ba8b3106ee0dbc5ab8bd1170a2b6c6598bdb2c6207ec41987c324d92cc61ba851d2bea0d245cb4af58e8a189c1ba851d15ea1af41bb836f1662323c15682bb09da436a647cad71a5e2b44a288a14974b03ac9f04b3186922cc419d8b9694f329e49d94b3196622e9460095c515d92e966118b4896630d246474af596622bd45e78ba51a5f127c5cac52528cd2bd63a28b3115ea0dd428e85a9172a34bc1ba8b54972b) (q (ReplayFast.packedGroup 6 0x1c742ed91cc952f2eec6f0873b0c7a2a5c5e995bd14692a5e6f08bd3152e1a4c5d5972514692a5e1e1973b1bc22a5c5e992cf111e46bc44b88030e7618f430686912d922e645b895c723912a5e6f08693152e2ab46798d152e4a29ba556cde10d1a32046be9469155932060b5868d0e7618f464086932d2a10ac54556958a2a14dc54555c38a6e10ac672c16b0a292a5e54b8de107865cec30692cf112e200cb6483671a2a29bc8eb8ce4952f378439d863d0d1a36a467f8c81152d37866f0973b0786183435391eb111e48c4b188bba9bc3378451a527da59e44de44a87f31c33131c93e4de197765cec5d594510d4e131c6f08bc90ba22dc26f0d73b07861a345d592cf28d20b943538d0b0a46557c0ea97529b774c946724d9f8956108431f92d10916570c7538eb69b230edc75b4abd876e4dda553c16126e926e627690008e772a9c39d8dbb0c6226e4ac283c30d7e3704b4a91fa93732a9c39d8dbb0c62367c6d489b913761afc6e0837b152e2af41bf8cfe957b0f0c30686a728fa561429093608e77364455e85210d2651cc55e8aa70a5637841e18aa70e2e1afc39d8abd0a56386429086c12e9634c425b8a8b077e128c89b816107555d2e349842b0a2a058455057498b3a2ae270ccaa70a5a2af6b9d83c3157a18147ea8aa7157a18c4447917f0e3237d63688bc89b23367c5e94abd87861afc70c860d154e3f54447917f157a364429a8de0957b2a9c38b86bf0e76367c6fa84ed22ce14e455e4d9fae922a9cb9d86a72316367aba4d73b154e14c45e456858da65a12298c6d10a615cee35f8bf0a70b18c438f4aa7954e28d2988c4c728d5344624f93431fa9341e28c973a995f5adc90d4aa7954e2fca5dac59d2d752a9e1e186bf0d4e1a343a28aa717ba2ed46c88dbb1c3214945efc4c70c1a51aa54ec4c715392f7629e91f0976b1afc5f880050a7a14841e192cf111e48c45dd92c917552a9e3a28beb17a614ec0024a9d8a4a51aa542c6430452124424580b5270929ae535873687870f0c3608bdc94eb14dc50d43c38d820f0c5da4a6b82c2513a1e1cbdf277e1a9c1e186c717be22543fe86e9111e45fc3608a6b0a562f0a535c6c726ce0e5c38e4a1b885614523c0c6a70d1a4c44b3385d3112a47aa1e1d7590d820f0c3c08a1b0a6e14f45534a1b8f0214841e18bdf2e925d6432086c10d1a286c6e396672e09286e29086410d4e1a3429d8a9d150a599c9a28841112a29d42a59305092e4df450d488b8c0e3f523c0c6c1145e5d24bac86410d8232cc3c0831516d51e061e1836717be5d24bac86410d8229ac68843c386ce5d24bac864117be1b043c083c32abe2a746598d07062a32ba1e1cbdf277e2f7c36082e50d4e0f0c2918a9d112a1ff4bac97490f0219043608cb32e951e065ef82e50d4e148492e87810787223c91883c28f034efc5ef43c3898e4c0444593bb231e13ec41f8895083a152c3f984d509ae0fdc07681370f020f0abacc6c117c1162e02380450b155d5e2909472aeab00c401a84dc99c321fc3a793be990314ec9144a6b94d656f48eb8c8119c25ac499093329a231b041b38d10aea7131c44a888f0fe648c426b93bb230603b40868083258b4b143bb47f18efa1fc41e1574997be1b04ba48bd917c21b2431a975106ce2e02ba8c37f23f65d3e8fa93beae9b5ac41c093faae931b045ec8bdf0d821afc34686c92e925d34ba8964eae9b1484ba8974d06624c54ba75751871628baba6c6950d1a0ca408b974d2e9f2f3c29d8a2eae9b148498088272b822f0aba4c6c12e9222543fe974bad622daaba4c6a70e0a2f7aba3c6c90c0e1684a305745acd658c2ba1d5bb24c52f7e36086bf17bd2e5e353868d10521ff42728b970dd15d0631c85330e315cce20c9732ae7f18cc5d7573d8932104c99e53678d661b1c9b3573b885614dc28652eb8c261a0c33c92eb253d5ce641f883d242645fcb5186830e395cde2368ff8ae6b0cec35786e6ae6718e499a5731893214a42a5572f8a561b44430572d883a5cae20f800cae531ce4b93c4ed22c95c960b0940cae4714a4b90c49f0c0e152c3e991eaaccb0e2cb32571fa5da5beab8ec38b2a055c6e3638718a6b3149c9ac5719858e1aec43957178a4e482ab8ac4c709ad5c4e33886750c361cfab88c24d2b5707ac1155283846e4a0a8ddc7870f5246eaab0c07b0155473e35787c30ffa473cad59560ae1f57cc626570d873243d2b85c61d2e131cfc3375707898e1352af9d5f32dea0dbc5c555f3866e2fd4af99705912a4efab81c8950ffa5ac2b80c42109561172b7fc0d125014c9e37992f709964c9a006c00d0f2a055ab7ec4ab0c7e48e2b7dc4cb0a5e49cab7cd57f253a4b3a91ec5290a9648f437256f7a52e534ab7ad265062a2efab79c59b2ac157feaff92b4ade3132c2e856efa3ee52242c956ed8d524ecc43f96eba32e1d3c92b85d523d55ba699092ceacdb1844b3656818abe5a0242ec6f310b9472637d91c8a317149c8c553b98d6e4ee22c5c6cf0b153ade30e8eb682db17e40b6521b8d6e486aabac6b72ae94f0630893c085cf1abc17356e78b36167c2c88e16adcb01b42e652b78c224f040fd92b6adc7187433756e197962f9c1ec8bacadbf183cb6451c58db64712b6ec4ab09155b6e4199630adb30d2488843a9a5d20ea2b6bc1eb04655b562d0859f18c9) (ReplayFast.packedGroup 6 0x374232ec4c90e7620141e1860d1faa22643a882fd112e4a8c90d86a7112a1fccbaa87fd0dda55fc120856d076e0ef4372868309ae27f46c7861d0d7e1cfc348868f22de197430084450cd9197617e86bf0e7e20148b78d5909921a9c1e1860d1faa225c95189fd0c3a15b41db85f30cba36460ce84609ab3132439d86a7100a0bf41e1860d1faa22543fe86e513fa187435f873f0d92576c44c87510cee35642a984970ce618ec6ef4d598e7620141e1860d1faa0bf435388950ffa35643764d8f8d7e1cfc30e82fd0d8217fc6c7845d22de125caa690e70aa5363e2ff86bf0e7e32bc30e813905fa067423084970aa63564a4886691eaa3d347c6951701924a5a6acc6bf0e7e352627690e0995f1874255842128163ada402c4c90cee1afc4028dff05fa0f0c35384c725ea357c30e8d59110a21fc3db921310363524b1884d51b3218fc65783b72e0132be33b86bf06ce349c0528b4704ca0f0c30880950c3a11548d08cae9ab31afc39d867705fa576c6f44d49898e484c40d963109aa36446cc48058d261afc1e1867705fa1cec40284c90d4e37a4aed887f110e206c3a89377076e5b44212861d260532be35f8ac18e7e19ca402cd5f2e4a183c90d83bf1b32213c402953493fb0f0c30682fd0cee1cec3538caf1a52355ca7c86c928bd13262648677179913261e186bf0e7619dc17e95db10fe1d3c26486051faa2fd2264cc811c350bf639d83c30b5219dc17e8d49099235646df95311bc5270620a88451b450bf626483c31a921cec2cf867705fa355c6dc95311bbd0bf635f873f0d821a3431d859b0b223a9c1e184ed227615ac17e908e8d0f17fc22e44dd8c3a1a4434784ab05b23adc33881eb010e0a3413c44c987861cec2d4867717de13241e18d490c1a1cec2cf859b0cee1afc26e8df31b723f5444792312c625a546c744dd8d1a18ecafe859b207e18742648d490cee1afc39f970b2dfa19b41268497096612d45eb84dd138201dc1b895ba89bb0f0c64088990ea21a1c69b44c98d2651cc1e18d490c1a1cec2cf8677158236e47ea88990ea222543fe87f3233e16a4708861d13fa27fc21285b10b5e0b9435385210a96125c06891cd0a0e11741db953309aa137409d84c925c9467e39d83c30cee167c5608db91a9218343498fd511321d44bab854c958319dc39d83c30b521a342cd8ac10b2218ec5f74ac18e760f0c2d486770d26467c56053118d9605ca560d37502c22b028cfc6c11d4e109430e93030d2614642558425233e14340b085469a931afc39f8d48a47b349c18a8cdc9a931cec33b86bf1b8a0f0c2d48e1b0b3e385c31d859b1a9237fc91e8d990a4a58c499292311a5220f430e96a90cd948f6b7e8de91abe148c99d4d498cee1afc3498d491b325c945634d498e7619dc35f868d078634ec2d48e1b0b3e385c1e9868d0c7619dc35f8dc50e760f0c3538de90d96131429484e31a9220a440a8d29108221f430e923c9a931b2c9ab4d4181b257d269dc59f0b52386c70b863b2dcd34de35f873f2526497a694c6770f022e7253ec73b0d964fda3c0cb8f078629f430686410e761a9c69b8d3b144a32cca28852126221e046944d3b878629f496788950ffa1cecb588b609a6f0f0c53e873b190222543fe96b116c21a341e1873b14fa320444a8a250c8232ccade85212cce34ea53ec3670e761afc69b8ce7062a324c6a0838b14f9350639d86bf1a6e1a341b38ce7062a324c32082b30a425d946a48a7d28a23504ba28d32aecb0acc35f853b14f95d8e27397598b360f4c8e25703ae064b3a33bd7590cee14ac51557598cee14b4bb1975917415d8e2958676aec314b42958cec90c7167c43157598d265c94bac575f8c861b04349868d07c60ed498c8590aebb228c3fe9248aeb70dfc9a65531877e4ccc9a59530aeb319dc29594030ced525e090832aa893167ca2453678c1a16a496786310d8e225c44a888f102e1ff48bf864d0dce0e54a4b4dfd8c7e122a33bc73b26ce19dc1e18dfd06ce2deaba9c28701960a0233bc73b26ce0f0c30686c70d4e5d4c38e8fd5112a1ff433b575387864d9c30688a10e9e3f529b3d7590d1a1afc1e1873b2e765d4c1bf93cf11462f2cb3392bf26cd5d6635f8be70e765d4c1bf93cf11461ff436383c30d4e4672ba9c6bf06ce2e229add23126b512f6b1884bd2e815d2e3499724ae771afc5de4dfd8d8e37f29fbd3f70e755b2635f8a7ca7ef13145cb53518c764d426fed2cf111e45fc6fe4cbfadfa44544488cbf01ba0afa95fc6c7257e4fdca2a56958e7e5bf29b3c63b17d919de363867726cd58a635f8a369bfb0dfc38e4de1870220c239dca352e760f0c39d92cf111e46bc8bf8de1155a37f2ae3d18b17912ab61bf8aac9bfb0d9c5c34de18e761a4c296852717a65c945d54a978da2342a39dca970e760dc45a24c818c1a3f5239dd73b152e370c1e1860d1faa1cec54b8c811aba370c1e1973b0c1a1afc348868f112e223c3db92311bc20edcae38dfd2c62365c16c8eb704c2025414282a70e7e2242ae3d5c71bc20edc44792310e762a5c6408d5d2d2a58a46fe569582a218746e196312b36365c20884ab1d6e061c22e55c7952e32046ae91cd8d264dd26f0ca970d4e370c44a87f326ee379a640d73b152e370c1e1860d0d4e1a4c421927d112e37f440196c91b2e5c945624aad8e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x29f42bf80b90e76059419484dd07861b0435f95311a86190464088952cce148433b8a8294fb1374554873b02ca13741e186bf13fa2aba05cc3c30e76059419480b905ca1a9c264c4c50d9614a464088952e061fcc41487fd09ae4e5c3748139174902e6234873b02ca0ca426e83c30d821afc35386930d1a132455f84ed0a522abc55d969110825cc453e861d084a51cc9ba85190172152c7c0849708da11747539142957f0f0c39d83290d96137435f96c1157d29f635f8d291aa91376563873b02ca0ca417e83c30d821afc353868d163e54c453e8d8f0c8a51a45ee853d09da1d1464089fd112a1fcc3fe93772bb60edc2cd9703172e343465e84dd0b25363e53e8b1f158e0ca40b2873b07860b9464088950fe65a3c3fe95d7027220a426286cb2e0635645d284e49ab3148c2948c9a94fb0bf435f868d0716593c17e838b163e0ca40b283c30a4229f444a8c80963f2b1c39d816506520bf436086bf0d1a13b46ac863d163e51a4a28853d172e345c18a8cc2972f148c8b0851f0c3a1084255848b1d4e195a58fcac70e760ca41e186bf0d4e2c7c5cb8df1099235fa5cbcb1f0652059439d83c30d7e1a9c5cb831506ce2e0c2648cf4972f363c58f86bf06522b1c6b18165098a1cec36582fd07861a9c264963119a220cc1c58b969b1f2c7c35f8329158e358c0b284c50e761b2c17e83c305ca1a9c6c68c9f0b3e0e2cae88a7d10fe21f4420881b102a1534b4784e503aa2e9258fc6bf06522b1c6b182fd1ab218f43238165098a1cec36583c30d1a5a443da88331082363cb18933b09f6152c2a68d331342267c2f185d30822125c06881d50c3a4d541db83bd08c24a0404a80a5163e0aa41424d8f8d7e2b1c5ea4d638a4614a46bf4d59958e1cec19486cb02ca0bf41e186bf0d4e1a343a28bdd1b1e364c6ac8df71ac61494320966a9b1f1814a208bac801b020c0064d639b2658c46fb4ac785fa1a549438ac69ab3383c2648d92958f0bf429d8d590c8a2b1c35f8d630e8a548a6b1c73b065205941e186bf09da1d14a198d8e9ab32b1c17e853b0d7e1a34b2c4ac785fa14ec346873b02ca0ca41e186c10d7e1a9c349863d196613b4b928d8f0a5213246b1973d02ca1cec3498ac717060c54a398c8c958f0bf431e86910d1a2b1c2cc8d590f01358e1e98ea71ac5363e5b183151adf5c0c67a4d638d9644e40b98827102a1d3c43e8c812bb6166c2b596b1211a5b4c6684d5983d647226a1c2fd0f02350a690c4212db933ee87296b086530f0c67d8165190222543fe83290e761a9c9d98b669a1b34a46464caf995e32da66accd5062a348267dc6bf179532be18a8d0c994f01149414329994e0ca439d816505fa0f0c5159451195e183464089fd112e205c67d853b178133ee8bb82b30c7a35bcb5e8dda995f329c19482fd0d7e1a346e7853b2c9d329eb1982fc929b0ef42d7856c89d318f491c432982ca0bf439d83c30d7e1a3419485210a4a253415994fd17be13a44fe8d6e97bf2a344fe8a86929b0bf419485210a4a1afc1c5894d15452a462cf8aba929b059439d82fd07861b0435f86a70d1a27f493e894d144e19de33b91f0929b34a453b46779b3e1d12194c16507861afc35383290cee059439d83c305ca1a9c54884e912992a4626387f309aa0ef426b87fd264a1834967925d2602223c09b883f10ce48c42a593bb09f6034407685d9021a1df43fd84a90b5219341cd86ec929b1afc551467782ca0f0c35f8833112a58c46408aa309d30bf435f94511ae90ca65ef8bca82cb2ec435f82fd0d1a13a4194838b2c9e1484b9d83c30e76059496788950d96132c5cb4329ae760f0c39d92cf112a1ff41b386a706524ecc63d43298e760ca436686cb19410ca6b9d83c30e76059496788990ea2223c91888950ffa20a46ac860d0dde1a9c33b852309964bdcb7d94630652152c2a686e92d9a49d42d785b1129a5bfa33bd73b0e765bb465044e982ca0f0cb9d82fd0e761a9c54792cf112a20a4306946327fe166c2cf83d3238a2a4a194c8950ffa20a436684cb24761ba418293aa82cb19dc6ac82fd0d7e28a427481650c7a0ca2274c67705fa0594ade8b6486532a543a29523194d059633b873b2e7605946ac82fd07861a9c34a868d1b4e2a446b18ca30c7a0e2c65992cf1b36148444a86cb099220a43fe86e90dca3694198859b065213a48e2467786ce19dc5bd4a67a89e1cda33bc73b2dda5cea0b2cd5905fa1afc3468165195e369a0b2ca6717665cec1e182fd0d261a34b29853708560dec28a81510cee2b4c349842b05fa14dc28a816502d25cec1e192cf111e46bc0a8868d2ca65c941bd86450d22187c82b826106b5299e1b3869319f65c945334d59ae760f0c96786a707861cec2d488950ffa57445d84d37ad86225a657c7452b6d19de424925b259d132636583d90c6e512217ec6770d7e13246e2873b0786183417e86a728c6368a563c63b290d132626486770d7e2b1c1e18c810e760bf444a87fd2bb6132433b8aa493fb1b24b464805a4364a8c44292490d064bd2347c1e704f119761db86579b221172264c68f09921cec353880505fa0f0c3068fd5112a1ff43728897254655fc37687f30d06135c4fe861d0d2222643a8921b2eaa576c120856d076e0ef46c78d590cba195c3008411195e472444792311b7e56fc69b4dbf8cee) (ReplayFast.packedGroup 6 0x47ec63894e90d2e1a84348816306f2137417f81810226065c96e8d4123e20c9a0b1d2a923f631c4a74927d0bf2157c2b0836702c6561c8f182b927d601bc06e92dd01ea17241b051e384b6478c1b0ce4d14a1058ea7486970d420d840b1832700c657d293ac5610aca49d4a4e92f8a607063417f52f9a4ea47ec638927d0d2e1a8419381a925f247ec0d480e12a960e4297cc25b07220d9c0c68e4d16b94af61b28378a4eb1cfc87386970bde1a842f4867301c64af493a832b027e457295ec6970d420c9c93ac5ef0abe17a42b086730cde103412885c898e3439c95e8c71296649d295ed0e70bde157c2f4856521c20dc417097089d033a042b58e9ea53b03848ae52978ac21594a4e527da4fa4a1e2af8be0a4fb158493e8be8a1cb53a434b86a1056a0a6490b90e5064d49f693e873f21ce166c2f485ef0cda167c2b0855f0ac6379c8708e8f0ad63b5420283cb236e12ac76f83d91b2d49f6873859b24eb17a42f79708a4e32d142cf8b3ea4b71014a5652438d2e1a8434e85610d220ffc1d85239a57a4b3a8fdc5610aca527438d51f1837e0e428e6d4b91ccd46860c5817925b9467e36a9326a1cb1a5c2fc86a10bd20a948ce82b506560e448728123824606fc96e519d8bf217a415282b5242d45be1748e888adb5adc2b650e78e86157c2b085c30e7b1cf48738f089d53064c22e4e3b9d1e3aa413e8e3aa2bb06a40ee4e4f9d1e3afc1748e4ea29b157c2b0806f00da171a873c56121cd44e6389850ca24f529473c50e7a1ce16a42ce8e14a1cf157c2b095a11c15439634b86a10ac21594116832719020e42870c55f0aca0a54846c253041d3d3673c94e71cd538460fd8b408e7b157c2b0873d0b86384239ecf4d0e7a1d04172855f1c0e15941bb8b41042607ec741833b17d53d5613282c907360e5cb6292d49e9b31cc7aa8e1106ea1d02708c55f1c0e15847a68e109eab157c2b085c28e7b1cf47aa506f85921ae413281fb25aa4b2c17550579d1615ac7684f8d8bee157c2f48563080a3e2e23183ce9eff39b47178e63019204dcb7b473d8abe381c2b08e1117d6167c39e837706ea491a7aac55f1c0e158470885c317d6167c2af8e070bf217a47aa94a318e63a340fd8b41054a06747804f5586ea1cf639e9680811703ec0454f4d97d6167c7844e1b881a2a42707cc7718d2167c6374df78bda17d43374df381c249fa6e8c61529f136fe836915b0a9245b26d3c2ad1231369636385270d5a4d6ca364d9389964db26c8c6130d521684a2b92ee9b1f3dfc23891409adf1aa4ba34d55a2ba45342368f8a974b10ac5d24d438c8a108424a4d338c7e013c0248421248534b6364919c99cb18e4b8d4c838c821b6cafe4a898c7e17ac23c866c94d71004205848a933314ac2938dca92df1b24837470f93362664015416f82de2fbc1dac52b178d05be0b78a3307122e120b7c16f076a1c3c2948a9e8e1f2a2429094fd08561a6467243b594da05be2908d3314d6148453382b3170625bc4b68d330df61a3436286970dba34246418beb0a5234b467887230e8a49c4215940d0a2e1c3c67e8ce30c02131483783631a360edc2be9595076a079c0b74d338a42299c34c94fd1a1214a46784a6782ea4a1c34d86a314cd34b639987350d3217cc3228515151205d46784d2981ea4e9a686c4690a52126425b91529a0f0df48964ce786fe558a65ec6450e8a1cd2640c327036a0caa5efc4cb09d52e963228494972f16e4b31487b8b3621ea58fc67f23d510c605c86fb0bee10c4b094ac78df6585c28a45df898a1b442ef4abf8d9e1c8255dc2292a9d2aa628d92f890bb131c9af47cf8c16560a1aac4cb0dea1f3c1aa885c8e131c241ae4a918ac2157c2e44a83a6664a749dc47038e062a0c33f940e950747ec33c870294fb183c9b54a77906e229c41c9261155929a62cc8593075e55a2170c257041d09d6170827506c9295e27f84fd0bb21a0c390494d8e224e2c32648d7a6de13fa3c0c6470e851cee34486830cfa1afe1bf94112d2e55548f54677884a145ca8f44dd817200ec01c82fe891b12b4a5b43c394d20c5452b43a98a92449a0b2c6db0c8205948e243298e26436a0b2c3a90b2502e635383c30e760ca40b286cb098a02e437984dd0c1a4b3c9cf8897112a223c95187f310521ff4918894d09aa135c37486e52c160ee407781390b3e148c182c4e324760f74182848d0239137626e962885fb0c5453040b9817219dc0b28329098a137417e83c30d7e1a9c349868d14fa2a0c55486450a6e10ac28a8a772bfa1e04baf953125ea166c2c988d714c208a4a4d4a778e76059419484c509ba0f0c35f86a714ee2aec54892f495771374b644a778d961834a9891eb112a1ff4372859f14ed2aa6541873b02ca0ca436583c30d7e1a9c5548abb2a6227f46964abb9b1a34cc2cf944b26152aa60b2832909ba0bf41e186bf0f0254c45464a838e76059419484dd05fa0f0c35f86930d1a341c5418a8d0c82320444a97572ccd2a0e39d816505fa1a4c35f84dd1a0e2f7c1e14a7d8e76059426e82fd07861afc3498a7d1506341c5ef4a8394fa1cec0b2831506521cec365816507861afc1b38b8313fa41bc6734a7d8e76059418a8329098a0bf41e186bf0d2629f43c083bf06c529f6683937b1add1b0636586e90dca0c14bb1467789ba1afc557868d05fa)) (q (ReplayFast.packedGroup 6 0x11474294d103be4c4a092cb01043600e411d80450bee17e42af856506020c341838e551d82012c07a8d29240e04940df81b5012639b471f8e6327e604ec66694eb29a24e72580cb011da9333606180c91c7e38bc0df8085017e02da10dd0e11c923a1417481df0272532c11d8045042e3b54580874d25061e6413d821b1c0e3b4c2c28ecb27d210047674b018abe15841f787d119ae3b4a3e8c3ef07ea1e6e9f48eca8e3703ac97243418abe1584a6c8ed4842f08ec7418e8503be393474f871b042e39b43cc8b0104323954183813f253a3b0210bc71b1cda085c71f80c10f150496180830d060e3954760813f0352049210bc71b1cda1e6c7418e8503be085c13d8f411aa1085e38d8e6d0f36085c3e88e831d0a014411d8ccd1d820c1c1a082e91aa306347244ccd835a5d0a38dc0d101923b547668e2f0cd60a6415d42179d063a1405f821706760cdc6a8871b27ea39541558e9f199a39b41cb80c301923b0471f8e2f037e5352666c0bf06621a5c350813f1d4a38fc0638ecd199a45741934ea5827e3a360d392629d07438474f8e4d819e032c3d6ce6d0f170644717471b8662085c08b871b066e0cec11d8e851aa2077c9fa821904f60aac3d68e9f0f1639347368ccd1d9a03347178e83018e38fa741c5f70bd23aa418c4ccd8abe1584aa68ed30b3e16a476a866b1999393606494e31c5e065c7244cd784b6199c2e34cd3826e0432665c80904f6025a638c39b1d3d2c0611d830d04312ade0ae92068e7b0e045af4555807246821b4c59f0b3a2faa091c12306f62adc51c41238aaa17a434883691602527c09181950e29048e2aa81231d060da4580949f0abe332c350869119ba1cf42cd8ebf259e225c951957f03e24c0cace4b0186d2048c2af8e83199643847648e8f1d560e3a1b4c1230ac23a0c669855f19960da42cd8e4d19ba18349678897102e2c0415386671dbe335a580c5f90bd2048c2af8e831996393466e83690b364b3c44b92a32afe07c458082a50aaa06440ce8ea49603048c2af8e831996393466e83690b364b3c44b92a32afe07c42aa86a10d222c0470393c1181a0bfc0c68c709c9b0da41bb8e8302462c042cd856119a6157c6658cdb0d9242247264e078cce415a1b4c1230ac23a0c669855f19960da42cf8cda86d3048c741855f19963b1c7038cdd06ee2c041b48e8d03f639361ba8c0c86d30ddc2af856504260da41c74e0782463a0c2af8ccb259e225c951957f03e2381c091855f1996155435086911c9a45e46064eab86ce0dac58081fb181909362b08565049a08ba39ec5ef0bd219bc39e4e839d563c041b38e829e030dac755cf0117ea157c5f086b1024615541c78b8b1d560ccc5ae95ff06e22b82780c37506ee3a0e2aa855f0aca084c7808e83211a2f840fd8ae0a11b5c3c63b5057a29a5692780c1232b393b7e317864c9d7b48f46e24e819d023b5a733ce671cdd15562aa81230f3e52b275ccef707f63b82745c55f0ac652aa740cee70b0a3a5a734c55f0ac614641e74e679cd2161473c4e119c223c2272fc0732959354674282011d2515562aa8d510e7d39762b085652915354609183750691155677d814d1aa2155409185ef0bd256c43374e119d3a161476f4e0f829a54541a74e0783363c026a8cd511bdb0bdca514d518e8635426c3cf091daa15ac7474d57a39a39e26a8c5550abe3c2476a8e8f0ad62f82640ce071c2231ca59dc55f0ac2103498e4b27835a46fa55bc1230bf21a842b28563124a2dd4493837d171648141b245558ac2048c12e855f27f217220b1d3c12cf2558a091c16321ce17a4348855502461c540ca8ab6824715540918b271676103ca87807115212cee0b187131de12c9e2f785e921ce19c477b840b09ee05340a591268aab048c0b1837721ce17dc2af85e910121554333866b1aa22d1459d8b270d5620146408b169aa33a342af83751aa2382c0fd8c769aa3157c6a88c6906763bdcb158ebc9aa307ec35585f70bd231344028c2d19033bdc20386568aab048c0b185e90d221c5428e85549583103c0b6455582c617a434887150a36158c2af83cf02c60ddc2b0837506de47cc76a85551b6a370c6dc8b27158231322aac5610aaa0efc6ae8b171aae30b4560c6c9211115562aa855f0ac238147058ded1a3e31a436486f3098e0b249f79248956f17bc2f4866f0ce6527c1e5c25d1c3505b612d8a908247048c0ce84ed1de1048e0b18377079605b415c816307961a5c350805f00ce096412691fb064e0dbc1c88c81024520262af856521190f2e2cd816321ce17bc2f4866f250e1c4c2b0816306ee49c42af856506ea383c10981fb1d1505b60b1837721ce17bc2aa855f0bd21584037806d00c617245608e5d0ce212d407184b10796381459d8d511b0e185c31b8413156e05b468f86f504ca0d2c40488771bb10f2e2af856300de0f2c2b2837700da083c8e68e8107363ae41ba94c29cbb01bc2b0855f00da17242b2816306ee083c87385ef0bd203943369287295a1c4c82b4ac180de15842af806d0b9253c477b41638e7e058c93e8f0882c7058c873855f0ac209742e4840f15823896a6c8efa9583097470d85ef0bd22b0206ec0dd053249fa6a0ce271cd609f47334163a4ea058c39f949e98e3066c75243619cba397c13e8e2482c7058c1b590e702c631c449290e482c7) (ReplayFast.packedGroup 6 0x101c77045458abe15842a24555a4b639c22a2c66924ed0c861908e5c8913002c1f984671cea58b424b80c70abe158ca5683cf08661164713807b01321db43f584a90c8e1dfc7a644678016157c2b18191079e101c21994151c690d062fb855f0bd2158c7c5429f8abe158c1e742998e561512127c12325264a4210ccee508da3b6a10bc6b10c1a15b2109cef51db2138472d41fd88de11c476b41b3a836025a092c05f00c22a4204dc0492751002e768800b03363922045c6650b8501563b292948017002c04d8ead048a090474f90e11d09002e02a809b1d5a04e40058e5501d6022c71781b3021a155409241b381363ab42af856505ca0ba4742829f0425022e0058e5501d6010c02a8ecd01363ab409c80310abe15940668125021a0b941748e8521c252cc1098e9f1da64ab4045412580863b3404d8ead027200c42b085630efa47841f783f31a51002e04d8ead042e1df40058e8529ee07f2005c0551d9a093c092809b1d5a04e40058e3f042e1df40d982e5021a03b40fece4d1cc506ce04d90e11d3e010475681390062157c2b294b304263b4c045c27b1d35002e02a8ecd049e085c3be81250096026c75681390062157c2b281b31d3e002c742803b0116398c076810d05ca4774a5982131d263b4c13d829f043638bc3b282188017085c3be81b31d3e0154766824f024a012c04d8ead027200c417494f7021a398c001800b01161d5c01b879d1c5e09f40fe41b381363ab48708e8529ee398c0d99322849f02fc06380cd01a238fc7178e6d010a119a10bc0550aaa0154766812501363ab409c803123c20114749821700ea485a10bc03100aa3b34092809b1d5a04e48f080470f3504961f783f30f35015604d8ead0272041c350869100aa398c076812505ca0bfc08690e10eee3a7c3b78217091238fa10bc09b020e1a84348812505fe438474f8ead0abe159406d839b072a39b476081ad03ba0dc4038820e824b026c75681251cda31c402a8e6301da026c7568139042e04343be87a121c23a142b085651daa19aca4e82bb1d2609ec9fa412581363ab42b08565049e0494a4e8e92849f093c74280551cc603b404d8ead0272085c086877d0ed23a7c0c88e2f04fa0862127c0551cc603b404d8ead0272085c086877d0ed2157c2b290e104263a7c13d8219053e38ba10cc07d0196025a10bc0551cc6026c7568217027200c42af856505d23a1487094b30426477414f8e9f1da609ec7498e2f0196011494a87670fa21d6a02ac055199639b202ac05501920614717405581363ab409c80310ac215941cd8ed51d3e19ac8708185293a3a147178e9305d2077c15d827b00aa329a10bc55f0ac208d412482451da63a7c334840d0b8d026e726809a81bb0a941bc409b842e026c73682190eca398c06e8e2f049e3a7c07687790532043210bc2190eca398c06e8e2f049e085c74f429980a24a5413d8df2849f032c3b89294842f026c73682e50292491204dce6301ba38bc04d82190eca534c13d87711d3e096407282c30cd63b5206ece6301da085c04d82190ef206447368137021a0b94a518e851c0e037411f82431d3e2cec7694217808a085c72e8e9281bb093c06e8e9e849f39b409b8e630062033c3ad8773199a00dc04d81070d3e1a842b2856300920214015810502825374767409b8062093c74980450aaa0a6474f82390f1639b409b8ecd0f4e0d043ad8773013609ec3b88e2f0bee17a432b81850632398c666d4eb1c7d1e2e14c8e9f043215543b2878b0ee24a547318ccb82fe3b423b8c55f0aca09ec13e923f1d090a6614c87711cd90a6614c8e3f01ba38bc03d8219049e3a4c2aa804506823b343b28031026e332c7429517046e1d6c3b9849901591eb60768cd285331eb42fb85e90532067422e83188f5b00c41278e930aaa1eb47428237068201143b88ccd04f63dfc726c1891da1333606c927e8f5b012412c82190eca157c2b2803b2946083c9f982e504f638bca0f92950262398c0458e548ee3065476845559d9a033406887ac849f093c90b434187de333210cc7850432155472e421980623a4c02282190ee2395409883411c0e1d5c7268e831d993936726840b1d9d3a0e06980d11d3e592c7364e4da63e3b3a703c5610ac60fbc66683cb1da60fd4694c3e91d9533362af856119991dc63b88d291d3d2c0606095608ee31dc47608b01017e032c06780c51c5e39b471f8085035202da580ce9304721dc476082191d260114018855f0ac2381c3ab83ef1601381e09b8e6d03520e346a8c36706913336a7f92ac8ee30dec10c86970bde17a46948e9f0ee23b343d38d510e6e333409186711bdb0e045b74d51873239b40d596ae8f4f157c2b086470c92170c76947719daa3a4c6948e9f0bde0dec10c86970ac2470476987710e6e1e9a48ac1a703b91e9e1a483750e7d1dc63d387710ac65084aa38ecb1c7e24540628009015534a612c82192a0a3b3a66bc66b0581086610c8e92999b157c2b094ff081e3b3a10cc3010f4e0d0410c81df1bda3a121a0c239047a3a7c1a08ed296031f44a7f8ed28aab0c8418094e31ca9086e022823d0ead085e02280431d260c8472a412584360494097813b026a39b472a804b01ea3a342aa4125842e0494580823b008a157c2b28ccd10124fcc13d8e2f005e1d5c3a687650f3208640048096999b))) (q (q (ReplayFast.packedGroup 6 0x4a8c45580630c8e019c15e8607007200dc016803b055a5194a47864d0b36099c13189b1121e07ec8c98f2f1f460ee4a8581092c1929f6323827111b602e4563891d121e16a4a3249b1807600f4af347038e061554635803b007a240c46d862b14fa243c9c08579123a23bc2cd8457112a1ff44d84a7d8aaa25e4635936712391c0e63586070c6223dc13292c10e0526c6aed89068c9b00ec01e864d25aa166caf3890e92f31a9c35986b1158e26c2138c063006e00ec033862b04e20b04152455598d618c465d8607007600f445288a1102e1d3c445897909464bbc53e864b0d4e155265dcc6b2e5e241a636c6d118d9323636386e898e31b44295936098d731ac4814c6d8a561c62635c91918d623cc636891d0d66329416b84dd191a0cc446d8c712609329647b868b11dd323647b868b06e223ba636c2df194a137419893bf111e45fc48e8c8d18da23fa652c91d11de0cec64688ff2e9e31b2646c037007a3adc47d933318e322543fe95d7120d31b629a890698d71b4c359974d12392cee16387d0964f47d48f64ac7807600f4311857c956f460438f4a918a4e29dcb5149598c3215e249ec627006e00f4212851708c924a68c8919b19c9202634188608ff3128ca2b47eb8a5a18e49b047dd8b42278a3e8c55725151eae26591b08f4f181c38347a18f4224f419989588f430cdc19d892882ef05dcb03476d8c0e1db23cdc13b1f591e2e19d910a8eff0f648a447718d665bc23b6c5291a2115ee1ec81728adb1b242d092488aab166c2bd89b08a8b1aa4a31448380f603040d9956088b3099496a43e7a6421bb2126c6b725e9066695993c0831f1af4b1b418b8fba558a0c3c04d00961a8c34c832e829702ec0118021011a023c2c795f907cd048e2908004823f183c9ee4105a4ca304204dc47d07b5014e02981d70136062c0cc8e748137014c0eb809b02f6061c73a409b80a6026c0ce81d71ce9026e34f86a1020a047c029814b0326026c06394dd1dc5026e0c9809b1c85047e029811f03263bc208fc1d71ce5026e01b85650ac6026a029c0530196047c7519297031e048c08f80530182075c05f8e73029246fc12695b129c23912126c25919ad063e091811f08b247ec12683692486063c4048377049e3bea22cd1fb049a396c759830d1d31063e005855f0ac23a24a03818f1ded048e08f8053019a3b8208fc6970d421a4408f869d0ac210041d8411f8246014c06080cd023e39040eb8e710296032c75085ef0bee122c0d792628247047c02980cd01963a840608e41252e075c73880bf0d2e1a840918075081e10047408459164e0cbca82445980a603340658ea1252e3a5c72c800b076e17dc2f484610abe158475791fb061a331464683bf1949048e94b8e970092052c72c800b0abe15842b183e7024649e403b8eaf23f6094c12d830d1d0e3b9c740818f8ad63312091c00f0175047ea4c840b00a6032c06081d7017e38f4735811f090612fc3358e7a823f101c0eb8369252e399c73c8e6f1ca2002c1db855f0ac239dc2708dd321c24732029c0531c621a5c350869d0ac21a441d884011c69014e711800b074a047c71080eb031e138409184590a8a387c23880528a8b138400583a5017e4bec234805288b3048c270852100160e9434b869f0d421a4456380530a4a2a6a091c4e10a42002c1d283d303ae389c34b85ef00a6155470f81ad0e6e14b4091418f9c72075c713818f1c3e06bc05f8cbb1c69063e0638e3303ae389ca4c8e34823f075c713818f1c6d014e0288053023d101e23f83db8ac2158ca974369881a151208fc369023d0f3e3d5811c86d31e243fc83da8117157c2b0808a843303240448085a7aa5422005c00b080e002cb1685610aca021411a8ef7047a08b474c40858016157c75383cf066211641b48e35010a002c7788e8b1dc2034475c8467043210cc2b68e6529be54222b6c1891de11226a8e875686d300c4019802f06d23882233c29f0642395a22cc00b1de2157c2b194cc879f002c77884670abe158c1e784591c69119e04281fd00163bc47458eb90abe3bdc2338e4b1d6612247538ed88913092404280c9005e002c023942d0ece00bc3ab87790abe15942b194ad079e01d4219809922fa001c13d810d041e45ba233c085019200bc0fe800b1de2157c2b183cf1d4e10cc0c18e6500fa02643b38467285a3b62233c2491d650da671494c71c550a7e02380451d29086614f800a83fb04ec75941a1838a122a042c00b034207f410c94ad010a062c7c6424f8cd61d12042c0d7007a397ca568f8d010a077210cc1a10016101c0fe817f0326063c10c94ad00e6093a1a0c561299e0d041b485a918d5093e06b8049007a1a5c2f785f90aca158c23381dd005606b40d792d30e6e093c77a41fd834207f40ca8e428343002c2038e72810b15942b18049010a00ac34f86a1034e0684082446780921a7c35081dd0ada069c08243418ac231b4a67416d8bde157c2f485610b8605b433942199cd2492a0fec00b08ce122400594ad080a158423491df03fa0864039806f00c202a40058341001600f434b869f0d421a7434881dd0ada06ac0c892de8b8f0dc4107456d8ada07722aace3108e238e2244c56108d2477c737846d0aa9119e005855f0912119c7538e6e8adb056c55b4489801612242b643418316063c1a0456da4b6) (ReplayFast.packedGroup 6 0x132242ec6f310b912260a48488927b00cc653492d8a4e5ce2492c6b315392486308956e923b17cc53449198d5a4dda246c4210919244e29593688fbb04c43ee45558e721552487c0c329d5242e1c48a66920f14dc5d249038c625cfa0b3c0b902cd23fe05c90d88d8702e436148fb8d5e29e247bc6c9209523ce37993aa91df1ab4a9948db817245e2465c6ab20e122ce35c94ba8aeb18642ba456f8d5e15ba455c60b287d215e35789e682e31aa40b84805abda57823ffc03526611f76075810c8f4310e411544478e9e465c16484470baa0d5a35fc6d10d7d1a56197832701fe5602314c05b002e0ddc05345e78bce17ac247460382761ba22d8c05d00b607722c3d0631ec211b482e4501a31e50ac90d44dda5ee4b9c43b44bb912a1fcc9bb42ff81720bfa244d4c303b90f9e0178488858b0f649ff42678b0e215c23942638d521acc6d4422d8d521ad490f422b819254220ccc6050d9651020c7c6cb28a905de3198817101a126c9a940698946019e97b8523105d019635c826503324adc1ca816280c7018c82883952091018e1cd970c807b00cc9ed403b8fb6498441b889b0a0200de2e98706802b003c025929a8027008c213969b0023529c232400f801e243c01b891c801f247431486b1001e23cc03380130456005447b818f2dd621fca1c400f802218a400a88f70ffe003c16b84dd123a0cc43548037121e4b3c44a888f0ffa46bc98d89130076018c49683570d0a1b9c2cd8267116500ee314800f05ae1374198891d002200dc487923906e205da01bc6290022005447b800f007600f424993810c0618640bb892d006e53e2008c01511ee1ffc0078011007600f41be88f31166019448784930bce18643a2939280cb18a4007801511ee0df4479891d05ae137419887ff1166514447f80b90c1a4b3c44a87fd2636244c32091c32b7a130c8d8890a80c70dc40074037801e223c44d91af0ea60d5c1ce82c50662137200ac367001f00dc47d80150b3626c40078919121e16a448e4015801e005447780111242246447f86071a6e115a01cc46d229d00de00a88ff001e246431988ef0022248435a849b006e523c46d4037801e246424d863300222484309841300c601a400a843309761ffc47780130076019c0328521006e0f9c44b880d102e11cc32583d30b36098c8e2822d122616148394037807a23bc01d908500723eec174803721ed01963ff80650566003c48c849b0c660044490861311de004c03383e7112e205c325859b0f9a53ec45943e78c26111a131c03b007a166c2b595ee80cb003c48c849b0c66244c00889211b22247201bc06500ce0d42016c5ff08c100561318925123a23bc35780150022004c033833b1242115c44a87fd2bd2244c4599451045623ccb7987cc802b2464007c8ef04c62494033806506a218a448e86b50676005496788950ffa572419d8015259e22543fe931b0f86225c95186b500ca018c00783e7016e077481186ed067600e401b802d007a16c42d7869523263eac79b8f6d026e0324020807b25311a5619d94a10c9b1a148c243e784ce244a00ac03b007a0f9c4ac83e706760194009801500ce01a44658267045a278c1f484f5213e443a1f3c33b0b361ad448183e7277d18a6008892084cf1b6c31e8013002a019c034903f0b2208aca2883e4831f098c492859b0b3e1f34489401186ea00420bbcda711b50046008851b002214741b788aa802305dc00980670fba08b43d0836f00ca01a427b8267031e1ffc36e806700ca0d4400886290e2a1a541958f69064d18a631388aa831f004c033822d0ffe1b740328351002224f4a918127064a0cac1bd8695058a1a8cb3087150bd618a4289892d02a20d7c3eb87fd031e19320bbc7dd0f420dbc03280690e2613dc13381770ffe019c0328351002608b44ab893d0e721b740c78011024e0c94195837b0e560b14351850f02a20d643eb87fd0c9b243c48e86ab0c9a241cae888051355255e36e838b2b7a14ec19385f32aed05de389806906de1ffc39c8063006e00f40bb84bf08b622aa0bbc0630ffe1c4c3d0836f00ca0044007945103ba05da3eec7a106de1ffc0c7806500c60044007801500d219043ee87390e264ce41f29451016e07740bb87ff00c601a449e85370856130424847dd8ffe1e84933838b0dba0dbc0c7801500d2255cadb87dd07ca4ce24abc7ff26ca150445587ff031e00dc01e80690c4e3adc210933908fa1182483d5d112f922ae0c7890f123a23bc47b8907121623ec2ab86ab059222aa3eec61b00c61ffc3d0926707164d9432086dd002a01a42a083e5127a166425c867306ee57d23d0c36f0ffe063c009801500ce01a411587a10c821b6ca4387cd0b9a1ce441d838d17ba0f923d0c06700ca0d443ff87dd0e721e84034818f00ce1724487891d1226167c88e47dd86de019c032835113e6255c3d087dc92af25b45f58957062a26d23eec069031e019c2e4891d223a19343ee49f380ce01941a880690e2613dc3d0910a92f31ae49de497183f6423a496c26511b522ae36593268fff098c4924703adbe1ffcb18464d8b52167c4f945558c3618f4337426780ce01941a889710f1624b2131c26312420dd41334271877e44ea133c26312420dbc4818ca51239098e63586470c6215544bc870304e2240c53e88ef11b6465444b88170f6e)) (q (ReplayFast.packedGroup 6 0x43d2799cff31fbe0c1c7f44f2f9f420e6c7d94f27a60220fa790c6470e893c7613e90249e1704d4785402d8bda00b278dc0bb0391024e21380929e2f09bc44140f581ea5a62658c6cb0d9a1b246584f0d8d524cb2785c30d000d3b7e16d82fe853b5824402839921e1090e14d92c28483090476f907904864302146c28d053a1802093c127196604a2200c40107d50a8614782a08b1f0ccc64e43af8df21f348e283af0b1d1bb631584628dd71bac33c86ec9e0f07ec58942a3855a2b22148c2a305213c062f595fa98c7191cb6a85a918c53b4e8208ed307360e648764ee3a0c63d6c23890589daf011c02280411ec908460188035005e3c6a02bc21100ae3b5a76aced51dc53bd611a82310475090676f82409dab033c76a4ee39daa034c0658f289aaf00c4019802f1e2d35066ab8d4115b12ace7718ab50b422aca776c421091d3b9e77390ed1fd60c348534ee79dce3f841838fda9dcf0c24188909c9dcb0c2418890a09dc716a4ba446878bda1a1a48ac04312293b8623890f8890f033c2434ec7890e034c7634edf848e08fc1228ea121013b6e76d90cf07e2434276dc3f907ea4332120cea104813b5e2b286a49d4308d4a4a823a84830904124907e875f0ebc1f24915808e01147ec413f81ae04fc48a4e558a924372487ce5522cd0446018811083d307a44874e9f9d423a7a06cc04901b1029ea1480a69dab3b5406480d11e693b5679380cd2069194e3298f5701823c9a102c20505fd3b4e85d83972189121e9f684871ecd3b46129825905fd194e06480c31e19194632985cf0ca13b3e861903d072e432a766c2ad15ad3b2e1568adc9d930ab45684eab826e3aaa763c0c51eb53b062e58c8300ed3afe1f991469c473c847eb8e231f993ae62d4859d16793abe1568a149d5b03140658f0a9d5704c47e84e7d82663e4272bc2ad11b903ee07d812899bf06d490e4a9b8c3a5c022fdce5719bd17c637b86f90be21cfc73e45f1a3b23c1c37d86f90bf617c454d8d811dfe076453584ee9d5310cc28f4e7d9dda39f42a48f069d4b1cac39f44618bd217dc230423d808e0114816423b847608f41238239214508f611d9099047a430211dc23b0492091484d4ea1847a09248154e9fa06208ec8234e9b863a5a22285c1a90a153a6612496049097273442589dc9b4b131c6d243cf898e0f3a74bcbeb0946127c6984e959aaa11bc2358f7a9d271264292854b108220fc3fe92132d561ba2417c525105e5bea3aac265256a1d544554df39be65912746c27900460f92745c4cb261e5bea744c6db10752c7e1328615163e0d5a743c2ad15a53a163048817100610ec9ef864a9d0702e42b086df21a50a56129829505853a060f3820c9cf30a2c14d84848d7f0b2435a86be9cef1ab49194e758a96381c2a64e71804a007c13c4e6fae5e14ac8d64e6d96aa14ec50f4b2f8ab21b5426283d910e6209c0b94b29965e149c2958b28965f2ce42918b2e9cd3343c2918d1881b3036403b4e679e3a3cf41748f329cc71084321848e9cbf012c02683249cb720f42a64e598d6e469cada4e578a4e14ac6274cdf98c2148c62a4ab18d6e1aec634484d92f221348c94aa5a78e128c24f8cde95372a6c558852315492a6e2958527153539562a491569b034a4c6c04e51804656a2726c4cb10e519f62e9867d09f5392631f948c90bb217441946498a465744324854a9c8b0b241ab400f885e003a3e9c54f0fa61c1a721c53915393906450874f27b101961648064866b0cd4b524e3f8c12128c3294e3d898e0efc97993b88bbf1aec16485de9c7301cc9c14e3784ae097417f4e338bce19ca718c61322e24bda717c1cd03a207640944e2b94624baa593cb272e5d38a616487d098cf500463386bb1b61388e13e94d281f3144c07c81149c43186c31e87390cd9387e01780cb23c124a629689289c0f034437486e50c064dc26f9c5d90bae59ea6e9c0f102b10b8e0b582e28e3f01340f28a7c879f362c293934e8157362c293964c8013149c6c5871d0e3e20dc9e44007847246ec3b980ab000e00241e747218da6362c41b85270de2131c27d85d90bba1c84b8c88a09b530ffc23f95369b17149c45393cf1bea1c72688c68906b12afe1b7851e950f18d455f4a319a2228c429185210c8258ea518c5211a221494543945114612a1e27c8a8719665c7431e8d8b052e35926d3c24b2be1364637b863b0c3618020d9d50700f606ca69bc4b1296d34a604380a6844f089c2de96409a23149c686c5231799334e35c81fb1eaa41bc95d83992ca21efa666c421290203648db848e9997147405187ae994f1ad46534cc5a12e421c2c2907698d71acc635934b23d932ee12a8346901700cc018880a861f0c3c2724ca7806600c4b3f4ca5806600d435c857098d7131c26d4ba585de4b2c143480b8fe61f0c26d868905dd11ce078815688631b541ec86370a5e1064265880b08e5003e0078430958f003caab42e3801e0b8a542c00f150910a60078428953b003ca3e4a7d801e55ea53cc00f242129a6007953c94cf003c93c43c5801e0f124f9c00f2935279e00791b48a0b003c28249e3801e4b7a429c00f10a526d600791749363003c9064883801e220a4d5c00f239525f600791c68057003c0154077801e01da4b6c6390da214a438c919b2e6125662198d0c92af148c8bd44c98d5a) (q (ReplayFast.packedGroup 6 0x31485b43079dca0c1c7f24f19a66e57741194ecb806200bc78c4c5d9d962faa624d17b230231222c7cb4906762dc2202c4051fd6163a620cc4118b93b8e7af902f1fa64114062903898ef3d647714c1b81b646423cdd06107ee415209cc79b02712bbe6248c7718363174633968518112b965728ae915de0c54571519188fe4642242c0bb04f2121209cd043027204ec7ce473d95e6149c576446186fe1cf21edc3db08c136f65de8b73062a2e2266accd51b79466e5c28bb9062a2dba020c04700823dba151c2a316ad46461ff84bea3030cdc5fe4f5789da41a2629cbff066e314a61dd4bf17d510167f58c3a81c710140714623a732095c3118f569a8b351424c8d7aa2f70ccc19d8ca8a2b314948ac4cbd8a7a32f28bcc333067632d2672c1fb0c220a1a43bcce52c8d201eb98880710ed3de6363833b05920dfca228f78a2eb017c02e83511cbd45c636a857a9cb74d6c72d516f988a2e0c18a8c049883310460a83151801457624f882e8a8b57442a2887f0ba65b3a42ec85d25914546bac95d091e7132c29188f2a29b148c86c43358d5e0cd289ec3f32501449e1c28a9ca23b587463450f98092013c81550f7857e19b287acad717a22d545e9856f179d436686c8c01066e317254bc6d1152d43b636a86cb1c29439e35486b518a5439635491eca1b30cec86c4dcd90864f649e68b12952f1b4c54b4d9b995a366c18a8dcca1b331741998cc099cb20dc4538ce4a1a735f418a8c9a9faf15647eb50d18bbe35ca201c453080617aa657cde5195e36824f3d3d313cd073e16b82fe81f7073c07d81cca18303fc1d945bb8b764302688c6a90dc905060a080fc952f1b1c65a473b8d8e2a5a01dc73b06fe00ec44091e71a2131d6605926518e9433e30c961ea19b390467250cb8d5e50ba863ceb7236e2532688cd112bb12a760ba947f153905de304817684cf0f6413350c5a59e47ac30a8ad8a187125c32850c187c2585285dc2d7065d42ae2229006a14f1b641678874a147145cabe4ff1884a53b2785d0f31fe20c3485540c5818a3c2a850c5ef248612522f5c5eb0be619b2544ca892d593aae06091a49b2336447558f9c9ec73c4c0608f629e5300bc8f087570efa1d94af5929505ca3ca23d3c7a7277e2a52230c00b076e118284fc33b0666297a84eca2306fa2882289c5050a25040e03a807102054106039806b097d26ae8208a3485f70bec1a8490f921e41a22e0c5c10b7e01da081c9ab0205417e9a3905f29d9426eb2e959f209a0e6c863444b88aa17c4225509981da5484af5509781da54843d650898182411e6e9946f1f493c5e37d842b1e2e411a788c07f00fa3c427f1c13b02663f8a734d4351cd1421e3139626a10b01bcb72508187ea44f2547c0b921a50f0e54783c3154141fe09a8fd0a0f31acc35886b5188541de363935c89b31ab426c4e118c2a3842043c601010e1a3a819c6c720661b9a83ac6ab0dcd41cea928c449c531bd47144e6f894639ba58fd1970e9e2c7a838c1612c1d418e83391610a92454282ec4b5096601da82cc0732831415e137802aa0a31bec90745038832140cba0504b8832140cb505049a5ee20dc6c550078cb2401a823c61f244541065148a21062a288a16dc5eb0be619ca100c00b076e3a3c74e8e4f1b0e0802102c2db04092016123823f047241d214ec805053a411281ec6592b65118e23186590c0105b62f785e902da19b26f9c5271be540c6363837f059258648c24df3898e37ca0a6c14d2489401e33086009fbf3fdc80385851fbd40b67f287cb1f5d1c2630a87088b7b103c20586708b2318ec2de85908e130994384502b8c7e125276ec00b07f20fc476e4e079c0e152a812c33b21d2558c13e9570a0471b248c24feb866e0cec5fd4ebd9d7a38727f4c6af0d5a312a7f0c049009e114a7eec4c724a93f6e88b839722650ade552854a856b0ad415b80769fb30dfc511467d8e0e19f43824fd78de21b3c994924c94ef111433940378e760dfc293800914ee228427d874f006d3f3630e95cc9f77131c937963090f34854382888f246245fc43c47fb8ff612a27d9d35b10793eae1bf8ce723320022390c3810e413e8e45080089c23183456c4b33ac622cca4f2ce1113c93e2e7c584629f43545ca0d8b009f23108432b4f8da2e653c492884f69f17108cae94f5988de11ac7ac4f7f8c0e480c3d34f7b8cae147a7b6d1d306e24772794c27b06f13c767948f1d2069004e04f80128d2b1a8c34a479b826e1e6a69bc63f1a6d202e35d880a9cfb02348e84d91826e39f25cbc61b172d34862b08d9083ff08dc0ff494d8c7e3482485c53b12150c1634483048d831a2436046258d7a25321e2c6250789099e31b826687cf03241f34f6980ee29a471b4f678e0e1accb374ecf898e0932071c0e3097d3a860318ece84833a841204f658c563c0423247ef8fde07ac0814dd380fe374a183c309060e3f727b0c37f16ed3d561568ad49d2b18143058ad89b1f4c848c24d559d2a363c6aa47718ee2264a75cceb915b11cce39987350d364f0a756cf55215d194e75686529eb7147c0cf4f579d021802789c0c301923c4a7aac30d1fed3d3635a8956875b0eb426940398072457a7a0c45b0c4e4cbc231842307993cde212938e9d8f1a44350869f13c53ab60678eac890f121c7634007818a001a79ac311061a) (ReplayFast.packedGroup 6 0x366c68243418c32473a197c5ed0bea19b2193c023005210bc441432199aa2faa18ec6c9067a169c3734305a2f2314a14fd1db1e3109662908c76848314ac8b3421b9512114a109d11520bd0806289923480af1bec02b41fd8cd2279a0d9c0c1036505b634c8694829b145c84341258d523fa2081d1ff25d6218206ec685060902f633f86c0813b0134542409b895a3332045c6b71c79015e28c83c480a714bc745400b89da3bc40ca805300ba018427b800b0e263bea005c05300ba018427b808b00a6049402f819d0b8e026c127812500ae002c1db85f90abe17a41528d411d4a398204dc053009a049402f85c7009e2792045c0531df6015c092805d0d2e1a847168ea5064e493cad84057824a013c025855f0ac2539410989cd138e27242cf8ef680a7066c0ca85f701361a7cb2b805721c2014c04585610aca527404e8a671fe9027600580351cf63c2474e820103ae391c1fc879d0435014e02980570136067434b86a1031244f494b809d06ea0d24b0d832e813b1a5c2f787370e7e42142058efa80a7015c870819d001609ec0298507013a299c1a0919d1cf63c2472781d71c8e0fe449e409d86ee17dc04d869f2cae002c1db85e91ef5014e1bb827b00ae43840ce809b0d2e17dc34f86a10d3a1584348809d2cae0dc494b814d2c36530473f905500a6394c28f83b108663b748be84671c4d02761b894bc81172b041b494c480af015c2af808b1eda3a442e3809d033a06242fb809b0d3e595c0b687130e8a147c9cd84331f9a07f41ed8edd053e39cc71a83e71cc9015e0b687130e7e015c04e819d031217dc04d869f2cae17bc045874500160edc34b86a10abe350417f837928ee48a42b085650466097c2f485ef0ce2026c34b869f0d421a742af86910a3e367c82e80bd13c6050c7594057813a06742fb809b0d3e595c2f4808b02da1c4c3a2800b076e1a5c2fc869d0abe1a4413d8371054a015c8ee82411cd6147c9cd84331f9a07f41ed8edd053e0d8204ec19d1cd606242f485ef0116026c0b687130e8a19c400583b70d2e17dc2fc855f0ac641fc1528d410e7e593c12c836701ba0c849fe8e9100ea01b418e81bf020642849cd84b920aa10cc04e431d863a0e3206ec69701361a7c2f485ef011605b438987450ce206240ce869d1d8e101c06d85f920fe0a9439f825906ce17dcb2b851f09da10cc25980dc84b317bc1bc94770691022e0b6808b013617dc34f96571fe905b60b6819d1ec2527a0b6c09b02da17dc34f86a10796386c71b82572cae06742fc85e9054a17bc34b872f1e0a393c71d873c82db3c1477585491cf5026e04d816d04b2299e335824f06ee1474929425989da3bea0b6c195013617bc2f4825906ee1c4c0b68efb2a1e19b47c6425981360964193c19b21c206740c485070d420bfc34b8a6722f61d14752873f06d6467419384ed00160edc2fb85e91ef614ec76c4a678d420bfc2f785e9213d141e2af85611582389212cc189033a026c0cd825905ca13b400583b70bee17a40c4819d033641547bd84f91c95096694b82590d2e17bc350869d0bd252f41a4961b1d8e0cbc752866d2991102e072840b14cd0b8612e927a8137066c2768efb05c238b404d8e8f033a0654735905503121c4c00580350bf21a842af8ea50e8a0d94751851f086612cc25a80dd1d8a3db411d829f0eae1d94acf850681bb39ac82a800b076e17e42af85e920fe03741528d41013a08d47488077068a3972751c73f1d4a1a5c34f93752ca63a8c7628feb0b8d3b162fc86a10bd20a948c04ea38bf2002c1db855f0bd241fc1528d411cc33a8c1cc8ec49c5b1c4c2f785e90ce21d12283ce2d2a123982170cefb0e2617e435085e901163fd4283819d032a0b84152917323030bfc8bdc5f90d423a9495e5173a0aa13e4a5e82e51c9738d47258e6500fa42621a0c6a105fe0d0289ec2590d2e1a7c350869d0d224ff49f589e2a13f19b41a04f61a0fe3d820b6c07302da45ca842d27f057601bc0b64d8784b249ea4f2c00b076e157c2b08d8713c9171e00583b70d2e1a7c34e855f0aca1a442e380569c8f04dc09d8e469ec317e42f482a500160edc2af8f609d673acc1cd8ea2a0ff002c1db86970d3e1a742af869104aa0bdc02b446783ae119c7478361a2fa38d204ec00b006a119c74787570eca38d404e83e706c139ae0eb8e6b0196389a7fac00b076e17dc2f48ff49db3427476240dd8bf217a4a5180dc9d1f3b64005493d9d1e24f474e41fd83fa39ca170c55f0aca52cc1b882e0a0ab535c7394ff58e263dea729c0450086394a148c06100b61302043c291010d3d866c38e3b15b13d667b08b9c9e6718f43c64edf884a3d62757c46d2279398e7578a328623011c0218ff486133ccc18483108b9b1be431e8a76881b170c84285cd12fa10347314a778c3a29dc300468f8d1e3b7c13c4a4da13e28ec19b8a4c88f318fc30084790ce54116b4596609e6f3cdc24750398042005c00f827308513cd68568f351fe5196e32d8242a05f580c38a40df88aa037a3c6c6750f1a19ca76cc3f11db13fc630e96269fc7519c7f84ebf87f63afa7decfe320fe410a6fbcdf72ce13d8e01880351f790c4618890a486835a0472783409e273c4c7b18f2c818b03148894feb80ea01b425c4fd3a9e2243a7afc5ed255d3d6616d96872d3d03167c390e32006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20a43fe93ff2ba22da42cd84ad11050596a28865716e22d9c3658b490172184c8c488950bd61fcc2cd816516ca4bfc5b546578dfe514413a8b4916da195c5b88b61231222543fe87f30d522d9c05c95d10b3e2dac8678b648caf514437f8b6d0a7a09d45b88b670d962d2405c81270c8a1be432b4cbd8dfe514429e827516e22d9c3658127169202e432286f929fa575434c8b6d197a195e210861d129a431c8db80870afa195c5b54cbd96c238c4b928b68969314f437f81270dde51445af8b7116ce2d2434b86cb0d5234d41bd94fd2baa1a645b697250ab2461c65e8b689a6b111c5eec87f230d2a162cf931b0662236a190cbdd0d3214f49b2827509da4594b92851f218e12ac0c98a8484eb314c09394510642314c093853d28a209d42e8cbb9178e1acc26285d116dd34ae35993bf112a1fcc9f2882913ae4e5a13acd0904ea1d1492f469785921a5a671c42119c5314e29e8c529a5302e4534838c84df18ac13783c49a2b01240278fe11a860a42671c62b0789335662e8b14997b393443f46578c1a167c2f5427582de148c689413f9c622f4a093c38928a20d9c1a495d506a611a432b8127197a057c13a8233032a06440c6958d21e2404479d8faf00fa03b40ab87930f2a1e1c3ba95071ee604fc7f28ee529c532f61c48cd50caf0e24aea853d084232f4255894d0c3a46dc32b4cd58a7a242ca28836b02be072c0e680f506323d6a093c389197a338c66a853d07125404335864506d6057cadd9551039607342ff8127244e37f401380750d293356671836728d203840e9945106921b14485836b1b9a0ae40ca889511324e6c3fe8751221633541824ce3871232f429e864528a20d9c1a494690d8a242c37c836b02be55442f685ff1a6e3734217889511321f0c3fe875119c6074c0ca8cd5060a2d9c56a90e716a642fcb2d8f3a99c70e24485851f0539335666a8b69276a2f4a66ac5230a9921ce8c386af0d9621fc43988fb05923212666c04f064e0fb263bc6bb2c2114ce276910c8017187c37d800b0a65314e3a28004985714e48d5417ba09e05ec79f4c1b898e10549954b938fe64f92404c527106a229440484fa96eb226c33e4b4d855a2c5615d943a88c7345419d8c148143109c00f82730142118a559c5c31566458a57bc6f70c3610a22d8d2e1287511fea728f84829706c42d840db81b636a460d847f0c3a052a549c13301860c041c58ac1234a1e142348a9285eb0bd41c64ac182665012549c7910a7e13e46e94a8f81863e92201c4af080511be2378f75220e11b487f446f88de3dbc2358f7088df11bc7704a89a21a15248814a8589da243a53fd08d181929de1bf8d3f11561b442958d5b0e3a22843a793bf1a6929ce309907923d514064c589c313c214044f847719346252c4ca89650ee22642535c4e11ffd299e1568eb894c72a2c18a8a7e94772ae418a8a9293cf466c5f549e5a54239d23f8c603067e0e7a34ec3d70b4a1b82312c6c719ce4de4b9a42818c2a4c14ab2828089fb151caa944a783360bfa10cc60b055a1edc40b862481bb16e481f94892a35020e58a8b1315ee5bb4581400d89da00343898189033606540ce901b1f8e41a410c8f48801b191c5c8800d0a36351c0418523115635742768a7b0a7a1c4c8b340839d2e2e54698400d8c8e146c4558b91001a14842918d4b052e0012006cb910a3622ac0068b930d5a1b2c2628083104e20a440a92131036210443e84fd09f65a3c48c854d0a96461c0c78603083a03b408684a70fe1020e01a883f10fe020a01ac6cb272e1bcc35684c52426206c01a84fb0d420b242ee88728107152c253854d03aa1b2c9cb8d2f0de61ab426291872d6615b435089d710323f7491885dd083a13f43b080f101b900d62629213103613f427d968f010603c4afb94e2801b1ab436584c5062a0d8cb58803510fe21f44439213103620543a8968f2d9a4e5c0b9854b01d60e9434e86f309fa13ec168800c8d3b191c6a58a730d3a0a5c29e800493c70dbc67148ab86de2ddc1ba88ab169924f64eb960091ff1a8433f8356915722ac5c885df171d22ae38b836f1eb1227635486c72c79224e26388778a4e396a3f7c3851c851e76363975d279d1cf631d85b92ddd1b0630881fb0fb2166c3db91a30aa91a9697684fa8d43148c265939713ae135a34fc60712ad1a766a284a3093e34aa312c8ab03e2189234bc2cf16911a56aea83e88c031184300427384e6415a227c44f08860f122f5c6a928c1103e20785eb14d5124631f84908d230df444e466387b2014a32dccc31bf60c5468b46238c321704336460196ea0df45c545f9a1a633ba2fbc315147517be7668bd08bd30dfc2ef45cd97f20c5461545c794c6294c18a8a7a85fb29c456182fd1531002e00590388b4f002c53b4565801617322b1c00b21551586005865a88f3002c23c455f8016188a242c00b0909050600581408a67002c78b444b8016112a146c00b051914be00590068a27002c828450780162a3a043c00b010d118e0058462895b002c3f742438016090a07ec00b01f90a8600582a088cf002c73c442f801634a2214c00b0851102e0059200880f002c8e442d980160b620b3c00b02cd0406005810087cf002c33143db801623fa196c00b06590f2e005889281ef002c07b43c5801618021c6c00b0d490da6299887686c3) (ReplayFast.packedGroup 6 0x1094553845d0d461a64a89832b0b361e2c4e189671266189447044dd82e215ec3a184dd29ca017402d805f00c23b04641801d07924bf4348851b0a762aca348c691052e25ec03489ac8f171e744ba831512c11a4602e805b00be01844ea89af2b9e25fa2bdc7430c4e147426e8c8329ca1a4402f805b00c23e2c05282c31cae436a26ec05d00b6017c030874319063b044fa84f709ba14741ba83510f1624ea26ec981003a01844db83c912de4bf44f442678af621cc0b88743009e01243948beb04ce127c251899d1dda260a133cbeb190627e429088d50a7614f44ee89cd133a137436a84191306099c313859d0d2227aa439c57b02e2280c3a08c830e5227ec3f289df10e6236413a89a30862273a439c04f0092127c25189a31dda26123f2c53b11b11f3629c88b68af7282c0b88521009e013439c8a0f0de215ec4fc86572d3a16e44ad89eb0da637844e688a31376131459d842c8af71ce450781710a421b3c92688a310521f344ce89bb0af627323e6c739141e18d4367804f009234ccb56898308562774b8b89ba8d230dd400d805f0d7a1a4234ac8d31a66230a348c3772b2d14c619d8337125513be027804921d611b47b544a58d521ab44df41718092013c22987cd118a012402784530f9a1a544d1853100ba012c03089930d221f844b28171132a475c0b084ef12ee454c7c190191ffa12948234171899605c40a894b1107220dc9189261113220f43f2959903a615323f2c37b110105c6a3f838b129605c44ce47e1803201241c4815f2bca38ba348c9a30a4626540b0890b132251fc4b2838b0d22252a3e6c7e10a522422298c6950a621f8429687e48a6301240278453134626a44c880490096264c2988913132a074c56d88c48d2b1a543e68739124d1f36024804f08a6017402d804b00be01843e689a91336320c7608997133a168443994e5132629ac8a348738092013c229899d1336320c4cb85a100ba016c02f80611d820dd44988351067644623f2c52913a51f363a187cd0fc30174030804f009213dca9347cd80ba016c02f80611d8214a43f089cb139a127c2d087cc8fc3320c4e447cd809e012489f84711ef91a5638b8049009e114c34a874313220174027804d00c213dc4ce86c70d5a264c29590b3228a51e44a58657132e49342c294528d2b013c02e806109ee012429695268caf013c026863b2a9d17169a187068b87184cb638fd4895b18cc8f4448d883219fc34485250d490e762929272853f0aecad1943a827f0a7c093826f0a7a06e40b294510c8a1cbc34c972504f604fc1ce92d717962f9c5ea8559099621cc9d0439d827e0bce3548c22827f2fc45cc813f17910a7e1bb81b884df06e4052853d129a3adc37c81b90c8a1084137945109560a7c75391b70b721f320dcc53d0df20e7432b92d105b202d40dc8739024e0bcc2568378890b0cdc1998b5885e70e7432b853d25a202d437c8645091a253430e81b90e72049c242802928a21e7c17941b98cae0e7429e936503710bce1798694895b1a3c0cb819b22290e761ce85c514ce170c1b78b84873b171429e8a67095a05943228739246e1cd43628389170e0cdc1bd839d15c61f922e2ca67095a059456f85c524ae46bc3f0837d073a0ccc2164adf82ca12b418a913515a5299e041816514ce171456e925724c2226c4218bf094cf059404196ed02ca12b4041913515bd1c561ce922b2311020e0938b870e2a049c0b294510d524ecc43f874f1ba246240414715824e2e22256caf714ce1c540938165095a2c3c5819189112a1ff4b588b06895b2bdc0b284ad15b92bde5338715024e059457b92b524c2226c4214af782ca2e1c36683371ba22254571c7fd2d662dea533c715024e51446de8bf0905b00740118027005209e457b47158cae1ce429e92370d1a186c38a945107c20dd40ca84ed105a0d2488d852321b24442416c349060a444232bc2750b8651441b789e68b87191c13a853d02ca0f841b780050b86191c14b8ad32b8a2dea2e1c647057613b462e8bd327e22f22256c31515a510b61ba8b5887c70df487441ef8e5e1a34955416587c607bc0b282750a7a51441f08005085a12b45b8829700d23282256cc91052e3222216ccc1052e328a1f0c51b20e107be0b2827506ea07ba146c549206d07be0b2827503de0ddc1f184ed23ae14f4a2883490c8a189c37c8421078a0014386963907c239c421681e72c5e46348db807102520a345b88b67067643ea216c2792b2610b21f1c16528a22dba1f0c3e307c22da21f1cccf18122bfc4168cc887c30aec1a483e1060a0cec29182a321b90f862e190bd14ce443a0f7c16504ea0ddca28853d02ca09d4aea838903de191431386f908420f1415d82790122428c5b78acb09da0ab45b393f116d107be0b282750a7a4d9432286270df210841e28029004a07bc8eb84d30e1a470a146cc09180e45bc5fe8ae30d5a48220dcd2d10842191437c96fd1122096c9f5828d218d0596a28853d02ca06e434696610e72191439a837b071213b434c972506ea0ddc0ce83e307c231f21f1cb711e920f845ff902515f50f861a49111229a459a0b2c53d02ca514491b8b7283730594a288b7282cb14f4a2886f90dfe09d45b886a9197a195c36d816516c2108430e92d1129a06e405a83e307c212b444a93bf16c912b61e98b6711ea)) (q (ReplayFast.packedGroup 6 0x31a0b8c1711406282402780490416179c7f087cd03fe14844ed89b713d253948b293250a3a22aa105c1711406013c00c801700360074024870f1aaa14fc00d805f0a360ddc1ba932f29ca239c49d820d12e227a20b8ca090032005c00d801d02e21c3c43c89db139614d445088a70e9e1d44b98898126fa239c9eb89b682e33f8450489cb0da2234c29c89db26b226da01cc03f014e00e209ac6dd070e1372063ce57287500e6641804f0092017c03080390dfe247c2e5891b122e168423f914f22be11b445b8275120100e648f8039009e012448089230bce3f8432285370a7a07fc29084eb121a24244828911267623f201cc91f00be320c03085cb1236245c02780490b4200e423f403f814e04d40b8803f018e082c219821b245a1484480853708b9086e0278049120218fc719821b00b6017caa5421b8092013c48096ad0856243447c89011fc214841bf821b141d082e0b889011a6623f2063c0a7026a016602e806109ea44ba01fc171026a191c053805d009e013401f8019003a0124025806108fe248c30d8375041607fc08a92b9079a0e4c2988ff3225242b48928fb92106447c06383f301d604c40ef8237074a1d7402c87571d5e1d243de8435077e10dc04083dd10be27c2298c92304160dbc22944f3809211fc027804b2e6e3fda229c92704cf0dfc47c420b8c3607fc02f8061190617247104135814e04d402780490a423554229805d009e012c03084f7200245242708992826b029c02f8061026a082c13384f3190605c44d1861b1c4207fc2e444f382e226a21aac2cf0c1a4b3c3589341112a223c484890d06aa245a1a6c04908fe013c02690af08da42c2133c13504160d3402480a71352013c6aa853f141e1aa402e806109ea459428c8266869b082c053834d09e614eca72916689e72314641805d009e01240308d550a7613d4463877f11990d36053820b069a13cc4ce89950d522314971838912965bc44b244f3814e082c02f806119063ccc024847f00ba016c02784f325c60d3c15c870d06e21214280c69112b513ce02780490a8235521a6c8c7009e01244c989cd190611fc02e805f25c60d3c34883370e19082e09a80a7009e01247f08d332d5a10ac105834d08bb14f422e434d9a66283c4c589e104374a844e9420b8092013cb56842b04363f842f3859b1a66017c030820b03fe140464185c88417284c29e88d8826b029c09a837b1a660124027821b0b365ab4215820b069a282c4dd89dd26fe260a1a6d3cf0d8e1294a29420b8092013cb56842b043634cc2f3871700ba017c030837503fe172432b8a97069a14c4279836f0af644441998aee826b04d41ba8171133a2644498836f0d1625920b8c0a700c20174024847f009e05c423684f7229107fe1ba801b003a4cbc35e83770a3a56220b8c05d00c250f209ac0a7009211fc1bd804d0096017c0308901245e229445188a110b21ff40b8820b0c4a04d44f681ff08da3fe4858830d12ba195c2e4887313f507fe027804d00963ab4431895d0cae27ea09ac6c70e9e0dec09a878b009e0134b4e8916826b1aa442c80a7009211fc027804d007e012c02f80610afe1a7443885c91fbe04d443988ad0dc21f948a080c71d321d643b987a3218a029c024847f009e01348578675003609ec0ff8cc527e62c047a147e588da161485846e18fca1b82439c59f10c61f96236915e8c4b05c41bd922f11421d3c50592cf13d5082e1bd922f11461ff431c804908fe0174027805f0e1a082c505862513f2195c1a7462593d61ac4306805d00be01842bf86cf0b9219d4ad8975b12e60e1446a420b86f61b1c10586a92066166c33a82a7156d082e027804d13da41d498d859b2d3a27ea0b8c37b245e229442c80a702e2282c31284a504151896053943113f60cec49f83710c4a21ec4e74171814e50c41bd922f11421d3c0b889f90d52082c6e8833b11ca0dc449c420b8c72012423f805d00b6013c819870d0b3619d4922820b24fd05c60b8891e8f17166c688462580b6017c15c867482e30dec91788a30ffa029c31281708e1b442423691008c4b013c026859b29ca47920b8c6cf1a21029e05386ff02e21cfa283c74f0a0e210c47045078e9e1acc980930511c5137616f924e82e305c426e853b116d13ae02780491e6e150226ecc8309ba13ac4fc89dd139a2674277c6d50cc513ae0b880a709ba1cac37c87250a0e397c6418521009a012c35486911dce0cdc3128367120213bc386890d12121bbc26584eb122d1c3616388f08c4b397c3488cb10c4a0b3c5c1896b12d2198c4b24691996225444a589550cc6254a312c6a90dde013402583371dce18944b289952de2264a312c4ef06fa2e0c4b58bdf12d1141e02e805f069e0d440c3850689bb029c37f874502e2148429e8d3308bb231c46a88c325422322133c9a9268a262a053c17104ce029c39f8c8313f61b243f289df11b214f44e786631345029e0b884dd014e11741ba917488bb1ce41b786010e7214841ba845c8af714c4b7a897512ce25ac98389628a6325844a78953260e2522053c36f014d117622e89c31266253c357947888bb1174363871d11461ff429896b288bb57cc4b040a782e213741bd87390c36148402e805b009a006400d801d0096017c03083750e261c341bb8115041a0d4445b81b1037a067c0538d330a7e) (ReplayFast.packedGroup 6 0x406a00ec017003a1b1c36889cc803b005c01d82d70e2e1cfc03d804d00960cac1988059007e0d9c00e8017018202b44e640c18d524fec374401d802e25cc35493fb003901ee01f801700760d9c01c84970d321b7c03d852b235a1c72056c05d0072537418082e5002e1c5c295871d0faa34ac450874f1376090444e9189014e1a542a340a7809211fc00b804b0482052c83480839526400203dc017139a25a446389c9006e1aa44e28701154e2e4202cc03f002e1c5c39f8058807f005c38b836708a500ee47a801706ce1c5c1c7846100ba0134025805f0e7e0d3c79a401dad66259a00dce571235001e0038521002e00746f0924d003605840a887170072125c027804d0a7e12042a5883f242600ec2ec84ff13b2553c4a9403b8e321b1c425401d800e148401c84972359006e00380170e2e150c2908151002e05ac460837f0faa236400d926111524f3c46a401ba61a212445e8373115d001e02e805b000e074c0bc817f003600740d181dc803b013c024804b02f63edc8988fef22423ddc03d80c101d604c427084710e1602b200dc017116e057c1334007916e054400b959902c2057c1bd800712d600744b4400782c205440c4959906f6001c93088a9002e00e401d922113b200fc9c2916d0036276a01fc52b138900ee293926111521f6c41b8a56800f56641bd80170072016c02680490096017c01f803b0106029c06190b720063e1c8358133000e335c87140c38a4e005a053c083002e00e41ba8377265e4ae4293804f009a0124025805f216e400c7c3914b20d6424409980c30066077c003821d21c645ac334953a8107005c36982cf06be178c29388d680770dec01d83cf137d00fe9868849126a0dc4471401d8da2590a00dc04f009a1994b4e4017924e00fc04180170072016c03084bf1a2a14f445b40178e72006c06f80172cca007464181650a01005e00d80df002e1ce4641872b0a7a45d4280801d924623e4b76891e80371ce400b8c830036236446688c1117a235446488c70d524f6436482c911e5006e02f805d002e0d4401c805b009e0134024804b00c2241c25c8519084a006c36e832b1cbe1a8c395850c80371ce405340178e7200e432c849700b6013c00b801b009201841b8801d03fe241c25c8279080d007601c873906e2078406f801d018e06e405c877101f61a6c09f81d3026a00e424b854f107e05c42838a0a827f017c02e834f00b601840dc84b90cd61be400b801b027e1cac14e82790ac504fe02f805d069e016c03081b909721ce433286590cd6198464186f9009e013400b801b0092012cb27837b04f2158c2278ee321b64eb42be839b21f604fa07dc0c701721be402e8049071a1c9439380fb02fa51fa0ffc8d9115e232446386150a4617120f0c05d29b905c642087fd105220fc25293b3129e254c01a8950827f273c4b4895106aa271a09ac5290a4a0d8200ec019003a134a06fc03900b6013c0248061120e475c25c40c7809a012c36e838b2175020e01f8367018e1ce4491836b018e1ce41a9803900b6018406f84b9010622da06fc0c7007212ac06f85210fc2231429488c681bf037c0e988b70092012c0af8b3081bf00e424b88dd0c2a1f4a063c05f00b600e403084c1097e191420582bd1a2a14f4395813500ba016c0ee805f068e018427a909a814f236446a88bf2dda2302040c60f183500fe040805b0072018405384b9007e146406f8c83092e017427b80c7027e26b44178990827f016c01c8061097210cc024847f092e2e54a0a8f48818f013c4ec89c50efe2652053cc8300be0184053813f018e1724a72804f009a479446640c78072029c255804f0092241c01f8619018d040e0ce8f00818f07fc28f40a7809e0124483803f190600e402e805b00be01842608d150a3a1484a728ec1014e00e424b80c713b226cc793854a818f013c02691e4814f5394027804d23ca27ea040c03f02e207844a280a7142602044f08039092e016c03084c11412113430389c31faa1acc44b80c7102e4ebc081859b2d7628020f0c08113c2029c5098039092e1ad40638103140205c45048607138623dc50741718102029c01c89e1092e270c28f84ab172a26a2081c04f009a040c2dc969c820700e424b8a0923da274c44c852325b1031e04089e1014e284c01c849700ba013c026804900be27c430692cf112e223c40b92311d52262c4e19631135234cc5048bb51402190c2068594814f02044f08039092e029c28e898b0522270c20a861b03fe27c499e89d2814f006c02f837706ea4cbc476820d128a27c40fd909281030204509851b007d020601c80a7010212ac4c580c70a42125c4e193432665020601c805b00c20202063c0a7085600e402d806121f2020604084c0814f00e402d80610972020628c803fa9ca459201cc039124e0204053803f007205c402d805f05822434a1d85271cae031c47e810306ee248a063c061014a0dac47c8037124614747a04081814e00fc01c817100b6017c04082c111fa50ec9be8e568103020448087cd1fc10206063827b014e00fc01c81710c12012423f805d009e013402f8d5509e60d34209849b0a423ba48a080812b96166c2c289170b2e23d4186834f0e19020631886f110ce21941a5917f01020784a3a9385249a08841bf87a904d9031e053803f007205c402d805f0586))) (q (q (ReplayFast.packedGroup 6 0x15a46af91eb2c462252045cb9d01162efa0fcc21f0ebd078e08f840b0d72155c37981f9177e131c11c8989130e2c5c674861103f60b2413282e903c64b54ba98287048e04240e8809902161d9c17788b30f521f143df8153254646bc3b085712ac60ee43a5875f0626087a0f1c2c903f6131c35c87b50f8638a417586e31ab9042613282c903f6184426386b90eb61d343b387990696042421482870f6a1ec43f687c31c5246bc175835d2ac60554185821f0ae2078c1dc8746843f160c10f442983a202621a5c265059207ec30886b911662e940aa809885d316bc6ae41d180fa107c0e84239977e08e4205405580aa1d5a11cc21709f22ca499241f9973a2efc72c82390816047c04583bf098e183c20a86b903f210fcb11880083f323a447586b9010201f40fc83530d720fec06680970ece1d8c3ad878f0672042c70c88230f920bb416681568507183c35c913723d508e6205821783f6022a08fcb9d0816085c5df86b9082a128c08f4217977e3b3c17489871312131c20586b90472357c306946b259e5be410b925d260222540fc83bd107e1fcc2a584d701a2042c9404239930e262426386b906ee2c5c30881fb27820d2c423884f10a20ef41dc92310ea220743dd963109f6135c2f1841f021604242a6854b01a212a4940881310221d2c3b282cb0ebe542c11c828285d3131c20582e906ee2c5c9e08847254622146ae86b90aae1bcc42b8d2d14623252174cd5f098e1ae496796f9112a1fcc3fe84d705d21bac6ae440da59e31e2205cc4d185a13e42fd9324880f0ddc14f41d1898e0994164955906b9035e0e881cb01ae02ea1f0c71328750a463188415052220221e7c743053d0f2e1bb8b3487531ab435786ab18850e4e39c829687032e0c2cf85a11a350d8e3548529268904865be8b870d960d541b18b8b0a560e045a586af230e51e443e8b5f22fe218429a871d249a2e145bc837b1fb22e0c21585390b76089c69b817100be058409081ca87030d8c5c58b7d170e0b945bd837306ea2e221b9c52b0d5a51e43658d2a86c70dcc1aa8a230a762e1c5be8b7b098a1ab41c08b892cca2d7cb5883632e0621fc1db8b810e9e4e049828acc87030dd41b9c355144614ec5c38b7d1696461c43f888723561d3c3a88b7723125cc45c483e116f10d7e354945926090d565be8b8716fe148c1aa8b4b230e21fc909874f0cfa2e241bb887d09961b2c9ad839d17162de40dc8a2286ab2df45bf8b8705ca0dd45c48b7b06a3148c3659315066e34aa181c6ad0da61bc46f983031b490d3e25188f6869b27045d9434b8d6e4bc426a434788e206ca19acc6316b10cb6b1894db09590c9e2518eba863f0a4441a42e3a7765cb427d42cf9512410a01ac81500690b0636392b1279d06ee28d81ba857b26646fc85231bc50ad69c48489221503de07b8114853b33fc19d8c10852310542518e8485030994140428d95f249945914273add2461a136c67f0cf24a92133c6b518e1090e1e580bb0382122a120c6a90a8908de97b9317230d088640f88851ced08763238b4c84374f6444a87fd0669001e0038d288017001c00540a1800e0282106c0070fdd082e00382728403001c31141ff800e0c9a0fec00703f9078600385c083bf001c10041dd800e41720e3c0070569061e0038f6882f7001c7214179800e0b8a007c007001d05c60038ac68297001c214413f800e56ba09ac00714f903ee0038a7881d7001c5344057800e015a06fc0072a51031e00389f28187001c28240c1800e0c7a056c00710a5029e00389b480f7001c4d84077800e220a030c00723a900ae003802a80bf001c03b405d97b6419a02dce1123610166225832d20c5013e72a90d4809b0ea4896404b97464582024c24306f100fe1be8b62807710941e24039a0760a3481a401d8c7a0f1200dc605176900667d9854a802f1acc83b4007800e005c47a801b24ca26ec00b8007003a006428e851b11ea006c1c1926514ee02ac4ee401b802e001c00e80190a3a146c01c88f5092e0e0400d897b135e24b4293854a8037005c003801d0032147428d88f50702006c4b180ab12d5006e1b7801c8033001c00e8019129e006c1b7894680370dd449580170d16256a00cc01d06ea23c4199801d000e017c02e8375068e53948854007800e007401f805d0072419401d801700321b3c31a84971192149c0244019802e18d438b805d009a0064025851b06ea04540cf83770c52554c27e93750a4234cc3518699030e0cac1bd833100362ada01dc039007e00ec466403f807200ec48b801d06ea00fa024d1ad0e3100fe00b80070092012c01f81c703920dec2908a87114e1d4402480070096072429096a9007100fe00e836f22ea052c1bd81d3002e18d400e8039092e016c030804f097219dc01f852727cd013e00e801707c200fc00b85270072125c9f3403f926a27747bc896a8077016c027804d00c2553c32b803a803b0074491403b8c8612fa00ec01d007e45d41bd805911e2005c35f844710fe00ec4e64059803a00fc8ba88b7070a23e201fc017007e0e0447a403f80be017400e8351002e1c5c39f804f009a00fc5ac892b0d8e1aa4242955b27f6429488086e71276166c2c2969d127100fe00b86b50e0a22543fe891f00771b1c8c2401d803a00e400380170e2e00ec39f88d900b20174a6e89cf014e) (ReplayFast.packedGroup 6 0x461c43e8815110a2034365833b0d5e1314ae0817302165b340e8811d042a0f542ee85d70f1211dc25091e088f340c4090431b915633a216dcd2f160d0a5e1e5833b05b611e428d829706360e4cb24431b86362a5214bc4790a360b6c1e5833b1452191c14b964888f30b6c19d911708f20b6c1bb83cb06761ce42768e63217911e616d837707960cec15d831b8e72592214ac0e503fa4cbc14a91f682131b2408442db87960b941a486dd298653041bb962b09ee134c43687390c7a20ec93f831b0aaa0b6c23c84b90a3a459223cc25d298649fc30d834929821bdc23c847d112220b4740954f079258bca7f44d385ca58ac1bb924709a613d227bc2e52c560f2c1a486dd29860ddc91b8e6324fe13d61f090da89e71af499780dd0e850f2e51c8a290d160d561b7812080cb01941b7835480cb2f4c1e58bcf00ca166c66981fb0c2209ecac58f79054e2f5c2aa90f487970f2c279837720622ce2279c4f306ee43d2279c3770e7228649718bb3062a2bf2275cb590bee290a26fc4c7099630fa24dcbeb0936297226ec3770575134e1bb8e6289830aec731943a897f35cc6b08ced062a326225dca6514c629521e8c37f06a900ee37b862700750ef61e895450779129615d85ef287504262d0810883170dfc0c5410186fe048203bc025003e040403b449b94da0c5454a42db85b63d7c30d801c8917191c15d44898a76058455442038406017a240c36d287511fe3198b4e88e30dc415c42f581720bd21c6cfd914710bc605c82f1071911b69cc92890cdd019e0338de684970204705420f8b1627da0f2c1e50496369cb3b820e88d73b7c28a44618e8a499a22fcfc50a923e7222ec6550cbe0f12021c1310085052e37e814b04ee00aa203c4070a56500a22cc25327d5114e072944c88970d0c1a2805e8087010c018871a887f0d2488b44358d8e131cb5f96a2885f05f41b244298c8e4102206c07f1e1d0a56335829485331caca9682988293052465d4335866a30ea00ec6f900390136026904c8817102c6bd85231ae1102e29485251b95101e6868bd682cf030c0b343df8dbe4d4427143cd857616c21e0c5992ad2164a146c28d160d0ef698c8c8f0ce90ee689d83f1229101160238045215d0e9e37a90a686db3d545e3400d8a3a003210fc5ed043d0d2e3558d2c8673059451043258c8e314a093c36d024d0c4e1d48c66861b1bd4865430b9fc63fc2184c6f31be50c1e1848f3485df311c18a8c1885870c1c161429382660a4a174cf1b04de09d2161d0a9060e3fbc18690f085570be40cf41e983d2022202ac2af055a015210ec27b04390a4e078804301a2117a141c3a507e20f0212bc6450abd090e3238e388473095c2b99539284d07d62ac855707ea07d43fa85b6843f17d4149842e842b010c2ae855b1ba601fc86441f58ab615641fa83dc8127096c060402d805a024a08fc33903aa0e7a084c62f2885022e1bf82650bc900d643f803510f9020627c85670102022c08480490a86367a024c081011604242558bbf0c3a159c08f804906d607d46a683b7098e159c558821509aa207c3f992a3112a464c9678b46842b159c558840d097631520fac0810146022c08480810ace01241b5811f0e7e078e255863f0c3a43dc44840498ace02040458109023e18fc210873f112213b477f8048823f12ac31f84210c3a1bdc1bb851d05b2004c54d8ccb1d4e2534b568243038a13b41b7912b105a39f430083cd29820c92084cbbf0102159c558843303ea078c1b78b5d03f6131c3798109073a20d441982150f6e202c19d8a0d1a4a047c22c4109934e26946cb810919ed08560fd855710661f0c17592bb0d0a0b9c69241e386ee131c2b38ab116422bcc5a2839d2462078c1b78b1083eb2efc0fa92cf17e907e63ef888e83eb223c9189631175d078e19d87bf103221f493684d50ad61baa0e8c76110fa5aca084c1fb0c220744ac5408b8116042439f829f06d60482084c743080d022e04595a301022efc045810903c62bcc3a1821c8213022c5708081177e022c0f1860506a610cc0fd892119a6019483787550f6a1ee42d5859d0b5a0ce43f68751194a07d405f810912be28c42a641f58ace0de428e81f52736436c944908a83eb0854161907c83c7159c558843318e62d046408a07140a18440e8958b17d5074603282650592131c2ab86f305520aac08f884d12f20ef41dc87c50f7e04243db91af0ec2042c67292b506ba0d2c0e881530ece1ea40fc874a823f0aac15480650c220e5419c956302121f641de952a81172efc040808b0ace2ac430691eb023e22643a888950fe618ac5e6852326ee152c1db84971f21047e3068925175d022e1bb8bf48103022c0408d0306d6078a045c1e306d6022c20581e306ee02041418d26811702040f1836b19d102060408819023e022c2b5840b0d725c1c5df4081977e102c08f81e30116087c20a92310ad607d42b48033059209ec35c85670aae1bcc263918f2b6a1d840a9815504720ba426f83a70102135440f87f3100622549e88a73019a4a54508960c85d308e4205811f03c6022c10f92312b6a05540a982c90d72155c37984c70ec2463c20a856b03ea15a4019827b0ace020426a83fb103e1fcc401889527a229cc066929514221d9c3f4874b074e11ac2c083de84730ddc0f1421f86ee1ae469c84c70ad6)) (q (ReplayFast.packedGroup 6 0x4e5c1a589d7186a1af4b004011802213b406e816d06fe186c296922f114622843f9919700920c04045810b000a24a4160879d11560cc42cd83770a36058421291ab154e40bc34984c30d461a6426884cf25b652242bb8013061600ac0c880a3044607ac15c803b213640f486d81c3076e0e6c7e889d709b1022e06e816d06fe14b491788a1232e0d4c38b801106ee022c0028ce702ed022eac2837f0a5a48bc450919711461ff4414863916b230fc574826501160d5c1368b8f0d12574455384e30b361a641e983d920e5012606e816d06fe14b491788a1232e0d4c0b98377051a339c0248bfc82e705b454b80dd06fe14b491788a1232e228c41480110e2e042c00296f512521e745fc8bff22e205cc2cd8aa7180a0f4c34c952482170dfc5ac85df19ce0ddc59640dd86de0dd406e816d0e2e06ec18d810b12da08aa14bccff000a304206ec16d03760dd4085822b0a6a228c414837702da004428b810b0a5606ec115873b084a2a9c34984c30d32134426780dc8457303c0028cf281bb042c27183d30c3603741ec8b830c7634841e085912b55042e60980051a15037627183d307b22e0c31d8abb01ba042a0b6c16d06ea2d74114c00517e507466f3800518a9011e35e8621008d05b61ba801106ee146c24484ed0e720aec86d82a3000a31720b1c0051b622c8c67f816304ca1b04ab141358a12003a008c135002206ec0e8837706de146c1ba8a41117622e450b8a3d02da5ca4525416d84ca1bd4319849f055a47e4305886710de465c3d985e10ea621241ab95910826105c20d83a105aa0b4cb06822a826b0dd409a8ac5052e294209ac1bb06ea04d41b78377002214b491788a1232e05b450b8a3d0116212451f815109f905b60028a1d2ac629ba09aca8b07962902008c2b7002213e41ba8a35052e39b2008c36f213a0dec1b780110be645dc1c640118022146c0be851080230b1c276837b02da1a4c0dd86f70a361c7c09a916520c607ac11487110a5e486400884b6858f0dec15b91772a0617cc89c42b786de0e3210ac3e92a8106ee0dd821506ea287a105c077041508560dd81d1800a28d20bbcb2d168a2c3c2ef8b22807f00fc090414d8e2e191c3a1821c826f15648cf412786660f8a008c51b2af2189c8518425030a00440a641098db22172024c3832aba466441840478e7a1634ab5400586de0012019c12703710016019829706ee06e40848047000a33c4684918710fe484c0248d130a76475c276895913c50126b188cfc800b00cc14b83770372011c3578005160a2c2499691870a522e0c44286410db605dc58191d705b62c2a002c377055a001419d82e5021213b4024400580660a5c2448033052e011c084836f06ee06e40e881370a42001420541d196120874684413780660a5c172804702120cec1b783770372461c43e8887102a1d4409b932f00ca4ffc1e99649298258acab99339070245a209bc51d056d042619d82e50066085414b40498652491c0e84047852e00cc1a980490676011c32082e504f6085408482bb026e0ab42768328826f0d4c5dc919b062a56f45e382c717a104269c9821d13cd011e08484ed06760124019829704f606e416486f50d5e0b9402382a7026e0bac4bc81f104fa0d743648215230a21fc8cb9563256a0dec18686210d7a4634a79956d2b3d0d7610a8be2826f042402480330f7e1f248d788892ac6461c1bd81370d8a1b2441d8dda826f0cec01997352d66166c2aa8d9c808f042419d8033052e012413d81b905921bd43579655226a41bc1bd830d0d7a011c0f88136861b2dac36e883b1baa36146d78e0103e714a4597413782120124019926d2b161f2430b8889230e2e4428e96612046376a023c033052e47dcb17859b08120edc023853b23ae058428d83fd0a21011e024913502120cec019829704f606e416486af05ca0d742ac86c9061a5cd4442887f111221643e0875305da0bac1d1803103ee07cc09b81d7008e08549ca8d7a808f1b2431b88250b12011c1eb931286bb2edc10a8def1f763622084c4ed06760124019829704f606e413282c90d5e0ab4305856f259a04240f8835d0a7611e435e847688f30b940328d831a5e36b223bc64709da18848fb918d04ba096c85e435d8c8e00145ec86210d7a47dc8c6825d03a31c4c885404980660a5c024831502ca0ddc0e8835d15ae14ec0b0851b24b20e2c565435d9a5e2c64163c035230d0746172829700660cec024821506ee0c540b28b1b06760b2437a86af165613b43659187098a14a443f81d11de6484c29d8b32842b1ce431e93932b1d01261bb8ad2806700cc81883548067012419d837705ca08545df96b30dd61b14364859b23ee4bf40f89489076e0dbc01986af058e34645c18fbb284a33da163c0330d5e49b43e38bd7103a5c1a10ac215177e21fc3e0835d076e206c3579707058d0d76024833b0d5e58bc0f882ea858f00cc5eb4215842a0b241b78d0e842b0b1c1648033230e0dbc10a40358a4600d210acd191a0639a401a404980660b94032829700922f82085c013005500ce1b7847917160a5c0dd84790a36058419d86af0dea0b2401985210a1e130c5e684ed0d9614a46b58eef03a100ce1bb847915c20a5c0dd8479175e11e45e6918710fe1f0493681f700660cec16486af05da09948cb835d2dea1bd427c8bbf01da) (q (ReplayFast.packedGroup 6 0x4ad41bd9363195231dc6674049800a0b941bb8e89008e0decab1836f1a390036000801b001a0124002802f029a382a024c0050d7a01246ae874325550126002802f17d6128c033400d800200bc00d800d000a2eea006c00505ca148c1bb84ed17d60124034800d22c24594395912b09ba436c02e8395055a0ad40dc8b1c8037006c21640d3810231a200dc375003500ee365816c8037000400d84ed007600bc26583770022034c5c78c2d18520e4c31e8173106658c461081b9147d05ce30d86cb06ee1fcc3fe961d12324924613846d0ad6423a069c0010d9600bc265852306ee4bdc41992310fe620a43fe883d0a96126403280d302db1ab4b5886a081a7290c0dc8c2e80cb020488e8c4c807700bc3238069001a2e3c00884ed22ca0e4c3a1401b800200bc26585230de60ddc313851d06ea006c35e836f265e00ec323842d0d961d0c27680d30c821b6cb77859b00ca576c8b08eef267e21f4a5a881522560c3c01a40658c8e4cbc3a1837700ca06e452140658c8e1d0c36d83770c825bbc2cd84cb0a461bcc6178c1115d21064319826504321f3c33d806481a7191c28e932f0e860dd41bb80d3188a34bc61b81b91491034e28e83750996148c1bb862f0b4222341ec80d315ce48243568c2e81a7191c997874306ee06e452186ad1a7900ee1ba8b5900360dbc35e83750c4e10cc000802f0a461b2c01d89411286307cb7a8c4d23e65b2c01a8833108258c473a403b8a3a0dbc35e83750c4e598462382ef2d96301c41996311619006e1ba8001005e006c634842d01a6319439c803a81a71b2c291864701a621a43fe816d066a0ea4372416d8c821b6cb338c4281a70ddc56c82ad1d2a12b461a81b9148d006e1ba851d0c4e10cc000802f0996148c1bb80d3085a1b2c355818f0332232c442887f10fa0edc40b881b102a4ffc27283f1074a006c1ee87f70ef21e943ee93e50505006e355801b2412125c9208ae6829b0dd404040d386ea0004017808100761ce41ba8b5680cb1b2c415888522a2138a01dc51d2e4d00be1bb8011007600bc313851d06ea05cc62b8aed18c210b40328c5b0e7218f41b781ef029a3102032c2ad0d96063c0cc85a91196221461983b7102e430c920402f8076004403280d3007605b41bb8011005e37ac59a8d4717d6128c5d992ff267a207c2ec881723f100be3a18011005d05b6008873906ea3182069c03b06ee00440b680d306ea0ef462b8c25176613b4138416d807605ca032c2e500c9034e0088377094900ee069803a823b099415692570eaa1f640f8881723ee166c71f40d3800a034c997818901e713b40cd819d032a406c7e38f491eae01f484b40d3802200bc0088bd6805f0e4c5d9400180020dd406980f300761af45ac802f0a3a4aac1b784cb0da214ac38b82970e8612f435d935b04562064085cabd153500be368852b06ee22ac97b8415052220d441b9231266a1edc6c5883d0bb6173c31a802f17d6224c35d80470a960e649848b3d08720a12079c0d306ea0dfc079810b0bd206ea085c3770da214ac1bf871d1142465c5ac8ce715a503ce0088bb30da214ac1bf871d1142465c06983750215034e00086bd0c4214ac002836f01e6228c41487fd01a65704b58893c81a700445d9852b00020dd406988ab06de03cc45092130e2e1af495587430c8e132c368852b2e6605dc43b801927fe48ec0eb83f30952204c40787870f1e13eca58841f01e22b04932815681e700441e893ce81a714ac008836f051a034c0088bb281a710cc00286bd0c4214ac1bb8011086a39bcb658c5b1146011c9268c58807700445e9402f802200ba000c375000100be1b78bb319fe132c548400182da14ac1bb8b5900024afc01d400182da2d6429583770da20dbc01794790022034c265826d0001034e29583770da200bca3c8011182a316c5768c5718020dfc132871d1146228441487fd232e57441a583570b36316434483de805f19fc3558ad9182e0dfc132940f0e3900060b6836f16b2004415b80011042088a000c4cb0da214ac1bb801127fe1394b6683d10e3a362c45288a311521d4495187b70ffa1d4cae886e90fe200bc19e80f30aa2034c00040f38fce1c72000c3f50ffe000408e878923c200f446f9635126d000600080f10a064e92017c33f067a0fd437881d7072e0e6c38e88a3005e1e2408e8ac101e6412c0fa8874805f478401e802f04fe237a15bc4cb0da214ac9ad817710321a820ddc6d10a561c7445091972426228c41487f3108a178c2ec91ef11fd05b6368852b0de20ddc008816d03760b241bf86810e3a22848cb8ce715b21f442658bb2851b132c136d29f106e088e1e88d8a837705b41b7800519fd043e07692c5021d05de41388292426228c42285d918d905b6368852b0e2e004437b84c50d7605b445586270a3a05cc449801926b6074c24b881926ee0edc343845b248256cc29f84ed00b105ce172801100c905b626282e50da214ac1bb801100ca1aec992889326124c1c905801926b62b641cc84370872176c912414da5c632fc2a040dd873250ea045c64519c501266978bea8077053456c4011802205b438b87430a365c9a008c3750376004401d8d67000a30ba01dc0dd02da0dfc0dd803b000a434201dc0dd02da0dfc30d8717037630c45ac852b0da25bd49e78bfb114659f441487fd186e) (ReplayFast.packedGroup 6 0x2bc20b9c0010a3d05b60008b9a82c70004649414d80022cda09dc0011b8104de0008caa824f00046d94125800236da091c0011b4104760008c4a821f0004592410b80023402084c0011ad1041600086c281df032c94c40d38ac259c2068c3fb210102ae67b85291a1d026e000928f1bd1021e25784908103000429d966480cf00045ac808100ce2d44043831518162ffc04d85cd06c62fec0b284ea813700045a8808716b20c5460593d90002026c3498b51010e2d6418a8bff0d96049444a87f3105213ac3508aa71881026e5ac8b51010e0c5404080670df22ffc04d80ab01a603445b540d38002302c365860d099227f42f58bfb22de166c16c8fcd2e225092068c001013618745ac8b51010e0c54605808100ce18f45ff96cb106622549eb8fd515ca174c02b8845188102ae0008b5916a2021c18a8c0b0102019c04d8bff0d1a1b6c8b789fd16d61864b65970481372d445ac8087062a2ffc0408067180e0004605876d06722fea043c00116a22d640928c1d17ee33849d9408196b202040828bfc810300045ac8081183a0dcc609408180022d6463a926506e62ffa033cc1f181a0c5462640658b8e2e3a02ec001146d011e0008f20807312142c7401b80020de200ccb831476296a008c0010641003600087410799001630e863f1122026c0f1400180020ddc0068b2d000a0dd4575400d801a00045d8400d8022006c00083770a3a0dd400c8b59001a0d5401c8beb146a182c15681b9065a35ca01cc353208a00e41bd963124d2558a01cc377208a2a841c58046801b0dd400c8b590022000401c8de70afe1aec2638527001a062c92682cd0596229445188a110b2202c909820f05c500e6008801b06ea00645ac80010a3a00e41258fab06de0004685403996b20ddc1b7803900ba13cc36f81d10e4232d202ec6bb1c2a2e0c164830880730ddc36284f317c9006600d83750a3a0044313800106ee001400c80390d8a1b2402e80d309e631ba02ec00106ea001402e83770372291202ec0010036004428e8375000a5ca46288d2f186100e635680050072221443f87b7102e484c40d96312e0e0edc02e8065000a0dd428e862706ee019c9208a9b0372125c5258a47055a16a43284067800a30c2032c3750a3a1af41b792fd2c5e59840f880650456331c61c406586ee1bdc210825680bb0dd428e80d3187a4cbc54d8742807300141ba851d0c4e1bdcb5992490b36017401c80650d7a0dbc99791f700ce30f43a18421222a18fc0434067800a59840338a310ada2c32033c37700cd0196002837701a60194033ca4d03721012032c521000a1b7451892372da90176924859b000a0dd42638d2f2c622e54419849700ca388462840398d5a0dd428e8627086600e4210805d103220f4b8390950a9501763568005098e48c427d85e30bb2017406989411286019435e932f0442210410c8e7480bb0ddc0dc8005148900e600283751861006635684c71b4a0da43638527061221dc9ad80190276206443e849701a25c1c26d84d724920edc1fb80ef021a0924920877d125e4782008c0010021006e000801b002300445e0401b86de00e400d8001179a00441e880aa80930aec240403980721b7400d800106ee0124550838b037220ec6b98beb0a4a1c0c9648633063e375a024c617000a0174024873906ea4b8c522405d869e28c41934049800a0dd4628403986ea00e2023c1b9097d00e600d84c706ee00e429396a3106e229c0248005042e1c845b5924d05222fac0238cce809300e400d8b590a4e02ac1819325086a300a01cc001002200e453f834916b20e4c18296488073006c10b8005000200e41148dd70e721aec00284c70de60ddc0088047265e2afc65a8ddd0dae1f5c95a8120807300145f5801b06ee191c2518039055a012402e8a35037212dc15d83e121ad0126156808101a62dac093836f1a3d00e600d8001007201245ac805d8946004475d8393024501260028349196a0ab4251864706ee0ccc02482bb07c101268828295217d00e600d8a7f000a336c1b7811d1a4900be0278038803700045c8400d8a4e3f5a000c001005e006c006804900ba019c002852306ee04245919325162504261b78001005e006c006804900ba042439c84ed00ce18f4172861b06ee159c23680050a46066c0c4819d032a07ec8058f311f4e409c03e81d519a636ec0874109800a1ce403384ed0c7a0b9430d83770ace11b4291904506f60dbc0b193251e0e422a033c63d05ca186c1bb85670e7211b42ab80050a4614741b7904509da0dec0b1908b03f62c3c1648a1d03724b8c58e810915fd017602482e5010200ba024c005005e012402e8d5d005e012402e800505ca1474705836f1a4a0b2403390ed1c2a156426586f323e6370c3cb81f3103a042c6cb4067800a0b9426586f306ee1cf45cb91f309da1b1436f81f11dde4e4466d405d800a0b9426583770e72017427680670db61cf41898d4f0a3a0dbc7778d1d2bc62dac9718ab480cf1ce4002805d09da132c37980670a3a4aac1b7932f208a1a9c68e8e0306f60b2477786d52365019e00283771aa61b543318d31037229ea02ec37715b21af49558b1280930014172802f06ee10cc0248ad906de2c8c0238b0f0d762cf41648136809300bc97b883924c220cc21980050de608a439c863d00920dbc09082c92ac6))))) (q (q (q (ReplayFast.packedGroup 6 0xcb210dc17322c10226164833b261a0e7c04482ec8417009c7d141e9a30628a20c7c44b065505fe41c8b7482f3058c50a416782a20c5a0b1cad723ae02045658dcd112a1ff49db8adc82bf09f4077412d8c3e1be4105801c82571fe49774127879e0cf425282bb28760db41d482a2823b149c2958294823746545ac411983e20a02087c64702f1030e18183671792439c38288950ffa5ac45d840618de6461c265887f11f6484c2ee884480a70c3413891d7230e0c3c43f92132c6204da00cc2e50692006419d8053061a058c13882370a520c3c29d853280a70b941a480290e620014090833b216900a600c84ed00520b1c165852900a60ad4485853b1a0e0ada029c13b098a1b64b188af5106613bc02981d304960f4c36d95250cce16e484d82d30692155c1a78367074e0ada014c01909da0cdc0148123021214a40618bb306961bcc030810b06ce0d2408e8eb111f5018636683371d262e3c30e84190de6048c294831f09da1be41be912d21de3b0c392879f2b720d2447d8acf01721aac0a081271fda53cc08c8061270e3ed482681d706e2043c89a92b504ca0aa43ec889f022207a4406849d07aa11d2061c90b0a76341c085402980325ac418a887d102a00a4485853b07260bbc1598529079500a6b58887d102a21fc40d9213062a1ab436684ed00520ce417181e3064e0e541a593112b821bcc422970727760e9408d806585a25caa014d6b110fe484c19b9631052a03841a583670692062c7588eb511f5009e909874f0cf9006600c80270e4a01942a089ab02ce030c1a48a4d06d64dec2768eb11d6a00a41828a811722439c9a24029949a00a4116812b15164d1453d412b8d960d7c565821b142d00a616c82c10506063c26288fa804f019439b8699000a0f0c01382d90582095c19b837d225a383c879402789760acc090812b14be2ae41be83d922460fb41f58027005201cc03a879f025208bc785412badda0d8c3548a532e3e51cc52c40658a421cdc00283c30a5212ea00cd2670e620014032849b00320f0c25d82fd1e1a28d2032c7350e6200149338019078612ec27683d922925524a1b915709d2126403240e187462eca068cebf01a2455206bc32d070e540c1c393c526c6057c0b59672816f3d7c15f832e809703841b582bb0572096c197842e800b00141b586dd15960d0436d86c5016e242c019804b06ce035c115831b061e09c40dd82c52812461206bc0d7198230046c78dd081af185426591b1193a101498a8c96816f1b74510404b86821b7448580331ab10016276836b000a1c9c02586dd146a0cdc6a89110800b012c00286dd0db61a6c06b9501065a05fc095812d243a01cc0358027003e0d9405b83e90bfe40aa0bfc04b0dba1b6c0bf95192d5e08c4156417f81ae0014a80804b0dba0d9c1a48a4d059e093c84d40d78096035c13b86dd0db60b6c183909b2a3205fc11882c2860f1b746a842db8096001406b8277057656ec9169263049e06248314277800a012c1a086dd0db61a6c1b3836506925b5c13b82ad832a0b0a13bc349149a0b3ca2e90fa81af1b749f1812b28b601c403582b92135012e00286dd0d36242c1c4803302be0d9c1b5873306ca0d2419687230bda09dc06b83d70096069ca9f8485059d012e0af81cd032a012a0bcc32d19a9001615687250e5a14840bc83410dba1b6c362869b09da0dac16d800502be0d9c1b28349045a5b5c3828307112a045c414939718924442002c1730a82001426042db89da1c9436e890b06ce0d245269110855b1c9436e8367090a10fa0bcc05d006605e439286dd0db60b6c1b38349055a100488842db8dba0d9c1aa42ad86de44020bcc1790e4e0e2492f83410d3214a429182db2b860ab20bcc3cd0c7a0d0436e869b06d605e402e803302be0d9c1ca836506920d542f6827701ae44341ebd39b29e251c415c85bc879b0dac196833c86830c0c1b5836716a60d9c02483cd21ce1b6c3468ad5260a225c44a8bc517924a8cb36834117850f3636e8b6680930cb402443cba2e22e0a1decffb22c213848a143a98d6a462a19ec33d16290aae0b082aa8003000423042e980020ba213ac00104e90c9600083248747000432d42fd80020bf21d0c0011b790e560008d6287270004657438380024a321c0c0011e510de60008ebc849f0004127437780023a921bac0012cc90dce0008d3a86df0004b70436980024e821aec0012c9d0d56000958c869f0004aba434b800236aa19ec00125c10ce600089a0866b000439f432d80021d12194c0010e810c9e000899e86430004706431f800226f218dc00119a10c4e0008c84861f0004661430d800232da185c00117a90c260008b5a860b0004551430380022f2a177c00119e90b8e0008d7485b7000454642d980022982169c0011c110b360008b42859700046ca42c780023792160c00115850ade0008d22856b00046fd42ad80022aba14bc0011a2d0a560008dce852300046f8428d80023712141c001153109fe0008bbc84e3000464f426d8002337212bc00114e1092e0008e128457000466c422980022fc2111c0011c3908860008d8c843300045d6421780022fd2107c0011bd107ee0008d2683eb000470b41f380022fb20f7c0011b31078e0008d7e83a300046ff41bb8002302a0ccc00118f1063e0008a4e8317000462f41778002) (ReplayFast.packedGroup 6 0x2dc004412d825a0022024c647009100a60148008867b191c19e4087810e00221d2d2c70011034e069800887471174004414b8296002200ec01d001107960f28008873f11ac00440018c8e00021ced67100110a7e323829e8017002c00440a1814200220b7c16f00110e56b3e80088403080400443878b4e00221c1c56500110dbe3c6800886db37dc00443658b7600221afd5250011084e109800883c3078400443559c9200221a7c52f00110d06289800883bb07740044337ad260022197c5910011071e0e38008865b34dc004432b929a0022113c22700110ca6b4f800886475904004431faa36002218dc64712b10c5eb718008861313a40044307adfa0022182d713001104fe09f800885fb15d400442fbacee0022176ceb700110b7e88a800885b7550c00440df81be002216cc3e700110b4ea54800885a350c400442cda5a20022163c89100110b069168008857b191c93542bb8b720022151c5bf00110a66333800884eb1994004426f8c7e0022133c63d001108de30f8008843f1874004420b8c3200220fec66b001107ce25a800883bf12c400441a1895e00220bdc4ab001105ae259800882c719cc004411b8ce20022072c66f0011020633680088097149c10540339ba2046a00bc017018614840ef803312160d9c1b5804b15ba2d645e48bd3175618547a6404b86d60d9c485803303be1aa4025833b15922d4c5aa8b4f0c2a255a025c36b06ce242c01981df0102012c564408183be0dac48580330096058c56a802717b9012e6e8835f111e1a0c365923117820e745d04017802e0cd40b5808100320dec1b5836705be21547af80b70096530ca789111072e41a2040c36b002e0cd40b58081070a215405b94f1225d020600c816a802f05ac00b83850031005e0ef81f306ce0dac00b8add16b21ad40728bd3153a05ec2908bab03420202072d5c703bd005e0ef81f306d60cd4354801705822a7456b918b15a9005e0ef86a90d8e0dac24b816b0c2a4c143f58895111e1ff48bf8017043e364c29396a7249a1f4c6f0839916ce50ec0fe80e5178a57d4b20401783be2a740bd8521002e2e7a10fc36716aa461c5e041f386ce0dac0ef8bf315c22d746e888950ffa461c5e641df86ce08a40ef830b1216085c18483030a56461c0f9887d06f645fc0bd821e83bf08a4184830303be085c0198219230e21fc909963104fd077e18482290676077a10fc535043107ce365871d11461ff48c341df9b4a09fa0b5c36b000a0f341e78367000a0dac00486070c620ca410e8ac904ce2b52034c30b060601a40b64005800a0dac15d4005800a0dac731824a800b05ac004803312160dac25b9483000a077c86b915b0bde3b24394915883bf242c0b58172800b0e2400281f282d7087c48584252c7e14640b5836b0a6e077c14c84c0843f0cb41b580090576129419e8cd504961aa48f6889511321ff43a88649009107e61848b53169e1db45a841f3865a1cc20bac6ad2e0d028631580a080ef1bec03b416f8806021a0a2c145046d022e37c808a824f17f410f40d784de09d2050c023014100260048bb8810318e427840658a9a4f2c42089d717250026519806517a2020400481f3006e2fba040c1f3277e223c918827501ae01960f9800900ca02042e8406580122fbc0f986b30e0a223c8d7917f076a2ab2004ca3300ca0a8c0044065801207cc359806514da344c13a870503f233c2032c00900ca07cc3598705111e48c413a80d797a2131c1ce8ba880cb002409381f315561e9c44a888f0fe60cb40f984c72462233c46881510d661bbc9e28a5d153e4f9442286d901da1074032400983e61acc382888f22fe05bc0908329058e0dac25280d71bda00220b7c16f024207cc3598705111e45fc51982c7059a05ec106837b10622dba093c1f30d66049c0b78a33057a0ca4382888f22fe04840ba90210a720b361638bc70a6a2ea2163c36b079d0af65198127054705bc0f986b304ea242c38288990ea2152c8eb8aa4824f2f4409384c703e61acc382888f246252c49dd959b0ba60af413a82a2824f07cc5e887a7111e48c4a588a9e81af035c1b38329024d0ab62e793b083bf05ac0ef40e38c561bb40718464854707cc6b891b11b9508fe22f8fbe83770b240cc41a18d8e37d20bcc32325d105de0df8f9282bf08fc0af414d87324dca061c00507120d72030d1e10efa57ac804405383425ab200cc061058e0cd4485803306ce00141c4835d0a4200e40bb86f30032030c265814d1086223c91884fb24e617745a788fb1755006631e8179054606ec115805300310a8e30a88430546225435487fd2b5905e664c82ad061905de03082c7066a242c0198367071200e40bb80c3195905de0bb830f19821b2c1af4177866a053442188950ffa2d545e986b52765053631e802880c30b1c19a890b00660dac1b3800507120d742908acb018601840bc814c80c31bcc265806109f649cc2ee8ae711f62c72030c837113201845ac93d902ed018641b889900c24e8c16642c786ce00e41b3958e858b00e488842c3800a0e2495342c18d52148456a918b15ae14e48668ad0857f19f45d942ad8c2a1eac5b342a3979208ac66087ab19390a0e31f84af081e243a13bc0e51fa5095e809901f1f9e3e5479180cd07f6010a12ac3830241092e196943a846f095417d422f8cca)) (q (ReplayFast.packedGroup 6 0x2ecc14a80e103c651ec1488001004d02f605e80cd004e2ecc069876d1b35034e5d980cb0d52181c1c5849f0eda23dcb908ba71b91033606580bd17660c5464d8d6d0dba009c1c5888b112a35bcb348d78817b032c06680bd062a034c5d04047808e4e4a069cc6b21ca22643a8888f2462225441482410d96148ca5793972abe16d42d982930a9502f687288990ea2223c91888950ffa20a46b786a9131a35846b282410d96132c29194af11e613942da85b30a96153405e8292819b032c354869f1a5e2ec2065c02701960c940698d7d019a2f22069c0cb01a60c945d540d38c0e03463d58bc880030e2c00040cd8eda2eca065c2b5004e0c941658d2f0275030e19a8047001d01767cf8f151e9e3e6c7cc827d068d013e12f805e801f003c29d8026809b0e84114400f801e009a021c0310f360182007c10f021a13b413380c32b7a05340078737056649640e68699199a05a402195b90175010e15982670e6e1a6c16086f9008600e400a82ce8087017407a8139033a129c8de909b053207f406882cf009a08fc1cb823d20c23cac8048e9f019a0e0200ac0cb2a7e02341a7400f802a04340a6810f09da099c37c800f0392010c065953f0a2a023434c834f0e5d010e0a681c901aa3ef413395bd018607fc831890f059e1c9c01c82e5017203ec09a812d0336129c11f92e908b20f040178ed5199a0914188839b20b63cac02183811f95010612c8586801f13b413395bd021a05340df800f0d321a4c37c80fd021e005407a813909f201048218f5d20123e7401c807f05ca4262020c06b00e2554c82c82cf00720e6c238804e801f005413395bd0186043c08684ed09f2143c28a819b033a0104069800f0e4e09dc88880ff9a9241a2069c0bf003600e413d900f1f5a4a1479c4041821e0054276810d0a1e066c09c819d0a2a10942ff81bf029a099cade80c309f2034c397800f003600e413d82cf1d96093c13a90590972194c1ce83ef07fe05e4020823b02521d343ad80e90f1e1d9c8079295081a0562069c10d0a2a109400a814d04ce56f408784ed0e4e243c1cf84b900ea11c41624015821a053413395bd0df20d24adc879f017203ec17c80d31d36050400a80ff0e4e3b441cf40d384ce56f41a482f905ee1e7c08681ff029a0f9417295b9021e13b427c86f9039204c478d8d9101aa1a640108079011e02346ab872f290e034c1a783a3271a49fc188823f01a200bc76a9099100a095c030875b008615243b38e22829b002c0dc413194ea05a478d410f821e13b408681950a1e13442858027035a13e40c8818d202e3fec8b08fc31e8e3e047888131282e14a4844412b8372009a08fc38b004d043e086819524b104360b0802681c720cc44a93bf057d033e0b980488197023c23d953e814f001416140878bfe021c10a408b8196033c79640118116009c0ef826f034205ec053844b070a006c169885b002205cc0b0800a8023009c0088048814f3544045802700220e3a045c33501160dd4013408b866a009c1a48371037101760e5802680ab0c940134049866a4592019c033008e0cf2019c0330092569c74386b3164e3d52024c48b049500ce2458027064a043c023943b067a3b2435497230091009e019836b004d00ce51a8a1501160cec02e8055006622543fe8a2b2bae28a2045c055143d022619d87c30ffa1934175405782f63e42013c0270241015601383670241009e19f802700aa28b2013c057050a148402e802710fe038a02bc10d142a0dc4044821d0116287c0538a27008e017450f86b5116a099c8bb8a3506f6015a053c05d043a022c0bf92612746223c91886dd29fa0dec72285e303d1022e2918a2a81130cfc10e80552cea0dec02e82ad145634d451a405780ba106424691b9004e05fc352815502a61f8c3e49261098e13341ab82691162287c3a387770111015602e82ad05aa087436e82ad00ba015c22b888f235e22543e18ca711361d4c44b88171006181c16486b505ca1bec0868a15116a029c9a08e4502a209842ed85e3023e0154512937d014a1464045937508520af434980f781ee067a02ac6070946193c095843b087a0ac402a40a780ba115c44b88170c0e0decb298a27095a0174814814d1451015e156821d021a285402e833f0dba099c053837b2ca628d45158a2706c609cc5128057145d029e053805d088e1f8c08f93a3112e225444788030f8646bc6538e4504c217541358341144e22d45148a250b860eec8d48a35067649b40af8714814f099c11b82c900ba1ad4212851902ce029a19fc2ad00ba0b5651c86bf14550ab650f8285821a1daa02ac3f900a90926368852b055a5d4210ec353135504360868353071a28a402e8b1f11424efc44791af147228ac2958aac821b28a402e86b32bfe28841d4805d277e22543fe87f3112e1edc35983a705ca099430a86dd146a135426b8107043a099c142868505aa4924b59824907f20cc419f81cf021a07c43be8281050e22d470f4285a77e22643a888970f6e1acc13286150e125a0c1bd87370a4217142a683990f5a0a143be87690f410876023821c875301741d3835309861a241ed909d2d050e9e50f805d232a22543fe80e3943e28d48c38a2a800b191c00240538c8e038a006c64700190026029800885070a0c00442c385860022125c6470495006600c8008816f) (ReplayFast.packedGroup 6 0x8e4795905b00821dec07784a91e39004e06984ed0006062406984ed00060654069838909da000c0ce86f90002099c08f80d7000a0034118821f1b22006c172803f038a4faca7a8013122a00dc00a95b9016208fc01782cf0d1e09141cd801d0892010a01fc38900360b94598900120363f1c7a480850fb9004e05c821f02c60c5c0b5844d03ba17240a782f70af9003605f82b9001a064c22a80d5090d003605f82b90002065405f8ed50ca6508c0654005823e0e2406980d709da000c00086f900ea01b403883eb000a0cc401c8205017208cc006872b0e4e03f40098195006f087c59882e9011e023400e401382b60574029400d85ca08d4038806d0002034c10f8045001a007c03c815d084e027c00e80b7011a11341dc8f63032a04a46c88f130eb647843b3877d01323c94af58f1e801b081413386f904f2014c1c382dd1da100160008267000a0ddc888806d000249fc12e8316800b035c038806d00060e24000821f023e099c00786f9000a0d2493f825d0172039408d8727002a03f40c481951661001603a83eb00e2000400281a902520b3c73880ca800b43ec5e4830306c212fc65885251fce3ec498a941c8007035c1c4811f0002099c00786f906f600140069347006e06c40d481d903b605c40d6804f007e0164056809304a6004c01c80028027087c05c82ff063e0b74009805280b34d1c01f81d30002087c00d80b900b20cc4a7983bd17920c0c35493e12189016600d820504662e8c062400380360b94001403f8002071c1b88039069200fa027c6db065d00fe02796d7007d013e052821f089e0a94a4982da807f02943d7828f04be09d488b403781ae00349a380050712047c00082670df200ac0f9844308a2113c0cf81bd036a459401b8275049e0d2400d91c5029e0a84b6b804e806f45940a8809104c20004015837b06e209e411780bd077a2f2418186a9218a223c8d7835b024100ae0159062801b0034015c37722c90036006800501ae0e24000821f023e099c37c906322ca005439382750056006c05c93af002600dc0cf8b3100b20504347403781ae0e24000811f001e1be40ad81b5007e087c9d7801303e6003c37c803700a7087c102868f00f6007201fc00103e6017c0e4814f02b60d2401bc18505e200ce1d994ee8057093c00081f3014a02847b2819f29de0dc40ad81b508460d24015814f0405003600280d70712000410f811f036206a40ec81db02e20644109845b29de108c213800d038e3d941b881490072442a006c11f0002099c00786f9003602e40758187290a3b440728727000e130c1de8361097e016c1c940058002087c133806f00ea05ac002845b014a0ae40b1872b0322418a002c06f01ae000410f816b2d3602ec08f879f00ea01cc1c482670df24d1c06083c70612046c082872b0e4e0ae407e8371007211bc87d84be800743f47f2911309c240b2000c027000600140008216800b0004001800d04f600fc0198003060617a41b440018066000c0028069064a475c00082ef1a5e0a5a000c00300d2475c1928000806709fc001c003006e098c0198003006e2f5c8f6888f22fe011c8fe86d11781011e00b83d0806f00dc01fc017024100de01f86070e0e22543fe803700662d745e6918717e500fe019878106e200dc14f4033800a048419280010007000c1b88032800702d41b580b500a6034c25180030f0202d4029827b02c213e401f82b1008e06540ce819b012e40547e08f44812f0ac43c0805304f6090ca6e8097225e058427c8f490906406ca09928501e205dc7a94097873241a2023c1612cbe03ea01fd43b05160a6c7bf86fb0c5a0f142158902800702d402980d30c0e0c940238707112e205c09080031efe030c2d1862d2b7a00fa001c0470c0e02d402980d30e0e225c40b888f235e22543e18803064a544429d827b02c213e415382b1055e000c92c81f9032a1ad47698331257607c408195670d320d72001c44106f60e2c34b835706b2176c2f1826b0c9610ec21e809707f2120ca09876701d2000c07680f10eb604bc08a8f51037e3e3a061c6070e0e3dfc44785db08fe46bc7228120816b005c00d4053a6fa029421285190df605845538c2b0d261a64029842906e203da043c027041e088c365810f019e10ac37d810904de07ec37a81612e4a14e434984c30d32133c268828d0186082c17e83c503ea021c2ac80b5267e04fc0dd40c3851a034c19083ab077e030c89d412381860b42087c20f03de14a40698109051a5cc4403884103ea088c1ca83788213085c034c02701a6042429d806882130c9410c84ed06360c0a069c0d302d903eea88915a81a703ec0698b9c81f72e3c3598705112a1ff407d96b1173103ee07d8b8f0d66003c382888f246222543fe817304ce009c0b28109071632cc2908b9109da4dcc89583972bae34c4b188d468213321cb188c8a81f7009c1928b8d171e1db45c840d3804e005c090837f172204840b68b8f0d660922066c3490072445a065c21f088a0f1205ec0b9040e0c7a055c601071e44ba040d7610155015619a8080808f011c8eb8026808f003c02a9483001d000600080bd0196011c0698109062a0332069cd2f093e048c2188124819b042411082e3006a15b2023c641019a011c01340cd817a0004065800507264574084831504e1000605e80cb000a))) (q (q (ReplayFast.packedGroup 6 0x13b48d580d302c24a4c01183350a5214ac0f78d971ad6459477c8efd20364f3430986cb098a01f444a8f6705ce065484b80248047000c19a802309da3d2200ec00d0039009600183351ead003e0079004803b0cd492f400f8f963f22006c00d0336000c006853f004e058427c8029001e045c00e84ed1b220cd40ce901b1f8e3d2403e802521321e1417294e306020cccb6c401f80020be417081451b0e0db400d400f8006009c19a800f003e06dc7c981832009007e001800f066a26e4001801d004e0cd40e1801f005200ac0cf813d0a7e3f6c0cf800105560b846c3832901f100ae001833509da066c7e3402980060cd400e8f56803f000c19a819d032e3f22007c01f0052000c19a80270382003a014c003066a26e2012c07d01da1d943bc879129a61eb40ab827b05ca0d4c00d401f8006009c19a801f036e0624802401f803e008e2768003033a0122010c0030091007e2768003066a406c0018335015200747898f4901da01fc00a84f902b21e543ba9560803b06540064015800614fa007c4ed1f09003600184ed0091002e0b085390015001630985ea8007009c006827f001a08a400194510002099c011811f22ee14840068301001e0d2c35686cb000a0c9c19c81e3006a00548c288331082019494f8e06800b0004011800d001e00841854003804600740068001001e0dac0708025000609c409b80210455000e0158003003e00341be8025000213b41338029225d000e219802709da0014001402b803e0074006836b06fa008c000800f01c2148c2768173225645843959164804b009c011800d0002003c00e836b01c2148c2768024803f009c00e800d06d6008c000800f01c2148c27683130216007c012c53d01ae086a011c00d06050076006801d0605008600a96da803b0004007800d061600840008267003a009c6598521001a51441808023064e0ce416586ad0d96005401a918510662104032918f1c0d008e010800d2c6220cc00a82288043003413f40158ffa20a43f98014803f0adc67d82ee803b0034013801d03720134006800104ce0e2401480a6803b009c0dc800d0002003c187813704e258c441987f310521ff4115830d002b461c01d400d804e007c00e800d002a0dac0b280d701a638c49bf8bc92dda33e200fc01d001a148c0138bc905e6059200ec0270002003c5d993bf112a1ff400681652d622f4a00ac12b0019004e9bf81750cba034a006c00d002e009a006c00d1756004c172800d0002003c13386a9002a00745d985f9062a0f6c26193d9004e225465987f3105235b4290801e803b003400980150d520004133801d131a263c9ec96ed004e225444c8c9719661ff43a88d610a421b2c4f2401d801a004c172801d06a212fa00ec4c700021aa4172826727b2009c44a888f113232cc3f992310ea214840ba84d72776463c2a6854b0f5a075c1fb87fb0ef900561728001001e33bc675835119d9004e0068bab002600349ec88950ffa00546178351186100568c38ba080270034000800f176630cc6be93d9112a0cec3fe95d71ad900360068001001e2f4c5e480d12e3e185411686b306e22c8a006c00d002a009c000800f27b2223c918801301c620a43f996ed05ca1aa400e80212df64b24650402197660d84262801f89ae275cae0401d80021aa400793d9111e48c407188290fe65bb417283db098649cc5d984d713ae5704000800f1781005600682e50d520004007802700264f64071888f10521ff491893b3002a0f6c2619273176634141ca83ca802b31ec63e835118fd003601386a90002003c009800d0d964f64071888f10521ff491886e92df600e45d9839522e2461c62c400d80260004007800d27b2038c44787fd246249cc341918509bd0036009800d0d5200040078bb3189e4d1416480d301c60cec044821f0fe61f0c3fe86eb11de07c42cd94a1076e15e46e340138002099c00785210a4a14a46598360801b000400793d901c6223c3fe9231001a1a0c36592731a09003635486e9230a0a7423183511825001e0238026800b047c07a80d7000206340cd8181005607cc0b58005006e4592002c001033606340158197023e003c37c83770e5a033417a8113075a00ca001c4ed01a6047c00082670df2000c0028007032a0dc414580390692032c888872b059d001e069800509da000c0038371023e000413386f900720d24006872b032a0b3c14780ca801b00041478382800f001408f80d3014a0004276800301ae0e241b880390692019c0ca9111001e1be439582cf002a2e8c7ba8fa11ccd001606984ed0006035c1c48001043e0014003800d04a201d402782251d1a0eba006c11f25d2000410f800f2b5653ec0f6801d004a11241d991c3020a0aec2bc40078db6099c48e83c11ca20072002c0d309da000c1c48001043e099c00786f9000a004c0e181a927fa006c006868f01960074487842321821c9c003400d81a613b4001800104ce0e2406b8005023e004c66f81a927fa070c00d819d05ca1be400681bf0462087c00780230042007c1f681291dae01ccadd802d089a00bc5d18f751f423cf2017c001005e4eb413a80fe805f08c476b82e50272124c2e48ef5005e0e6c83d8fa921be3b6c01e877d2bd64032017c21120a6018402e8f96805b01e409c80d3043e08fc167802d005e046c01882450736) (ReplayFast.packedGroup 6 0x249ec889b0ea6223c8d788950ffa225c3db819d032a0dc4007800d0d5208d41138ed1041250ec1638ea11c22022c79780d306f600743648a850fe200c40338ad904ca21240028287003f16941c0401d85fe07c417286a900662e0c01680692172236c54186850b5e1fc408840198002005400493d911321d4444a87fd033606541b88011001e003401f83650506006400e82e5004e14e402c83510101006629082d70d521b24542803115b200a42a696b306620e6c08c82fe802b003400a818d02fa3f2400c80272cbe06ac03d916c80330b94008830113ae401200ac00d00220c041728371002a3d2c234906d003240140998023203a067c755801f004e3e2488b80b31a9211c49cd8020804740140c089d71f910066000800d0012004418082e506e200549ec888f246222543f9800f0d52006401381b7050651c48b2401980020b7c069819f020e009cb2f80812e2a01e200ac4690322065c0c2906d1f9240743d687770ede1e0c5609005002a0c645478f88802b000416383070842028c06f814322c90046013800100320024006800f0022020400a801780024f6444a87fd0d5238c4ae880d30b360c1a00ac05b00e2011a008c00d006e13b4044400f801a11a400885270a56009c007818d032205f40ca8fc91e96407403e80ed02b21e4c3ca87870eea21aca839005034e3e22007c00100121aa40068015060e034c97788971006184c00885210d8e005c8368dbf1e0615240ef800f1e9610f409384110bb20b6406e934c801f000400486a9001a005418380d325de22543fe8011002e323429091650d8e0a0c295814720da0254013819f230a0e5c00781b52265005e00080090d52003400a830701a64bbc44a87fd0022149c3638189033606746468f570c0613b480d8f491f8e01f419d9098802b004401385210d8e0034004859b002a0014069401580020b1c0bd82cd0656096c2f88467244d004636380090022173c72087188023009c00486a923d6223c8bf93cf002e0402004c0270606004400a800700020044006803501a610840bd826f002a14ac36880230e3a228c41487fd0076132c27183d300125ad201dc001060e166c0c59735056900d60088015006a4124011818b0a561b4438e88a30ffa461c15a4035802200d2011c367010a004400a811d004e00ec01184ed225e41a48b381bd038a070c80d80831f09008e1b384ed004644ba01dc027001a004402a801508d200ec01e9133034606c40d481ad203a45b48028f890a565ae40289046807b00541bf8367052d00ee293916d035e06940d581b11f124074802913300fe0dfc239946f015d00460068001004e002c01b801b002213b4042912e8023000401b842b0a720cb4b9284d10d460584b2f800b04de008c01d84a71d3600441a2834324fe00244be806e807700042158539065a5c9434c86a3001600ec0df8459035a0794141818e807700042158539065a5c9434c86a30d26002c13786fb02de12541aa844b0762114c11381e5292e017a01bc001041a006201ac007002b011400a804100e6010a00ac045002a00dc01a974b004d00d600a8035099e00f201ac001002a00dc01a803b00c213b401f86fb04de10ac10583c5079215f401e81e709a2052c043403f8002082c13781a10546000a01ec015006e5c94013403b807600f4020803512de034a01dc001002a00dc0208035085609bc06986fb044e1b7c1b2803f098a1b2c01d8061020a4d5c97f824d0a4220642cd807500ee009c40a832307a605c4273809d01b6045c56d403b80021b7c113842b04de1bec105812305fa0aec1e2869306460d7c0f5847d0512031c50d4037806a00dc1b5808c8073000411382fb288e0b4201bc001007e00ec01a80d3002a1becb9e80610416201c01e86df05fa0aec349832306be54342bc8e83291100d601380151856003200ac03f002a1ab4020401589da00540b98020802b000401c8523043e00d48b0801502f609bc92083b726ee207444380412c4a000a01ac039033600dc1b88035039e000410f800d00ca0c1c11c8056806b0c0401a403780720c0401b808f006b0cc402080352b59023e0329349008101560b9800100aa05ec006405580aa064c00081db03b20194006826f06560bb41008ea680ab064c00081db03b206bc0b9821f002a09bc0bd842105da123c75381e1000500460008011032a072a001c00300a9021e0018086811b000c0874089800602aa042c00304a902060018bd680f7000c203407980060d3203ac00306e501ce00195f280e3000cb7a406f80060c12034c00313fd019e00189ee80cb000c19a406180060c8202ec00317d1016e0018d0e80b3000c6ef405380062f32027c00318a9013600183908093000c5f94047800632e2022c0030519010e001826c8083000c111403f8006083a01ec00303e900ee00181ee8073000c0e8403780060662019c003167d00c60018d1e805f000c6ec402d80063812015c003189900a60018db4804b000c6d1401d800636e2006c003001a0072011c003071d00360018023001a009c19a92931b0213b4012809b005214b45d04029800646ac06993cd11321d4444a87fd0c262f2435481611aee27446d184990b86459480d93b30aa60eec0cd807d197203240ea8fc7224e4a141c0909701020aa40fb958a804b000c013800d1b02)) (q (ReplayFast.packedGroup 4 0x543739249067600aa00ac6c91c55000e000800f000a0024006801b05160d0404093d9111e48c4001817b01a64bdc02940038002003c0028009001a006c9ec88950ffa08dc13786a90006166cae88052800b003c00486a927b222543fe8005066256b402940058002003400281df00da006400a819d033606541b8801105ae09bc17f81f1003a039c1b7804d03ca588200ec00500d601b400c80150012067435482a701b200741408120803b003423494f11e9206cc7c240058032005400493d9112a1ff40cd8011001e0034225800505ae0bfc1b886a90dbe00e47b694250b36574446d802e800b000400c80110896007402f8015033600240ca800f001a007c105805d0d920084002812080430dc40088a1509da577a002c00105ae0bfc0f886a905020a9c16383a501a6166c002401f80020064008844b003a017c097801503360b5c17f81f100124f6444b87b7032a0dc4172800f001a1aa470885c9060e034c00f8033170600b403482650502236c5419753048e3cbc2d78110803f0004006830701a600241b88e1100320044225801d00be04bc00a819b05ae0bfc0f893d9111e46bc44a87fd112e1edc0ca800f0d521b24542831d0062019c56c826505025d4c1438f2f00c60dec002801f1091007600080150336004416b82ff03e2) (q (ReplayFast.packedGroup 2 0x16024800380120034007800300220d9c0028081002e4f6444a87fd230a013a008c0010d921b2c008800f001a00240028081002a28c49ec80d3112a087c0bd84210fe6004c01240058006003401b80268007009c00080090d52003413780050036000c19b859b058e034c97788950ffa0044007800b0102) (ReplayFast.packedGroup 1 0x65001a009c0008003000a058401b800b09f2006c17280f2800b000c08680032cbe009a001c00500060024003804b17a5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31445 : (runProg 6 (evenMask 217) (s31445,get4 s31445 0) p31445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h30 h32 h44 h46 h48 h64 h78 h87 h94 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31445 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R (R Z7286 u44 44) u64 64),(R u1 Z5 1)⟩,⟨Z888,Z4708,Z888,Z888⟩,⟨(R u68 Z1853 68),Z5319,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2752 117),Z5853,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3860,Z7520,(R u1 Z187 1)⟩,⟨(R Z1098 u30 30),(R (R Z5003 u15 15) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2011,Z5425,Z2011,Z2011⟩,⟨(R u57 Z2920 57),Z6354,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4212 u23 23) u87 87),(R Z7717 u64 64),(R u65 Z430 65)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R Z2320 u46 46),(R Z5549 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6694 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4500,(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u32 Z1560 32),(R (R Z5229 u23 23) u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2621,Z5731,Z2621,Z2621⟩,⟨Z3420,(R (R Z7027 u44 44) u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R Z7396 u64 64),(R u65 Z29 65)⟩,⟨(R Z943 u23 23),(R (R (R Z4922 u15 15) u23 23) u87 87),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u117 Z1900 117),Z5352,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2784 117),Z5958,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z264,Z3882,(R Z7584 u46 46),Z264⟩,⟨(R u94 Z1120 94),(R (R (R Z5026 u15 15) u107 107) u124 124),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u48 Z2039 48),(R (R Z5464 u106 106) u107 107),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2943 121),Z6470,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z525,(R (R Z4246 u23 23) u87 87),(R Z7778 u46 46),Z525⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨Z2401,Z5582,Z2401,Z2401⟩,⟨Z3237,Z6758,Z3237,Z3237⟩⟩,⟨⟨Z733,Z4547,Z733,Z733⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5259 u23 23) u87 87) u107 107),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2671,(R (R Z5759 u106 106) u107 107),Z2671,Z2671⟩,⟨Z3493,(R Z7081 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3760,Z7438,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),(R Z4941 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1950 u46 46),(R Z5374 u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2843 117),Z6078,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4068 u15 15),Z7641,(R u4 Z335 4)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5053 u15 15),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2082 u112 112),(R Z5485 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2981 121),Z6570,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4309,(R Z7822 u64 64),(R u68 Z580 68)⟩,⟨Z1418,Z5189,Z1418,Z1418⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5678 u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z6862 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z749,(R Z4586 u106 106),Z749,Z749⟩,⟨Z1734,(R (R (R Z5277 u23 23) u87 87) u107 107),Z1734,Z1734⟩,⟨Z2705,(R (R Z5786 u106 106) u124 124),Z2705,Z2705⟩,⟨Z3564,(R Z7162 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3806,(R Z7474 u44 44),(R u68 Z163 68)⟩,⟨Z1023,(R Z4964 u15 15),Z1023,Z1023⟩,⟨Z1973,Z5396,Z1973,Z1973⟩,⟨Z2899,Z6258,Z2899,Z2899⟩⟩,⟨⟨(R u68 Z377 68),(R Z4152 u106 106),(R (R Z7681 u44 44) u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5072 u23 23) u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5526,Z2207,Z2207⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z6654 u44 44),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4368,(R (R Z7843 u44 44) u46 46),(R u78 Z629 78)⟩,⟨(R u94 Z1476 94),(R (R Z5210 u23 23) u87 87),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5708 u106 106) u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z6943,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z823 1),Z4648,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5302 u23 23) u87 87),Z1797,Z1797⟩,⟨(R u53 Z2734 53),(R (R Z5811 u107 107) u124 124),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3614,Z7242,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3682,(R Z7302 u44 44),(R u1 Z13 1)⟩,⟨Z905,Z4720,Z905,Z905⟩,⟨(R u68 Z1860 68),(R Z5324 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z5860 u124 124),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3864,(R Z7556 u64 64),(R u65 Z208 65)⟩,⟨(R Z1102 u30 30),(R Z5008 u15 15),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2022,(R Z5444 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2928 57),(R Z6382 u44 44),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z450,(R (R (R Z4220 u23 23) u87 87) u107 107),(R Z7722 u64 64),Z450⟩,⟨Z1347,(R Z5106 u107 107),Z1347,Z1347⟩,⟨Z2326,(R Z5555 u107 107),Z2326,Z2326⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6710 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4511,(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1595,(R (R Z5233 u23 23) u87 87),Z1595,Z1595⟩,⟨Z2635,Z5743,Z2635,Z2635⟩,⟨Z3427,(R (R Z7033 u46 46) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R Z7410 u64 64),(R u65 Z33 65)⟩,⟨Z958,(R (R (R (R Z4927 u15 15) u23 23) u87 87) u106 106),Z958,Z958⟩,⟨(R u117 Z1909 117),Z5359,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z5974,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z3886,(R Z7601 u46 46),Z281⟩,⟨(R u32 Z1193 32),(R Z5031 u15 15),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2053,(R (R Z5470 u106 106) u124 124),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z6490 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4254,(R Z7786 u64 64),(R Z543 u107 107)⟩,⟨Z1390,(R Z5157 u107 107),Z1390,Z1390⟩,⟨(R u48 Z2406 48),(R Z5654 u107 107),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3245,Z6787,Z3245,Z3245⟩⟩,⟨⟨Z737,Z4552,Z737,Z737⟩,⟨(R u65 Z1689 65),(R (R Z5264 u23 23) u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R Z5765 u106 106) u124 124),Z2677,Z2677⟩,⟨Z3501,(R Z7113 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3776,(R Z7443 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),(R Z4947 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1955,(R (R Z5379 u106 106) u124 124),Z1955,Z1955⟩,⟨Z2878,Z6138,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z345 4),(R Z4092 u15 15),(R Z7656 u46 46),(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),(R (R Z5057 u23 23) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2093 57),(R Z5496 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3001 57),(R Z6598 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4324,(R (R Z7826 u44 44) u64 64),(R u68 Z589 68)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5193 u23 23) u87 87),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u48 Z2463 48),Z5685,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3319,(R (R Z6877 u44 44) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z753,(R Z4604 u107 107),Z753,Z753⟩,⟨(R Z1760 u106 106),(R (R (R (R Z5282 u23 23) u87 87) u107 107) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u124 124),(R Z5791 u107 107),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3570,(R (R Z7169 u46 46) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3828,(R (R Z7482 u44 44) u64 64),(R u68 Z167 68)⟩,⟨(R u53 Z1041 53),(R (R Z4970 u15 15) u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,Z5407,Z1977,Z1977⟩,⟨Z2904,Z6298,Z2904,Z2904⟩⟩,⟨⟨Z387,Z4185,(R Z7686 u64 64),Z387⟩,⟨Z1302,(R Z5078 u106 106),Z1302,Z1302⟩,⟨(R Z2214 u44 44),Z5531,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6669 u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4388 u107 107),(R (R Z7848 u44 44) u64 64),(R u78 Z634 78)⟩,⟨(R u94 Z1533 94),(R (R Z5214 u23 23) u87 87),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2573,(R Z5715 u106 106),Z2573,Z2573⟩,⟨Z3376,(R Z6981 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z4680,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R (R Z5306 u23 23) u87 87),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2738 117),(R Z5816 u107 107),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3620,(R Z7247 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7349 u46 46),(R u65 Z21 65)⟩,⟨Z914,Z4731,Z914,Z914⟩,⟨Z1871,(R Z5330 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2760 53),Z5865,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3874,(R Z7561 u46 46),(R u65 Z218 65)⟩,⟨Z1108,(R (R Z5013 u15 15) u106 106),Z1108,Z1108⟩,⟨Z2027,(R Z5451 u124 124),Z2027,Z2027⟩,⟨(R u121 Z2932 121),Z6402,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4232 u23 23) u87 87),(R (R Z7726 u44 44) u64 64),(R Z466 u14 14)⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨Z2345,Z5560,Z2345,Z2345⟩,⟨(R u94 Z3199 94),(R Z6726 u44 44),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4516 u106 106),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R (R Z5249 u23 23) u87 87) u107 107),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2660,(R Z5747 u124 124),Z2660,Z2660⟩,⟨Z3443,(R Z7048 u44 44),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,Z7421,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u87 87),(R (R (R Z4932 u15 15) u23 23) u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1917 117),(R Z5364 u107 107),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z6002,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z309,(R (R (R Z4053 u15 15) u23 23) u87 87),(R Z7622 u64 64),Z309⟩,⟨(R u32 Z1202 32),(R Z5035 u15 15),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2066,(R Z5476 u107 107),Z2066,Z2066⟩,⟨(R u57 Z2951 57),(R Z6513 u44 44),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4272,(R Z7791 u46 46),(R u4 Z548 4)⟩,⟨Z1394,Z5166,Z1394,Z1394⟩,⟨Z2413,(R Z5660 u124 124),Z2413,Z2413⟩,⟨Z3259,(R Z6801 u44 44),Z3259,Z3259⟩⟩,⟨⟨Z741,(R Z4566 u106 106),Z741,Z741⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5268 u23 23) u87 87) u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2681,(R (R Z5776 u106 106) u124 124),Z2681,Z2681⟩,⟨Z3527,Z7125,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,(R Z7460 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z4951 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1963,(R Z5386 u107 107),Z1963,Z1963⟩,⟨(R Z2884 u64 64),Z6174,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4107 u15 15),Z7671,(R u4 Z352 4)⟩,⟨(R u57 Z1250 57),(R (R Z5062 u23 23) u87 87),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5501,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3011 57),(R Z6614 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,(R Z4336 u107 107),(R (R Z7833 u44 44) u46 46),Z599⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5198 u23 23) u87 87) u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z5697,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨Z757,(R Z4619 u107 107),Z757,Z757⟩,⟨(R Z1764 u106 106),(R (R Z5288 u23 23) u87 87),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2722 53),(R Z5795 u107 107),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3581,(R Z7197 u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3833,(R Z7488 u64 64),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4977 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1995,(R Z5412 u124 124),Z1995,Z1995⟩,⟨Z2908,Z6326,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4192 u23 23) u87 87),(R Z7701 u46 46),(R u1 Z398 1)⟩,⟨(R u94 Z1315 94),Z5086,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z5538,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6674 u44 44) u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z639,(R Z4410 u124 124),(R Z7852 u64 64),Z639⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R (R Z5219 u23 23) u87 87) u124 124),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2585,(R Z5721 u107 107),Z2585,Z2585⟩,⟨Z3384,Z6986,Z3384,Z3384⟩⟩,⟨⟨Z864,Z4692,Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R (R Z5310 u23 23) u87 87) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2743 117),Z5830,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3637,Z7262,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R Z7389 u44 44),(R u65 Z25 65)⟩,⟨(R Z938 u23 23),(R Z4913 u15 15),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u53 Z1885 53),Z5336,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2780 117),(R Z5869 u124 124),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3878,Z7567,(R Z250 u14 14)⟩,⟨(R u94 Z1116 94),(R (R Z5019 u15 15) u106 106),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u48 Z2032 48),(R Z5455 u107 107),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2937 121),(R Z6430 u44 44),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z503,(R (R Z4238 u23 23) u87 87),Z7730,Z503⟩,⟨Z1368,(R Z5139 u107 107),Z1368,Z1368⟩,⟨(R u78 Z2383 78),Z5565,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),Z6737,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4538,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1614 32),(R (R (R Z5255 u23 23) u87 87) u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2665,Z5752,Z2665,Z2665⟩,⟨Z3481,Z7070,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R Z7430 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4936 u15 15) u23 23) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,Z5369,Z1937,Z1937⟩,⟨(R u53 Z2820 53),Z6018,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z329,(R Z4057 u15 15),(R Z7631 u64 64),Z329⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5048 u15 15) u124 124),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2078 u112 112),(R Z5480 u107 107),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2955 57),(R Z6518 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4296,(R Z7809 u44 44),(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z5171,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2442,(R Z5671 u106 106),Z2442,Z2442⟩,⟨Z3292,(R Z6834 u44 44),Z3292,Z3292⟩⟩,⟨⟨Z745,(R (R Z4578 u106 106) u124 124),Z745,Z745⟩,⟨Z1720,(R (R (R Z5273 u23 23) u87 87) u106 106),Z1720,Z1720⟩,⟨Z2693,(R Z5782 u106 106),Z2693,Z2693⟩,⟨Z3533,(R Z7144 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,Z7468,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4958 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1968,Z5392,Z1968,Z1968⟩,⟨Z2893,Z6210,Z2893,Z2893⟩⟩,⟨⟨(R u68 Z366 68),(R Z4116 u15 15),(R Z7677 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),(R (R Z5067 u23 23) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2160 u44 44),(R Z5506 u124 124),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z3015 57),(R Z6634 u44 44),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4358 u124 124),(R Z7837 u46 46),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z5205 u23 23) u87 87) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5704,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z6939,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z785 78),Z4632,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1782,(R (R Z5298 u23 23) u87 87),Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z5806 u107 107),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z7220,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,Z3841,Z7501,Z175⟩,⟨(R Z1070 u87 87),(R Z4998 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2005,Z5417,Z2005,Z2005⟩,⟨(R u57 Z2914 57),Z6342,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4200 u23 23) u87 87),Z7712,(R u65 Z422 65)⟩,⟨(R u94 Z1326 94),(R Z5092 u106 106),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2295,(R (R Z5542 u106 106) u107 107),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6685 u44 44) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4474 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u94 Z1548 94) u96 96),(R (R Z5224 u23 23) u87 87),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,⟨Z2609,Z5727,Z2609,Z2609⟩,⟨Z3413,(R Z7015 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z879,(R Z4700 u124 124),Z879,Z879⟩,⟨(R u4 Z1834 4),Z5315,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),Z5834,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3645,(R Z7282 u64 64),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7287 u46 46),(R u1 Z9 1)⟩,⟨Z891,Z4716,Z891,Z891⟩,⟨(R u68 Z1854 68),Z5321,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R Z5854 u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z193 1),Z3861,(R Z7538 u64 64),(R u1 Z193 1)⟩,⟨Z1099,(R Z5004 u15 15),Z1099,Z1099⟩,⟨Z2012,Z5427,Z2012,Z2012⟩,⟨(R u57 Z2921 57),Z6358,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4214 u23 23) u87 87) u106 106),(R Z7718 u44 44),(R u65 Z431 65)⟩,⟨Z1342,Z5103,Z1342,Z1342⟩,⟨Z2321,(R Z5550 u106 106),Z2321,Z2321⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z6700 u46 46) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4504 u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,(R (R Z5230 u23 23) u87 87),Z1566,Z1566⟩,⟨Z2622,Z5738,Z2622,Z2622⟩,⟨Z3422,(R Z7028 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7400,(R u65 Z30 65)⟩,⟨Z945,(R (R (R Z4923 u15 15) u23 23) u87 87),Z945,Z945⟩,⟨(R u117 Z1903 117),(R Z5354 u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),Z5962,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3883,Z7586,(R u78 Z269 78)⟩,⟨Z1121,(R (R Z5027 u15 15) u107 107),Z1121,Z1121⟩,⟨(R u48 Z2044 48),(R Z5465 u106 106),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2944 121),(R Z6474 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z531,(R (R Z4248 u23 23) u87 87),Z7779,Z531⟩,⟨Z1384,(R (R Z5154 u106 106) u124 124),Z1384,Z1384⟩,⟨(R u48 Z2402 48),(R Z5584 u124 124),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3242,Z6776,Z3242,Z3242⟩⟩,⟨⟨Z734,Z4548,Z734,Z734⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R Z5260 u23 23) u87 87),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2672,(R (R Z5760 u106 106) u107 107),Z2672,Z2672⟩,⟨Z3495,Z7083,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7439 u44 44),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4942 u15 15) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1951,(R Z5376 u106 106),Z1951,Z1951⟩,⟨(R u117 Z2844 117),(R Z6086 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4076 u15 15),(R Z7642 u64 64),(R u4 Z339 4)⟩,⟨(R Z1234 u96 96),(R (R Z5054 u15 15) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2083,Z5486,Z2083,Z2083⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6581 u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4311,(R (R Z7823 u44 44) u46 46),(R u68 Z581 68)⟩,⟨Z1422,(R Z5190 u124 124),Z1422,Z1422⟩,⟨(R (R Z2450 u107 107) u112 112),Z5682,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z6868 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z750,(R Z4588 u106 106),Z750,Z750⟩,⟨Z1735,(R (R (R Z5279 u23 23) u87 87) u107 107),Z1735,Z1735⟩,⟨(R Z2713 u124 124),(R (R Z5787 u106 106) u124 124),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3566,(R (R Z7163 u44 44) u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3823,Z7476,(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R Z4967 u15 15),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1974,Z5403,Z1974,Z1974⟩,⟨Z2901,Z6262,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z378 68),Z4160,(R Z7682 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5073,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),Z5528,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3061,(R Z6658 u46 46),Z3061,Z3061⟩⟩,⟨⟨(R u78 Z631 78),Z4376,(R (R Z7844 u44 44) u46 46),(R u78 Z631 78)⟩,⟨Z1484,(R (R Z5211 u23 23) u87 87),Z1484,Z1484⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5709 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,(R Z6945 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z833,Z4674,Z833,Z833⟩,⟨Z1803,(R (R Z5303 u23 23) u87 87),Z1803,Z1803⟩,⟨(R u53 Z2735 53),(R Z5813 u107 107),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3615,(R Z7243 u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R Z7315 u44 44),(R u1 Z15 1)⟩,⟨Z908,(R Z4724 u124 124),Z908,Z908⟩,⟨(R u68 Z1862 68),Z5325,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R Z5861 u124 124),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,(R (R Z7557 u44 44) u46 46),(R u65 Z212 65)⟩,⟨(R u94 Z1104 94),(R (R Z5009 u15 15) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2024,Z5446,Z2024,Z2024⟩,⟨(R u57 Z2929 57),(R Z6386 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z456,(R (R Z4222 u23 23) u87 87),(R (R Z7723 u44 44) u46 46),Z456⟩,⟨Z1348,Z5107,Z1348,Z1348⟩,⟨Z2334,(R (R Z5556 u107 107) u124 124),Z2334,Z2334⟩,⟨Z3196,Z6716,Z3196,Z3196⟩⟩,⟨⟨(R u78 Z689 78),Z4512,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1598,(R (R Z5234 u23 23) u87 87),Z1598,Z1598⟩,⟨Z2639,(R Z5744 u124 124),Z2639,Z2639⟩,⟨Z3428,(R Z7035 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7412,(R u65 Z34 65)⟩,⟨(R Z964 u87 87),(R (R (R (R Z4928 u15 15) u23 23) u87 87) u107 107),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1911 117),(R Z5360 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2789 117),Z5986,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z3907 u23 23) u87 87),Z7602,(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1196 32),(R Z5032 u15 15),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2059,(R Z5471 u106 106),Z2059,Z2059⟩,⟨(R u57 Z2948 57),Z6498,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z544 u107 107),Z4256,(R (R Z7787 u44 44) u46 46),(R Z544 u107 107)⟩,⟨Z1391,(R Z5161 u107 107),Z1391,Z1391⟩,⟨(R u48 Z2407 48),Z5655,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3247,(R Z6788 u44 44),Z3247,Z3247⟩⟩,⟨⟨Z738,(R (R Z4554 u106 106) u107 107),Z738,Z738⟩,⟨(R u65 Z1692 65),(R (R (R Z5265 u23 23) u87 87) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R Z5766 u106 106),Z2678,Z2678⟩,⟨Z3503,Z7120,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,Z7455,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),(R Z4948 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1959,(R Z5380 u106 106),Z1959,Z1959⟩,⟨(R Z2880 u64 64),(R Z6150 u44 44),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4098 u15 15),(R Z7659 u64 64),(R u4 Z346 4)⟩,⟨(R u57 Z1244 57),(R (R Z5058 u23 23) u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5498,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z6602,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4328,(R Z7827 u46 46),(R u68 Z590 68)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5194 u23 23) u87 87),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z5686,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3321,(R (R Z6880 u46 46) u64 64),Z3321,Z3321⟩⟩,⟨⟨Z754,(R Z4608 u107 107),Z754,Z754⟩,⟨Z1761,(R (R (R Z5283 u23 23) u87 87) u107 107),Z1761,Z1761⟩,⟨(R Z2717 u124 124),(R Z5792 u107 107),(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3572,Z7173,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3829,(R Z7483 u46 46),(R u68 Z168 68)⟩,⟨(R u53 Z1043 53),(R Z4973 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1982,Z5408,Z1982,Z1982⟩,⟨Z2905,Z6302,Z2905,Z2905⟩⟩,⟨⟨(R u1 Z389 1),Z4187,Z7698,(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),(R Z5079 u107 107),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,(R Z5532 u106 106),Z2215,Z2215⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6670 u64 64),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z635 78),Z4392,(R Z7849 u46 46),(R u78 Z635 78)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z5216 u23 23) u87 87),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2576,(R Z5716 u106 106),Z2576,Z2576⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),(R Z4684 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z5307 u23 23) u87 87) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2740 117),(R Z5825 u124 124),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3621,Z7259,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7385,(R u65 Z22 65)⟩,⟨Z915,Z4732,Z915,Z915⟩,⟨(R u53 Z1874 53),(R Z5331 u107 107),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R Z5866 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,Z3875,(R (R Z7563 u46 46) u64 64),Z225⟩,⟨(R u94 Z1110 94),(R (R Z5016 u15 15) u106 106),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2028,Z5452,Z2028,Z2028⟩,⟨(R u121 Z2933 121),Z6418,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4234 u23 23) u87 87),(R Z7727 u46 46),(R u78 Z472 78)⟩,⟨Z1359,(R Z5135 u124 124),Z1359,Z1359⟩,⟨Z2346,Z5562,Z2346,Z2346⟩,⟨(R u94 Z3200 94),(R Z6730 u64 64),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4520 u107 107),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5250 u23 23) u87 87),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2661,Z5748,Z2661,Z2661⟩,⟨Z3445,(R Z7052 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R Z7422 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z969 u87 87),(R (R (R Z4933 u15 15) u23 23) u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1924,Z5365,Z1924,Z1924⟩,⟨(R u53 Z2809 53),Z6006,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z316,(R (R (R Z4054 u15 15) u23 23) u87 87),(R Z7624 u44 44),Z316⟩,⟨(R Z1205 u23 23),(R Z5042 u15 15),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2068,(R Z5477 u107 107),Z2068,Z2068⟩,⟨(R u57 Z2952 57),(R Z6514 u44 44),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4276 u106 106),(R (R Z7793 u46 46) u64 64),(R u4 Z551 4)⟩,⟨(R u32 Z1395 32),Z5168,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2415,Z5661,Z2415,Z2415⟩,⟨Z3260,Z6803,Z3260,Z3260⟩⟩,⟨⟨Z742,(R Z4572 u106 106),Z742,Z742⟩,⟨(R u65 Z1703 65),(R (R (R Z5269 u23 23) u87 87) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,(R Z5777 u106 106),Z2683,Z2683⟩,⟨Z3528,(R Z7127 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,Z7461,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4954 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1964,(R (R Z5387 u107 107) u124 124),Z1964,Z1964⟩,⟨(R Z2885 u64 64),Z6182,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4108 u15 15),(R Z7672 u64 64),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z5063 u23 23) u87 87) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5502,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u57 Z3012 57),Z6622,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z618,Z4340,(R Z7834 u44 44),Z618⟩,⟨Z1447,(R (R (R Z5199 u23 23) u87 87) u107 107),Z1447,Z1447⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5699 u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3339,(R Z6900 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4620 u107 107),Z758,Z758⟩,⟨Z1765,(R (R (R Z5289 u23 23) u87 87) u124 124),Z1765,Z1765⟩,⟨(R u53 Z2724 53),(R Z5802 u107 107),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3589,(R Z7198 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3835,Z7495,(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),(R Z4994 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,Z5414,Z1998,Z1998⟩,⟨Z2909,(R Z6330 u44 44),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4194 u23 23) u87 87),Z7702,(R u1 Z401 1)⟩,⟨Z1316,Z5087,Z1316,Z1316⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z5539 u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6677 u44 44),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z640,(R Z4412 u124 124),Z640,Z640⟩,⟨(R u94 Z1544 94),(R (R Z5220 u23 23) u87 87),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2602,(R (R Z5722 u107 107) u124 124),Z2602,Z2602⟩,⟨Z3385,(R Z6988 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z869,Z4694,Z869,Z869⟩,⟨(R u4 Z1825 4),(R (R (R Z5311 u23 23) u87 87) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),Z5831,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3641,(R Z7264 u64 64),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R (R Z7391 u44 44) u64 64),(R u65 Z26 65)⟩,⟨(R Z940 u23 23),(R Z4915 u15 15),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u53 Z1887 53),(R Z5337 u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2781 117),Z5871,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z251,Z3879,Z7576,Z251⟩,⟨(R u94 Z1117 94),(R (R Z5021 u15 15) u107 107),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨Z2033,Z5456,Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z6442,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z509,(R (R Z4240 u23 23) u87 87),(R Z7731 u64 64),Z509⟩,⟨Z1372,Z5144,Z1372,Z1372⟩,⟨(R u78 Z2384 78),Z5573,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),Z6740,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4540,(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u32 Z1623 32),(R (R Z5256 u23 23) u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2666,(R (R Z5753 u106 106) u107 107),Z2666,Z2666⟩,⟨Z3488,Z7075,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,Z7431,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z978 4),(R Z4937 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1945 u46 46),(R Z5370 u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2833 117),(R Z6026 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4059 u15 15),Z7637,(R Z330 u87 87)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5049 u15 15),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2079,Z5482,Z2079,Z2079⟩,⟨(R u57 Z2956 57),(R Z6519 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4300,(R (R Z7811 u44 44) u64 64),(R u4 Z563 4)⟩,⟨(R u32 Z1407 32),Z5182,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2443,(R Z5672 u107 107),Z2443,Z2443⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6835 u46 46),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z746,(R (R Z4580 u106 106) u124 124),Z746,Z746⟩,⟨Z1723,(R (R (R (R Z5274 u23 23) u87 87) u106 106) u124 124),Z1723,Z1723⟩,⟨Z2698,(R (R Z5783 u106 106) u124 124),Z2698,Z2698⟩,⟨Z3534,Z7146,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3793,(R Z7469 u44 44),(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z4961 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1970,Z5393,Z1970,Z1970⟩,⟨Z2894,(R Z6214 u44 44),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4122 u23 23) u87 87),(R (R Z7678 u44 44) u46 46),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),(R (R Z5069 u23 23) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),(R Z5507 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3036 121),Z6642,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4360 u124 124),(R (R Z7839 u46 46) u64 64),(R u78 Z626 78)⟩,⟨(R Z1471 u30 30),(R (R Z5206 u23 23) u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5705 u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,Z6940,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z786 78),Z4636,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1787,(R (R Z5299 u23 23) u87 87),Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z5807 u107 107),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,Z7221,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3854,(R Z7507 u44 44),(R u1 Z176 1)⟩,⟨Z1076,(R (R Z4999 u15 15) u124 124),Z1076,Z1076⟩,⟨Z2007,(R Z5421 u106 106),Z2007,Z2007⟩,⟨(R u57 Z2916 57),(R Z6346 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4206 u23 23) u87 87),(R Z7713 u44 44),(R u65 Z424 65)⟩,⟨Z1328,(R Z5093 u107 107),Z1328,Z1328⟩,⟨(R Z2316 u46 46),(R Z5543 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6686 u44 44) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4476 u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R (R (R Z5225 u23 23) u87 87) u106 106),Z1553,Z1553⟩,⟨Z2610,Z5728,Z2610,Z2610⟩,⟨Z3415,(R Z7021 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z882,Z4704,Z882,Z882⟩,⟨(R u4 Z1837 4),Z5316,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z5835 u124 124),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3647,(R (R Z7283 u44 44) u46 46),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R (R Z7289 u46 46) u64 64),(R u1 Z11 1)⟩,⟨Z892,Z4717,Z892,Z892⟩,⟨(R u68 Z1857 68),Z5322,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z5856,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3862,Z7540,(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),(R Z5006 u15 15),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2016,Z5429,Z2016,Z2016⟩,⟨(R u57 Z2922 57),Z6370,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R (R (R Z4216 u23 23) u87 87) u106 106),(R Z7719 u46 46),Z436⟩,⟨Z1344,Z5104,Z1344,Z1344⟩,⟨Z2322,(R Z5551 u107 107),Z2322,Z2322⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6706 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4508,(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1591,(R (R Z5231 u23 23) u87 87),Z1591,Z1591⟩,⟨Z2623,Z5739,Z2623,Z2623⟩,⟨Z3424,(R (R Z7030 u44 44) u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7405,(R u65 Z31 65)⟩,⟨Z947,(R (R (R Z4925 u15 15) u23 23) u87 87),Z947,Z947⟩,⟨(R u117 Z1905 117),Z5355,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),Z5966,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3884,(R Z7587 u64 64),(R u78 Z274 78)⟩,⟨Z1125,(R (R Z5028 u15 15) u107 107),Z1125,Z1125⟩,⟨(R u48 Z2045 48),(R Z5468 u106 106),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2945 121),(R Z6478 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z540,(R (R Z4250 u23 23) u87 87),(R Z7781 u64 64),Z540⟩,⟨Z1388,(R Z5155 u106 106),Z1388,Z1388⟩,⟨(R u48 Z2403 48),(R Z5585 u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3243,(R Z6778 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z735,Z4549,Z735,Z735⟩,⟨(R u1 Z1663 1),(R (R Z5262 u23 23) u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2674,(R Z5763 u106 106),Z2674,Z2674⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R Z7440 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4943 u15 15) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1952,(R Z5377 u106 106),Z1952,Z1952⟩,⟨(R u117 Z2846 117),(R Z6098 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4080 u15 15),Z7654,(R u4 Z340 4)⟩,⟨Z1235,(R (R Z5055 u15 15) u124 124),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5494,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2999,(R Z6582 u44 44),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),Z4312,(R Z7824 u44 44),(R u68 Z586 68)⟩,⟨Z1423,(R Z5191 u124 124),Z1423,Z1423⟩,⟨(R Z2451 u112 112),Z5683,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z6873 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z751,(R Z4592 u107 107),Z751,Z751⟩,⟨Z1744,(R (R (R Z5280 u23 23) u87 87) u107 107),Z1744,Z1744⟩,⟨(R Z2714 u124 124),(R Z5788 u106 106),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3568,(R Z7164 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3826,(R Z7478 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4968 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,Z5404,Z1975,Z1975⟩,⟨Z2902,(R Z6274 u44 44),Z2902,Z2902⟩⟩,⟨⟨(R u68 Z379 68),Z4172,(R Z7683 u46 46),(R u68 Z379 68)⟩,⟨Z1288,Z5074,Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R Z5529 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6662,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),Z4380,(R (R (R Z7845 u44 44) u46 46) u64 64),(R u78 Z632 78)⟩,⟨Z1499,(R (R (R Z5212 u23 23) u87 87) u106 106),Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5712 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z6964,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z4676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5304 u23 23) u87 87) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2736 53),(R (R Z5814 u107 107) u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3616,(R Z7244 u46 46),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7338 u44 44),(R u1 Z18 1)⟩,⟨Z911,(R Z4727 u124 124),Z911,Z911⟩,⟨(R u68 Z1863 68),Z5326,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),Z5862,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3868,(R Z7558 u44 44),(R u65 Z213 65)⟩,⟨Z1105,(R Z5010 u15 15),Z1105,Z1105⟩,⟨Z2025,Z5449,Z2025,Z2025⟩,⟨(R u121 Z2930 121),Z6394,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4224 u23 23) u87 87),(R Z7724 u44 44),(R Z461 u14 14)⟩,⟨Z1349,Z5109,Z1349,Z1349⟩,⟨Z2342,(R Z5557 u107 107),Z2342,Z2342⟩,⟨(R u94 Z3197 94),Z6719,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4513 u106 106),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5247 u23 23) u87 87),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2648,Z5745,Z2648,Z2648⟩,⟨Z3430,(R Z7036 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7416,Z35⟩,⟨(R Z966 u87 87),(R (R (R Z4929 u15 15) u23 23) u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1913 117),Z5362,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,Z5994,Z2806,Z2806⟩⟩,⟨⟨(R Z303 u15 15),Z3950,(R Z7604 u64 64),(R Z303 u15 15)⟩,⟨(R u32 Z1197 32),(R (R Z5033 u15 15) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2060,(R Z5473 u107 107),Z2060,Z2060⟩,⟨(R u57 Z2949 57),Z6502,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4258,(R Z7788 u44 44),(R Z545 u107 107)⟩,⟨Z1392,(R (R Z5162 u107 107) u124 124),Z1392,Z1392⟩,⟨(R u48 Z2409 48),Z5658,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3256,(R Z6792 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z739,(R (R Z4556 u106 106) u107 107),Z739,Z739⟩,⟨(R u65 Z1694 65),(R (R Z5266 u23 23) u87 87),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R Z5774 u106 106),Z2679,Z2679⟩,⟨Z3505,(R Z7123 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R Z7456 u44 44),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4949 u15 15) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1961,(R Z5381 u106 106),Z1961,Z1961⟩,⟨(R Z2881 u64 64),Z6162,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4104 u15 15),Z7660,(R u4 Z347 4)⟩,⟨(R u57 Z1245 57),(R (R Z5059 u23 23) u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2100 57),Z5499,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3003 57),Z6606,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4329 u106 106),(R Z7831 u64 64),(R u68 Z592 68)⟩,⟨(R Z1444 u124 124),(R (R Z5196 u23 23) u87 87),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z5694,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3323,(R Z6883 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z755,(R (R Z4612 u107 107) u124 124),Z755,Z755⟩,⟨(R Z1762 u106 106),(R (R (R Z5284 u23 23) u87 87) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2718 u124 124),(R (R Z5793 u107 107) u124 124),(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3574,Z7182,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3830,(R (R Z7485 u46 46) u64 64),(R u68 Z169 68)⟩,⟨(R Z1044 u23 23),(R Z4975 u15 15),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1984,(R Z5409 u124 124),Z1984,Z1984⟩,⟨Z2906,Z6318,Z2906,Z2906⟩⟩,⟨⟨(R u1 Z392 1),Z4188,Z7699,(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),Z5080,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R Z5533 u107 107),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6672 u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z637,Z4406,(R (R Z7850 u46 46) u64 64),Z637⟩,⟨(R u94 Z1535 94),(R (R Z5217 u23 23) u87 87),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2581,(R Z5717 u107 107),Z2581,Z2581⟩,⟨Z3380,Z6984,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),Z4688,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1817 u107 107),(R (R Z5308 u23 23) u87 87),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2741 117),Z5827,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3633,(R Z7260 u44 44),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7387 u64 64),(R u65 Z23 65)⟩,⟨Z916,(R (R (R Z4904 u15 15) u23 23) u87 87),Z916,Z916⟩,⟨(R u53 Z1879 53),Z5332,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2762 53),(R Z5867 u124 124),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,Z3876,(R Z7565 u64 64),Z228⟩,⟨(R u94 Z1113 94),(R (R Z5017 u15 15) u106 106),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2029,Z5453,Z2029,Z2029⟩,⟨(R u121 Z2934 121),Z6422,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4235 u23 23) u87 87),(R Z7728 u46 46),(R Z490 u106 106)⟩,⟨Z1363,Z5136,Z1363,Z1363⟩,⟨Z2347,(R Z5563 u124 124),Z2347,Z2347⟩,⟨Z3205,Z6733,Z3205,Z3205⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4524,(R u94 (R u78 Z694 78) 94),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u32 Z1611 32),(R (R Z5252 u23 23) u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2662,(R Z5750 u124 124),Z2662,Z2662⟩,⟨Z3446,Z7065,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,Z7428,(R u4 (R u1 Z39 1) 4)⟩,⟨Z970,(R (R (R (R Z4934 u15 15) u23 23) u87 87) u124 124),Z970,Z970⟩,⟨Z1925,Z5367,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z6010 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z322,(R (R (R Z4055 u15 15) u23 23) u87 87),(R (R Z7626 u44 44) u64 64),Z322⟩,⟨Z1221,(R (R Z5044 u15 15) u124 124),Z1221,Z1221⟩,⟨Z2072,(R (R Z5478 u107 107) u124 124),Z2072,Z2072⟩,⟨(R u57 Z2953 57),(R Z6515 u44 44),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4284,(R Z7795 u64 64),(R u4 Z554 4)⟩,⟨Z1398,(R Z5169 u124 124),Z1398,Z1398⟩,⟨Z2418,(R (R Z5669 u106 106) u124 124),Z2418,Z2418⟩,⟨Z3261,Z6823,Z3261,Z3261⟩⟩,⟨⟨Z743,(R Z4574 u106 106),Z743,Z743⟩,⟨Z1706,(R (R (R Z5271 u23 23) u87 87) u106 106),Z1706,Z1706⟩,⟨Z2684,(R Z5778 u106 106),Z2684,Z2684⟩,⟨Z3530,(R Z7140 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,(R Z7463 u44 44),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4955 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1965,(R Z5389 u107 107),Z1965,Z1965⟩,⟨Z2890,Z6202,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4112 u15 15) u124 124),(R Z7673 u44 44),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R (R (R Z5064 u23 23) u87 87) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5504,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u57 Z3013 57),(R Z6626 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4352,(R Z7835 u44 44),Z619⟩,⟨Z1464,(R (R Z5200 u23 23) u87 87),Z1464,Z1464⟩,⟨Z2507,Z5700,Z2507,Z2507⟩,⟨Z3341,(R Z6916 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),Z4626,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1770,(R (R Z5290 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u53 Z2725 53),(R Z5803 u107 107),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3591,(R Z7201 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3837,Z7499,(R u68 Z173 68)⟩,⟨(R u117 Z1067 117),(R Z4996 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1999,(R Z5415 u124 124),Z1999,Z1999⟩,⟨Z2910,(R Z6334 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4196 u23 23) u87 87),(R Z7704 u64 64),(R u65 Z415 65)⟩,⟨(R u94 Z1320 94),Z5088,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z5540,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6678 u44 44),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z641,Z4420,Z641,Z641⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R Z5221 u23 23) u87 87),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2607,(R Z5723 u107 107),Z2607,Z2607⟩,⟨Z3386,Z6989,Z3386,Z3386⟩⟩,⟨⟨Z873,Z4696,Z873,Z873⟩,⟨(R u4 Z1828 4),(R (R Z5312 u23 23) u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),(R Z5832 u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3642,(R Z7273 u44 44),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R (R Z7394 u46 46) u64 64),(R u65 Z27 65)⟩,⟨Z941,(R (R Z4918 u15 15) u124 124),Z941,Z941⟩,⟨(R u53 Z1888 53),Z5338,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2782 117),(R Z5872 u124 124),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3880,Z7582,(R Z254 u14 14)⟩,⟨Z1118,(R (R Z5023 u15 15) u107 107),Z1118,Z1118⟩,⟨(R u48 Z2035 48),(R Z5461 u124 124),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2939 121),(R Z6446 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4242 u23 23) u87 87) u124 124),(R Z7732 u64 64),(R Z514 u15 15)⟩,⟨Z1373,(R Z5145 u124 124),Z1373,Z1373⟩,⟨(R u78 Z2394 78),(R Z5574 u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R Z3234 u64 64),Z6745,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4544 u124 124),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z5257 u23 23) u87 87),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2667,(R (R Z5757 u106 106) u107 107),Z2667,Z2667⟩,⟨Z3489,(R Z7077 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R Z7433 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z980 4),(R Z4938 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1948 u46 46),Z5372,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2834 117),Z6042,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z332 u87 87),(R Z4060 u15 15),(R Z7638 u44 44),(R Z332 u87 87)⟩,⟨(R Z1231 u87 87),(R (R Z5051 u15 15) u124 124),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R Z2080 u112 112),Z5483,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u121 Z2977 121),Z6526,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4302 u124 124),(R Z7818 u44 44),(R u68 Z574 68)⟩,⟨(R u32 Z1412 32),(R Z5184 u124 124),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2447,(R Z5676 u107 107),Z2447,Z2447⟩,⟨(R (R Z3312 u96 96) u124 124),Z6836,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z747,(R Z4583 u106 106),Z747,Z747⟩,⟨Z1726,(R (R (R Z5275 u23 23) u87 87) u106 106),Z1726,Z1726⟩,⟨Z2699,(R Z5784 u106 106),Z2699,Z2699⟩,⟨Z3550,(R Z7151 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3801,Z7471,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4962 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1971,(R Z5394 u124 124),Z1971,Z1971⟩,⟨Z2895,Z6238,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4124 u23 23) u87 87),(R Z7679 u44 44),(R u68 Z372 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z5070 u23 23) u87 87) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5508,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u121 Z3038 121),Z6646,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z627 78),Z4364,(R Z7841 u64 64),(R u78 Z627 78)⟩,⟨(R Z1472 u30 30),(R (R Z5207 u23 23) u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5706 u124 124),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R Z6941 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z4640 u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1788,(R (R (R Z5300 u23 23) u87 87) u124 124),Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R (R Z5808 u107 107) u124 124),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,(R Z7223 u46 46),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3858,(R Z7508 u46 46),(R u1 Z180 1)⟩,⟨Z1088,(R Z5000 u15 15),Z1088,Z1088⟩,⟨Z2008,(R Z5422 u107 107),Z2008,Z2008⟩,⟨(R u57 Z2917 57),(R Z6348 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4208 u23 23) u87 87),(R Z7714 u46 46),(R u65 Z427 65)⟩,⟨(R u94 Z1332 94),Z5094,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2318 u46 46),(R Z5547 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z6687 u44 44) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4478 u107 107),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u32 Z1554 32),(R (R (R Z5226 u23 23) u87 87) u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2611,(R Z5729 u124 124),Z2611,Z2611⟩,⟨Z3417,Z7025,Z3417,Z3417⟩⟩,⟨⟨Z885,Z4705,Z885,Z885⟩,⟨(R u68 Z1848 68),(R Z5317 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z5836 u124 124),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3651,(R Z7284 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7292 u64 64),(R u1 Z12 1)⟩,⟨Z899,Z4719,Z899,Z899⟩,⟨(R u68 Z1859 68),Z5323,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z5859,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3863,(R Z7551 u64 64),(R u65 Z207 65)⟩,⟨(R Z1101 u30 30),(R Z5007 u15 15),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2021,Z5443,Z2021,Z2021⟩,⟨(R u57 Z2927 57),Z6378,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z440,(R (R (R Z4218 u23 23) u87 87) u107 107),Z7720,Z440⟩,⟨Z1346,(R Z5105 u106 106),Z1346,Z1346⟩,⟨Z2325,(R Z5553 u107 107),Z2325,Z2325⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6708 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4509,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1592,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1592,Z1592⟩,⟨Z2634,Z5742,Z2634,Z2634⟩,⟨Z3425,(R Z7031 u46 46),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,(R Z7406 u44 44),(R u65 Z32 65)⟩,⟨Z952,(R (R (R Z4926 u15 15) u23 23) u87 87),Z952,Z952⟩,⟨(R u117 Z1907 117),Z5357,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z5970,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,Z3885,Z7599,Z277⟩,⟨Z1182,(R Z5030 u15 15),Z1182,Z1182⟩,⟨(R u48 Z2047 48),(R Z5469 u106 106),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z6486,Z2946,Z2946⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4252 u23 23) u87 87),(R Z7782 u44 44),(R Z541 u107 107)⟩,⟨Z1389,(R Z5156 u106 106),Z1389,Z1389⟩,⟨(R u48 Z2404 48),Z5586,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3244,Z6781,Z3244,Z3244⟩⟩,⟨⟨Z736,Z4551,Z736,Z736⟩,⟨Z1680,(R (R Z5263 u23 23) u87 87),Z1680,Z1680⟩,⟨Z2675,(R Z5764 u106 106),Z2675,Z2675⟩,⟨Z3500,(R Z7090 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3775,Z7442,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),(R Z4946 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,(R Z5378 u106 106),Z1954,Z1954⟩,⟨Z2859,Z6126,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4088 u15 15) u107 107),(R Z7655 u44 44),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),(R Z5056 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5495,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3000 57),Z6594,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4316,(R Z7825 u44 44),(R u68 Z587 68)⟩,⟨(R Z1441 u96 96),Z5192,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5684 u124 124),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3317,(R (R Z6874 u44 44) u46 46),Z3317,Z3317⟩⟩,⟨⟨Z752,(R Z4600 u107 107),Z752,Z752⟩,⟨Z1750,(R (R (R Z5281 u23 23) u87 87) u107 107),Z1750,Z1750⟩,⟨Z2715,(R Z5790 u107 107),Z2715,Z2715⟩,⟨Z3569,(R (R Z7166 u44 44) u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3827,(R (R Z7479 u44 44) u46 46),(R u68 Z166 68)⟩,⟨(R u53 Z1033 53),(R (R Z4969 u15 15) u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1976,(R Z5405 u124 124),Z1976,Z1976⟩,⟨Z2903,Z6294,Z2903,Z2903⟩⟩,⟨⟨Z384,Z4176,(R (R Z7684 u46 46) u64 64),Z384⟩,⟨Z1291,Z5077,Z1291,Z1291⟩,⟨(R Z2213 u44 44),Z5530,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3074 u64 64),Z6666,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4384 u106 106),(R (R Z7847 u44 44) u64 64),(R u78 Z633 78)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R (R Z5213 u23 23) u87 87) u107 107),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2560,(R (R Z5714 u106 106) u124 124),Z2560,Z2560⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z4679,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5305 u23 23) u87 87),Z1814,Z1814⟩,⟨(R u117 Z2737 117),(R (R Z5815 u107 107) u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3619,Z7245,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7348 u44 44),(R u65 Z20 65)⟩,⟨Z913,(R Z4728 u124 124),Z913,Z913⟩,⟨(R u68 Z1864 68),Z5329,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),Z5864,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3873,(R (R Z7560 u44 44) u64 64),(R u65 Z214 65)⟩,⟨(R u94 Z1107 94),(R (R (R Z5012 u15 15) u106 106) u107 107),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2026,Z5450,Z2026,Z2026⟩,⟨(R u121 Z2931 121),(R Z6398 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4230 u23 23) u87 87),(R Z7725 u44 44),(R Z462 u14 14)⟩,⟨Z1353,(R Z5112 u124 124),Z1353,Z1353⟩,⟨Z2344,(R Z5558 u107 107),Z2344,Z2344⟩,⟨Z3198,Z6720,Z3198,Z3198⟩⟩,⟨⟨(R u78 Z691 78),(R Z4515 u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R (R Z5248 u23 23) u87 87) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2658,Z5746,Z2658,Z2658⟩,⟨Z3441,Z7047,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z7419 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨Z967,(R (R (R Z4931 u15 15) u23 23) u87 87),Z967,Z967⟩,⟨(R u117 Z1914 117),(R Z5363 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z5998,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),(R Z4052 u15 15),(R Z7617 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u32 Z1200 32),(R Z5034 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2062,(R Z5475 u107 107),Z2062,Z2062⟩,⟨(R u57 Z2950 57),Z6510,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z546,Z4271,(R (R Z7790 u44 44) u64 64),Z546⟩,⟨Z1393,(R Z5164 u107 107),Z1393,Z1393⟩,⟨Z2412,Z5659,Z2412,Z2412⟩,⟨Z3258,Z6794,Z3258,Z3258⟩⟩,⟨⟨Z740,(R Z4560 u106 106),Z740,Z740⟩,⟨(R u65 Z1698 65),(R (R Z5267 u23 23) u87 87),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2680,(R Z5775 u106 106),Z2680,Z2680⟩,⟨Z3521,(R Z7124 u46 46),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R Z7457 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4950 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1962,(R Z5382 u107 107),Z1962,Z1962⟩,⟨(R Z2883 u64 64),(R Z6166 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4105 u15 15),Z7665,(R u4 Z351 4)⟩,⟨(R u57 Z1248 57),(R (R Z5061 u23 23) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5500 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3010 57),(R Z6610 u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z595,(R Z4332 u106 106),(R Z7832 u64 64),Z595⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5197 u23 23) u87 87),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z5695 u124 124),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3331,Z6886,Z3331,Z3331⟩⟩,⟨⟨Z756,(R Z4616 u107 107),Z756,Z756⟩,⟨(R Z1763 u106 106),(R (R Z5286 u23 23) u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2721 53),(R Z5794 u107 107),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3575,Z7185,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3832,(R Z7487 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),(R (R Z4976 u15 15) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1986,Z5411,Z1986,Z1986⟩,⟨Z2907,Z6322,Z2907,Z2907⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4190 u23 23) u87 87),(R Z7700 u44 44),(R u1 Z395 1)⟩,⟨(R Z1313 u30 30),(R Z5085 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z5534,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6673 u44 44) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z638,Z4408,(R (R Z7851 u46 46) u64 64),Z638⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5218 u23 23) u87 87),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2582,(R Z5720 u107 107),Z2582,Z2582⟩,⟨Z3382,Z6985,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),Z4691,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5309 u23 23) u87 87),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z5828,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3635,(R Z7261 u46 46),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,(R (R Z7388 u44 44) u46 46),(R u65 Z24 65)⟩,⟨Z917,(R Z4905 u15 15),Z917,Z917⟩,⟨(R u53 Z1883 53),Z5334,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2763 53),Z5868,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3877,(R Z7566 u64 64),(R Z249 u14 14)⟩,⟨Z1114,(R (R (R Z5018 u15 15) u106 106) u124 124),Z1114,Z1114⟩,⟨Z2030,(R Z5454 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z6426,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z493,(R (R Z4236 u23 23) u87 87),(R (R Z7729 u46 46) u64 64),Z493⟩,⟨Z1364,Z5137,Z1364,Z1364⟩,⟨Z2382,Z5564,Z2382,Z2382⟩,⟨Z3211,Z6734,Z3211,Z3211⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4536,(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R u32 Z1612 32),(R (R Z5253 u23 23) u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2663,(R Z5751 u124 124),Z2663,Z2663⟩,⟨Z3477,Z7068,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R Z7429 u44 44),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z973 4),(R (R (R Z4935 u15 15) u23 23) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1936,Z5368,Z1936,Z1936⟩,⟨(R u53 Z2818 53),(R Z6014 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z328 u87 87),(R (R (R Z4056 u15 15) u23 23) u87 87),(R Z7627 u46 46),(R Z328 u87 87)⟩,⟨Z1224,(R Z5046 u15 15),Z1224,Z1224⟩,⟨(R Z2077 u112 112),(R Z5479 u107 107),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2954 57),(R Z6517 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4289,(R Z7807 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1401 32),Z5170,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2441,(R Z5670 u106 106),Z2441,Z2441⟩,⟨Z3263,Z6831,Z3263,Z3263⟩⟩,⟨⟨Z744,(R Z4576 u106 106),Z744,Z744⟩,⟨Z1712,(R (R (R Z5272 u23 23) u87 87) u106 106),Z1712,Z1712⟩,⟨Z2689,(R Z5781 u106 106),Z2689,Z2689⟩,⟨Z3531,(R Z7141 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7466,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R (R Z4957 u15 15) u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1966,Z5391,Z1966,Z1966⟩,⟨Z2892,Z6206,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z365 68),(R Z4114 u15 15),(R Z7674 u46 46),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),(R (R Z5065 u23 23) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5505,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u57 Z3014 57),Z6630,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4354,(R (R Z7836 u44 44) u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1469 u30 30),(R (R Z5204 u23 23) u87 87),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5701,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,Z6934,Z3351,Z3351⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),Z4628,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1771,(R (R Z5291 u23 23) u87 87),Z1771,Z1771⟩,⟨(R u53 Z2726 53),(R (R Z5804 u107 107) u124 124),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3593,Z7209,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3840,(R Z7500 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1069 117),(R Z4997 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2001,(R Z5416 u124 124),Z2001,Z2001⟩,⟨Z2911,Z6338,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4198 u23 23) u87 87),Z7706,(R u65 Z421 65)⟩,⟨(R u94 Z1325 94),Z5090,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z5541,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6682 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z651,Z4472,Z651,Z651⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R Z5223 u23 23) u87 87),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2608,(R Z5724 u107 107),Z2608,Z2608⟩,⟨Z3412,(R Z7005 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z875,(R Z4699 u124 124),Z875,Z875⟩,⟨(R u4 Z1831 4),Z5313,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z5833,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3644,(R Z7277 u64 64),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,Z7395,(R u65 Z28 65)⟩,⟨(R Z942 u23 23),(R (R (R Z4921 u15 15) u23 23) u87 87),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1891 53),Z5339,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2783 117),Z5954,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3881,(R Z7583 u44 44),(R u78 Z263 78)⟩,⟨(R u94 Z1119 94),(R (R Z5025 u15 15) u107 107),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u48 Z2038 48),Z5462,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u121 Z2942 121),Z6462,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4244 u23 23) u87 87) u124 124),(R Z7775 u64 64),(R Z515 u15 15)⟩,⟨Z1374,Z5146,Z1374,Z1374⟩,⟨(R (R Z2395 u106 106) u112 112),Z5576,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R Z3235 u64 64),(R Z6747 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4545,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5258 u23 23) u87 87) u106 106),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2668,(R (R (R Z5758 u106 106) u107 107) u124 124),Z2668,Z2668⟩,⟨Z3491,Z7079,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z7436,Z88⟩,⟨(R u4 Z982 4),(R Z4940 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1949 u46 46),(R (R Z5373 u106 106) u107 107),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2835 117),Z6070,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z334,(R Z4064 u15 15),(R Z7639 u46 46),Z334⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5052 u15 15),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R Z2081 u112 112),Z5484,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2979 121),(R Z6530 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4308,Z7821,(R u68 Z577 68)⟩,⟨(R u32 Z1413 32),Z5186,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2448 u107 107) u112 112),(R (R Z5677 u107 107) u124 124),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z6852 u46 46),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z748,(R Z4584 u106 106),Z748,Z748⟩,⟨Z1729,(R (R (R Z5276 u23 23) u87 87) u106 106),Z1729,Z1729⟩,⟨Z2704,(R Z5785 u106 106),Z2704,Z2704⟩,⟨Z3563,(R Z7158 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3803,Z7472,(R u68 Z162 68)⟩,⟨Z1018,(R (R Z4963 u15 15) u124 124),Z1018,Z1018⟩,⟨Z1972,Z5395,Z1972,Z1972⟩,⟨Z2896,Z6246,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z373 68),Z4125,(R Z7680 u44 44),(R u68 Z373 68)⟩,⟨(R u121 Z1274 121),(R (R Z5071 u23 23) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2206,Z5521,Z2206,Z2206⟩,⟨(R u121 Z3040 121),(R Z6650 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4367,(R Z7842 u64 64),(R u78 Z628 78)⟩,⟨Z1473,(R (R Z5208 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5707,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,(R Z6942 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R (R Z5301 u23 23) u87 87),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z5810 u107 107),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3613,(R Z7226 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3859,Z7510,(R u1 Z186 1)⟩,⟨(R Z1097 u30 30),(R (R Z5002 u15 15) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2010,Z5423,Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z6350,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4210 u23 23) u87 87),Z7715,(R u65 Z428 65)⟩,⟨Z1338,(R Z5099 u124 124),Z1338,Z1338⟩,⟨(R Z2319 u46 46),(R (R Z5548 u106 106) u124 124),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3158,(R (R Z6688 u44 44) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z682 78),Z4484,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1557 32),(R (R Z5227 u23 23) u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2613,Z5730,Z2613,Z2613⟩,⟨Z3418,(R Z7026 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z887,Z4707,Z887,Z887⟩,⟨(R u68 Z1851 68),(R Z5318 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z5837,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3671,(R Z7285 u44 44),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31445 ok31445)
