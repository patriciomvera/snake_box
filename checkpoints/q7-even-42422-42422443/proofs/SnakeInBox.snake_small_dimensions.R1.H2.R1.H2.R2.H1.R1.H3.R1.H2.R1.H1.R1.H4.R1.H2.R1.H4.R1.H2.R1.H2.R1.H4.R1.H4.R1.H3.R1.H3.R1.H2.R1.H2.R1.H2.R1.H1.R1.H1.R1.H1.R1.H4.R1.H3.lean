import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s19384 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126456320278606) (lf 90117) (lf 90117)) (node (lf 12550824099) (lf 1044959918186889238) (lf 12550824099) (lf 12550824099)) (node (lf 1153045214162190496) (lf 140749300269104) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3424633)) (node (node (lf 13624270987) (lf 8855419052257054507084) (lf 13624270987) (lf 13624270987)) (node (lf 8338874188302428700867) (lf 124807723843652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584194637) (lf 1008923973201428566)) (node (node (lf 1253401) (lf 1144037459110920276) (lf 1253401) (lf 1253401)) (node (lf 1062963875027697860) (lf 7305703364793423233038) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8121147447) (lf 117653516222510)) (node (node (lf 125906229436579) (lf 1135039062794436708) (lf 125906229436579) (lf 125906229436579)) (node (lf 66526963769431) (lf 1153009475872096282) (lf 66526963769431) (lf 66526963769431)) (lf 3260709) (lf 12080578644))) (node (node (node (lf 7158066364012550996100) (lf 1080983769819512922) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091735) (lf 1022424878290599968) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003074085041039229092) (lf 118760007237720) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 131950455947310)) (node (node (lf 1140973581) (lf 1144026463994839116) (lf 1140973581) (lf 1140973581)) (node (lf 98530627489893313900199942) (lf 17181728860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449927727) (lf 1080987064797626464)) (node (node (lf 14563877013) (lf 8265123247394833252438) (lf 14563877013) (lf 14563877013)) (node (lf 101553901350691461298454544) (lf 1153040261392826382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1007707) (lf 138553498271790)) (node (node (lf 1384489) (lf 1022401787203895308) (lf 1384489) (lf 1384489)) (node (lf 137453652033690) (lf 7969786161343779700768) (lf 137453652033690) (lf 137453652033690)) (lf 3342661) (lf 1080989266974998628))) (node (node (node (lf 1368199) (lf 16912957560) (lf 1368199) (lf 1368199)) (node (lf 101717107974313) (lf 140752723410980) (lf 101717107974313) (lf 101717107974313)) (lf 66527500755045) (lf 1144014369970962486)) (node (node (lf 14026940557) (lf 1080983764853276750) (lf 14026940557) (lf 14026940557)) (node (lf 5973352521) (lf 1153002877996924942) (lf 5973352521) (lf 5973352521)) (lf 141303419314353) (lf 1144040758250029158)) (node (node (lf 10805747853) (lf 138552827379798) (lf 10805747853) (lf 10805747853)) (node (lf 14430134467) (lf 5903651740395191353366) (lf 14430134467) (lf 14430134467)) (lf 9445881521099734106302) (lf 981884786405228598)) (node (node (lf 15637749925) (lf 1022413881966198798) (lf 15637749925) (lf 15637749925)) (node (lf 794703) (lf 936836689597956128) (lf 794703) (lf 794703)) (lf 3277145) (lf 138550679601206))) (node (node (node (lf 1253521) (lf 1035940071327039564) (lf 1253521) (lf 1253521)) (node (lf 139650796044470) (lf 124806381666352) (lf 139650796044470) (lf 139650796044470)) (lf 909387) (lf 131950455947342)) (node (node (lf 7748434236364146507923) (lf 139654889193550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758980291) (lf 1153006176531857422) (lf 13758980291) (lf 13758980291)) (lf 2023603) (lf 123157785346094)) (node (node (lf 188431) (lf 9372026973210245202010) (lf 188431) (lf 188431)) (node (lf 119311441748167) (lf 7674638250666331865110) (lf 119311441748167) (lf 119311441748167)) (lf 3211529) (lf 112162266316876)) (node (node (lf 11142328842320922066958) (lf 1022424877485293588) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510288977) (lf 1153022671488221232) (lf 6510288977) (lf 6510288977)) (lf 3424615) (lf 1035927977907241014)))) (node (node (node (node (lf 286739) (lf 139650460008526) (lf 286739) (lf 286739)) (node (lf 134702591025301) (lf 1022413882771505178) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892579) (lf 7969876246530466807864) (lf 1892579) (lf 1892579)) (lf 3187075)) (node (node (lf 9887797105876965343236) (lf 8412724216084984234060) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97926090784102505085681668) (lf 1022435875957178438) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 893005) (lf 1035945571099918422)) (node (node (lf 2214797333) (lf 138553766740052) (lf 2214797333) (lf 2214797333)) (node (lf 1062962225558880396) (lf 7305739393590442262542) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798647) (lf 131948912214062)) (node (node (lf 8412526037914533249156) (lf 1144052859119059044) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 123709622509769) (lf 1153018271965249562) (lf 123709622509769) (lf 123709622509769)) (lf 3440943) (lf 117659824750678))) (node (node (node (lf 565253) (lf 1035951072080609376) (lf 565253) (lf 565253)) (node (lf 100617327796375) (lf 124805307924512) (lf 100617327796375) (lf 100617327796375)) (node (lf 57731273252903) (lf 1153049061109858372) (lf 57731273252903) (lf 57731273252903)) (lf 12080283655)) (node (node (lf 2214731789) (lf 125351037141070) (lf 2214731789) (lf 2214731789)) (node (lf 1035937878814244998) (lf 5903633720499123699724) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114734831) (lf 138553498574944)) (node (node (lf 1269787) (lf 9371927891819419615318) (lf 1269787) (lf 1269787)) (node (lf 132505178579089) (lf 6789194534027151147028) (lf 132505178579089) (lf 132505178579089)) (lf 2056379) (lf 138553766740014)) (node (node (lf 7046766631) (lf 1022431474018287628) (lf 7046766631) (lf 7046766631)) (node (lf 53332555817037) (lf 855785095008026656) (lf 53332555817037) (lf 53332555817037)) (lf 3293511) (lf 139650057355384))) (node (node (node (lf 204817) (lf 963882476215320652) (lf 204817) (lf 204817)) (node (lf 833265998702641304) (lf 1022424878693253158) (lf 833265998702641304) (lf 833265998702641304)) (lf 66528037642281) (lf 16912957575)) (node (node (lf 1204243) (lf 123153356161102) (lf 1204243) (lf 1204243)) (node (lf 14027399367) (lf 6789077437138304417806) (lf 14027399367) (lf 14027399367)) (lf 9445818464107210014896) (lf 12483723310)) (node (node (lf 10738679948) (lf 1008926171352268890) (lf 10738679948) (lf 10738679948)) (node (lf 981902380672499858) (lf 693636812161368086) (lf 981902380672499858) (lf 981902380672499858)) (lf 141304359002353) (lf 100067638706230)) (node (node (lf 1400875) (lf 1022431474152505358) (lf 1400875) (lf 1400875)) (node (lf 745559) (lf 1044923081460252704) (lf 745559) (lf 745559)) (lf 3473755) (lf 1135024766056054838))) (node (node (node (lf 1646745) (lf 1144026463994544204) (lf 1646745) (lf 1646745)) (node (lf 466993) (lf 140754334122032) (lf 466993) (lf 466993)) (lf 1941707) (lf 117656804573268)) (node (node (lf 1243039678253408260) (lf 117655797940308) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 14698504331) (lf 7231844330904412749838) (lf 14698504331) (lf 14698504331)) (lf 9224480056518695862450) (lf 16912957486)) (node (node (lf 15100813465) (lf 8486529217773582450784) (lf 15100813465) (lf 15100813465)) (node (lf 135804250415255) (lf 1153022669743390742) (lf 135804250415255) (lf 135804250415255)) (lf 3195149) (lf 119858847760462)) (node (node (lf 11879645328) (lf 124804502618132) (lf 11879645328) (lf 11879645328)) (node (lf 53332555800609) (lf 7674728336952530599984) (lf 53332555800609) (lf 53332555800609)) (lf 3457387) (lf 1144052856032051254)))) (node (node (node (node (lf 1335431) (lf 16912957524) (lf 1335431) (lf 1335431)) (node (lf 1098979476296319124) (lf 1022431474957811738) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 57731139018789) (lf 7969885253729721565240) (lf 57731139018789) (lf 57731139018789)) (lf 3383707)) (node (node (lf 1171471) (lf 8855464088253328293964) (lf 1171471) (lf 1171471)) (node (lf 125907840344261) (lf 1022435876628267088) (lf 125907840344261) (lf 125907840344261)) (lf 16980484325) (lf 1144031962157006934)) (node (node (lf 5972959257) (lf 138553900974164) (lf 5972959257) (lf 5972959257)) (node (lf 5436465167) (lf 936853185627815950) (lf 5436465167) (lf 5436465167)) (lf 16577781975) (lf 1080981565829988398)) (node (node (lf 56628540203047) (lf 1144040757646000230) (lf 56628540203047) (lf 56628540203047)) (node (lf 123159866687640) (lf 6789149504627947126816) (lf 123159866687640) (lf 123159866687640)) (lf 3350935) (lf 1080983769416859738))) (node (node (node (lf 1613957) (lf 1144037463137697888) (lf 1613957) (lf 1613957)) (node (lf 9076653869361651925158) (lf 1022413883442593828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135805189808295) (lf 8560262136579375169606) (lf 135805189808295) (lf 135805189808295)) (lf 12080685176)) (node (node (lf 5436088337) (lf 981902372551442510) (lf 5436088337) (lf 5436088337)) (node (lf 1646665) (lf 1153009474932572172) (lf 1646665) (lf 1646665)) (lf 13577312605488510992464) (lf 1035953267681312868)) (node (node (lf 14698111115) (lf 1135030265761759318) (lf 14698111115) (lf 14698111115)) (node (lf 1008921229187940496) (lf 7969822183543728963604) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 140754468946156) (lf 138553900974126)) (node (node (lf 7046832169) (lf 140752723214348) (lf 7046832169) (lf 7046832169)) (node (lf 6510305367) (lf 972881983854805024) (lf 6510305367) (lf 6510305367)) (lf 3211601) (lf 7896125297933001785398))) (node (node (node (lf 1187975) (lf 1080976068271784012) (lf 1187975) (lf 1187975)) (node (lf 105015911211163) (lf 124805710577702) (lf 105015911211163) (lf 105015911211163)) (lf 132506789404841) (lf 1026932871938015239)) (node (node (lf 10403094675) (lf 1080989262411497550) (lf 10403094675) (lf 10403094675)) (node (lf 14564270277) (lf 7969669057857863204878) (lf 14564270277) (lf 14564270277)) (lf 9445818463007429755056) (lf 131953475846190)) (node (node (lf 2214813711) (lf 8855464095949909688410) (lf 2214813711) (lf 2214813711)) (node (lf 51132995510293) (lf 855771900197208086) (lf 51132995510293) (lf 51132995510293)) (lf 141304291885296) (lf 12483723348)) (node (node (lf 102266058326154) (lf 140752723230734) (lf 102266058326154) (lf 102266058326154)) (node (lf 8523538511) (lf 1153018272636338212) (lf 8523538511) (lf 8523538511)) (lf 3490145) (lf 1135026965079343158))) (node (node (node (lf 1006739467) (lf 8486466156383682871372) (lf 1006739467) (lf 1006739467)) (node (lf 175925618933792) (lf 124806918537272) (lf 175925618933792) (lf 175925618933792)) (lf 1958059) (lf 125351037140999)) (node (node (lf 1237015) (lf 1035947767908483156) (lf 1237015) (lf 1237015)) (node (lf 44535388872717) (lf 720654011879129102) (lf 44535388872717) (lf 44535388872717)) (lf 7852564565) (lf 981896874993221678)) (node (node (lf 11208532131) (lf 1135039062526001248) (lf 11208532131) (lf 11208532131)) (node (lf 972895731106496662) (lf 7674737329858134196246) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178773) (lf 131953475846222)) (node (node (lf 131953274978448) (lf 1022407285433204758) (lf 131953274978448) (lf 131953274978448)) (node (lf 141302345441489) (lf 1153030368069730352) (lf 141302345441489) (lf 141302345441489)) (lf 3408241) (lf 981896881435787340)))) (node (node (node (node (lf 1597579) (lf 138552827920470) (lf 1597579) (lf 1597579)) (node (lf 1499191) (lf 1022407286104293408) (lf 1499191) (lf 1499191)) (node (lf 134705812644037) (lf 140749837140024) (lf 134705812644037) (lf 134705812644037)) (lf 3539327)) (node (node (lf 79174434898054) (lf 1035940072535146572) (lf 79174434898054) (lf 79174434898054)) (node (lf 1026932878448541828) (lf 124809066020952) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8523751535) (lf 119855828107354)) (node (node (lf 12416393367) (lf 1144046255204073556) (lf 12416393367) (lf 12416393367)) (node (lf 62127843434573) (lf 8560181040999756775438) (lf 62127843434573) (lf 62127843434573)) (lf 13872496543863466164312) (lf 138553095569454)) (node (node (lf 1035920284480454790) (lf 1144052859924365424) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6241869851) (lf 855780696961450016) (lf 6241869851) (lf 6241869851)) (lf 3195205) (lf 1080987067951743072))) (node (node (node (lf 319495) (lf 138553901662310) (lf 319495) (lf 319495)) (node (lf 1515577) (lf 1022431475628900388) (lf 1515577) (lf 1515577)) (node (lf 9076843046387410583718) (lf 140751984623704) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 139650057412734)) (node (node (lf 11879456911) (lf 138552827101262) (lf 11879456911) (lf 11879456911)) (node (lf 7047028807) (lf 7674638245168773726220) (lf 7047028807) (lf 7047028807)) (lf 141303419363537) (lf 1080990363466727526)) (node (node (lf 981886983751221386) (lf 1135032464785047638) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1728595) (lf 104463537504276) (lf 1728595) (lf 1728595)) (lf 141304358953199) (lf 139654889193518)) (node (node (lf 12416524455) (lf 1022405085873045518) (lf 12416524455) (lf 12416524455)) (node (lf 6510272591) (lf 1153029267484344352) (lf 6510272591) (lf 6510272591)) (lf 3473749) (lf 1026920777310126134))) (node (node (node (lf 1187973) (lf 963882476215369804) (lf 1187973) (lf 1187973)) (node (lf 1126002723126591642) (lf 1022425978875985968) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8855486620552901755048) (lf 9060384846)) (node (node (lf 12013723795) (lf 138553900974158) (lf 12013723795) (lf 12013723795)) (node (lf 15638143177) (lf 5903651735997144842254) (lf 15638143177) (lf 15638143177)) (lf 2007251) (lf 12482887726)) (node (node (lf 270351) (lf 8855473103149164445786) (lf 270351) (lf 270351)) (node (lf 5973401671) (lf 8560009908611962896406) (lf 5973401671) (lf 5973401671)) (lf 3514795) (lf 131953879056496)) (node (node (lf 401421) (lf 1022405086275698708) (lf 401421) (lf 401421)) (node (lf 1843297) (lf 1153022670817132582) (lf 1843297) (lf 1843297)) (lf 3424613) (lf 8486529194683838267446))) (node (node (node (lf 11476770955) (lf 9371909871923351961676) (lf 11476770955) (lf 11476770955)) (node (lf 14161584323) (lf 124808529952848) (lf 14161584323) (lf 14161584323)) (lf 1663147) (lf 8053751815)) (node (node (lf 963853893275631750) (lf 1144034160575987796) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100344827939107644646129676) (lf 7674593210272011567118) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 138554908639412) (lf 5637783598)) (node (node (lf 8338730055520019054755) (lf 8855473108646722584676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1108003719927611542) (lf 1153040261929697302) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326229) (lf 123157382692948)) (node (node (lf 12148170899) (lf 1022425977131155478) (lf 12148170899) (lf 12148170899)) (node (lf 140752589619408) (lf 972874282710007856) (lf 140752589619408) (lf 140752589619408)) (lf 3506545) (lf 138552156831820))))) (node (node (node (node (node (lf 155655) (lf 131953878499406) (lf 155655) (lf 155655)) (node (lf 12550824083) (lf 1022405086678351898) (lf 12550824083) (lf 12550824083)) (node (lf 827491) (lf 1153049059767681072) (lf 827491) (lf 827491)) (lf 3449251)) (node (node (lf 11476885643) (lf 981896877006602316) (lf 11476885643) (lf 11476885643)) (node (lf 1613893) (lf 1044959921273897028) (lf 1613893) (lf 1613893)) (lf 925805) (lf 1008923973335646294)) (node (node (lf 1677910037) (lf 1035953265466703956) (lf 1677910037) (lf 1677910037)) (node (lf 936861435992506508) (lf 7674638246268285353998) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523800679) (lf 119852807913518)) (node (node (lf 125906229469349) (lf 9372026978707803340900) (lf 125906229469349) (lf 125906229469349)) (node (lf 66526963769429) (lf 6789194537325686030362) (lf 66526963769429) (lf 66526963769429)) (lf 3309861) (lf 16912908372))) (node (node (node (lf 106501) (lf 119859250659418) (lf 106501) (lf 106501)) (node (lf 135802505339063) (lf 1022425977802244128) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003056068993060733092) (lf 140751985426520) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 16912539694)) (node (node (lf 2214731791) (lf 1144052857508446284) (lf 2214731791) (lf 2214731791)) (node (lf 98531217821732469624815622) (lf 140753059471464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8523735087) (lf 1080987064931844192)) (node (node (lf 12416458905) (lf 8855419057754612645974) (lf 12416458905) (lf 12416458905)) (node (lf 101553901350691461164236816) (lf 140747018567694) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2072827) (lf 1035953265466703918)) (node (node (lf 2751782949) (lf 1022405085738827788) (lf 2751782949) (lf 2751782949)) (node (lf 137453651968154) (lf 792721501521838112) (lf 137453651968154) (lf 137453651968154)) (lf 3162439) (lf 1144039661758300260))) (node (node (node (lf 1630343) (lf 139650460008568) (lf 1630343) (lf 1630343)) (node (lf 101717107974297) (lf 1022413883576811558) (lf 101717107974297) (lf 101717107974297)) (lf 66528037642343) (lf 12483354702)) (node (node (lf 11879587985) (lf 119854821228622) (lf 11879587985) (lf 11879587985)) (node (lf 7047094345) (lf 5682272792713718054926) (lf 7047094345) (lf 7047094345)) (lf 132506789224625) (lf 16912539768)) (node (node (lf 87971266199692) (lf 1144052858179534934) (lf 87971266199692) (lf 87971266199692)) (node (lf 14430134419) (lf 6493947550754970746902) (lf 14430134419) (lf 14430134419)) (lf 1153061709118619838) (lf 1008906384169500726)) (node (node (lf 12416589993) (lf 1022418280012775438) (lf 12416589993) (lf 12416589993)) (node (lf 1040481) (lf 1153035864554209312) (lf 1040481) (lf 1040481)) (lf 3342681) (lf 8265105215404137693238))) (node (node (node (lf 1384593) (lf 1080976068271833164) (lf 1384593) (lf 1384593)) (node (lf 139650796044470) (lf 1044959919931719728) (lf 139650796044470) (lf 139650796044470)) (lf 109412288176133264657432618) (lf 9060679758)) (node (node (lf 1220629) (lf 981902372551442516) (lf 1220629) (lf 1220629)) (node (lf 14698520779) (lf 6493974567954688507918) (lf 14698520779) (lf 14698520779)) (lf 1859795) (lf 125356808634414)) (node (node (lf 1318945) (lf 138553095815258) (lf 1318945) (lf 1318945)) (node (lf 119311441748119) (lf 1153018271696814102) (lf 119311441748119) (lf 119311441748119)) (lf 3227913) (lf 963882482523619404)) (node (node (lf 401455) (lf 1022425976996937748) (lf 401455) (lf 401455)) (node (lf 6510288929) (lf 972881984928546864) (lf 6510288929) (lf 6510288929)) (lf 3260777) (lf 1135033562149208118)))) (node (node (node (node (lf 1138821) (lf 119859250413652) (lf 1138821) (lf 1138821)) (node (lf 134702322458773) (lf 1022418280818081818) (lf 134702322458773) (lf 134702322458773)) (node (lf 1859779) (lf 882806688208945208) (lf 1859779) (lf 1859779)) (lf 3219847)) (node (node (lf 13758472331) (lf 8855446073854818779212) (lf 13758472331) (lf 13758472331)) (node (lf 97926681079912863791333380) (lf 124807858061382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177957) (lf 1080981567373705302)) (node (node (lf 3825410069) (lf 1144039658134208596) (lf 3825410069) (lf 3825410069)) (node (lf 1062963875027648652) (lf 7674674275065304383502) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114783975) (lf 8053751854)) (node (node (lf 1026919682161262724) (lf 1135039062928654438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 123709622509721) (lf 140750240301082) (lf 123709622509721) (lf 123709622509721)) (lf 3457327) (lf 138552827871318))) (node (node (node (lf 1155205) (lf 1080987068354396256) (lf 1155205) (lf 1155205)) (node (lf 105015642742935) (lf 1044959918857977888) (lf 105015642742935) (lf 105015642742935)) (node (lf 108203214782563847118798918) (lf 8560226107782356140102) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 12080701524)) (node (node (lf 3288473613) (lf 126450682986574) (lf 3288473613) (lf 3288473613)) (node (lf 8486466154191170060422) (lf 6493974566855176880140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 17114718439) (lf 138553498591328)) (node (node (lf 12550627475) (lf 8412724221582542372950) (lf 12550627475) (lf 12550627475)) (node (lf 132506252353737) (lf 855780696156143636) (lf 132506252353737) (lf 132506252353737)) (lf 1153060609606975724) (lf 1144039658134208558)) (node (node (lf 3825541157) (lf 1022435872064864268) (lf 3825541157) (lf 3825541157)) (node (lf 51133398294605) (lf 1153022670414479392) (lf 51133398294605) (lf 51133398294605)) (lf 3342663) (lf 1008908583326974006))) (node (node (node (lf 335889) (lf 1008918473160114252) (lf 335889) (lf 335889)) (node (lf 101717040758936) (lf 1022425978204897318) (lf 101717040758936) (lf 101717040758936)) (lf 108807456308923179341512744) (lf 963882479503720524)) (node (node (lf 1543675923) (lf 138553498271822) (lf 1543675923) (lf 1543675923)) (node (lf 14564270279) (lf 855766402102116366) (lf 14564270279) (lf 14564270279)) (lf 8892402629997261095088) (lf 12080283694)) (node (node (lf 10335977612) (lf 1135030266030194778) (lf 10335977612) (lf 10335977612)) (node (lf 51133264076869) (lf 1153006177068728342) (lf 51133264076869) (lf 51133264076869)) (lf 141304359002337) (lf 138550680387638)) (node (node (lf 385067) (lf 1022435872199081998) (lf 385067) (lf 385067)) (node (lf 8523571279) (lf 140748226527264) (lf 8523571279) (lf 8523571279)) (lf 3195229) (lf 8265123229802647207990))) (node (node (node (lf 1646761) (lf 8043744298613848326220) (lf 1646761) (lf 1646761)) (node (lf 466977) (lf 1022424879901212728) (lf 466977) (lf 466977)) (lf 1941675) (lf 123151745449989)) (node (node (lf 12147925139) (lf 138552827101268) (lf 12147925139) (lf 12147925139)) (node (lf 981896882577490058) (lf 7305631307199385174030) (lf 981896882577490058) (lf 981896882577490058)) (lf 2007157) (lf 139650460008494)) (node (node (lf 15100813457) (lf 8855464099248444571744) (lf 15100813457) (lf 15100813457)) (node (lf 118211661586583) (lf 882809990636142614) (lf 118211661586583) (lf 118211661586583)) (lf 3244301) (lf 123157382692942)) (node (node (lf 16107577512) (lf 1044959918052671508) (lf 16107577512) (lf 16107577512)) (node (lf 53332555735073) (lf 882802290162434096) (lf 53332555735073) (lf 53332555735073)) (lf 3539307) (lf 112162668920908)))) (node (node (node (node (lf 1597575) (lf 139650460008532) (lf 1597575) (lf 1597575)) (node (lf 9002839869819446395028) (lf 1022435873004388378) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 107598678076773038304280644) (lf 1153030368606601272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3408255)) (node (node (lf 3154255887) (lf 1026932873280389196) (lf 3154255887) (lf 3154255887)) (node (lf 918844288368394372) (lf 124808529150032) (lf 918844288368394372) (lf 918844288368394372)) (lf 15906676941) (lf 1008926172358901850)) (node (node (lf 5973155865) (lf 1144040757645852756) (lf 5973155865) (lf 5973155865)) (node (lf 5302181903) (lf 140750240202766) (lf 5302181903) (lf 5302181903)) (lf 16577781943) (lf 138552827101230)) (node (node (lf 88859811120682653817520134) (lf 1144052859253276774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119311374549144) (lf 855775199403229216) (lf 119311374549144) (lf 119311374549144)) (lf 3375425) (lf 119858848006234))) (node (node (node (lf 1105927) (lf 1080989267377651812) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 1022418281489170468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076870068535266394310) (lf 972891874896052304) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 12080578567)) (node (node (lf 5436219409) (lf 1008923970718318670) (lf 5436219409) (lf 5436219409)) (node (lf 4899528773) (lf 1153011673955860492) (lf 4899528773) (lf 4899528773)) (lf 13577312605488510992432) (lf 1080989263955099748)) (node (node (lf 14698373275) (lf 9371954913417183887446) (lf 14698373275) (lf 14698373275)) (node (lf 1080978823225868432) (lf 828743701471100948) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 139105000128748) (lf 138554572144686)) (node (node (lf 7046897705) (lf 1022398488803180558) (lf 7046897705) (lf 7046897705)) (node (lf 6510305359) (lf 104464342810656) (lf 6510305359) (lf 6510305359)) (lf 3244369) (lf 8043699250522946633782))) (node (node (node (lf 1253511) (lf 112158239735884) (lf 1253511) (lf 1253511)) (node (lf 1126004372998078634) (lf 1044959919260631078) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 132506789388489) (lf 1035940073541779532)) (node (node (lf 12013707411) (lf 125352379449422) (lf 12013707411) (lf 12013707411)) (node (lf 15638012101) (lf 675618015605342222) (lf 15638012101) (lf 15638012101)) (lf 974931) (lf 139650057355310)) (node (node (lf 270363) (lf 1026940569861783642) (lf 270363) (lf 270363)) (node (lf 102762974726248130400632900) (lf 7231844335302459260950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304291885280) (lf 119859251150938)) (node (node (lf 352293) (lf 140754333843470) (lf 352293) (lf 352293)) (node (lf 712783) (lf 1153018272770555942) (lf 712783) (lf 712783)) (lf 3514795) (lf 8412724203990356328502))) (node (node (node (lf 1812045835) (lf 8855401037858544992332) (lf 1812045835) (lf 1812045835)) (node (lf 4765294659) (lf 1044959920468590648) (lf 4765294659) (lf 4765294659)) (lf 1859787) (lf 125353386082388)) (node (node (lf 5838921751) (lf 1080983764853276756) (lf 5838921751) (lf 5838921751)) (node (lf 51132727140365) (lf 8560009904213916385294) (lf 51132727140365) (lf 51132727140365)) (lf 16980549861) (lf 1008918473160097838)) (node (node (lf 11476967587) (lf 138553498468448) (lf 11476967587) (lf 11476967587)) (node (lf 1108004270019068054) (lf 891795195766030358) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195157) (lf 12080578638)) (node (node (lf 12282405043) (lf 1022413882503069718) (lf 12282405043) (lf 12282405043)) (node (lf 123709622460577) (lf 936845485690978352) (lf 123709622460577) (lf 123709622460577)) (lf 3441009) (lf 1008918479200059468)))) (node (node (node (node (lf 1335443) (lf 1144031965579558998) (lf 1335443) (lf 1335443)) (node (lf 31339772698647) (lf 1022408385615937568) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705812644005) (lf 972885284402954308) (lf 134705812644005) (lf 134705812644005)) (lf 8926117934)) (node (node (lf 9664848006) (lf 1080976068808933452) (lf 9664848006) (lf 9664848006)) (node (lf 1026932878649892996) (lf 1044959922616074328) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7584211023) (lf 138553095938138)) (node (node (lf 14563877015) (lf 16912416852) (lf 14563877015) (lf 14563877015)) (node (lf 62128917192783) (lf 1153030365788028942) (lf 62128917192783) (lf 62128917192783)) (lf 13872496543863466164280) (lf 1144034160575987758)) (node (node (lf 8486322021408760414342) (lf 139654889193592) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 104576584816600607743361050) (lf 7231916398394055458848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227973) (lf 123157382889568))) (node (node (node (lf 581639) (lf 1144040761672581222) (lf 581639) (lf 581639)) (node (lf 8120639543) (lf 1022435873675477028) (lf 8120639543) (lf 8120639543)) (node (lf 9076870067985174806694) (lf 140753058463836) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 139650057429118)) (node (node (lf 14026940559) (lf 1144031961552699470) (lf 14026940559) (lf 14026940559)) (node (lf 5436416069) (lf 792710506405560332) (lf 5436416069) (lf 5436416069)) (lf 141303419347153) (lf 126452897874022)) (node (node (lf 10805797013) (lf 1135033564296691798) (lf 10805797013) (lf 10805797013)) (node (lf 5839167571) (lf 1153029266679037972) (lf 5839167571) (lf 5839167571)) (lf 141304358953151) (lf 100067638362166)) (node (node (lf 15637749927) (lf 1022407284896333838) (lf 15637749927) (lf 15637749927)) (node (lf 8523620439) (lf 7674737335355692335136) (lf 8523620439) (lf 8523620439)) (lf 3490133) (lf 1080963973643878454))) (node (node (node (lf 1253509) (lf 981896874993287244) (lf 1253509) (lf 1253509)) (node (lf 9224227823600260169882) (lf 1022431476434206768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1049465172316979368) (lf 117656804573262)) (node (node (lf 14161207443) (lf 131949449314382) (lf 14161207443) (lf 14161207443)) (node (lf 5302231115) (lf 855768601125404686) (lf 5302231115) (lf 5302231115)) (lf 2007219) (lf 12482936878)) (node (node (lf 1812127759) (lf 1135033564565127258) (lf 1812127759) (lf 1812127759)) (node (lf 5973401623) (lf 1153009475603660822) (lf 5973401623) (lf 5973401623)) (lf 3547567) (lf 12483723384)) (node (node (lf 303117) (lf 1022407285298987028) (lf 303117) (lf 303117)) (node (lf 6510321753) (lf 855785096081768496) (lf 6510321753) (lf 6510321753)) (lf 3457381) (lf 1026920778652483638))) (node (node (node (lf 13624254603) (lf 8265123241897275113548) (lf 13624254603) (lf 13624254603)) (node (lf 13624729795) (lf 1022425980218163268) (lf 13624729795) (lf 13624729795)) (lf 9224444023323630321834) (lf 9060679764)) (node (node (lf 7896026202252887867526) (lf 1026943867054456916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 114912724082829) (lf 1153012773601722382) (lf 114912724082829) (lf 114912724082829)) (lf 8523817079) (lf 117653516173358)) (node (node (lf 1351717) (lf 1035953266674679908) (lf 1351717) (lf 1351717)) (node (lf 1777753) (lf 6493974574551758274586) (lf 1777753) (lf 1777753)) (lf 3162391) (lf 125356405981268)) (node (node (lf 12550856883) (lf 1022431474689376278) (lf 12550856883) (lf 12550856883)) (node (lf 123709555343520) (lf 8560262124484747264048) (lf 123709555343520) (lf 123709555343520)) (lf 3252619) (lf 1144026468021420108))))) (node (node (node (node (node (lf 548871) (lf 12483231822) (lf 548871) (lf 548871)) (node (lf 101716973625493) (lf 1022407285701640218) (lf 101716973625493) (lf 101716973625493)) (node (lf 843875) (lf 104465953423416) (lf 843875) (lf 843875)) (lf 3473785)) (node (node (lf 13624369291) (lf 1135026966555738188) (lf 13624369291) (lf 13624369291)) (node (lf 55530505150531) (lf 140752723673156) (lf 55530505150531) (lf 55530505150531)) (lf 7315693645) (lf 1026938369496236039)) (node (node (lf 2214797335) (lf 1080989262411497556) (lf 2214797335) (lf 2214797335)) (node (lf 8707800064226900869260) (lf 1153018271159943182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523800631) (lf 123151745450030)) (node (node (lf 810740302977712260) (lf 138553766903908) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 103971162662587912732344344) (lf 855780696558796826) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3309863) (lf 139650057355348))) (node (node (node (lf 172037) (lf 138553096355930) (lf 172037) (lf 172037)) (node (lf 101717107859607) (lf 1022431475360464928) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003074083391570215076) (lf 1153040265016705092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 139647037456430)) (node (node (lf 3288473615) (lf 117653516222542) (lf 3288473615) (lf 3288473615)) (node (lf 127008023060679) (lf 5903597691702104670220) (lf 127008023060679) (lf 127008023060679)) (lf 7449731119) (lf 123154228772960)) (node (node (lf 14563942553) (lf 981902374564741206) (lf 14563942553) (lf 14563942553)) (node (lf 132505178579145) (lf 1153049057485979662) (lf 132505178579145) (lf 132505178579145)) (lf 2089211) (lf 1080989262411497518)) (node (node (lf 3288670247) (lf 1022413881831981068) (lf 3288670247) (lf 3288670247)) (node (lf 1126020317460381850) (lf 8560081971703559094304) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227975) (lf 1144046258828066928))) (node (node (node (lf 204807) (lf 139654889685118) (lf 204807) (lf 204807)) (node (lf 101717040857256) (lf 1022418281623388198) (lf 101717040857256) (lf 101717040857256)) (lf 66528037642341) (lf 123157785665632)) (node (node (lf 14027071633) (lf 138553095569486) (lf 14027071633) (lf 14027071633)) (node (lf 7047159881) (lf 5903633721598635327502) (lf 7047159881) (lf 7047159881)) (lf 141303419117745) (lf 139654889250942)) (node (node (lf 87971266199692) (lf 8412724223781565628506) (lf 87971266199692) (lf 87971266199692)) (node (lf 14698569923) (lf 855768601662275606) (lf 14698569923) (lf 14698569923)) (lf 1153061709118554302) (lf 1026920782679015478)) (node (node (lf 15637815465) (lf 1022424877082640398) (lf 15637815465) (lf 15637815465)) (node (lf 6107619407) (lf 972865486616985632) (lf 6107619407) (lf 6107619407)) (lf 3359067) (lf 8855401025763917086774))) (node (node (node (lf 1646737) (lf 112158239785036) (lf 1646737) (lf 1646737)) (node (lf 17047216314) (lf 140749300326448) (lf 17047216314) (lf 17047216314)) (lf 1958125) (lf 16912539726)) (node (node (lf 1243006692703223812) (lf 1026938369496236116) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 13758980235) (lf 6789122473134578204686) (lf 13758980235) (lf 13758980235)) (lf 1859763) (lf 131953878499374)) (node (node (lf 270361) (lf 1144034160576233562) (lf 270361) (lf 270361)) (node (lf 135804250415303) (lf 7305739397988488773654) (lf 135804250415303) (lf 135804250415303)) (lf 3260681) (lf 981896881033134156)) (node (node (lf 7583703087) (lf 1022431474555158548) (lf 7583703087) (lf 7583703087)) (node (lf 6510223393) (lf 104465416552496) (lf 6510223393) (lf 6510223393)) (lf 3359083) (lf 1135039059707428918)))) (node (node (node (node (lf 1138823) (lf 123157785346132) (lf 1138823) (lf 1138823)) (node (lf 828761849185206420) (lf 1022424877887946778) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1859747) (lf 1153029269094957112) (lf 1859747) (lf 1859747)) (lf 3416479)) (node (node (lf 13758505101) (lf 1135030265090670668) (lf 13758505101) (lf 13758505101)) (node (lf 97926681115941660810297348) (lf 1044959921408114758) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16980517101) (lf 117656804851798)) (node (node (lf 5972893717) (lf 1080990361923141716) (lf 5972893717) (lf 5972893717)) (node (lf 5436465223) (lf 1153022669206519822) (lf 5436465223) (lf 5436465223)) (lf 17114783959) (lf 16912121902)) (node (node (lf 1368103) (lf 9372026979807314968678) (lf 1368103) (lf 1368103)) (node (lf 123159866687688) (lf 6493992592248802672672) (lf 123159866687688) (lf 123159866687688)) (lf 3522863) (lf 1008926175378800730))) (node (node (node (lf 1220741) (lf 123157785542752) (lf 1220741) (lf 1220741)) (node (lf 135802505322647) (lf 140752723378208) (lf 135802505322647) (lf 135802505322647)) (node (lf 108203214782563847118798886) (lf 1153035867104346182) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 125356406251620)) (node (node (lf 5435957261) (lf 8053751886) (lf 5435957261) (lf 5435957261)) (node (lf 1035945575462789254) (lf 6789122472035066576908) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1974385) (lf 1144037459580928096)) (node (node (lf 14698111123) (lf 8855446079352376918102) (lf 14698111123) (lf 14698111123)) (node (lf 132506252353681) (lf 1153018271562596372) (lf 132506252353681) (lf 132506252353681)) (lf 1153060609606975724) (lf 1080990361923141678)) (node (node (lf 7046766629) (lf 124803965747212) (lf 7046766629) (lf 7046766629)) (node (lf 53332555767885) (lf 882809991307231264) (lf 53332555767885) (lf 53332555767885)) (lf 3375437) (lf 1026922981836488758))) (node (node (node (lf 598033) (lf 1026932871938031692) (lf 598033) (lf 598033)) (node (lf 101716906541208) (lf 1022431475763118118) (lf 101716906541208) (lf 101716906541208)) (lf 132506789404901) (lf 1008918475777507404)) (node (node (lf 1812111379) (lf 1144037459110920270) (lf 1812111379) (lf 1812111379)) (node (lf 15638012103) (lf 7305586271203111387150) (lf 15638012103) (lf 15638012103)) (lf 9445818464107209818288) (lf 119858847760430)) (node (node (lf 10738630796) (lf 9371954915616207143002) (lf 10738630796) (lf 10738630796)) (node (lf 51133264076821) (lf 6493974572352735019030) (lf 51133264076821) (lf 51133264076821)) (lf 141304358904033) (lf 1144014372990861366)) (node (node (lf 12550758563) (lf 124804099964942) (lf 12550758563) (lf 12550758563)) (node (lf 745551) (lf 792723700545093668) (lf 745551) (lf 745551)) (lf 3342685) (lf 8412697182392592056374))) (node (node (node (lf 7379454317793767374980) (lf 8265105227498765598796) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 401441) (lf 1022431476971077688) (lf 401441) (lf 401441)) (lf 1958115) (lf 123151745449991)) (node (node (lf 12147957909) (lf 1008926169741606996) (lf 12147957909) (lf 12147957909)) (node (lf 1679437) (lf 7674566188674247294990) (lf 1679437) (lf 1679437)) (lf 8121131109) (lf 112155823800366)) (node (node (lf 123156108083344) (lf 8855473106447699329120) (lf 123156108083344) (lf 123156108083344)) (node (lf 135804116066455) (lf 936853186164686870) (lf 135804116066455) (lf 135804116066455)) (lf 3260685) (lf 125356405981262)) (node (node (lf 16107577488) (lf 1022401787874983958) (lf 16107577488) (lf 16107577488)) (node (lf 53332287299617) (lf 1153029268558086192) (lf 53332287299617) (lf 53332287299617)) (lf 3285391) (lf 112162668970060)))) (node (node (node (node (lf 1204363) (lf 1008923976758198358) (lf 1204363) (lf 1204363)) (node (lf 1098977826827436180) (lf 124804905271322) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 107598678076773038304280612) (lf 972878680756518968) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3441023)) (node (node (lf 5301985295) (lf 9371972922318135263308) (lf 5301985295) (lf 5301985295)) (node (lf 8412634141899923931268) (lf 1044959922079203408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16980484301) (lf 1035947770123173978)) (node (node (lf 10268893333) (lf 131949449314388) (lf 10268893333) (lf 10268893333)) (node (lf 1712209) (lf 1153029266276384782) (lf 1712209) (lf 1712209)) (lf 16577650871) (lf 1026940568519524398)) (node (node (lf 127004935774371) (lf 138554572210288) (lf 127004935774371) (lf 127004935774371)) (node (lf 1008925627905540248) (lf 1153012774809681952) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473729) (lf 1144034164200161370))) (node (node (node (lf 122887) (lf 138553767444580) (lf 122887) (lf 122887)) (node (lf 9076626847213796245654) (lf 1022424878559035428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076870068535266394278) (lf 1153040265822011472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 16912908421)) (node (node (lf 9731956877) (lf 1035945568885194830) (lf 9731956877) (lf 9731956877)) (node (lf 5436416071) (lf 6789194529629104635916) (lf 5436416071) (lf 5436416071)) (lf 13577312605488510795824) (lf 125352379449351)) (node (node (lf 120409073868947) (lf 8486529212276024311894) (lf 120409073868947) (lf 120409073868947)) (node (lf 1080987069898653840) (lf 882809990501924884) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2089087) (lf 1144046255204073518)) (node (node (lf 11342766245) (lf 1022399588314824718) (lf 11342766245) (lf 11342766245)) (node (lf 8523620443) (lf 1044939577892864032) (lf 8523620443) (lf 8523620443)) (lf 3342673) (lf 8265060179407863906358))) (node (node (node (lf 1384583) (lf 138552155947084) (lf 1384583) (lf 1384583)) (node (lf 1126004372998078618) (lf 1022418282294476848) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1080992019110461640) (lf 112159246712908)) (node (node (lf 14161191059) (lf 138553766740046) (lf 14161191059) (lf 14161191059)) (node (lf 14564335817) (lf 8559964868217642598414) (lf 14564335817) (lf 14564335817)) (lf 2023669) (lf 138550679355438)) (node (node (lf 2214780943) (lf 1135032465053483098) (lf 2214780943) (lf 2214780943)) (node (lf 102762974726248130400518164) (lf 7969714098252183502870) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141304291786976) (lf 123157786034272)) (node (node (lf 401445) (lf 1022399588717477908) (lf 401445) (lf 401445)) (node (lf 1040471) (lf 855785095410679846) (lf 1040471) (lf 1040471)) (lf 3375461) (lf 8855446061760190873654))) (node (node (node (lf 9597722763) (lf 963882478497087564) (lf 9597722763) (lf 9597722763)) (node (lf 13356277955) (lf 140752723574840) (lf 13356277955) (lf 13356277955)) (lf 1859755) (lf 126452897726548)) (node (node (lf 84023517546404981246148614) (lf 119854821228628) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 51132458639373) (lf 1153009475066789902) (lf 51132458639373) (lf 51132458639373)) (lf 16980549813) (lf 138552155930670)) (node (node (lf 11476983971) (lf 1144037459111116896) (lf 11476983971) (lf 11476983971)) (node (lf 9076770979996205891734) (lf 972859989058846742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227925) (lf 139650057355342)) (node (node (lf 12550840499) (lf 1022418280549646358) (lf 12550840499) (lf 12550840499)) (node (lf 141302345441441) (lf 8560226095687728234544) (lf 141302345441441) (lf 141302345441441)) (lf 3457393) (lf 1026932877709574220)))) (node (node (node (node (lf 1597587) (lf 1008926175781453914) (lf 1597587) (lf 1597587)) (node (lf 105015777091763) (lf 1022413883174158368) (lf 105015777091763) (lf 105015777091763)) (node (lf 128108474179749) (lf 107764890959940) (lf 128108474179749) (lf 128108474179749)) (lf 9060384814)) (node (node (lf 9597698182) (lf 9372026965513663807564) (lf 9597698182) (lf 9597698182)) (node (lf 1630279) (lf 140752723837016) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 1026943869403299936)) (node (node (lf 10805780629) (lf 139646433427540) (lf 10805780629) (lf 10805780629)) (node (lf 62128917192781) (lf 8560226076996030562318) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466033208) (lf 1026943867054456878)) (node (node (lf 1035927981128999046) (lf 1022395190134030348) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 120410684874907) (lf 7305703374689027883040) (lf 120410684874907) (lf 120410684874907)) (lf 3260741) (lf 138553498959968))) (node (node (node (lf 1171591) (lf 138554572750960) (lf 1171591) (lf 1171591)) (node (lf 8120639513) (lf 124805576359972) (lf 8120639513) (lf 8120639513)) (lf 1908841) (lf 1008906381149601846)) (node (node (lf 10805715085) (lf 1008926169741606990) (lf 10805715085) (lf 10805715085)) (node (lf 5973286981) (lf 8560081960708442816524) (lf 5973286981) (lf 5973286981)) (lf 132507057660081) (lf 138553901244518)) (node (node (lf 10805797005) (lf 1080981566367072342) (lf 10805797005) (lf 10805797005)) (node (lf 6107603027) (lf 1153040261795479572) (lf 6107603027) (lf 6107603027)) (lf 141304358887615) (lf 100067638411318)) (node (node (lf 11879653541) (lf 1022408384407977998) (lf 11879653541) (lf 11879653541)) (node (lf 794711) (lf 1153030366995988512) (lf 794711) (lf 794711)) (lf 3178841) (lf 138550679552054))) (node (node (node (lf 1384581) (lf 1008918473160163404) (lf 1384581) (lf 1384581)) (node (lf 140200551866551) (lf 1022435874480783408) (lf 140200551866551) (lf 140200551866551)) (lf 1080992019110232232) (lf 123154362794062)) (node (node (lf 12013756563) (lf 138554572144718) (lf 12013756563) (lf 12013756563)) (node (lf 6107537483) (lf 7969687072256372719630) (lf 6107537483) (lf 6107537483)) (lf 2023651) (lf 117660227125294)) (node (node (lf 221207) (lf 1080983765390327898) (lf 221207) (lf 221207)) (node (lf 48934106488855) (lf 6789194535126662774806) (lf 48934106488855) (lf 48934106488855)) (lf 3383707) (lf 16912957620)) (node (node (lf 11142328842871013457958) (lf 1022408384810631188) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 6510321745) (lf 7969822198936891752496) (lf 6510321745) (lf 6510321745)) (lf 3506533) (lf 1135032462637563958))) (node (node (node (lf 10403045515) (lf 8412697194487219961932) (lf 10403045515) (lf 10403045515)) (node (lf 14161600707) (lf 1022431477776384068) (lf 14161600707) (lf 14161600707)) (lf 1941613) (lf 16912539732)) (node (node (lf 963870386017198214) (lf 1035951066443415636) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 114912724033677) (lf 6789194530728616263694) (lf 114912724033677) (lf 114912724033677)) (lf 8121147495) (lf 131948912164910)) (node (node (lf 10773348921001831055364) (lf 1135033565236215908) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53332287348821) (lf 855771900465643546) (lf 53332287348821) (lf 53332287348821)) (lf 3211543) (lf 126455917625428)) (node (node (lf 12282388643) (lf 1022435872735952918) (lf 12282388643) (lf 12282388643)) (node (lf 140752589619360) (lf 1153040263674527792) (lf 140752589619360) (lf 140752589619360)) (lf 3375481) (lf 123157785346126))))) (node (node (node (node (node (lf 548875) (lf 16912957518) (lf 548875) (lf 548875)) (node (lf 134702591025317) (lf 792718203456716826) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876195) (lf 140750240546872) (lf 1876195) (lf 1876195)) (lf 3539321)) (node (node (lf 1155085) (lf 9371927886321861476428) (lf 1155085) (lf 1155085)) (node (lf 55531042086981) (lf 1022431477910601798) (lf 55531042086981) (lf 55531042086981)) (lf 893029) (lf 1026938371845161046)) (node (node (lf 5972893719) (lf 125352379449428) (lf 5972893719) (lf 5972893719)) (node (lf 1062963875027697804) (lf 855785093800067086) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7986798679) (lf 126450682986542)) (node (node (lf 1026913085091496068) (lf 1144039658134372452) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 103972048137830297449857048) (lf 7674638252865355120666) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3359023) (lf 1008923976355545174))) (node (node (node (lf 303109) (lf 1026943872825852000) (lf 303109) (lf 303109)) (node (lf 105015642841239) (lf 1022435873407041568) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892455) (lf 140750642446404) (lf 1892455) (lf 1892455)) (lf 12080685134)) (node (node (lf 5435957263) (lf 123151745450062) (lf 5435957263) (lf 5435957263)) (node (lf 963880284776317062) (lf 1152999579327774732) (lf 963880284776317062) (lf 963880284776317062)) (lf 16175194343) (lf 123154362990688)) (node (node (lf 14564139161) (lf 1135026967226826838) (lf 14564139161) (lf 14564139161)) (node (lf 132506252353741) (lf 6493974571253223391252) (lf 132506252353741) (lf 132506252353741)) (lf 2056411) (lf 125352379449390)) (node (node (lf 3825541159) (lf 1022424876948422668) (lf 3825541159) (lf 3825541159)) (node (lf 53332555817045) (lf 1153018272367902752) (lf 53332555817045) (lf 53332555817045)) (lf 3260743) (lf 16912908408))) (node (node (node (lf 598023) (lf 112155823816780) (lf 598023) (lf 598023)) (node (lf 101717040857240) (lf 124807321796646) (lf 101717040857240) (lf 101717040857240)) (lf 66528037642313) (lf 16912957573)) (node (node (lf 14027202705) (lf 1144034160575987790) (lf 14027202705) (lf 14027202705)) (node (lf 13490512069) (lf 6493929531958414721038) (lf 13490512069) (lf 13490512069)) (lf 9445818464107210014928) (lf 139654889267326)) (node (node (lf 10738679956) (lf 8855446081551400173658) (lf 10738679956) (lf 10738679956)) (node (lf 14698569875) (lf 7969687076654419230742) (lf 14698569875) (lf 14698569875)) (lf 1148555360443678910) (lf 1080963978207559734)) (node (node (lf 15637881001) (lf 1022425976594284558) (lf 15637881001) (lf 15637881001)) (node (lf 8523571287) (lf 1153040262600785952) (lf 8523571287) (lf 8523571287)) (lf 3391835) (lf 963870383869182006))) (node (node (node (lf 1384601) (lf 138552155996236) (lf 1384601) (lf 1384601)) (node (lf 17047216310) (lf 140752723509296) (lf 17047216310) (lf 17047216310)) (lf 1941731) (lf 139647037456462)) (node (node (lf 10182981044251920580612) (lf 1035945568885194836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14698504387) (lf 855771899660337166) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 12483231790)) (node (node (lf 794657) (lf 1144052858447970394) (lf 794657) (lf 794657)) (node (lf 119311441649815) (lf 7969822184643240591382) (lf 119311441649815) (lf 119311441649815)) (lf 3326217) (lf 1080976072835465292)) (node (node (lf 925745) (lf 1022435872601735188) (lf 925745) (lf 925745)) (node (lf 53332555800657) (lf 140750240481328) (lf 53332555800657) (lf 53332555800657)) (lf 3391851) (lf 9372026953419035902006)))) (node (node (node (node (lf 1204359) (lf 131953878499412) (lf 1204359) (lf 1204359)) (node (lf 1098979476296319140) (lf 1022425977399590938) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1876069) (lf 7674737348549831868472) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 918813498284261508) (lf 8486529206778466173004) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 125907840311491) (lf 140752723689542) (lf 125907840311491) (lf 125907840311491)) (lf 16175177933) (lf 138552827502678)) (node (node (lf 3825475609) (lf 126451891093588) (lf 3825475609) (lf 3825475609)) (node (lf 44535523106831) (lf 882809990099271694) (lf 44535523106831) (lf 44535523106831)) (lf 17114783927) (lf 139646433132590)) (node (node (lf 56628003282983) (lf 138553901121638) (lf 56628003282983) (lf 56628003282983)) (node (lf 1008925627905540248) (lf 855774099891585056) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3277113) (lf 1026940573888315482))) (node (node (node (lf 1351813) (lf 138553499009120) (lf 1351813) (lf 1351813)) (node (lf 135801968320663) (lf 1022408385884373028) (lf 135801968320663) (lf 135801968320663)) (node (lf 128108608413863) (lf 972886377337913414) (lf 128108608413863) (lf 128108608413863)) (lf 131953476018288)) (node (node (lf 3288604689) (lf 16912121934) (lf 3288604689) (lf 3288604689)) (node (lf 1035945575395639430) (lf 855771899526119436) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 62129454063665) (lf 1144037459715145824)) (node (node (lf 12550627467) (lf 1008923972329013334) (lf 12550627467) (lf 12550627467)) (node (lf 1080987069898653896) (lf 7231952420594004721684) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 140754468946164) (lf 126451891093550)) (node (node (lf 3825606697) (lf 1044959917515800588) (lf 3825606697) (lf 3825606697)) (node (lf 12839366271999406669900) (lf 936853186835775520) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3457357) (lf 138550948839478))) (node (node (node (lf 79791760605869320014184452) (lf 1035940071326990412) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015911276699) (lf 1022435873809694758) (lf 105015911276699) (lf 105015911276699)) (lf 132506789404873) (lf 1026932871938015237)) (node (node (lf 10134659219) (lf 1035953265466703950) (lf 10134659219) (lf 10134659219)) (node (lf 14027399365) (lf 7674521152677973508110) (lf 14027399365) (lf 14027399365)) (lf 9445818464106941382832) (lf 123157382692910)) (node (node (lf 2214813719) (lf 8486529214475047567450) (lf 2214813719) (lf 2214813719)) (node (lf 48933972254741) (lf 6789122477532624715798) (lf 48933972254741) (lf 48933972254741)) (lf 141304224686305) (lf 12483723342)) (node (node (lf 12550758539) (lf 1044959917650018318) (lf 12550758539) (lf 12550758539)) (node (lf 1040475) (lf 8560081973902582349860) (lf 1040475) (lf 1040475)) (lf 3318163) (lf 8855419040162426601526))) (node (node (node (lf 1138699) (lf 8412679180088710447180) (lf 1138699) (lf 1138699)) (node (lf 3825606689) (lf 1022435875017654328) (lf 3825606689) (lf 3825606689)) (lf 1958091) (lf 123154362794068)) (node (node (lf 810731505810817156) (lf 1026940568519524436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 51132727140421) (lf 7969714093854136991758) (lf 51132727140421) (lf 51132727140421)) (lf 8121131093) (lf 963882476215304238)) (node (node (lf 2617548835) (lf 1135033564967780448) (lf 2617548835) (lf 2617548835)) (node (lf 1108004270019068102) (lf 140750240268310) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326221) (lf 126455917625422)) (node (node (lf 131953274978448) (lf 1022405086409916438) (lf 131953274978448) (lf 131953274978448)) (node (lf 12986944727638820388896) (lf 7674737344151785357360) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375473) (lf 963882482926272588)))) (node (node (node (node (lf 1335435) (lf 1080981570796257366) (lf 1335435) (lf 1335435)) (node (lf 1098979476296204436) (lf 1044959918455324698) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 107598678076771388835266596) (lf 1153040264211398712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473791)) (node (node (lf 79174434898054) (lf 8855473095452583051340) (lf 79174434898054) (lf 79174434898054)) (node (lf 1026930679425286276) (lf 140752723771472) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584211047) (lf 1080983766396960858)) (node (node (lf 10805780631) (lf 138554572144724) (lf 10805780631) (lf 10805780631)) (node (lf 53331750412365) (lf 7674737325460087685134) (lf 53331750412365) (lf 53331750412365)) (lf 66527500640313) (lf 1080983764853276718)) (node (node (lf 819747502366670982) (lf 1144046255204139120) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 123159866572952) (lf 6789194540624220913696) (lf 123159866572952) (lf 123159866572952)) (lf 3522881) (lf 1026943872423198816))) (node (node (node (lf 188423) (lf 1144039662160953444) (lf 188423) (lf 188423)) (node (lf 9076653868811560468630) (lf 1022425978070679588) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8781695141208057757862) (lf 140751447752784) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 16912908423)) (node (node (lf 10805715087) (lf 117655797940302) (lf 10805715087) (lf 10805715087)) (node (lf 5973286983) (lf 7231916387398939181068) (lf 5973286983) (lf 5973286983)) (lf 13577312604388730732592) (lf 138553767026788)) (node (node (lf 120409073868939) (lf 1026938370838528086) (lf 120409073868939) (lf 120409073868939)) (node (lf 1080987069898621072) (lf 972881983049498644) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1720444884832141422) (lf 16912416814)) (node (node (lf 11879653543) (lf 1022401787338113038) (lf 11879653543) (lf 11879653543)) (node (lf 794715) (lf 140750240350240) (lf 794715) (lf 794715)) (lf 3391829) (lf 963870381587415094))) (node (node (node (lf 1646727) (lf 1144026463994495052) (lf 1646727) (lf 1646727)) (node (lf 1126004372998013082) (lf 1022424879364341808) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1080992019110461608) (lf 138552156414028)) (node (node (lf 10403111059) (lf 126451891093582) (lf 10403111059) (lf 10403111059)) (node (lf 15638077641) (lf 1153003977508569102) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 112162668904494)) (node (node (lf 270359) (lf 9371972930014716657754) (lf 270359) (lf 270359)) (node (lf 1761367) (lf 720658409925640214) (lf 1761367) (lf 1761367)) (lf 141304157569248) (lf 125356809289828)) (node (node (lf 3288637453) (lf 1022401787740766228) (lf 3288637453) (lf 3288637453)) (node (lf 1040463) (lf 7969822193439333613606) (lf 1040463) (lf 1040463)) (lf 3391845) (lf 1135030263614275638))) (node (node (node (lf 10403029131) (lf 1135024767532449868) (lf 10403029131) (lf 10403029131)) (node (lf 13624713411) (lf 124807724646468) (lf 13624713411) (lf 13624713411)) (lf 2056363) (lf 131950455947348)) (node (node (lf 819738705199775878) (lf 138553095569492) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 100344827939109294114947140) (lf 1153011674090078222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443547829) (lf 1144026463994478638)) (node (node (lf 12013854883) (lf 1144052858850623584) (lf 12013854883) (lf 12013854883)) (node (lf 1108004270018969750) (lf 8560262110191096102934) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277077) (lf 119858847760468)) (node (node (lf 12148170915) (lf 1022424877619511318) (lf 12148170915) (lf 12148170915)) (node (lf 141302345375905) (lf 1153035865627951152) (lf 141302345375905) (lf 141302345375905)) (lf 3482023) (lf 1080976073238118476)))) (node (node (node (node (lf 1597603) (lf 1035947773545726042) (lf 1597603) (lf 1597603)) (node (lf 105015777091751) (lf 1022418281220735008) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003074085041039229124) (lf 140750643249220) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 131950321729582)) (node (node (lf 1187857) (lf 138552156291148) (lf 1187857) (lf 1187857)) (node (lf 56630687948871) (lf 127558583386204) (lf 56630687948871) (lf 56630687948871)) (lf 8523735143) (lf 1035951068658057312)) (node (node (lf 12416393365) (lf 139654889193556) (lf 12416393365) (lf 12416393365)) (node (lf 101553310987325458780586000) (lf 1153035863346249742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1040507) (lf 1080987063388209198)) (node (node (lf 1035927981061849222) (lf 1022399588180606988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 137453652033738) (lf 7674638256163890004000) (lf 137453652033738) (lf 137453652033738)) (lf 3293509) (lf 1144037462735044704))) (node (node (node (lf 1237127) (lf 1144046259230720112) (lf 1237127) (lf 1237127)) (node (lf 11511308765289750265880) (lf 1044959919126413348) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 62129454243941) (lf 138550680018998)) (node (node (lf 11879456909) (lf 1026940568519524430) (lf 11879456909) (lf 11879456909)) (node (lf 7047028805) (lf 1153018271025725452) (lf 7047028805) (lf 7047028805)) (lf 141303419314385) (lf 1144040758115811430)) (node (node (lf 10403094669) (lf 1135039061854912598) (lf 10403094669) (lf 10403094669)) (node (lf 14698602707) (lf 140747421220884) (lf 14698602707) (lf 14698602707)) (lf 1153061709118619886) (lf 963870387895713846)) (node (node (lf 12416524453) (lf 792711606386950158) (lf 12416524453) (lf 12416524453)) (node (lf 8523620431) (lf 7969930276531855818784) (lf 8523620431) (lf 8523620431)) (lf 3211609) (lf 981884780365381686))) (node (node (node (lf 1646725) (lf 1026932871938080844) (lf 1646725) (lf 1646725)) (node (lf 12819316918) (lf 96763667775536) (lf 12819316918) (lf 12819316918)) (lf 1080992018976014504) (lf 126452897726542)) (node (node (lf 14161240211) (lf 16912416846) (lf 14161240211) (lf 14161240211)) (node (lf 6107553867) (lf 693632414114856974) (lf 6107553867) (lf 6107553867)) (lf 2023635) (lf 119859250413614)) (node (node (lf 221199) (lf 1135039062123348058) (lf 221199) (lf 221199)) (node (lf 5839052823) (lf 855780696290361366) (lf 5839052823) (lf 5839052823)) (lf 3178761) (lf 139650460450942)) (node (node (lf 11142328842871013457934) (lf 1022413882368851988) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6510321697) (lf 828759094633889840) (lf 6510321697) (lf 6510321697)) (lf 3359079) (lf 9371972910223507357750))) (node (node (node (lf 11476787339) (lf 8486484170782192386124) (lf 11476787339) (lf 11476787339)) (node (lf 14161633475) (lf 1022435875822960708) (lf 14161633475) (lf 14161633475)) (lf 7584194661) (lf 139647037456468)) (node (node (lf 963870385950048390) (lf 138553498271828) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 130306155323533) (lf 855780695753490446) (lf 130306155323533) (lf 130306155323533)) (lf 8121147479) (lf 16912072750)) (node (node (lf 99517145063587) (lf 9371981942711529554020) (lf 99517145063587) (lf 99517145063587)) (node (lf 66526426882133) (lf 7969714100451206758426) (lf 66526426882133) (lf 66526426882133)) (lf 3326231) (lf 131953475846228)) (node (node (lf 12282388627) (lf 124804636835862) (lf 12282388627) (lf 12282388627)) (node (lf 140752589553824) (lf 1044931877553274928) (lf 140752589553824) (lf 140752589553824)) (lf 3408249) (lf 125356808634446))))))
set_option maxRecDepth 524288 in
private def p19384 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe40c940e9804a03a2073c02501cd0a8e01d82a2854300ec150442d880a10b22dbc60d0b6d175e30685d68bbf18442ef459d8bda16722c0c5ed0b0115b62f6856c8ba717b42f145a78bda169a2cdc5fb0b3515d62fd85748b4b17ec2d245bb8ba616ea2ecc5f70bd1173e2fb85f48b9b180c30045cb8c0617622c8c5910b9916862c885a08b8716442e145b58b2216d22d5c5910b5516162e785848b07173c2c145998c16172a2b3c60b0b31118e2f58462809f159c02745618ac2013a2afc55f009d0e6e290839a882b100c20a44178806105a13dc04304f531e601f8c7899ab149466a4c43807a310a669c40919a532f60218cbc8ba314942e84c9d8a4a327264dc5251935318e01f8c6299f306d40cb4c8f880e323a637c02d18dd31b60218c6c872300fc1c84c858a463212633c52718cd31962948c6498b306d462c4c5d83763172625c1c7189506660208198833701040cd419f8082067a155c04305550abe02182ae8553010c15442a780860a9a156c0430559150e29285428a8314942a045458a4a151229fc5250a7d151e2928546987b149461e419d808206720c3c02f030d0e8e29383a28743149c1d0425b8a52096a1cfc527073d0e9629383a48a5f148c2974179881a05e2140c40b0501027601e809c8877102421d40f9807e03e207dc03f01f503fe01f80fe81fb00fc07e409b807a026a04cc03d0131023e015808e81df00b407740f7807e03da210c4070841108e20384228873102421c4437881210da21ac409086910ce2048432830b00bc0c24189805e06220c5c02f03150a560188294852700c4149429980620a6214bc031052d0a6e018829a84a714a412942558a52095212bc52904ad09662948258884b101c21245338a4614ca298c5230a6114ae291852a99d700f46754ce3805e338a653c527194d179602085e4956707640ea8ab299ef059c5d34097812e01fc040847a99eb079c0f1873299e711d40e781cd09d233c61a08343004133be0a6814700ee023a676c49f085933ae05d8cea84f709ec1544ceb81020262674c5211049339e1eb83d511713396021837099c701540088188846f00fc02082368c1f183c2ea4ce1880a1284284819108592f560c88bd499bf129c2644cdd84ba33521b0c36109d133460f18cd099b711c426643cb85820f2a2c3c6110b0d33660d18a5287970f2c0274cd780b201740f44cd589521502669c4a7086933460e581dc8bb717dc2ed4609893e10aa2b1c5fb0ac6013a2bdc6090af533160918cc48acb15940274ccf8b7e15ce3058572879715a42b043c786be0c4c32d43c5878a0ec41d983b511750f161e388cd078a24ca1e3c3c7079622ca490c8bd07a22482666c9290772231a665c3bb077e22c2446cccb199a22341d588fe999b0e9c1d488669997252c44283ad11ed3326196806c997f332465f892699930f1c1e888c4998f16c42b4c60b0ad13316061806c9987031403645658aca039c2f685768467013c11985c09983049c0364cbf879622e265ec33f04fa0a9a65dc0c502da01a419b4cb98a4a142c2558540996f115c64fc0c302d931f664f85408eb731f43ad4cb5818e01b2659c287184d32c60f181de995f01ac0f84cad83ca07ac5f34cab8a5214c2654cc8708f5329e23984e30749329614f842a988702e404c42038a52328412c8c430402080c6464ca38466013a650c52908f207340e78c3e885f10bc22d4c9f89c2094a2f4c5e908c53276254853e98ef31dc2974c9b8a1a14fa64bc529192e0e8264cc52902660e8c1d08479192f139c12d4c95863212d22e2c6110b89174625485448ab315642e8439181ae03fa1c6c38d00d20e420f6c1c503d107ae0f6806303d531f663e878907a61dca63ecc7d0f260dde294813318cd0dc61bb84df06e114de25185058a3e141429b4c938a3e140c24f8536992315242a04c8f837606d421045e5881210340cc455d8aba179423145c78c1a171a646c2e905ce0082645c2e505c20082644c1e7096517862f08614990f102c20680208b5f17dc2d74c85892a14c22d6c5ad05f1320e30785ee9903126463fc51f0a6d16360f384b48ab7156c2c645898b12178630185e098eb072c63a4c7d879a1dca63dc4630b9217dc2f44c79823603da63bc4d9073d16b62e286110b5931d60f281dc8b1717dc2c54c738b1617dc30b4c71813a026c00a806101f131be06780ee832f01040cb42338bda15920ffc1ff09d2036c1194c6d84ea0aa210bc02f036a05c40c4420d841a136c10b4c6b808206dc0cb4c698446092a633c33f0741034e06a80d309d131960fa825298c703dc28a80f898c30b241994c5f805a047c0364c5d885e0b346294c5b82e2061c0c284f7042131660b8818698af0b1c16483008003001c000834f0511314e0208c5298ab0b8c23d4c538336007c1554c518812149428584e8989f04ec10a4c4d82820852625c2d7097e11722d1c1b50b453126091816c8b4701040b8819a8a5b18242d143358a461244279852c865f0cbc0328334988f07d410a441f880e107a622c51509d1184e291849505c614cc26c83a48b2f156c2cb45e7851e0082123c51f0946072c29b84630c2618342f34245848e019c122460f8c22183a621c3a509ce0962620c3ad06a530fe1d28345068e008261ec50f0a8d115e030806703e1115622a806b08ad) (ReplayFast.packedGroup 6 0xe1417683d907c60f8457a8b1f018a0cc2104c36d00762c6c1038367164205dc01c8afb18de082c10484f715ee2c342188b150c662c94217c1bb085d18ce28b84110d6910c613a829686db00ec58d820706ce2c841ab803915f60a9416682c9058e168c5928b1f162a2bdc1f0841106da0d2c591436d800a01140238385051a08a62ce85c0840f00e457d803b1636317459282291642081c034806b058e03ec58a80cf15820d3c33c851704962c32103c229164200ec58d803915f6317459280ff02ee00740678ac1049213dc14b8b15069e19e4338851708222c341038af6849300e457d8249161a145c319422980762c6c08d822882ef00ec58d817706d7046c1b3822985960e4a0bbc17715ea045c01c8afb00762c6c4e989d104520dac218830b01ed0dae01c8afb00762c6c4e989d11a46007400d80d903360dac03582aa845305dc57a811700722bec01d8b1b13a62744115822f045208940ff836b01f105de01c8afb00762c6c4e989d102ee0dac342836d04562c4a1b6c03b163627440bb89d300722bec218830b01fe0dae1b5836d09d105de01c8afb18b608a40bb8d871ac62c326c3c26f18d62c1262dc1b703722c141378b0c98a715cc0724685964200e457d803b1636274c4e88c5b162a314c2d18c5d15ee108c59284110ce21a141bf86b498a7314c115822f044a07fc07c4c5380d2019c1558c5304fa08bc6c34dd38372066a637c11518dd080610081cd04a536962768da49ba302fc06383048f8b03143e24dcf816e340a6e6c2e30745372e12e8c3c9b93071c091824c9b8f15246d744d1891a351a267c4d108ca133a6e2c48f064e131a6e1c11701f1182624d8405088618226e0c11901f936fe22285189b7b15242954dbb837a07a26dccda30a3136de6448db58a3636ce2e685f29b6307ec1294c89890632226d7c4a9193536b62ed85c89b570b4c14d4da98a4a143c6d3c1f309d1337630b86150bb6173420a851b02f633726cecd9d0c2d175e2eb85f09aeb35d430a4da5888a104a6d1c5d70bfd10e621c86049b4303140b64d9f83f203ac1084d9d8b9e12ca6cdc22718f10c2e06d80d909d10c0e18584690605366610081cd04b1365e159827301ce16841444249823206e411282489b2b11ac23c83068003000404445ab89ee10922bfc5ab0afd364e071834f04261dea6c8c4ab0a8d356e0358d5a9b1f01ac033838e9a5304940b64cb7824a34a465b4cf788ca11bc1834cbb80d205b22d0c5a10af132de0928394995f079c25683d9196e32bc65d8bfd05aa0cdc0628cf6996f12b46c78167196e2f0c1ee8bca996f0f6465b4d8f97ee0f746004cbb87b20f8c65d8ba6995f031c657833685ff13d429942fb85f60bfc23d4d79816a35e206ec0dd09d1363605d80989b17032c0734d89883a117a6c3c22909d1361620e82969b0701d405a80989b03139426e82349aff084410a8d7d837e061a6bdc0c3189135e603a808e9aef0cfc1b9435386a616dc2ff4d758b9a146a6b9c50109fe1f226b8c2c1152935be08f82149adb2a245278429153535ae1a680e69ad3088407e4d6780c601841264d658442358e08c824a9ac333c41b945f58a06324c2f085f49abf138427383729abb01d404c4d5b80d2092a62dc2c718b5311629481fb1889356608b80fc9aaf02dc04d4d5581ca15cc2be4d5389ea07d4295846b04b1095e12a825709c211c42a04d5183f6097412a42f985ba0be26a7ccf304a5353606b80f89a97072c6964d498a1e09742a04c4789ea311a6a3c4f50a55351614384169a87099c6984d41847614720f0c09505b6078469fc55b08c534f667982589a7713dc20f4d3980ea008269bc4a30e5934d608a80f69a67144421a4d3183ea0952697c43d086934b604a84a503bd32a60358067072d1f9e08d80fc8f8b02f4182419d837206723ddc7c50fca1eec2a587e6826f04dc09a8251195134ae09283971a5301940b64d278246092a692c1f50421348e08b80f69a4304cc1014d1f83ea13a268ec07f0139346e171839e9a3309e41494d178a16323e255853e8873176c209433b886610e42328c8f032e05c421042f7890a0df4278833b075a0a1c1a982f70b5e16e268ac14f16dd344e07b80150139344606b8c628f771eec3ea4cfb8512168402746098c1214642fec5df0bf92ef65e38bbd06ba2d6a148c4930522107a66ec239041d1f163e287e799ba1f9a3e2c7c519f6326a687c0d7023203da686c4ed0882146a685c07d013934262208c77890a31da2b3c56705113106143837d067613c46204d0781ea15ec2af4d0580fa310a681c07d013134060b38bca8bbb104c2ddc3530b7617723ddc3c10f7533fe05d809a99fb12542954cfb88de1eec1e68c7d0f9d33b66388b2088b3071422c4cdd87ae1eea662c0d701ed329627783830a3132461b8836f068603da63ec33f073d31de14384128f8b1f141e987ba98eb071422e4c718172026a62dc275055530fe22085188c230dfc28c4097807a025a306c527187d182e0178c5a8c13141c65246038a4e31da300c52518f917ee2028cec8bef149466e45f5880a18222f6c1c3198917ae24e8c748bd300fc63845e38a4a3242000c2bd0001104e201841281cb0094072442b880a10aa0bec02702f90a2e014828a851300a4144428d80520a32044c023011103d601b80f48327)) (q (ReplayFast.packedGroup 6 0x9de13b82929657099c12a42c7973204ec3d4404f809e16d418f42758842108c163827509260a4a3d4cbe516562e641a683f517c51d363a687a8982b04840774c1198f60e6a2efc5df0bdd302e08d80f88e6b079c0f1873496cf2d9c1af8c1092ff110c4bf4b33982a2ccc1a78c0a8e9b08ec3a6427f84fe0d2264bcc9708f20e8a6d8cdb108e230f2737c4fd092e110c21685fd0a3539b617980069cd732246d98cce9cd312cc28ccdb30a3136de3de88df0a0236da283c4ef0a0d36de3de88dd11be236411d84ef092e110c6db45e78302179a733cc890abb15742f74e65838e0b3422f4e6383ca3672730cb0d0bf62b5a72fcd0b013a01fc12c44a5894a078c0e58d3e826f0b8c2478136991b111466741f989ce07e464683a49cbb396c10383a107460d1c17480209cb70d14173839e999f1404667405b805e0174016805b0496083272ccd6f041d34fe16f8d3f1a5935d62228d7502ed178e24685e309aa14aa6cec49908fe05dc2228d9c9caf35242388e5099c311046704e55867e346a301c53108d2180a6dacdb5096533261958cc89207111448141e1894a078269ec5291a79353e2948d4e826f14a409b4229857a08a2003c0ad000d33ee1598cfa99e714a4679460b836a182a282c4990a0938fe1628e3e9c7b0b3c71e4289807e0a22729c10b0b09343627e8d0c854307041504c7585ae31d2111c1150445106e0e0841a9b4b11fc6d24d9b81b2366a6b4c1bd030d17ee08c8d688a07140c2fd45e38952178a2fbc50f0bed000e01a800288630b1c2184d9185a219c267cc50b1b2105c60b88cf898db0b1c6364c59805e3162728c25d1b61330e0fc8cc2999f08ec28d4453821a333a148c4530521393e24388ff041223ea726c2d9072d33060e18cc09c970a5400c808e9c3f0a4c70f82969c930b541c94e1d892a14ca150c2d31c3900161ac83e1054200141c242a186b20c341504e47806e041c2b14d3b830a34ec0c34e4580d601940f44e438176340a720c1c308ae092a6b5c0cd021a35aa71fc1130a2e0e1a71ec03101820bf403680130529389e0608e269c770214041847a98eb130c63a4cc383ee008209ac13500410a2608b8cc2845308a41444d1f8a52347a71cc12f0256321a71bc40b0812138c26e836f1c6b0b2415449299c6a22ec1e689289c6b0f4c1e488c69c6712740ef4e31880a125c2ae420989220822717cc6509ea182623585328a0f141c1bf86089b17040c6c540079c060c340034e2d8232088407b4e2b8a2e1e02714c01d054d239620888e49c4f0bf404740dd81be0372712c2f31c4301c47104e2380ce018c0b64e218142022270fc493084138261868e088aff03d42bf82a29c3b107422d422984520e1270dc1270495386616982969c2f0b341554e15816e0262709c2cd054d384613a82c70525383e05682f10111383605682f31c1701cc04440078b6616c42d28569000e382615a82a09c0f071c0364e05861603e2116c227045a13a2111c0cf01f10876111821d09d1001e00380888017002c006806c9c070ad4186831e9c030184032839699f700ec1398cfa80f7071c22d407980f201ec23d4d8585a636122b2c0250ac937fe08d8d4c9bfb09e414c4d89819a0d446cb4585819a039220dc2d31b11085e20d8216832716140c94dfb819a04341a68ccf81ce333c1c24df981ae31e26fbc1a302de05f26fac48f061137ce01482bd194527764ee842913c537c61ae8a009bdf09ac1368a549bdb01f46434deb807e01046c04de9814627226f3c4af1449240e22189029bcb015c02983968ce7101c204867b0ce6110433a4de3824e316e16a8396913710246f18c5b050e226c44cc43f1131378e2228441112e0a1c4864dd981c2321a6eacdd515060aec54a4cd99bb2336451f4de1898211526efc1110212279a6eec121072d376e05980a5139135be1228d6f049537660d681a9145d375e01480271469375616182bf14f923a605480b11351239e47388e8831308140c44d879b0e298c0d28a529b0f06c40d48a429ac7278c1ae89d498bb0c341ac88a498b7101c2048915121f241c21f890e90c32194430844110bd28ce11d874293a7101c20481c708b601a41264189880e10340c4496d93a625a4222896c93a71104221896a9243104451048e7880e1024473844111c922ce26e84e30812102c15483748d6b0d443bd468595462a7428b8a748b4f19e451485a7144d19e633c83ed07d62a6233cca9307d22a422eec485050e1772338c40708160a5a319ca9d152e0fb45164629843627ba2d3c3e7144909260168248885f28cc2088a6a88330304198436d87ae22ca0c4c1bf03110dae29a83c5124106660db81988493034403b8c868467152464e420989e614ca103c131025a00820bbc49909f631fa023c2cd085d000e01b800315ad01161198384800b169c2e0400380722bec01d8b1b02ee000c1128b0d000a13dc1b58b21008e0b341638b25008a2c52023c4f700722bec01d8b1b08622c542178b25008b145c319867915ee0d3c1058ac0800b00ec58d800506d62c82002cc6f158200ec58d8629069e2c54163817700762c6c0028430800705dc01d8b1b040e0d9c590836d00062c5421884f7000b10641248b2480070824560836d00762c6c103836716420d3c1ab80050006011402380e70aee15e42ce85c30512) (q (ReplayFast.packedGroup 6 0x13bc2dd89470faa25ac19e850104760a1c1a9851c8b771f2c19e85bb0fa614040f3823b09de14742ff86070b8e20222ddc4ef050e16ec3fd4945816e025a3e5c94503be1f2a1f7c16707dd2586415882712c21b8257fc3cd0ff92bce2808d4095e32bc41d683ab10392bc63f983a70fe12ba61d683ab128a1f2c0ef894695cb01440104ae3864e2b2624782e3060d2b1e28a8cf283f307e423984e883f307dc0fc4aa9998613a252fc4110515281e0fa8258932b0104021843a92bf078c6a5495783c61b42421c1e30e2d20262cb8808873704a41cd480990120b1a216c497088613f421648418266373241ec133114120de1378bb29013054c13845eb84ba36c2096c7f506321ffa003c007025a17ac421429189ee0a422f5c007025a17ac4044835867e13a217cc3ab05f12026422854f107d184627786108baf126c2eb47fb850e36923afc29706051bde24a82fe8c2313fc308464780ce117a2f5c12d000e1d7c0968007095a154427a8e1d0ff6082441b85ab1011175e18c84b08b57126c222847f050e0c646d285d70961162624e858b0b9e17ac2d58c8883bb07742c4842c8bdf162c2e781dd096616ae0c68d2e8b0f12ac2858434825b001c096854b0eb9146606880ee858f0eac37b412d8a9a07ac096420d858e08345994493893a255a211caf302c22d620efc4ef050e32346d18da4825b001c096854b0846077c42044238a9a152c211895f079a2372211cc67127e0f4c46e44218e320f3437f41df83be37344ca41df8a961ba424e848303961924323854d19ea2b1c27b81df1cb60e8c72e846903020a4e2d582930841077e2a587f90dd233a4412833d07560b7450382dd0756297c0ef412d800e152c420854b0a9a265421186e9107a346c26c8e55026204b424e8cf509de191c3248819090613fc1bf8519092610f47344519906a2aa42228518884715342a58cf5132a1ba42a6854b159220f424e84f71cb604c432386490ff2081c66184890396060462784230bde161c69688068847322425a843d062a108c70f82d107f52b262a6854b107a1274563cac70ff10a4e1698292958f255c41a4aa9906a20f43748aa5893a26fe2228c88803b007409c49958a9620942a583cd100d263e1368bb292c312740f28957850e179a49cc48f18a922762888cd28fcb019c03081e88d8b02fc0474007800e15342a786c70d8a34843d4c9670da70f34470460b89121762101c1c303d1001e0038202886f2ba40b08b5288372d540b08aee85bf035c71642c796660d341a88c0884172bc40b08b56822b0454105420d965e0d2c598420b969e0584572411582ae056456440b5954a058455440078a9633d416f8133025614a4163824f04ba07ac2a586d304d602d40038df901ee045c08a8ba317420d3459340b592c608ec3e8400783d6152c3a582390a7a14ec094800707ea0fdc09e813b0422083426c84f70c160dcc05a83030862106c21b83cd1b6d02d61e48939128224fc2ad8876800f0f645d18a1d0f4a0eac1e48d0300ca018405a80bb029a2aac1fd8b9f03b6001c1c98b8d173a082c1b046d38a9614ec29e81eb0da638b42c98d030e6e09c42ca858b0f4a349c0dc81c7086a36dc1e6895f0e32072c04a8e328f4f126c64a47a5969a0584571473782ae056456346d38da62d744ab8161172e2bf40b58d028da737e407b81150da50b1e16f812f03d61e941634731832239ba38dcaff02aa2d7a16fc8a105bd164e031806104950b7e2a587a904ba14f40f585290e3607d412c81c908d611d416f826b0b2605ac04b87a70476258c4ca87370e62237a3d3c7e50daa1f443de87318906126c04a8521137e34fa2c9c14716f603ac076815d01ee2d3216fc54b0e3614f429d81eb0f4e227413885950b26162c4b08d270372071c21a8db71a5a1ccc38c87310a420b7c2418e3092c3051c5bd80eb02ba38b45a6489d82c6051c0758e2d02a6055c5a147a7970622740af8b9715fa05ac04b471b83d609143a5871b113a162c2ca82708e3707ac5c18bdf02be0e644af871b0e311d2e3d3823b0e951ea60f58b851a6205740a98b5f18de1ea24abc15716b922861d083a309ce11e412c489d82a62e0a44ac995110f2604220898a90af11144c747a5813a1e8e0ac8afe8e570d4459b471b839638ca20bc4f1050e105c37bc33d05ba0e6a369cbdf17ba0d34594463b97b609b45d445e788fe11142f38da48ab70eac2ad45e78bae12ca101c2030aa1105e6d684168407179c0f582028b5b070c125455b89e211fc222833d050e0b7431d84128407080c09481330da638bc27a8e1d0a66119c23e871b0ab6260c4b0889d067a0a1c1d582dd17d60e6c0ec85ac8ab7079c2ad86f712ca228414383ab17d51c6e0fa82991bfa0a6c00f8d1f00d201ac0c38c69041d1bde2ad840303ce111438d85210e562ffc6d58beb050e1bda38dc445110e0a1c6d285cb0be6322424e871a8e57100c29087a28ab7079c4ab88950a421cac24e81cb0ab51e8e1d586f78dee129442b46d38f4a120c3d1879508061b4a3bac3cd0ee918ee6d6839a840718243d287a30c7218ec241840304061e54369c5210da612943ba460983ea13d430482589823127425945e7841215422adc33d07560b7452f8c108927124c20f85e70841118e0c0802083bf057c231855b03bd281e2908a071821) (ReplayFast.packedGroup 6 0x31f21aac49106a91a8627a86a090f70d2c59d484b80c20cc2258c4450fe636cc258483180c20cca258c49b063612c2417c54d1b5d1e9e24087a6904f12342a785308f9f0cfc3e78532902b23b41c088e2901303cc47547fd870223aa3fdc38309de2bca25ac31d090212d2297c4f50a5d1fce2768dbe8fe30c6c18e884c890b13b4242841486330c644574511870608ca227c0d118290a962278511094e0a9421947d781160b9418347d58a220dca149c48b09ee0a4a3e7c4d506e51f2e378852a81df003c07742db88060b6a3e1c4ef050e1f0a077c05301dd1f1616483308f8711146dc8da48c1731942358d4685b70b6c30547b589de3422216c191085910ae221842a8f67102422a8aa28f3f0cfc622478d8f1a18f220fc48b083d0a3e14782808f3311144b4479799361e362378c7c8f0f1434274449384be17fa149c355052508ce249883d04651d0e19f83a48dc304cc12c850788f20e92249c82f0926141c3f9848909f6082441387fd08060b6c12386e08e3f14d43ce471b805e00b410a46a18a6611a463e4493905e20c428387f30dc2078c3aa84f50a5e08242a48827092620aa31ec50d0a8d16ee38d8b9884671a843c6879f0f1a18f43c382330e3e395c19a8a33048a141c2dd8799095212343a18c0d050e1e5a3c6c78d0c7a1e7627a876b8ed614ba3c6c63d09ea1c7c297463d92ee141c446878d0f3a18f417c8c190b2639046248c010f5709b45e5463d8f3a141c446863d1832164c6248bcb04da080c600479d84761f5a3c6c2331cae18f417c47878a0e21ec1e6884a846720741e782328c1f05dc30787fa8ed71554390c48d0a6508ce418882f0e3e141c19a872109aa1fcc11989608e8736ac14d82cf098d1cc624685308e4320bc38f83350a0e14ac24689610fe51c7e2a482f88e2b079c0f1871e8de72cfc61c834f184d1bc626c839e8d5b07d4354c13316551636241858c8d47128c63f45078a0e1aa435183d50f0d141e35485070f3d1aa637b86a90d460db428386af0d5a348449983c912991aa628385530d460e341328c2306fe24c21b6c3d506d91a8e72a85070d031a04350c3d7079e22f2340c94d079a2332309c2d30ce117e616883968b930dcc1b88341055116be0db81e88a0f1aa428385f90b921a042d787550266184a340c38d146609142ab8c1706fe1e1a2fcc5af05c61aa428385f918fa0e34340837f0d4209743aa4681902a1a043418d208d43079c0f58be28bf3141c35487988b9339542d745078d521bdc2ab85af0bf2172472a850710820e3440a87ab06fe08ec07986f1182d141e65c85070c8f04cc6984507902a1ff428388288bf31aa42d785f90d420b8c3238c7d102a1b843fe838d06fe079404a8ced17f91a8635086a31a4220aa2ffc50d0a8517e635486f70aad17262d782e30d521bdc63e8557071a24b41bf81eb0e3e078c5fe45af8a6a1aa417c85ff0bf217243ce83350b5d1b3624a8caa8bf314d435482f90d9a17242fc882f0e42097465645f9866a17e2366c94b092a1c522e4c6a90b9225c22ffc5350d520be437b894b12e2148439081e503d6120c53285fe8d5312a436686f3091e149429886a90d5620bc0998ca1194e24e238ec325052d1bce37986cd091e1c5438e852b09aa327238ec3c912611c564a58cab10391bce3668dae8de317ec5bc46cf8a1e1502046c08d03d11b3631e854905c631f449883d31195191e099825d1a6118f62a4894b0a920f3446545ff894a232a2dbc2cf05350be6003855705f216dc2e4c49505fe1e643c883b30ee116de2ab82090aae17242ff849505fe16dc3c78757074e09740f581e717c916de1c1849505fe16dc1d387531ca2097423c81eb0d9a079c24e81670bce2e645f182830f8a34a22dbc44503d6079c5fc85b717fd17fe2ab849505fe1e342e485570bf3125417f85210eaa1e5c728840308fe1b3c0e481e5093a34fc3b545c98aae13bc2d78383076e125417f874115e618142e7878f154a1b322dbce4d05b2191a2d7c49505fe13bc2d78743199e18142e786cf0f2e11fc21245af888a1e5a2acc1f301da090c1084463895610ca212c1e518210fbe168829a85f3001c17c83ef0fe60edc3f843ef85f210941f783b710410fbe212838305f22bc4240831d08c6079c2d785f90ab20fba2d7c4b5093a1b7a231c3b7084b0be457f881c85f317ac17c4355806200bc21242f98aae0be41aa820908c5156e0b3827088c7118c1db888088c713bc1db87b310fa1114735849d0de10d56277888b0f6a0d54104888886a7101c1a9429388c60a4a1aac4451cd6127437942f98aae0be41048354882f059c5d04355875a0e0c27783b7082e1f3c4a8850104761224143851d0c0a17fc2ed85b71a8a0d540bd80e3188e1e4220bc31d0ab608ec20b455b89021f340f387fb088a172c2f984b6882f0c74240838309de14040ef851d0c0a079c2e784b5093a1c521a9cd1f03ea0d0469e8293025e0604678433d8a1a0dba17cc5570412155c574833d06fe0d4c4a386a312d61a844968489050e14343cc84f503ea34f409482c7082e17240ed85af05f10d4e2dd87cb03ea016c27a855b04760d4c3e945bb8e86077c3cb455b89de13d40fa805b06a61f4c34e892b0a1a353c69e853d02521c7416387310b9216244b4435383be156c31e87c30252143469e433d95d2)))) (q (q (ReplayFast.packedGroup 6 0x11046dc87b4858f237c0e4808d06fe13fc163872909ea135448787c311ba2cbc1de823283bf026c27a88c481370f4c046c09b03be13d43d7808d0dc21f42046c4f50392026c46f808d0466077c1d987bc83bf237c0e4808d046610840ef408d858e023441781df0136237c39484f709ea13ac24d8d1707de1eec4c58887199e17f467043ef89ea237c04d82c7011a345c23184f7105e115426a853f08de077c0e4872909d6136422284d30a0e16ac2a08d1b0fa208ec1f744d387de08ec1e687bc89370b1c046882f0392201c57f446389fa14043f1408d8392201c27a808d1302023427a88df0392026c3e481df058e153411984218ff608ec303859703c6156a046c4f511be026c6b987c903be0b1c39484f709d6135411d83ef127e023421e84411276118c669843102e2078c59f81b718d6006c07f87e503d216bc2d680c3161a2da40aa8baa811b13d416388df0392026c3e4823b03be13ac3948d7307de24fc25484f7199e181430385db0b2e13c443b81e30476156c046823287df11fc222849a83bf077c0e482c711be13d43898733105e1ba411986e1076e1c620efc4f5084213d40e4809b11be1ca426c86d503be346c37a409b8baa0b1c269825d11be072404d8233100e13d426a80070bba0f341f78c8f12750fbe0e48807000e0b1c46f872909ea20bc68b898b088a0fba2eec8d909562cea2eac2c711be072404d8233100e1ca427b84f5084e13f422080070baa0f3445c86ff105e128422a88dd03ca179c61d45d591be072404d8233100e001c3948441084e0b1c269825d09ea136426a850707de249c68d8b2f10ee16ac49f43ef858e13540e48807000e13dc27a84d9105e2cec22a846f07de150468d88248a83221437a809511aa1d0a1f7c1c90e520bb414383ef1851141e16381c90e5213dc27a84d9117223144178d1b07de1154519885489a7237c0e4809b0466201c00384d50a860b1a21bc54d19a9026e04d843709ea0f0445c4437858e0f6427a84370aae17fa21bc2c7095218f204dc3c1058e13d426a809b193a32bc46e409b876e026c27a84d9118a346c42a409b87b213d4163853d02ce237c0e4872909ee13ac26c84d5050e134c21e844111b222e42318435086208ac1b98e011a56026c21b41c989ea0724408449b83ca12746da41c98dc20722046cdc5117a071404641c98baa0b1c46f84f509b6135438681c9095220bc2a685410bee1f044578e5f0476202428341c98e5213d448b847f09ee126c163870d11be13ac21285f30b9a32343e0825d039222ba2eac4f511ee17161db83cd114d141e04a8e60858f201c16384f5123d10ce16682a8858f1ea421988070e5213d426d88a309e217542e285dd0a0e259c163812904b22112283c4d90a0e1ea427a880711be10cc39488a309e2176c302861112861b4c1f7c4f708620fbc59b46d391be13ac3948433100e13d43d488a309a608cc003828704ca307a2eec4f5100e237c39484330f52228c27885db0c0a18444a184790bba31f44b345dd89ea201c36944d389e2176c3028383075a329426985dc82e705cc0e847a989ea201c59387a8811b123c04688ca968711e41804b3f97da10445e84433900e13d4470843311be201c27a891f078208ca4ccc3cd12cd10ce26a84f50e52237c403891f0882264c21984451332129c27b8431000e10f46e288a309b22cfc65945af817216ba59fc3ab12ce141c4224433888211144cc8993094e10ca463c3b70782231a487c80711be13d4433890f04660f0442a4b3b800e14fa403cb3b07ae13d44034b3b8dc20f3c27a83d711890c6618c88668a0f04cc2838a06966f136426a836e900b0f5c4024b33879e230e1eb88c2925f0edc1e4892e96631354597c54d19392cae0328cba930b032c0818d5491bf261427a88de96530df44a048df87ae237a593c4d91a35129629084a4930b13d44c288df12360f344b183c112e60f4c003879712812bfe27a8980954b0f3446d498589ea266a4c0c0070aad243e0038d16921b0b340e0845e920711c42a346e189b6136437048d59a162c92394c4f709ea2614484872904660f0446a472989ee13d44c2890909aa240c4c4800711aa1ca404a8d17193a25f422a8981088607945928c711805240e27b84f507ae23522f3c47f088a179a3f9c4ad0aa1179e25985e70be60d2c2e687f29077241448a8441121920e6481890e8937245c48d84451211072627b84f5122e23dc484849b0a42100c23f870d03ca34fc0e48c65102120a629a8006903f110c21f8984900320e441d880110521f2c40f48018782200241dc80107ae20ea40fcaa5103d2bce16582aa95e3030c0f84ae985ae381a552c3cd100129960f387a694bf1234295417582ea08d2519c287185125de0ba819692e30b44018803d0172330221ccd0d088210e215bc0070aa5001615b8004917b123c45e496b819615922ecc2dd0bb11ece20387b292d30afc52f49398a4e24e2278c4f118ed178e2a485e28f97152c3e549618472364a4a5c4ed19b910ce21e84410866264a4a3c06308bd24b624784c88f9724b429587cb09aa11bc29f492d88ca11a429f892b89be0e7a471c2d50661118e285846291970c9c183830319ee0b8470c8dc4917b0c9c266488b84be150a418c069106109d60b882749113110c22087a09103152c19a427b84f6) (q (ReplayFast.packedGroup 6 0x20bc0f541c5838a247c4978a830a2e1ce453f41c5950a1ed43a4818d0f6a07144a48a831bae030c0d3823900721374272823502da24fc1fb8a7d047e163c48a8ca28e9308e427284d7041e1d224a4c23909ca135c08e8117042636043a441c58186071454284c103dd24fe15888d9057224f641a8a7a925f247c5418517124329fc1fa8a84923f101c2048de11509245e4e28d5d134d245605689a7122a029c4e2491588e6119c1808d788fd3028c05789c08d7f06ec38c443f888210fc28342618d7e053c0a889b48407080c130846709ae14cc3f448db881210340db819a8e73049464f46298c52287a35fc9ef02b626e203ec02d081a102c03e80d100411906204840d0376066a130c4d708ce14cc13087388c5318a450d426184061024206819f0c82098448a8a468c83139423a825908121034101819f11b6080c204864103221afc71c491590020644375491393ba27aa486c90d150d24064808a22921f243c16282c31521243e6b88a9a921b2a542148a4c9203286c2148a2a91bf0bb414c48db84ce291a46cc2bf058a29fa46ac409081a374a465c40908160aa2451ca7b082228da422ca3b069e276a360c3f1072d190632086c10322189240bc7331455203e40b8a5c8ff711d427287fa90130b64726806709e11f8e16c86fe8f37071c38c46ff838a13c22b3c46709ae14aa101c807040515664d382f314f908c60ea8a1c84071bfc10187e31545080e10182310ab2101c204840d038e274c22d871905b21e6c6b48de109ca135c62685668f37071c38c846d08ce133437fc8090aa5080e10188448c671e6c33845678c66100437f420384621f8c1018065080e102403d89af00c6101c206818703b628fa101c8a304621f8c2ac82030ace078c39c456788da101c2338409081a298c4d281c7101e13ac22d82cd05a60b6401180a9148628c415882d714b2295c52e80390346133452d82730222158415b82f10acd22be4d18a1d03ae2862451c23108ea139412c812b025e232c45182031346076450e48a3825604bc46582310ab2139426b86f5189222bc41f88a3189d232e206840b00b22b92457cc490406372441f48a3880e10240178e3900ae01ea118c2310fa208c43f18559114628ac2608a2c914709ac53984c114e91f0616c84f0886706dc2f242318812103421981990866030c6f584dd09ca08c40f4847509ca01743e044338ab211b423984e308ce10cc26688a311960fcc1cf88ae919737ac26e847509ca08c411a811702da01643e0c7fb04c910ce2ac84dd09ca154c41f88cb046208d446a84330f81235623a84e51b86035c12c82649197154c2ac880f107d2326032806309e122be71b8928914711b420384670812133426482d70376116a443ca61147a075c4d64885937209ac4e1483f88da119c26483f7099520d6204840b06ce0aaa416ca2f08222922415c1d7134d209616786708ff738e412c47e3880e10244c489930882266a3dec409081a06646c0473392422862045c47308ce022a103c40d0816081a2acc7fb0e66101c3f180071216209439987fb0fc6001c3de85590472102423f84ed03ce244c24b84fd1b69209639987fb0fc6001c48e47fb8aaa1fea40bc9df069e295a403c467100d1fee203840908aa1fec3994559880e102422a8558901f06ec2f24809800e247a219c409081610ca3f1c7b30f7b10243f1455988ce1ccc2ac87bd100f135c2994207840e329a3fdc40915461f8e3f18445087e26423f1c40708121f8a3dec407081215445518a410f7a2a1420887e392fe261a3dec671059e01940358a9703e212bc5334559881a101c0c58407081a35a4203840d030e139426b8d9f0ab213740358063036a08d43de87d19bde287c1348a1c8f7b1024205816d01f20aa43de87c189ba138c1fa836e8f7b29d41348a668f6b101c2068d688f5f28ac6f38a1c8f5329d41358a2c8e67101c4c18409131a119c26b8507088214cc399479b88e6101c233840b059e1d0e18382988e6715443d9472981ae37b237fc6ff09a51c6616b84f08e1b11ac23884c88dff08cc48046f58186080a370c2d519920e5a36ac23309a50fb65e58c3907da30da369c3eb07d230d230fc1e303ce187a353c4d509b21772352ca5f0665184658f83131859181e286833f0bb90e3e02b8053071d181627e8c3e8bfb12ac28589948bcf014c02b83928bc3072c65845af907a16ba2eec03f00860de22d7c5af107e17561eb88028b5f20f42d7882b0782200a2d7c83d0a6a200c1e988170f2e001c40745ab819e34d2283c8db0782134c2838aa512b915061228c068a0f141c4cb83d711b5141e29a850711b61e5c1e9893c8a0f001c48a450399261784281450185920aaa27bc08d0a4e11cc1748aa883f30234293833f0a1a07e43a144f58906399a045c08b061113c6204840708b5134e269882c89d707040c344d389d6134c2788d430f3513c64b9879b0d4a1a9c690894909a602340fa8d531a6214ec69e892e89d7134c35386a51a4235444a483cf12e9134e26981331291134e1e688c8893706e46b74463811a085410881bf1a4d10862a4873087df1524268433b80ee0082163c527106909d61e28ccc83bf06040e4cc590876243421a409b889a0cec13a8434811b02341e4809b03be2c9c46f81c9011a0dfc27f872909ea13ac16388d910aa) (ReplayFast.packedGroup 6 0x43450f8971144d184e2e08a190866286c01c8a2b035a009c203840b0ac215a46828a0311be382a2f6cd83115e170651585c1143e20946c88a270a2e1ed423684670f5e132c28345c1880e10346be408980de022222cc1c718bd0226044802c812311b420384670812115437f84cc81132744038cd830c6501be016840900e231b433882cf00dd01c6016840700e202242188a22811300b4412802d0ae6022409e815f141d01c6016807108b22094048856582820222048c613104a2a5415c829d14f227942728409081a135c0488199121a15943da82130edd1596204865f13ca00c42f682d115221b144554091952a00d4048846d08ce132c52d8ddb036217046c88a91021a1b142da856513f6032471646c5869a2a4a2e0cd9114da2a5420384091522145c46b843f11a516d6081896a8987045c0b642d3880e10241694459904a2892169c4c308b101c60388a2905a600b22b7ca9906ba27fa169c31505a6022218fcb2b0ce10b4e23a84e5080e103426b813d028209646bf874e80e30c5415a80a7006a00b4233815f00e2022409e814113ae15ec3eb8671052b00c4203840d0816015c03582d305a200840c38a1714260324502810d069a06b42b2408988e6101c233840b0e8501c650185c1014e0c54239840708ce102c18389a3052a01c4179808905a215bc51385b507ce0c7a2e0c0c302c227ba2bdc40708160a622b9c407086115661a68c5c86d7332c1b541c5838a0d641ad89f8838b2a241af89fc81f7045c6a640c3807e035c19d407d87ee2a82037c31106262a1a016c0c313c201bc506802d02762882016c02d0b8101be016815f138900b601689f7007a030c4f0807d0ae500b62bd8a7d007a030c4f080fb150207141ec802d019e321c0378075134e156405680890ade16d47018a7b0c830b2c41a457b81f607141f88a848ae728342b9814f144103ee2b98a2101f628342bd815119fe271207dc5731442030c4f080fb0b8305644e2457b8ae60fec0e245739502030c4f0847308ea1394233814102760c2440382590ae615643fc457391aa07122b8c4dd09c600fc0218374821311cc23384d7021114064b78911074e256a155c2ab09a504260a08108870f00f469c42b182420b541ca42ab880e10244b64225897e11520e2c46709ae14cc2398467038a0c2454084e3073e22320e2ca81038a28341cc847309c60e7c06189e108ea13940a08a2104b20f7c40e41c5818627840e2813f134d071623984e3073e2a0423384d7010e04261848533111903ee01e807c81c7102420585008187030c0718a6b035e06ac52b87b51469030e06180e314d6042c07d89f70196039411280cb006e29f40718a6b02160094204840b0ae215dc2bd8ca30562375415a8a7b05560d5c07a82190436190452440fb818629f40718a6b0216009401f80fb021215dc0e28387138a00d42b085691ca6039450680c90ae60cee206840b00560cea2b9c9a70e7238821c3c1090aee00fc0718a6b02160e1c51a802f0e5216145064387821215dc1c38a57007e038c5358e53141a1ca4015882a870f038c5358e531a0a28320e2c09f014e02b448b4109818608940618a7d01f6038c535810b004a328c01c8a49021201ac2f24109804a030c53e80fb01c629ac0858ca30076232c53d40fb85620b0415a893d14fd030e0718a6b018603ec51040c381c629ac08580c50212030c52488db0f7a045c46a816c8213295c071826914d503ee1378a8514ae13140f540e3950a03ec3a48a570dea28840578109038a1b1401284070812312c54181b101c627dc49f8ca30b8215cc53f8a81069a0fa447e88fb08820e1a2b9c6c501c627dc08c8c5a81c71b1407185731b162a041a68de314fd03ee54283d90e92295c37a8a21015e04240e286c5004a102462583f1150629fc54081b111b20d344b580450aca27dc1ab80c90232247c07d46f58e92295c37a813d03b2269a46ac3f715091d2646a86c48deb1d244d386c50dea295c46ac1c3018e07c42628a848e93283448a8748838b00e40e288d51491245648a8a571242033462980e292431b14015810d020629fc4fb82d5051206fc0ea8a34922b1b1401580cd01c615cc0e180e5021a040c53f89f705aa0a223a4ca21141a360c48a46c58d8a295c3a4826d144124560a889c48e931b1452b80e30ae611cc23386f5134e04f4506880715020c046538d6b1242223237ac407081a075c6be8a348d8b1b144d387b503b628d2362c0e30ae61b1403b8a0d019a039408486f514411b16239846706021b1239cc559150115f6203840d030d089648a8a7c81c7038c0dc85e481c71ce44d3802b149215f44fb81030e92009401c892f0ac2038c27184e5044a295c05780a51442271401e8075027a3762497c40908160ac4497879b15060ae41548a7a925f101c20489488e731ce40ec8a568e7315f411289f68afb15f44978a568afb15f404f80ab014a245a2beca49034a29dc2be8a4900720094203840912ba1584158873892bb11d40868a7f1bf2097c5038244929301ec6ea492f823216b42bec57d123f088453b4749834a06a452b891f15051ce649f807b150515f610c857d13ee040c06580f506ae1024205835b06be29fc5798a7a844b058463889c4838b00e401b8a49044a27da061c0c3038a086410d89f714ee045c0b680fd04ce))) (q (ReplayFast.packedGroup 6 0x201c01680a7060a0b4c0258a9b13ce28ec54c84110d690c160ad8a10809710342038d69005a106407182d3009627a44ed8d6313d60d2c472404b805a0a0c203834f00962a34451877a80970d74025426180e207161308a02833310342038d69005a0a0c26b807109ca04f451389d9137208541a78193814e1dec51282d3102d03ce004809f09c6139405c8d0301c1012626b807108ce012450e8a2713b202cc512833b0832288c1ae85330095012600484e309ca04f440380e10172012407989cb06ba064a079c357014e029452d8a5d01c60d7452c404981e6064c05380a514b6106402441939382271c2ac8dda81e7138c26e829d06ea012405289b30096272a05cc02b081a102c1c3404b805a0d3c4754049805a0a0c40788ea80130f440558199060a1064071800914b227cc52e835d005a0a0c2398467061215cc5304009860a066420c80e3038a01c404f802d0506101c20482d30172002410c88db189227bc5138a2b1202288c1ae89350f6a1cca004c43301720c1416981990832038c0e2807100920134025809f005a03cc6248a2714362404511827306ba0a8c2bf85a90012064a079c0b9038a01c404f8c4913dd02e618282d30332106407181c500e21ef446d80f3017210bc50f40b98f7a236c16984d70832038c23387b50ac21a1429980b88ac3101c20487db0fc21f1c2b082c2885f10245138a2b1202145c3f040f38f7a236c31480f3193d106626e84e308320dd2079c7bd11b60b4c034811d11661ed4071856501e600b4272840709ae27f450089d513ea10bc4b040f38af6160c0798a53043629ca079c0f311cd160e0168407108a0d3c28889eb1ac6104449b457b94de086c5274565805a101c2048583108a15ec6b685651535160e27284d704261cf22bdc02d069e14446b187c6860b06640e283d1015602b4038809f005a139426b8a2513f6296c5488433149a312453687bd043605b408e89e50f6a084c1a7873c83330c141e880ad00e2289409281c50331159620887d8860b027c0e28d29060910be0168283082220b4217821b13e10c1616a81c507a202ac038809f143a0cdc2628a2c838b0f4405580ad00e200b4141847308ce10240e28565060a0fcc07189ef143a288c51482d308660d7c17a8901061221c2182c0ad00e20c122b2c30509ba138c19d8378860b28941fa8a96838b1374271837307a202ac0168565060a160c2c7857b038a15cc4ff458f805a102452e82d30866071454c8d6d05ea21c22c1c02d050615f62398467061115ee1ec80ab00e20124026802d080e10242bd8a1d14460b4c219827306ba24041518871126a14b414385bd070915ee01683f7038a15cc55043058aca0f44056802d050611cc233830513f62a1c548835d152200b4549857385ea0d2c42c45658812102c157455981c6106616488b287a3267c04f815d02c22684681899c8333027c0b6407180e202a4051899d19fe23a2038c0710aca027c6ae4071881a01c42048199014615641e8833b138e00b403882d3139e10342038d691376104404f89bd085210640e189d1098a07ba20cc9cb139e101c20489c30a2e25ea1e8c0a30ab20cec4e3802d00e20b4c4e7840d080e35a44dd84110056027c20482d507a226d42b789bd08521ac466087bd1386086c3ec43d185aa00b405185590676271c139807105a6273c20684071ad226ec208802b009a027c26e8409007e046c03681b7137a10a446785730b3e25a4176841906662cbc2d4820307a20a8a2b9c5831bed15be02088db19821ef22b0c02d0506228c214882c8ab301d46218070867710242058e3485a70b5c16940718fd2360c03841ad834206c40d6833a844b101c204822488730ad465140318572328a016c02d1b2200c2218c407081a361c6b48cd88677101c2068187146103261a684531bf6032419d8a16815f101c204844508861ac2018c02d080e102c70c802d104a00c2038c0af01522692037c35d008900c6037816307f600c411c806f0cf201c4269430f807600e452542958ade2a2a11fc8290aa101c620384090daa393c47e88fb09da10e2018c02d047e15f40388030847f01ac338403180de058c442806f0062044401ac10f14dd00c6018806f0aca243c0168473080e119c205823f006a04fc3a1423f82a201ba044c1a10bca336201ac035142e282c0448a050366009c651858f047e08640aa85ab13d900c60378565121e00b42038467081a15ec6ef87d70ce210c402b806b030e15cc01a81510062285414a89d68063156427284d70426119c016857b0fae00c464380c900de159471c856118a60c3a2b9c4e509ae084c4e789cb139a270c4d9834d1c5515960588de88ac31024206856119b206646f7430f9366278c4f2830f0e9d1566012802713b501c6038802c863f23f422088fa85872a6c6f88a8c80df00b4038806e81730fdc26285568113284c50b8517141501be05c808900de00b44e682c313661374271831f07ee0fd44e4857313960dbc2ac89c6858720942b240b980de00b4203840b137238644128a2b0b8228640d68027007a00c451282c30bda364451380b9143a1ebc05986131c8e27bc0678c8700ea22ba309c0b30b6628a46c88a27080e102c1f388df064502e62e080b90c2635744d1461383b628622f6ca2b144a0b0c4ec8d83134602b42f686130216) (q (ReplayFast.packedGroup 6 0x114622886aa85970b2c15441d7955e075c5c746f5906a1bd2182cc8119060c1244cc171033e07dc107489391262e040ae8b5a9127054c45547db95620bd45dc46f59132224a308c7db1575108e0ac815715ad02ce37a8610814f029c0598b0483fb07f421148bb96b6058457a48b38a1e097a457c1e50e6d22ae0ab8b4a8fb7076c5e640a98c3e0852051c0a301522a9a3b7c76f0fb51ef65db8d15171505460a88b12829f1ef40a78ae102aa2d2a0a7c151029e2b5a3f4c7e91711228e0f3873683fb05640ab8ad480ef01dc047417584be07440fe8174805f00bc581430188ce11cc18040e189ca138c070489b8c3e0842168caab04d22ab213bc2d104ed215e0358856842707dc109488580ca01841c9485780ce0e4a422ce5b0039147628e8c04902f205c5e04837960605845b04835888a110c447483185960ab2040c08101391f665c387d9160520b65c1815f15f920ae5768313177520960ac8b10903f207c42b897c903b0554588401d803200723d2cbb5095e2eba39bc7370f4916a62358b4281c303842d44817974612bc5e4481582b22b0a407c313181d06de02081b700d9200605b84c28ff735345c447f1974e2c140aa8b628fd32e9c0a78b628f332c4c5db815516dd1cc625687310f32134a3d7c0b10f5d1f861358ab48017002c04747db974e09ac5f047d982b62d823ebc17f04251f1e1cc83ae8f7b2e0457a815b16b51ebe0518b1e8f33110c3cc47318e6211143f84749859e1d223c3c16902d601b23a4c0c10e911dbe1368269175503d622e85fd00d901be06580f4806f00dc03747498016389a3a1c40d08ce139469d8212806300ec01840f7845603da113cc6f011a089a39ecbd9034a2f8239cc2fb011d16862d080b88c5707ec31547318a0e0c7418d8852844f0d8c113472982a60296394815f01491ca656c816116811c6e5828b8902b62d8a37ac311061a2c6a0d5c1ab035e2f4202fcab300bd1b861fe83f9051b048c062828c837701040dd806c8d8b0d8c11a4275878609d21e2c3c1077a22ea1b6c3c306d90dae1e2836b04ea253235dc33f0b1d13de17384f68a37152c29744158a9e13420bdc4ed0b96173420a851b02f608e410744b789020c7425b45a398b21a142d146b5932a1aea342c44d083d19e624f84991a6d19c601180ab194518e60568e0a8c6b07cc1074633837a083a03cc079011d176629085d88c6320c41fd402b805638e2317c02b0ff5081e01582068c5b00ac37041f9805607e227bc02b09ed18ae0158ac686a700ac1a946298056397209bc02b026d189e0158cc8851300ac144461f8056330a30dc02b1981184e0158d208c1b00ac69e45f9805635822f6c02b1a9d17960158cf08b8300ac67945bd805633ba2dac02b191516a60158c86820f00ac306402180560082036c02b00d901be083806e86eb16a41ba8bf305e22faa1bac2f506e916a655d8ab905de2ada2cfc08505d5163e2928786894f00ac16a8cb48137129c04d42f98a6a0be221cc03b08710f4609183d08b07047464f427587b209d209ac083026913ce27684f28aff023462740e5820603922bdc08d1a4915ce0468d1e8adf02346d4420f811a083a10ac08d04290846046821089f3023427c4565811a252a2b0c08d1899156628888148a3b20dc5f244f389f635d2259c02919f512c644d802c81cb032c0724217811a085a21cc0b1087111d65db81591625114634d83a70cf910be1a880cb0206365a20cc3c30831043e088810f0a39106636a866e826b00ac0e68134844f089c2744213811a084a1e8cd6702d90e1e046822184420912184c45119bd0a360158ae8838b10441a7877a817309cc159828c80bb04842fc405b88fe13fc1c084b08057016c01540598a1e2cba017c31317dd00ae31a8cd700ba187c02c802b005e017e55f81db17a10176398805980b618c402e830900be02e42a4845f00b207bc02d861f038a00ac0178bcf03b62af2184c30900b618e21bac2f317d10c26184837509f61a8c30b858b03c6072c02d8d2d0c4d0dd602d863086ab0a1c612430987ae186a182c49909650b1e24c8c8884c300dc2da423185c637d20e2c62d088a18ba0ccc0371a0d02960ae8ac480b7029402d41938a1a35da079c515011a07cc16340b989e60d52052c08d03e61c6a024c3d507ae196a004c071005a138c2728407081a135c004804913de050409e89ff13aa03841a880b9136a029407989f3140235a44f88c4d08221dea079c049014e02944fd82d313e5012e53080a5139901260048071013e01240a0804b144a029c6ae89b8809701c400480490096050416984e5027e11d412c840908660cec48088008097002402480710282101c2068a1d014a26e405c80eb031608c450c4049801201c40168049027a27645148351009628740528d831371012e038802d05061394203840d09ae35a40798215032626e2024c00900e2138c27280e10172071427184e501c20124004802b013e11cc203840d09ae201c1d2804b014e029418283f305aa06646b482d30ade3134130815b14290986016828308121404446808b190e010c489802d06a218aa0ccc15b1411012e05c815d136d0126004802d08ea1394203840d09ae01246b480f30332098462682590096272c4d9834f0ea1012e2728009009203cc0cc826109ae10342038d69189a) (ReplayFast.packedGroup 6 0x23ec1428a29153204440028a8a81131374271808904de080c01b40af808600f427184dd0bba084c01f8a01139e0f1c54640378426010c01f83d9005a101c26b8571006e0c9c0d3864b058619cc143852b0d6d00de14a82130086010401f802d09ba11b43348431006e195c057834b1ada1ad201bc73b001200b40148a9b140200dc54642958ae2084c0218041007e102454f8a5115160a5434e426f81120f6426e84e3036e080e2ee85e6836f00b414183010426010c39d803f0012010401485710c960a540d382ef08622a44543803713f5069e021803f042615c432582c30082102432a865310c20dfc6b6408988ce135c29982bb01120cec0d383f108ce11b4264861b0f51069e1f88320818702fc3d940898676102420582cb057609bc01682830602101c20480891456289451182ef061a213c426844110a502fe20484070dea224421f8896811311cc23684e3073e0ffc15d826f005a0cec26e840708ce102420685a51072153426582030112232c17780bf1ad228e42088cbf07160e241bc81b7018624345088399129d0226233846d057609bc01682830602169441c84cb080e102404487b5147210cc208890d111d059641a844110f90226016828304de0aec2d2846708da20e426581a7095a01c46ea83d900521ae42d987b5011205942b145a5805a0a0c1808a95151a0bbc1868854864320e43d942bb86760b6420484070fc601ec3e8426f867628a4038826f07fe0aec320815713fd0aee0168a9305760f645458273061a23ac256854d0642080c2d985a507aa3822475c839153d09be20384090fc60b64530807b04de29c2430c4070812218241dca0102aa273a35cc2ef06450cee1fe833b0a9a080c23984e307f60e7c71b8cbe867720ec19d86b90812101c22a802d10722a6c1a5836e90771ae4204840708aa00b4141830110722a6c54a834b05de219a41cc4070812207a35cc3fd0812101c22a8a9f047e195a1b7c4e3153613741b78a8d06b223aa359c409080e11540168a99153e27a41a786568d0f00b45508687107119a62b88213008600fc20384090d161acc35c843f0585186e06382d50c3506be0d28a43035e29120c5c4e5080e1034334818a90731ecc32bc407081220e432b46698cd2084232bc407081220ea326c571008600fc01684070c96193432b8294922b0bbc54b490f94e209a453041c5805a1394203840d1ad205042b08a3d038a27a2343c34b153900de1a58036861f1a1c01641d594c2075451e41a788660c3a0d2c1a7034a295239eca9f07d22a6a343c34b06a2279a334c02d0506119c20681bf1a75192e01684070c9619a41438686806b1cf401a8a2691d300b415d82bd15210f9654983e514511f860e0820e8e7b044c0888a1e863f134c119831e8d3f12346de45a3811a01042d1861f041d0b463f082d08d3b10a434444f189a61a74220869e8427015c02a84f082e705cc10981d0870723a41c1471d921e1cf2040c08108f508c638e82309227145411a482b98ae0aa2018c1a900610c2670083e6832f0c240cb466d88d6336a184c309033d19ae1b9836509ce18322fcc371008617e21b2c4d509b20dca022c4d3046619ac336804486c30d941b04815902a20aa488cba10a2e2e923c4c311061a2c02391c443088a1c8a022c2c100891dce0f389568e7f1cfc11d87888cdf19bc3b948e986fa23a2216c44308591e4e3518c7319a11d063a0823b0f2522560e585d88a5712342a7852a903f207c44a45ef83ca12042f748ab86b60d645b9442d885a177c45548b791be2df21c1c8a5070622da46ac3db11a9243e0d381af17a51ff63fe838316511ff63fe891a91d322b41c088a48ef3236c1d688eb07021de246dc8db10b20e0c43a401d8af6007444d48e7859e346233ec0c51891195e33e83ad0cad115e262845691cb055c5a248df82ba2d4246dc38106fa21923f0c26d0fc12336068802086db0db449983d311991cae3958c1a91af0d4459e48d597f20f8c5d1489f80ca251a40dc08d1b4d0f7e1ef83e307b62eca1efcc2107be2ec203bc0c100ed0a0616782c905011de644f83ad1235184e0dc897686d72a8454e83e9145909d61b582750ed61b54046877887db1b5417f877884eb0fb413a43dd87ba236a1f6c61307860ef440d43e787ce0fb2469c8d311ad0dae1b5861311aa1b5440648d591aa154c68048db91b60f8c1f28c3291b72f141f08bc091b30ca4192806c909701a442548d797960f8c61c46d38c7609a45cc43e78da62f1c1f38bc291ab154c46943dd87b60f7c1ee8bbe80f3030403c48d387b60f7c5e348bb897222ea467c46908de13323ebc1f70fad232e01682f505de26a2463c8c711ea0ea443248c7874e0eb4441409188da119c04884c6917712ec23d473981821ce243fc2d905aa132a42ec2d905aa133a39dc02d057e0acc546466f84761cea326c66f0d3a0a1c32641d783ae2e6241ac87f050e253a3afc30705c21d7a40ac311061a2baa105c835041514b60af8ae682b72c4c5b7815b17150a8e269823310b904a629682a2814b04a40528157102922662b387291541108e21188ba8e53081c446419d833a2262094c1290e510f161e183c49157120c212406f820601ba147c2e1051d07e630381f88bdf12742f746a599fa1a9241ac15702b22b4a340c6810786231a3d1c7a31731))))) (q (q (q (ReplayFast.packedGroup 6 0x65e0008944831700041b04189800208b203cc00100f1059600088ba8253000440d412580021ce2088c0011c0904260008226820f000435d41018002163a079c00101e5038e000879e81c3000471d40dd800224e2069c0010ae5033600080dc8193000410e40c380020c2a05fc0010add02be00082fa812f000404b40ad8002034a055c00103fd0266000847a81230004274408b88d611c4263408981fe03f400a8061013101f600c801f05ce041a03dc2b7102501d61ea88b080e70e443cc4071892e10aa025c11503fa145c023c41b02b2055c56840458476141a01bc1fd0e6e1e942578824805300a447288b6806b00d42968b7c806b054c0ac8ada806731ac0cb402d89461e4a015c37b11a900161f880048053054c46f4009811a0d4a002c2d50d490006000805700a600241cb846709ae14cc00082950012001401682830c9a11442be813d194d00260008213000a11b42038467081200241fa83f3015e159c263881e80130f640008037036d000623384d7000214cc0044001800a00a4092800118b500261038009000200b41418301111900a623384d70a6600ac0148009061e081c0008005005a0a0c239840708ce1024205888d0a020bb42be813d105600cc088891a806700b454d89eb142e2a340868d888057081c0048001000a00b414181088053119c26b853300120c3c1038001000a00b414184e5080e1034446857d09d615843c14009800200240148005024a11b42338397193e21fa014c809153e0aac0028125005a0a0c203839705aa0c0454980bf09620c7418b88d080130014016828300560c042be814100520022015c001000a00ac0a08583110e0624487402b800200ac54f802d15320af44f486b3069e218401989ad05e22a4c55084c514c206b4055826113fe001408b80011b4100ce54c8a9f008e062c0ea402b954210242038de1121e2324624800480530b4c38c81c103a9002654f802d050615f418082ed1532001423984670812102c4f486b3069e04344158a8b1542131403d804b00ea3852000c005005a11b42338045000200a40008045005a119c26b8009005600cc1a589ab05ea14cc0384033808a0014016803310c100ae21e800509ca101c204840d100e050441c830f107e35a42b0877d0ef611043c04009800200b40048a9b069600d44d782f50056011423382ff0ec100d6000802d00122a6c1a582bd07b20014403814113d600ac06482ef06ae2a54071836e8013000402284070812135c22a852b001200d4038c62f0ff100d6002802d00670bd446583f7136100ae022886680130004022800509ae102420384550a5600b42728141061e18bc3f682ef00121e6c108875c8013001409e814108120f6420588e9152227945088dfb06ae385c1ac8a86800300d402283d9000a00b454c82bd00022a7c00484ad107e011c4d6803302762854039802b05e202b47078cc70645011e0e280048013000454f846709ae195c299823f154100060168a99057a0f6400284070812115400484ad1526011c4d682f1015a0c8c2d985b10b3615a40004047881200b454c82bd000a0f642058141027a27a450a834f019a114c1ab8e1706b22a2a022c005005a0a0c18083f707e60c9c343402987ea0fcc01484c7122a030a01ac00507ea2a82019ca99000a00b44f4834f10c20bc4015c07d152500a6204840708aa00141fa83f305b20242000c0011c1e27a4039813b1429002603e8005805a0a0c2038409081a001402a80410086084c004890114561ac40c3873280130014109805300aa015c044802d0506101c2338409081a00a4278800907d234ec1cb8213008601040168407081228ec6b684110d6100260028089052a00241ab838e80530014109803f007a20ea004c21300861cec01f8009008200cc016802913fe29445458a9f020a06a413984290252157a002c089005a0a0c2038467081a001401a804506020b546ee802b19520e5c4ec87c11a76049c1a88a2b0e861ccc3bd402b808a00b4141808b000a0c0416a808908ce135c0238ca9072e10f4093811b0e86038401585330eb9011e65483970f82046c0ab8a00808b00d40448047080e1024022831e808f00d400280891c0232a43e08a2b008e238c54a4047805a0bbc1f582a2806b28a403880050112101c204838d1c0232a41ab87c1153e0c7c01a806d05aa0f9201ac02d0f822a7c15f8029081210340808121024e046c4f48a7113fe032c0d981990432086c0cd8a50800b02240168283080e119c20484d7000a0c7c023857d006a05941d3830f0492329c29984070812258c280844112a9059623384d70a6600d40448409080e001448d82070a020446220890880f700b432b84b3098a06c45304047811210242038005063e00d4022c047075a0ea4022820711de11044784047805a101c2048861074e01141038164808b081c4634035811210242038005063e28a41f18a98800b0014044802d153e28ac54d873d069623fc23383ec800b02240168283080e10242058455000a0bb41808325044a0b4c3cd86bf05520dac01a81af09a608cc47e88a7151e09cc259829f00e208a45134005811200141128898800b022400288070e51001604485a705461024203840b14522a6454980710222001470b82cd008e0d5c37f807b14a2069402240058112134c119802d080e) (ReplayFast.packedGroup 6 0x2b0401f8ad7004e14bc591813d00862c6c029805100aa015c00582ed085e2c543a48649140e07a4336803199ea008a013c00300a6014402a80570016321431b400380062a9c0268b0d004e08140ed8af6804f03bc001caa71582009c0098057052e2b0401f8ad701ca15dc2e9804115f6076c57b8103004a2bd40218b1b00aa000c207841d164a06a421482b90ce2112c01184ad15e1009e01f8ad7154e076c57b8043163601440088055162a0acc1398027011a03942bb81d90b3a061c011840f051607c41788685083e31d458f402783b62bdc6718b15007e2b5c08180cb00862c6c207803b0b42039a012c025004e2bdc02a80110309009e012803f15ae04140218b1b00822bec0298055004e068c0188b1500de03bc56080e50aee1d2421c8b1e806301bc0188ac1004a03ba018c03f15ae010c58d805300a2015402b800b05da00c2012c043163600fc56b805300a2015402b805f1582009405187af0e92002c1768b15006310bc5914025807e2b5c02f8ac101ca15dc2ce8025020a010c58d804115f6004c0188b25010e2bdc6c28b15013e103c01d80b8813f004402a8186810f00fc56b805f158203942bb8581004a04140218b1b00822bec02980550006068c0b781db02fa10e46518aa7081e2c7c1598e3d1629017e0268b0d040a2bdc02f806f83b62a9a02fc03f02c604fc0a7404d808200fc56b821b00be01bc0268ac080df01bc01f8ad702760574570406f84d62bd202fc03f15ae010c58d835d16420d5c2f3404d930a01ba01dc3511645008e026803b02a62e9c02f80230e3602dc08e816c80bf054c5d38023009a1c6c0558b2d02a62e9c011804d17121c6c05b803b1a5230045fe8d6b0aee33fc2b68e0d17ed01360a98ba700460a145b14039824237e46ff8d110211008e01c8b2d022e00ec4008003160a2f9c2618e231b4202f46b28bf7157e2f84085804d17123314600822b0e3a008c7008bfc809b045c01d8801098636845fb8b05017a2afc026856b047d013601c8b2d17ce00ec7118d6517c2042c2ba8584807301345f08a69019e045c5f38dc30b56318c0a0810904562afc5fe8c0117a61c740898039010d008e050802300bd021e01181170076130c6d0809f016e2fdc582805f87963892026c0cf00bd00ee1308b63007601345fe810d165a033c0898be100bf38b45f3404d97ce00ec1308b631b36013411185fb165a042c5f0404d807609845b18a6906d20d8c048808d18de2cb4085822117c100ee124804d17fa0fcc5fb826116c6021c1b38bf1061a0ad401d8c0107b203a45c4813b1bf22cb40128dcf014e2f9c16f822b0e3a017c02740e984c22d8c0268bfd010e0d9c5f8835707e62fdc60083d902be2c1473680ab9b062afa043c26116c603ec5c48dc3002a057c70a8b04809b09845b1804d165a088c0268b2d04920dec137835707b2021c1c282bd0305021e09d826f18022e241cc83d90b7e16641d78141157e0bd40c1404d84920134600837b04c22d8c01f83d907f21b8460182c5010e0d5c6fd8b8905be2f9a043cc03058a30041308b6307b203ec5c48dfb06b22fc41648e291b850136600834d009a03a202fc2f3050501361248be100be2afc600834d07b215e42e18e3f180615dc2c0826116c6045c05e804d010e0b5c14481bb034207045e98bd1007237dc6f9840f17da0bf47254087809a09845b1811717c2017c55f8c01069a0f642bc85c31c7e300c2bb802514d22fdc160822906ae370c07e8d830006328c38e81ab0456085c11780aa809b2f8402f8abf04c22d8c600834d07b215e42e18591009a08a41ab80fb171230041ec87c705da35e40af8b0480bf30041a683d90af2170c71f82951806021c1308b6302a62e9c16b82890382017a14ac5790b8615dc2b6837b180209845b183d917ee100416082f3022e08a431c83570ff509861248261050b373c0b08b04850704f455f426f98022ff41a5818397da29a40a98ba7023a09bc5b180cf0b56318c637812906820fe45f382cf051238b414b81830c6909be0a98ba7027609860ae8b8884932e9c0a9c15302c61fc468587e8847f3894600415382a6058c3b7415397ce0b7c0a98b88846708cc584830d161508ce188880e845b0d6c5b341dd8a120772114c34d0709089e1af835916ed089609481f30d890776250819103b9086e57d821b15ad08760618c788433134c11981fe84270b543604207807e3392101c4a91b9507fe40688ff0e0a393c41e88ed041223ec20184a5114d07f624682fe835f0f540cbc877032e06bc43c81fd0a9e21cc24c887502ee185c2e78209137e21ba0fec7630a5e21da0d7c19710ee1f2c43583cd109103fe07f80d9035d065e4368197078621e20cbc6ef10ee1fbc0fe81ff091a152425485250bee134439f8245032e3564586816116d107f6439886d10ea1fbc0fe825d0f6210b443884ab0a1608ec0f2816704e216242ca41ff8a9221b40b3838d11b62f1a0fec76310ea1fbc32388770c16178c17c88588003347400041d583c61bf2022c0450f7507160e2843f0e5a111439741c58e4e1c8c39241b78052344c01a41b387a6230203ac92900ea0f3c49441b1811a39620d7c5ab1b8208420d6c7e51ad216b410741a788b6131a0d2c3390735066e1e483cd114906660f3884280eb0f5c03a40819c86108a000c0010101)) (q (ReplayFast.packedGroup 6 0x398c47740b58cda02d438640db91f223d4479820909e623ba068c1eb004502ee238846b012f02ec04b40cd83ca008a03ec38d07b9000e001807c816b000c14640af800619aa056c00304e902a6001889a814f000c054409b80061e1a04cc0030269025600184a68107000c22c406f800618b2036c00309ed0176001829280af000c31540098006002202ac0030c51014e001862680a3000c30f404b80061832024c0030bd9010e00185e48083000c2e0403d8006317a010c00300410076001806c801f000c007854d03ea023425485250406007401e80410b26356c62480430b82086402885c900960122028cca91c350126001800f0406010400e80d3008607d4292808d068612a424785c1013216d42a682190b26025c624803d009210ec44e818b09821cdc02383e303b202d2024c1f5011a05c40ca8d6e808712a400e85470a4a080c00780410a9a00f424785931892025c02180d3011a01240668a06809702bc1ee404384a20292020c03d003a12a42a3800f0a9a149402080d3011a123c000857b015a0124128804304f203b42d48da10149012624780dd04fe0262021c00303ea02340e781cd004202b41084041800600f400e84a901a6080c007854d03ea023424785250b820d0404c82e50082026c1528297140e15ec09f85a3060612fc44e4041843215ec02085c906e2019403482c902da0f72020c00303ea02342e0812100ba281c09f8213060500f600e84a90a8e034c10185ab01b638b42bd401d801e14ec632800f0a9a143410c838d003a14ec2478479060e0f7409e8d30803b000c007853b09be1534194803d18ca11e40e7839f1a6204ec624801c807b003c2a6853b0a1a0e34019c3df0431003e0198daf001d00ce6d784a9117a123c26484cd03ea3524019803d038e349c01fc8d3043100f600181f50422083c0e080ed11b100ce05382b10421003e00181f509523524247800f1b32096401987e5035a11e42d680c1041e06f40f488d91ba20a84263400f8006003c0fa808d091e12a42928251026e0264170803d0a1631440668348807b1494254848f04a2026417080e103ea3524001848f0fca16b4108820f01a206f401081e911b2060403281a6801f07d42548d4919aa32e412b86010402137c0418003035a1f9414885ad055a084414788cc801b055c573400589520262001c00d000a1a3c01e80e7001e000c021803f06e20fcc0524005801e0014073401381720512007c00300a6039c6d080e48007004c0018535001e04cc340400f8006190c1df8644800b010c01f800506e2003a009c0e7007a00fc007820707e600461f88422801f0124001400d80060d5c024400580a203f400240038006003c00680e8801f0414006c00301ce004c00783f7001a014401e803f00aa07bc0038677115e1872007c109001b153407384b900a200340088057001e0cc40e880dc801f014c028800f001a05b409c80e48027000c00980ef01ce014402b833700a601440b685fd008201542a486ab0c7e0434361824b0476059c5c84013807e00f400180e707ee01542a685fd00ae1174077805304960fc4003804b0cf5000e00180f5012a042c0098b2f026601ba009c82f0026040a085c82f00260284081c69b079a0f2432d401380aa014c297824d0026039c0288041007e015c1998cfd0d9a135426d8235111503f602980570205004e3e588810bfa14940738051001a004c02a8057064e12a424682eb0132116c0f4870c800703d401e8003021603f4332410b81ce014402b833709520cc42fe8055066a116c0f4892c8213039c0288057066d03d607a866681cf039c0848095812a014402a81f102150256330803d00060254310410d8c461af40c8863e81df143c12e80ee8217079c011410981ce00f402180b30cca010c01e80b30006014c01f80570cb2198c08483970a2205845bc410980a6015c1fc852b02071a9c1c940fd812a188a07ac03d0006025431240ef83f608da073c0ef0a6a17f407380f5000e19d207ac0ef01ce040c084816101de039c08183d3007a010c07780e70206014c02880550a9a015c07a80fd061a2c64084810b040e0fd40ab881482171a2c221868c81fb010c020803d01fa2be42148b16821300f401f810906260c345674109808600f401f8b7106222b32081c535000e1962073c0e70cca03bc1e683c10d26181c1e9868281df039c36383d70cc9039e07380ef02061524082c6af0782199a081c04300a6014401f805500ae040c333865d0cc217f407a865f0cc6110c6f283710cb60e041138c308207155410c805300a2015402b80f507720ecc0818109020a1a34303869882131a2c3038696820b0c6c22180fc820717f434486070d2903f6021803d18560c4c58e40ef8832039e2a7854b01ce0fd407483d700a201540f8803d007e228c33040e9800e19fa073c043007e0dc4024866707a61a42072c03d007e0292067c149089e0532065c3d71331030e0f58735004503062268586817b078c38840b98182023a05bcbf507c22fea015c02b082d02ae37b8750814f363c70d40a3808601f415740a187460e8423784df0a7d027e609835f16d1021e25480dc80df22cc2e8405f975e20745b6404d976e05445c5403b828e052c05e816c804f348c6ac850d0185009610e83690fcd002e06b8d228007009457a80030282) (q (ReplayFast.packedGroup 6 0x97429d854d0a9600ac0138387011a07ac6e68151007900ae6e6825d005605040578043048a0544020404383ea118a020c1eb105a00e601c8198805707ac6ca8a07048a00ac01eccf5105900e61e480bc805736545038dcd02a1007e12e824f003e04ec231854b0a6a001c3c1401f8a4a153429e825d025e094400f854b1a1607ac67a8736803f05346fc812507f500763ee801f0fa600743ef854b0a5e1d1200fc7ad107a0edc3e6401d87ae1ee200cc1cb03b9003e0648e1a800b001401e800503ea003c195809b02c6047c12c870d016a1f82007c0c51b4231240314005801e131400e80050af6088c67f8104800b001400e8075003207d4196832b02aa00143544019800a007400780390159003e25d8005011a0fdc0374005800a003c00c853b0266007a00cc647001f001428781f5003214ec698800f0276118a007c005003214ec262854d001e023434f8039043222344c7802a8033006401ec03907fa00fa00fc0050a1e00640fa84a9001e14a412c846b012a1c3403c82d70ede164c04181428033001428781f508c604ec07682591b32368404a825508d602d438681230fc2026a002c529011a07d40488019068a3274450809909760e740024019801e14a404681f50122239c00e801908d6122c25d84bd04b2394406f8349003e09f4020811f007a1dba020c187036100f600e80ff001e01dc0fa8039037e047c01e802304da2ef43ed8196807b1eac3084019803a02342948019007a0464088403d8032023434f800f0a5212a4597888d0cfa025c10540198a5202340fa8091001e1a7c00e857b01aa0d2413f8019000a025405c803d165e223201ec03d165e212c6d08148807b094409d851c803b07d4046801d001e0404083850d06820104025803d0b3e001201ec1f5011a0074080800f0a1a012c0208e51008600f42bd813b02ae12ec3b7403d8b2606fc6ad8d27007a16f2021c1f5011a083c24d80e2803b015c06181f5003a096403380390a52040c074805302fe010a029c0531b4200fa074c529020607d412c8c650212038e0bc8043825e010a061c01d0185015e294801d02ca07d412c8c65011a015c19382670206038c074405789760234037401d812a023402b82670039048e03582d7059e34ec634820e803b34c40e781cd008611e403381f5025600841408123018a047c00e4123839e34c40998067011a015c66280bb0d020c9c02980b90b7609b409181bf0da5048e2dd826d03ad047e09d857f037e084204ac1f5018e058c0f4406780ce00e40318123026a0ff4340406780c201a401c81f5097212fc25d8063023e055410a80c30232019c0e686131a7634cc636837080df14cc2a9406381da15ea01cc1f5007208440938215037e01ba01cc12100de07d409080950072084c38681c70fc100e609082d5007205c41c9403983ea09642948c65007204ec0b680630242025416a826702aa05bc1ca83f10edd05c6417839682df0554489416d837206d41074095812a058e0e1863282af031c6dd41558482090c00e415395be05845a441518cde0f343a040e78a6a001c073414d801616ac0a640058a4a00120a7c14f0de503d607a8766829f0d3443d414b96d62c3c0aa8bac828b10ec7098434827336ac2db84ce817b079c05e41378a2a0892078c0f1045904d607986ac825313b430240278a4a009a05dc477017504761188ac88227044c0af815d1595044e56d8161168902ae0c4825e80e313f4240844300e2177c2eb403b81560234390803a8187099c632403b807602ac06d811301862462089c03b0a0e02ac06d84fb0412241420184870dee039416e82470e1102ae01d877f01561e1406d8827076a07fa055c03b08421dfa01dc0db015600ec061c51b0b8900ee01d82090ef502ae01d8209121602ac48381e702ee185c2e787a7115100ee23f811d00761e140468e1d10d2247422280c3090a172c2f984250e1d030e08e803b01b61e140468e1d10d2100c48e844505ba14840e984f5093a1c3a01dc03b03fe152c07a403b823a0f64256803b0aaa030a01dc0db03ce044c24e81cb007611fc201852105ba157425a411383ce0f6438584450d9602340fa812902260b741d884b70e0217c428681010096171c0d241298dee039a08ec3cf01b5045e2a482f882270ea41d581fe82171b6c37486e702161b741bf86c9011a13fc37b82090a561b5c37187c30dc9043636f83cd0db1042e08586eb0dd21b9c08686e501ea1b2435082f90db5043608586eb1b8e1ba2085c3d70db1042610f8634820b1cdc13481148207145409440fd86fa249201dc0f50a9603940ff84ad03ce07ac01d802b076e0e3472a80da807734ac37b84951c3a082426c803b1a360d940cd80da807731bc08b803b02da04f46d080650ebd02ae07280ab041203f424a82ff0ef6398c36540fd8412241c201847f107a036c38584a51159039607280e710d2219c37688651cc6082442f40f5895a03be0f380d081cf211c07381ff10ce1f2c1e680da81d30d042cf40e78782211a072c76110c607f443340db90161ddc07287bf01ce23e438188f703c623d411d853701b6186420a85970ab607fa073c8f50e0603943df808d11ee1a7c0e5819903d623cc37b885b047610b401188f10a96142c25585ef03fe16542ad40e58bd623e447b870311ea1e7420a820911e6) (ReplayFast.packedGroup 6 0x141c18e80db18820bdc2dc84610b9e1632027c0070aaa008c02740418046001c2a4879d0f2900e610483570046001c02b84d100721e3c3b280db00820e341aa4057804600b2029c6f70eb5013e08b80da808b0eec01b401f803e18ea020c023000e156407e80da804b15246424023907a008c02083c10e9d008e0fe82ff08d20e7c19f84df0746119402a81f70036001c37b832f1cb6082414c8219071a013c71180231b8615fc6e7813d15e2117c15381df008a0dd441b8025016e1cc44284051878a0db2027c00700f9011600380bd077a1c52020c0070ea900de003821880472cac003c0070a5e209c01b8773004500ee0908e48806f00dc0f58b310a5500de020803700761dd2020c3cf006d00f60a786f311ae309201bc03d006e001c29780410d9a209c06d804511862592022c78f0f2a03d430787908083001c2978753007b001c301403b800e14ba01cc29b1c8a04e201bc007066900b60f581990045007608681eb0199001e016801d000e0054409402d803a001c01d401d803a00b441e8b32805b201400ec03d005a005401b854f003a00b4122801503d61d1c3b9823b007100ee41e803a807b153c2ea801d805a153c00a8499003a08ec28284f30c2e173c104858d007a1d5c37b812c807b08ec0f381eb006e091401cc26717b500de1338e2e803b079c0168d9d04120072016c02d0a9e00dc27d810b0d461d6430b84a30396147c40182090dee20cc16d87f6805b00dc2a78039005a20f401e402d805a13ec35186170b16257c3b8402d83f613ec10482ff1c5e119423e8495005a100c02086170aca10f402288970cf21cb40e585d9107a2562022c513086a0724084404189f61a8c2d7803d879e1c5a016c72512f200b4289818d039210ec21a8e65041d00e60fd803709f6153c202849f0072082417f847d092a31fc30b883d0082159401e872480831014213843f038a00f6448889512a100e60f58209093e101421384fb08aa222463f85f50a06185c30a87730bb6162c2e68bff0f421b4427684871a1a04a4209883d0bc2091c0c7823d06961e4404982dd096500de104848309f600dc0f98039088a0b1c0bd85f2807300e401b808d007a38743fa403d82ee185c2e78a650ffd00e601b808d0906079c24c84fb07b238740bb8d9d060a185c30a86190892111c2e785cd0b2e163401c8271016220f401d84ef021e00f453283cf117d00f6327865107ae013a01cc4990a9e00dc0bb86170b9e163418a81e7090613ec182843d03d6023470e860903e6148c11c82110c6a3164135813b027e244440b82d1026e0bcc0d7403783ce36741eb876c805f032c46283cf11c100963c4802e8017154400a8556800303cc005800106ee31f42498c6719d6009402083f304c611d2005c001002a0fdc1f88c7d18ce396c01e8ceb1a1e0ddc131800b006e2ea40ac8b06801700041fb83f118fa396c01e8c671a1e16ac04280a88003000400583fb1bf2319a005c00b18cd00060008039002a20f413140398f2e0ddc13140378e9a0f5c3374001800231f46338e5b010a04ec01b803908f211a405480451abe1f3c129875c808b0e2404d403998ce04ec63e846906ee01543eb875d0f9e0fd429840379a4e09140df80a680030fec72a852718fa1e341ff846908de09dc01b837700f60004105805f02960f5c17787ea806f153c2d784ad03d600e463e84691caa319c1bb804500a20fec1ff838b002a1fcc17f851904c612b410485bd019e227c6c1803680a300e463e84691cb6319c0988377095a04ec02983f50a621d74028846280a7064c02087cf0aa1011601c84ad1caa01140b583f318c20dc2022cc7d19d600e472d80110079010672d833f0faa0dc471a83f8807b0cfc3ea83711c6a0fea01cc4ad1caa319c0058df90c623312012c00b1bf20ff2010c0bd0045005600a854b0a6a001c408401f847209ac36940158bd6005401e80250052342c2a6801503d600f40128021003d009601c8015004a0e443c6850d0a8e11c46328150804b00e400a8c97004a096c0fa8150804b00f400a852508e2151c26a802507f602ec01a403d802a010400a8039007a32640218150807b355c0894039802a00f46988039007a17ac021c13b008500f62f58039002a00f4020cd231ab2002c06c850d1206096a01ec039048a00541fa83f70a9a00f464b8d57008a11c429c825b09ce0dcc0204045992e151c2868040807b373c09d8cf9193204bc09e8201033e01140298c6d041a036c01e819a80a70dc40138233116a2f543db4045808a0dc401382330df5011614e8c6d0606083437c87090e0e1c2c03880e4807b14342fc4039802a32642a6803903d61e8c0cc87a3079a079c0ea4039802a342c6a88cff07f600e41c581b680731f9c014402781e22d9c1ac8b64803f15342dd8829003d00860f385ba803f078c384401584ba007c00a8149028e360c2d580a4802b355c1fb801f04ba14ec2a6854b004e005401e808d03ea034c41e8a0708c6012c6cc81cf01d6050401082790a9a14d401c800701c900e60f5803906e900f60f58245007900562a6854b19ea0052015c15d02be2b4a00ac54d004e097400a802b008900562a681eb02d605a41fa83f704ba14ec6918d59002a32440478e1106ea039a015c01f0a9a07ac1fb87d9004e152c29a80070631009e1fa83f7003e)))) (q (q (ReplayFast.packedGroup 5 0x23c067408198fa0e32016c38d067e11e41cf4027804e0234016404d8a1e013202ecceb00b900360068acb02b22d4203bc13304c90166002804c801701640054075810e002a039c139001501c6571800a80df030400540639592002a02fc11d00150176467800a80b70594005405790ba002a029c05d0015013e06e800a809b327400540498976002a021c4a9001500e6263800b801600e2016c3d300ad00ae0638308804f023402740258056054a010c0150141006600a85ff003212a421b86cf004a17a46858d570f7900660168027002a17fc0108018805b009c1e68052804f00540774025802a17fc024804d09c204ec231807d0a81008600a8024803306cc49140058a1a143c0108015000a0ff43f383ff0102224a002c02d0a1e14346ac80210032142c011804306560fcc1568005048a054401340438a1e14346ac8021002a0064285805b1b9e010c12283f9106202cc337809e80b700840b5802d002a138412c866d03da022a016c0210046008400a8019079200b2026c073009901260268d5902b5008610c83bd0033012428680210432005425480490a1e142c286807700b6017c03a84050046078c0e5819100c60064290843d1b8a065c24481e100e10126287850b0a1a01bc286804880df01dc0ce816707b201bc02d8075047606440498e23196e349c0428bd68043002c0104093972614ec5ca4091802a14fa03dc07b11562dd203dc8ab06be30ba01cc07b01a100360b0800c805f00e400e4007800e00ba046c00719cd021600387fc8107001c3bc407d800e1d2a03dc00719e901e6003855280ef001c3e44075800e1c4a038c007117101be003894080cf001c40c4063800e249a02fc0071261016e003893a80af001c4a14053800e2372027c00711c1012e00388c48093001c3c54045800e13e201cc039008a30741a68b34808b0d3c1a58b3880731cac610400b800e002a01bc0070ff100c641781eb000e00544178030804b15142a1846f1255008e00a813301410076003881080131d74003c0090046036c00385c48013001c36a83b70012001c36a80230dee0112004c0070daa00dc0278009004600e41f788231042045c00e4009804a00dc00386d5009e07d4046802300a62494441816700ae25941f7850d020206640f58009009601246fe895304ba0a1c0218b9a80af001c01b86d50e3e013a029c04f011a001c3b5802307de045c016404f804601161e0876880830edc10c402183d6008201cc08d000e1daa01bc3b7006d00262488008804b00dc02283b10046082401c86f70f1e1e540298041004a1e42020c05b0ed100e601c82090082008c02789531106) (q (ReplayFast.packedGroup 4 0x97c00c4003808614940018019002a0244018800b09aa138426f800507fa215c442800f00421f9c1ff8d0300760454108807c800b010c001809109c2002c010813b08c6008c0044003800a00d46a8800303f20022001c043000a0094014803500660294115850f1b9a000c10c802d0a4a051405180371096044426c83a0806f059c40a838315de057c5bf4033805a00d402680250432149401983dc806b0014012883d0086097c014c63d187a00a40448034806733ac6c6807f00b50096002802d07420e8c6e68c67068e0ba46e182191c2a00940418033168e058456e403382ba057c5684005805a010c01b8547187a138400280330276118c0044037808e04f402481330262013c0318e23008a0864016806107a2312469380bf00ca32f400e806700f60eb401b4061808e04cc098813b1cb602a4004404f8086368433e804f08f224ac0ba404f809e212a023c049043200b41ee8cff008e0f6c1054049808a086401680430a4a03ec11185fb1a9a0e4403480611b9601341ee804901c20cc403a81730011011601680430a4a18f419f8193067a035c036806500c2331407b8189008a01bc13d406d808618f40168193067e0cf410c8525098601b409986f1015501b617187c507b900b61c6833f00861434700802d009e34ac04082e900da) (ReplayFast.packedGroup 3 0xc22001c0050005003603c8038800300440008011000a003402a80171c2a006c6e1801304ca003a009c013001a01c409e8dcc802700341fa80550036370c0088005002e385472d801300a60a641328113027600ba009c009002300141bb8026801f2c4c0b08b6e801b00341bb800180020022006c00f00aa005c0098d8d001a0294099801107fa0054132401180aa005c0098d8d001e0042009c3ff002a015400b800f013a029403b800c801f088c00780550036302c1fd83fd002a099402a801702662104009400f80aa006c07c8c0b02320fec1fe8457003d000e001800b843201041e0804a800b005402c8015009a))) (q (ReplayFast.packedGroup 2 0x2c10c8dcd001a212c08d83e6801b000c0058079043200440158dcd000a108c00783a508d211bc00683e7066201ac0f4400d80063934471800c8023000c03c80050846004408d8057072d00460018079007d003e29384d909be0cfc08840058006002c03c8c7100ba00141d2833f00a1001610c8d031c86) (q (ReplayFast.packedGroup 1 0x142004c00300f204cc098813b027a211402a800903ee15fc0548d2b003a06046bd803d00be01ca002c003001601e4002847500ee000c03c80050846) (ReplayFast.packedGroup 0 0x50002000c0034005801600140048c670006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19384 : (runProg 6 (evenMask 217) (s19384,get4 s19384 0) p19384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h30 h31 h32 h47 h64 h78 h86 h87 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u22 Z1502 22) 30) 32)
  have u26 := (R u32 (R u30 (R u22 Z1511 22) 30) 32)
  have u62 := (R u32 (R u30 (R u22 Z1515 22) 30) 32)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19384 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5537 u29 29) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1279 121),Z6226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2506 u110 110),(R (R Z7684 u64 64) u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3860⟩,⟨⟨(R u65 Z214 65),Z5683,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1706,(R Z6614 u110 110),Z1706,Z1706⟩,(R u53 Z2756 53),Z4594⟩,⟨⟨Z546,(R Z5773 u106 106),Z546,Z546⟩,⟨(R Z1971 u110 110),Z6975,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z3003 57),(R (R Z5268 u87 87) u106 106)⟩,⟨⟨Z899,(R Z5858 u62 62),Z899,Z899⟩,⟨Z2248,(R Z7306 u64 64),Z2248,Z2248⟩,Z3493,(R (R (R Z5379 u26 26) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5562 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1373,Z6318,Z1373,Z1373⟩,⟨Z2608,(R (R Z7787 u31 31) u110 110),Z2608,Z2608⟩,(R Z4240 u87 87)⟩,⟨⟨(R u4 Z335 4),(R Z5706 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1787,(R (R Z6698 u64 64) u110 110),Z1787,Z1787⟩,(R u53 Z2819 53),Z4658⟩,⟨⟨(R u68 Z587 68),Z5789,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2055,(R Z7030 u64 64),Z2055,Z2055⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5296 u62 62) u87 87)⟩,⟨⟨Z970,Z5966,Z970,Z970⟩,⟨(R (R Z2344 u110 110) u111 111),Z7429,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3641,(R Z5404 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5584 u29 29) u62 62) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1422,(R Z6398 u64 64),Z1422,Z1422⟩,Z2668,Z4368⟩,⟨⟨(R u68 Z373 68),(R Z5728 u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1836 4),(R Z6900 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2903,Z4708⟩,⟨⟨(R u78 Z689 78),(R (R Z5814 u62 62) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u121 Z2123 121),Z7173,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3259,(R Z5319 u26 26)⟩,⟨⟨(R u68 Z1012 68),Z6054,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z7475 u110 110),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3729,(R (R Z5471 u62 62) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5667 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6478 u110 110),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R u53 Z2728 53),(R Z4540 u103 103)⟩,⟨⟨Z436,(R (R Z5752 u62 62) u103 103),Z436,Z436⟩,⟨(R u117 Z1903 117),(R Z6931 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2938 121),(R (R Z5228 u29 29) u87 87)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),Z5834,(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨Z2217,Z7232,Z2217,Z2217⟩,Z3352,(R (R Z5353 u26 26) u106 106)⟩,⟨⟨(R Z1155 u31 31),Z6138,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u47 Z2459 47),(R Z7642 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3787,(R Z5500 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5541 u29 29) u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1330,Z6246,Z1330,Z1330⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7707,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3866⟩,⟨⟨(R Z250 u14 14),Z5687,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1734,Z6634,Z1734,Z1734⟩,(R u53 (R u22 Z2763 22) 53),Z4604⟩,⟨⟨(R u4 Z557 4),(R (R Z5777 u62 62) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1975 u110 110),Z6985,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u57 Z3014 57),(R (R Z5273 u87 87) u106 106)⟩,⟨⟨Z914,(R Z5862 u62 62),Z914,Z914⟩,⟨Z2273,(R Z7342 u64 64),Z2273,Z2273⟩,Z3539,(R (R Z5387 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5567 u29 29),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1381,(R Z6334 u110 110),Z1381,Z1381⟩,⟨Z2623,(R Z7817 u64 64),Z2623,Z2623⟩,(R (R Z4275 u26 26) u106 106)⟩,⟨⟨(R u4 Z345 4),(R (R Z5711 u103 103) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1814 u103 103),Z6749,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u117 Z2834 117),(R Z4666 u62 62)⟩,⟨⟨Z599,Z5795,Z599,Z599⟩,⟨Z2072,Z7107,Z2072,Z2072⟩,(R u121 (R u117 Z3149 117) 121),(R (R Z5301 u62 62) u87 87)⟩,⟨⟨(R u4 Z980 4),Z6006,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2350,(R Z7435 u31 31),Z2350,Z2350⟩,Z3649,(R (R Z5416 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5654 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1444 u124 124),Z6418,(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2684,(R (R Z4416 u29 29) u62 62)⟩,⟨⟨Z387,(R (R Z5735 u103 103) u124 124),Z387,Z387⟩,⟨(R u68 Z1851 68),Z6906,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2907,(R (R (R Z5194 u26 26) u29 29) u87 87)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R Z5820 u124 124),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R Z2131 u106 106),(R Z7184 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3292,(R (R Z5324 u26 26) u124 124)⟩,⟨⟨Z1023,Z6078,Z1023,Z1023⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7484 u110 110),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3738,(R Z5479 u62 62)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5671 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z6492 u64 64),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,(R u117 Z2740 117),(R Z4556 u106 106)⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R (R Z5758 u106 106) u124 124),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R u117 Z1917 117),Z6938,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z2945 121),(R (R (R Z5233 u29 29) u62 62) u87 87)⟩,⟨⟨(R u78 Z797 78),Z5838,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z2225,(R Z7247 u64 64),Z2225,Z2225⟩,Z3373,(R (R Z5365 u26 26) u103 103)⟩,⟨⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z6154 u110 110),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2467,Z7661,Z2467,Z2467⟩,Z3806,(R Z5508 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5549 u29 29) u62 62) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1337 u94 94),Z6270,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2576,Z7713,Z2576,Z2576⟩,Z3881⟩,⟨⟨Z281,Z5694,Z281,Z281⟩,⟨Z1750,Z6654,Z1750,Z1750⟩,(R u117 Z2784 117),Z4620⟩,⟨⟨(R u4 Z564 4),(R (R Z5781 u62 62) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u47 Z1986 47),(R Z7003 u31 31),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z3039 121),(R Z5281 u87 87)⟩,⟨⟨Z935,(R Z5867 u124 124),Z935,Z935⟩,⟨(R (R Z2291 u106 106) u124 124),Z7412,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3613,(R Z5393 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5571 u29 29),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1389,Z6354,Z1389,Z1389⟩,⟨Z2659,Z7825,Z2659,Z2659⟩,(R (R Z4302 u26 26) u124 124)⟩,⟨⟨(R u4 Z352 4),(R Z5717 u103 103),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1818,(R Z6792 u64 64),Z1818,Z1818⟩,(R Z2880 u64 64),Z4676⟩,⟨⟨(R u78 Z634 78),(R Z5800 u62 62),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z2078 u103 103),Z7123,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R (R Z3208 u94 94) u110 110),(R (R Z5305 u62 62) u87 87)⟩,⟨⟨(R u4 Z989 4),(R Z6026 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z2402 47),(R Z7456 u31 31),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3690,Z5445⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5659 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1487,(R Z6434 u110 110),Z1487,Z1487⟩,Z2699,Z4491⟩,⟨⟨(R u65 Z418 65),(R Z5739 u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1859 68),Z6912,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2911,(R (R Z5204 u26 26) u87 87)⟩,⟨⟨(R u15 Z707 15),Z5824,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2154,(R Z7193 u31 31),Z2154,Z2154⟩,(R (R Z3312 u96 96) u124 124),(R (R (R Z5330 u26 26) u29 29) u106 106)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z6098 u64 64),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u47 Z2418 47),(R Z7511 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3762,(R Z5486 u62 62)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5675,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z6518 u110 110),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u117 Z2745 117),(R Z4567 u106 106)⟩,⟨⟨Z493,(R Z5763 u106 106),Z493,Z493⟩,⟨Z1937,(R Z6942 u110 110),Z1937,Z1937⟩,(R u57 Z2954 57),(R Z5250 u87 87)⟩,⟨⟨(R u65 Z840 65),(R Z5848 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2237 u111 111),Z7272,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3412,(R (R Z5369 u26 26) u103 103)⟩,⟨⟨(R (R Z1234 u86 86) u96 96),Z6178,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2497,(R Z7672 u64 64),Z2497,Z2497⟩,Z3827,(R Z5524 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5557 u29 29) u62 62),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1341,Z6294,Z1341,Z1341⟩,⟨Z2600,(R (R Z7729 u64 64) u110 110),Z2600,Z2600⟩,Z3886⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z5699 u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R Z1763 u106 106),(R Z6674 u110 110),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u53 Z2808 53),(R Z4640 u124 124)⟩,⟨⟨(R u68 Z580 68),(R Z5785 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z2033,Z7020,Z2033,Z2033⟩,(R Z3073 u64 64),(R (R Z5290 u62 62) u87 87)⟩,⟨⟨(R Z966 u87 87),(R Z5871 u62 62),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u47 Z2299 47),(R Z7425 u31 31),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3633,(R Z5399 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5579 u29 29) u62 62),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1394,Z6378,Z1394,Z1394⟩,⟨Z2663,(R (R Z7845 u64 64) u110 110),Z2663,Z2663⟩,(R Z4310 u26 26)⟩,⟨⟨(R u68 Z366 68),(R (R Z5723 u62 62) u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1828 4),Z6823,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2893,Z4696⟩,⟨⟨(R Z651 u79 79),(R Z5805 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z2083,(R (R Z7141 u31 31) u110 110),Z2083,Z2083⟩,Z3242,(R (R Z5312 u62 62) u87 87)⟩,⟨⟨(R u68 Z1004 68),Z6042,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z2406 47),(R Z7467 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3712,(R Z5458 u103 103)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5663 u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1498 u94 94),Z6466,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2715,(R (R Z4516 u103 103) u106 106)⟩,⟨⟨(R u65 Z427 65),(R (R Z5745 u62 62) u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1864 68),Z6917,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2933 121),(R (R (R Z5224 u29 29) u87 87) u103 103)⟩,⟨⟨(R u47 (R u15 Z714 15) 47),Z5828,(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u47 Z2194 47),Z7200,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3337,(R (R Z5336 u26 26) u29 29)⟩,⟨⟨(R u30 (R u22 Z1090 22) 30),Z6110,(R u30 (R u22 Z1090 22) 30),(R u30 (R u22 Z1090 22) 30)⟩,⟨Z2454,(R Z7587 u64 64),Z2454,Z2454⟩,Z3778,Z5494⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5679,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u65 Z1694 65),(R Z6578 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2751 117),(R (R Z4579 u106 106) u124 124)⟩,⟨⟨(R Z541 u79 79),(R Z5767 u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1949,Z6965,Z1949,Z1949⟩,(R (R Z2998 u106 106) u124 124),(R (R (R Z5258 u87 87) u103 103) u106 106)⟩,⟨⟨Z859,Z5853,Z859,Z859⟩,⟨(R Z2241 u111 111),(R Z7286 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3420,(R (R Z5375 u26 26) u106 106)⟩,⟨⟨(R u121 Z1271 121),Z6206,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7678 u110 110),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3831,(R (R Z5530 u29 29) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5538 u29 29) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 Z1280 121),Z6234,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7687 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3861⟩,⟨⟨(R u65 Z218 65),(R Z5684 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1712,Z6622,Z1712,Z1712⟩,(R u53 (R u22 Z2757 22) 53),Z4596⟩,⟨⟨(R u4 Z548 4),(R Z5774 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1972 u110 110),Z6976,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3010 57),(R (R Z5269 u87 87) u106 106)⟩,⟨⟨Z905,Z5859,Z905,Z905⟩,⟨Z2254,Z7332,Z2254,Z2254⟩,Z3495,(R (R (R Z5380 u26 26) u62 62) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5563 u29 29) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1374,Z6322,Z1374,Z1374⟩,⟨Z2610,(R (R Z7790 u31 31) u64 64),Z2610,Z2610⟩,(R (R Z4248 u62 62) u87 87)⟩,⟨⟨(R u4 Z339 4),(R Z5707 u62 62),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1789,(R Z6710 u64 64),Z1789,Z1789⟩,(R u53 Z2821 53),Z4660⟩,⟨⟨(R u68 Z589 68),Z5792,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z2056,(R (R Z7033 u64 64) u110 110),Z2056,Z2056⟩,(R u121 (R u117 Z3136 117) 121),(R Z5298 u87 87)⟩,⟨⟨(R u4 Z973 4),Z5970,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7430 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3642,(R Z5407 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5585 u29 29) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1423,Z6402,Z1423,Z1423⟩,Z2671,(R (R Z4380 u29 29) u103 103)⟩,⟨⟨(R u68 Z377 68),(R (R Z5729 u103 103) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u4 Z1837 4),Z6901,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2904,(R (R Z4724 u62 62) u124 124)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5816 u62 62),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u121 Z2125 121),Z7176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3260 u111 111),(R Z5320 u26 26)⟩,⟨⟨(R u68 Z1013 68),Z6058,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z7478 u64 64),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3732,Z5474⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5668 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6486,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2736 53),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨Z440,(R Z5753 u106 106),Z440,Z440⟩,⟨(R u117 Z1905 117),Z6934,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2942 121),(R (R Z5229 u29 29) u87 87)⟩,⟨⟨Z758,(R (R Z5835 u62 62) u124 124),Z758,Z758⟩,⟨Z2219,(R Z7237 u64 64),Z2219,Z2219⟩,Z3353,(R Z5354 u26 26)⟩,⟨⟨(R u32 (R u22 Z1184 22) 32),Z6142,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R u47 Z2461 47),(R Z7655 u31 31),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3797,(R Z5501 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5543 u29 29) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1334,Z6250,Z1334,Z1334⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7708 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3868⟩,⟨⟨(R u78 Z263 78),Z5689,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1735,(R Z6638 u110 110),Z1735,Z1735⟩,(R u117 Z2780 117),Z4608⟩,⟨⟨(R u4 Z560 4),(R Z5778 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1976 u110 110),Z6986,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z3036 121),(R (R (R Z5274 u87 87) u106 106) u124 124)⟩,⟨⟨(R Z915 u86 86),(R Z5864 u62 62),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2275,(R (R Z7369 u31 31) u64 64),Z2275,Z2275⟩,Z3540,(R (R Z5388 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5568 u29 29),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1384,Z6342,Z1384,Z1384⟩,⟨Z2634,Z7821,Z2634,Z2634⟩,(R (R Z4276 u26 26) u106 106)⟩,⟨⟨(R u4 Z346 4),(R (R Z5712 u103 103) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1815,Z6781,Z1815,Z1815⟩,(R u117 Z2843 117),(R Z4668 u62 62)⟩,⟨⟨(R u78 Z631 78),Z5796,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z2073,(R Z7109 u31 31),Z2073,Z2073⟩,(R Z3205 u110 110),(R Z5302 u87 87)⟩,⟨⟨(R u4 Z984 4),Z6010,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2353,(R Z7443 u64 64),Z2353,Z2353⟩,Z3651,(R Z5424 u29 29)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5656 u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6422,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2689,Z4480⟩,⟨⟨(R u1 Z389 1),(R (R Z5736 u62 62) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1853 68),(R Z6908 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2908,(R (R (R Z5198 u26 26) u87 87) u106 106)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z5821 u62 62),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z2147,(R Z7187 u64 64),Z2147,Z2147⟩,Z3293,(R (R Z5325 u26 26) u62 62)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),Z6082,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u47 Z2415 47),(R (R Z7485 u64 64) u110 110),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3743,Z5481⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5672,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z6502,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,(R u117 Z2741 117),(R Z4561 u106 106)⟩,⟨⟨(R u78 Z472 78),(R (R Z5759 u62 62) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1919 u103 103),Z6939,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2946,(R (R Z5234 u29 29) u87 87)⟩,⟨⟨(R u78 Z799 78),Z5839,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z2230,(R Z7257 u31 31),Z2230,Z2230⟩,Z3375,(R (R Z5366 u26 26) u103 103)⟩,⟨⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z6162,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2469,(R Z7663 u110 110),Z2469,Z2469⟩,Z3809,(R (R Z5521 u29 29) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5550 u29 29) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1338,Z6274,Z1338,Z1338⟩,⟨Z2581,(R Z7717 u64 64),Z2581,Z2581⟩,Z3882⟩,⟨⟨(R u15 Z289 15),(R Z5695 u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R Z1760 u106 106),(R Z6658 u110 110),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2785 117),Z4624⟩,⟨⟨(R u4 Z566 4),(R Z5782 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u47 Z1995 47),(R (R Z7008 u31 31) u64 64),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z3040 121),(R (R Z5283 u62 62) u87 87)⟩,⟨⟨Z941,(R Z5868 u62 62),Z941,Z941⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7414 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3614,(R (R Z5394 u26 26) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5573 u29 29),Z88,Z88⟩,⟨Z1390,Z6358,Z1390,Z1390⟩,⟨Z2660,(R Z7833 u110 110),Z2660,Z2660⟩,(R (R Z4303 u26 26) u124 124)⟩,⟨⟨(R u4 Z353 4),(R Z5718 u103 103),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1822 4),(R Z6805 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2881 u64 64),Z4680⟩,⟨⟨(R u78 Z635 78),Z5801,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z2079 u103 103),(R Z7124 u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R (R Z3209 u94 94) u110 110),(R (R Z5308 u62 62) u87 87)⟩,⟨⟨(R u4 Z990 4),Z6030,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z2403 47),(R (R Z7457 u31 31) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3691,Z5446⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5660 u103 103) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1495 u94 94),Z6442,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2704,Z4496⟩,⟨⟨(R u65 Z421 65),(R (R Z5740 u103 103) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1860 68),(R Z6913 u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2921 57),(R (R Z5207 u26 26) u87 87)⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z5825 u124 124),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z2157,Z7194,Z2157,Z2157⟩,(R (R Z3313 u96 96) u124 124),(R (R Z5332 u26 26) u29 29)⟩,⟨⟨(R u30 (R u22 Z1081 22) 30),(R Z6100 u64 64),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z7577 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3763,Z5488⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5676,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u1 Z1663 1),Z6526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2747 117),(R Z4568 u106 106)⟩,⟨⟨(R u15 Z512 15),(R Z5764 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1939,Z6944,Z1939,Z1939⟩,(R u121 Z2977 121),(R Z5251 u87 87)⟩,⟨⟨(R u65 Z843 65),(R (R Z5850 u62 62) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2238 u111 111),(R Z7274 u110 110),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3413,(R (R (R Z5370 u26 26) u103 103) u124 124)⟩,⟨⟨(R u121 Z1265 121),Z6186,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2498,(R Z7674 u110 110),Z2498,Z2498⟩,Z3828,(R Z5525 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5558 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1349,Z6298,Z1349,Z1349⟩,⟨Z2601,(R Z7771 u31 31),Z2601,Z2601⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z5702 u124 124),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨(R Z1764 u106 106),Z6682,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2809 53),(R Z4644 u62 62)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5786 u62 62) u106 106) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2038,(R Z7021 u64 64),Z2038,Z2038⟩,(R Z3074 u64 64),(R Z5291 u87 87)⟩,⟨⟨Z967,(R (R Z5872 u62 62) u124 124),Z967,Z967⟩,⟨Z2320,Z7426,Z2320,Z2320⟩,Z3635,(R (R Z5400 u26 26) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5580 u29 29),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1401 32),Z6382,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2665,(R (R Z7851 u64 64) u110 110),Z2665,Z2665⟩,(R Z4312 u26 26)⟩,⟨⟨(R u68 Z367 68),(R Z5724 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1831 4),(R Z6825 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2899,(R Z4700 u124 124)⟩,⟨⟨(R u78 Z679 78),(R Z5809 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u57 Z2086 57),(R Z7151 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3244,(R (R Z5316 u26 26) u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6046,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z2407 47),Z7468,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3713,(R Z5460 u103 103)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5664 u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1499,Z6470,Z1499,Z1499⟩,(R Z2716 u124 124),(R Z4520 u103 103)⟩,⟨⟨(R u65 Z428 65),(R (R Z5747 u103 103) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u53 Z1874 53),(R Z6923 u31 31),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u121 Z2934 121),(R (R (R Z5225 u29 29) u87 87) u106 106)⟩,⟨⟨(R u15 Z716 15),(R Z5830 u62 62),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u47 Z2196 47),(R Z7201 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3339,(R (R (R Z5337 u26 26) u29 29) u124 124)⟩,⟨⟨(R u30 (R u22 Z1093 22) 30),Z6114,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R u47 Z2455 47),(R Z7634 u31 31),(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3780,(R Z5496 u124 124)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5680,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u65 Z1698 65),Z6602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2752 117),(R (R Z4580 u106 106) u124 124)⟩,⟨⟨Z543,(R Z5768 u106 106),Z543,Z543⟩,⟨Z1954,(R Z6970 u64 64),Z1954,Z1954⟩,(R u57 Z3000 57),(R (R Z5259 u87 87) u103 103)⟩,⟨⟨Z864,(R Z5854 u124 124),Z864,Z864⟩,⟨Z2242,Z7295,Z2242,Z2242⟩,Z3422,(R (R Z5376 u26 26) u106 106)⟩,⟨⟨(R u121 Z1274 121),Z6210,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2502 u110 110) u111 111),Z7680,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3854,(R Z5531 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5539 u29 29) u103 103) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1328,Z6238,Z1328,Z1328⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7701 u31 31) u110 110),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3862⟩,⟨⟨(R u65 Z219 65),(R Z5685 u62 62),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1718,(R Z6626 u64 64),Z1718,Z1718⟩,(R u53 Z2759 53),Z4599⟩,⟨⟨(R u4 Z551 4),(R Z5775 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1973,(R Z6981 u64 64),Z1973,Z1973⟩,(R u57 Z3012 57),(R (R Z5270 u87 87) u106 106)⟩,⟨⟨(R Z911 u86 86),(R (R Z5860 u62 62) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2264,(R Z7334 u31 31),Z2264,Z2264⟩,Z3505,(R (R Z5381 u26 26) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5564 u29 29) u62 62),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1375,Z6326,Z1375,Z1375⟩,⟨Z2611,(R Z7811 u64 64),Z2611,Z2611⟩,(R Z4252 u87 87)⟩,⟨⟨(R u4 Z340 4),(R (R Z5708 u103 103) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1799,Z6716,Z1799,Z1799⟩,(R u53 Z2822 53),(R Z4662 u124 124)⟩,⟨⟨(R u68 Z590 68),(R Z5793 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2068,(R Z7036 u64 64),Z2068,Z2068⟩,(R u121 (R u117 Z3142 117) 121),(R Z5299 u87 87)⟩,⟨⟨(R u4 Z976 4),Z5982,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2346 u110 110),Z7432,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3645,(R Z5414 u26 26)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5586 u29 29) u62 62),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6406,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,Z2677,(R Z4396 u29 29)⟩,⟨⟨(R u68 Z378 68),(R (R Z5730 u62 62) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1838 4),Z6902,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2905,(R Z4730 u62 62)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5817,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u121 Z2126 121),(R Z7179 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3261 u111 111),(R Z5321 u26 26)⟩,⟨⟨(R u68 Z1015 68),Z6070,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u47 Z2412 47),(R Z7479 u110 110),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3733,Z5477⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5669 u106 106) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z6489 u64 64),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,(R u117 Z2737 117),(R (R Z4548 u62 62) u103 103)⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z5755 u106 106),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u117 Z1907 117),Z6935,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2943 121),(R (R Z5231 u29 29) u87 87)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5836 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2223,Z7241,Z2223,Z2223⟩,Z3355,(R Z5355 u26 26)⟩,⟨⟨(R u32 Z1191 32),Z6146,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u47 Z2463 47),(R (R Z7656 u31 31) u110 110),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3801,(R Z5504 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5544 u29 29) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1335 u94 94),Z6262,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3875⟩,⟨⟨(R u78 Z269 78),(R Z5691 u62 62),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1736,Z6646,Z1736,Z1736⟩,(R u117 Z2781 117),(R Z4612 u124 124)⟩,⟨⟨(R u4 Z561 4),(R Z5779 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u47 Z1982 47),(R Z6991 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z3037 121),(R (R (R Z5275 u62 62) u87 87) u106 106)⟩,⟨⟨Z917,Z5865,Z917,Z917⟩,⟨(R (R Z2289 u106 106) u124 124),Z7399,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3543,(R Z5390 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5569 u29 29) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1386,(R Z6346 u64 64),Z1386,Z1386⟩,⟨Z2635,(R Z7822 u64 64),Z2635,Z2635⟩,(R Z4290 u26 26)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1816 u103 103),Z6782,(R Z1816 u103 103),(R Z1816 u103 103)⟩,Z2859,Z4670⟩,⟨⟨(R u78 Z632 78),Z5798,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z2076,(R Z7117 u64 64),Z2076,Z2076⟩,(R Z3206 u94 94),(R Z5303 u87 87)⟩,⟨⟨(R u4 Z986 4),(R Z6014 u110 110),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2359,(R Z7453 u31 31),Z2359,Z2359⟩,Z3671,(R Z5425 u29 29)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5657 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6426,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2693,Z4488⟩,⟨⟨(R u1 Z392 1),(R Z5737 u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1854 68),Z6910,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2909,(R (R Z5200 u26 26) u87 87)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z5822,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z2149,Z7190,Z2149,Z2149⟩,Z3298,(R Z5326 u26 26)⟩,⟨⟨(R u117 Z1067 117),(R Z6086 u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R Z7508 u110 110),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3749,Z5482⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5673,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z6510,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,(R u117 Z2742 117),(R Z4563 u106 106)⟩,⟨⟨(R u78 Z478 78),(R Z5761 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1924,Z6940,Z1924,Z1924⟩,(R u57 Z2948 57),(R (R Z5248 u87 87) u106 106)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5843,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z2235,(R Z7259 u31 31),Z2235,Z2235⟩,Z3376,(R (R Z5367 u26 26) u103 103)⟩,⟨⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z6170,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2472,(R Z7666 u64 64),Z2472,Z2472⟩,Z3823,(R (R Z5522 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5552 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1339 u94 94),(R Z6278 u110 110),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2582,(R Z7723 u110 110),Z2582,Z2582⟩,Z3883⟩,⟨⟨(R u15 Z301 15),Z5697,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1761,Z6666,Z1761,Z1761⟩,(R u117 Z2787 117),Z4632⟩,⟨⟨(R u68 Z574 68),(R (R Z5783 u106 106) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2030,(R Z7015 u64 64),Z2030,Z2030⟩,(R u121 Z3041 121),(R Z5286 u87 87)⟩,⟨⟨Z947,(R (R Z5869 u62 62) u124 124),Z947,Z947⟩,⟨(R Z2293 u124 124),(R Z7422 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3617,(R Z5396 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5575 u29 29) u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1391,Z6370,Z1391,Z1391⟩,⟨Z2661,(R Z7836 u64 64),Z2661,Z2661⟩,(R (R Z4306 u26 26) u62 62)⟩,⟨⟨(R u68 Z361 68),(R Z5720 u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1825 4),Z6818,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2883 u64 64),(R Z4683 u124 124)⟩,⟨⟨Z644,Z5802,Z644,Z644⟩,⟨(R Z2080 u103 103),(R Z7137 u31 31),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z3211,(R Z5309 u87 87)⟩,⟨⟨(R u68 Z999 68),Z6034,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z2404 47),(R Z7459 u31 31),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3696,Z5447⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5661 u62 62) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1496 u94 94),Z6450,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R Z2713 u124 124),(R Z4504 u124 124)⟩,⟨⟨(R u65 Z422 65),(R (R Z5741 u62 62) u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1862 68),Z6915,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2930 121),(R (R Z5220 u62 62) u87 87)⟩,⟨⟨(R u15 Z710 15),(R Z5826 u62 62),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2162,Z7197,Z2162,Z2162⟩,(R (R Z3315 u96 96) u124 124),(R (R Z5333 u26 26) u29 29)⟩,⟨⟨(R u30 (R u22 Z1087 22) 30),Z6102,(R u30 (R u22 Z1087 22) 30),(R u30 (R u22 Z1087 22) 30)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R Z7579 u31 31),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3775,Z5490⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5677 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u65 Z1689 65),(R Z6530 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2748 117),(R Z4572 u106 106)⟩,⟨⟨Z517,(R (R Z5765 u106 106) u124 124),Z517,Z517⟩,⟨Z1942,(R Z6945 u64 64),Z1942,Z1942⟩,(R u121 Z2979 121),(R (R Z5256 u62 62) u87 87)⟩,⟨⟨(R u65 Z849 65),(R Z5851 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2239,(R Z7283 u110 110),Z2239,Z2239⟩,Z3415,(R (R Z5372 u26 26) u103 103)⟩,⟨⟨(R u121 Z1268 121),Z6190,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2499,Z7676,Z2499,Z2499⟩,Z3829,(R Z5526 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5559 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1368,Z6302,Z1368,Z1368⟩,⟨Z2602,(R (R Z7772 u31 31) u110 110),Z2602,Z2602⟩,(R (R Z4216 u87 87) u106 106)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z5704,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1765,(R Z6686 u64 64),Z1765,Z1765⟩,(R u53 Z2810 53),Z4652⟩,⟨⟨(R u68 Z583 68),(R (R Z5787 u106 106) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2044,Z7025,Z2044,Z2044⟩,(R Z3075 u64 64),(R Z5292 u87 87)⟩,⟨⟨(R Z968 u87 87),Z5954,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2339,Z7427,Z2339,Z2339⟩,Z3637,(R (R Z5401 u26 26) u62 62)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5582 u29 29) u62 62),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1413 32),(R Z6386 u110 110),(R u32 Z1413 32),(R u32 Z1413 32)⟩,Z2666,Z4344⟩,⟨⟨(R u68 Z371 68),(R Z5725 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u4 Z1833 4),Z6827,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2901,(R Z4704 u62 62)⟩,⟨⟨(R u78 Z680 78),(R Z5811 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u57 Z2089 57),(R Z7166 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3246,(R (R Z5317 u26 26) u106 106)⟩,⟨⟨(R u68 Z1008 68),Z6050,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z7473 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3725,(R (R Z5462 u62 62) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5665 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1592,Z6474,Z1592,Z1592⟩,(R Z2717 u124 124),(R Z4528 u103 103)⟩,⟨⟨(R u65 Z430 65),(R (R Z5748 u62 62) u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1879 53),Z6927,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2936 121),(R (R Z5226 u29 29) u87 87)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z5832 u124 124),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨Z2198,Z7227,Z2198,Z2198⟩,Z3341,(R (R (R Z5338 u26 26) u29 29) u62 62)⟩,⟨⟨(R Z1151 u31 31),Z6118,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u47 Z2456 47),Z7638,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3782,(R Z5497 u62 62)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5681,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u65 Z1700 65),Z6606,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2753,(R (R Z4584 u62 62) u106 106)⟩,⟨⟨(R Z544 u79 79),(R Z5769 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1963,Z6971,Z1963,Z1963⟩,(R u57 Z3001 57),(R (R Z5264 u87 87) u103 103)⟩,⟨⟨(R Z888 u26 26),(R Z5855 u62 62),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2243,(R Z7298 u31 31),Z2243,Z2243⟩,Z3424,(R (R Z5377 u26 26) u106 106)⟩,⟨⟨(R u121 Z1276 121),Z6214,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7681 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3858,(R (R Z5535 u29 29) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5540 u29 29) u62 62) u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1329,Z6245,Z1329,Z1329⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7704 u31 31) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3864⟩,⟨⟨Z228,Z5686,Z228,Z228⟩,⟨Z1729,Z6630,Z1729,Z1729⟩,(R u53 (R u22 Z2760 22) 53),Z4600⟩,⟨⟨(R u4 Z555 4),(R (R Z5776 u106 106) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1974 u110 110),(R Z6983 u31 31),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u57 Z3013 57),(R (R Z5272 u87 87) u106 106)⟩,⟨⟨(R Z913 u86 86),(R Z5861 u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2268,Z7337,Z2268,Z2268⟩,Z3536,(R Z5383 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5566 u29 29),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1379,Z6330,Z1379,Z1379⟩,⟨Z2613,(R (R Z7814 u64 64) u110 110),Z2613,Z2613⟩,(R (R Z4270 u26 26) u103 103)⟩,⟨⟨(R u4 Z341 4),(R (R Z5710 u103 103) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1813 u103 103),(R Z6730 u64 64),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u117 Z2833 117),(R Z4664 u124 124)⟩,⟨⟨(R u68 Z592 68),(R Z5794 u62 62),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2070,Z7070,Z2070,Z2070⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5300 u87 87) u124 124)⟩,⟨⟨(R u4 Z978 4),Z5998,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2349,(R Z7433 u64 64),Z2349,Z2349⟩,Z3647,(R (R (R Z5415 u26 26) u62 62) u124 124)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5653 u103 103) u106 106),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z6414 u31 31),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2683,(R (R Z4414 u29 29) u62 62)⟩,⟨⟨(R u68 Z379 68),(R Z5731 u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u68 Z1848 68),Z6905,(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2906,(R Z4732 u62 62)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z5819,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u121 Z2128 121),Z7183,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3263 u111 111),(R Z5323 u26 26)⟩,⟨⟨(R u68 Z1016 68),Z6074,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u47 Z2413 47),(R Z7482 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3735,(R Z5478 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5670 u62 62) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6490 u64 64),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u117 Z2738 117),(R Z4552 u103 103)⟩,⟨⟨(R Z462 u14 14),(R Z5756 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u117 Z1914 117),(R Z6937 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2944 121),(R (R (R Z5232 u29 29) u87 87) u124 124)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5837 u62 62),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2224,Z7243,Z2224,Z2224⟩,Z3359,(R Z5359 u26 26)⟩,⟨⟨(R u32 (R u22 Z1197 22) 32),Z6150,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2465,(R (R Z7659 u31 31) u64 64),Z2465,Z2465⟩,Z3803,Z5505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5547 u29 29) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1336 u94 94),Z6266,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2560,Z7712,Z2560,Z2560⟩,Z3880⟩,⟨⟨(R Z277 u86 86),Z5693,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1744,(R Z6650 u64 64),Z1744,Z1744⟩,(R u117 Z2782 117),(R Z4616 u62 62)⟩,⟨⟨(R u4 Z563 4),(R (R Z5780 u106 106) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1984,(R Z7001 u31 31),Z1984,Z1984⟩,(R u121 Z3038 121),(R (R Z5276 u87 87) u106 106)⟩,⟨⟨Z924,(R (R Z5866 u62 62) u124 124),Z924,Z924⟩,⟨(R Z2290 u106 106),(R Z7402 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3585,(R Z5391 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5570 u29 29) u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1387,Z6350,Z1387,Z1387⟩,⟨Z2649,(R Z7823 u110 110),Z2649,Z2649⟩,(R Z4298 u26 26)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5715 u62 62) u103 103) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1817 u103 103),(R Z6784 u31 31),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2878,Z4672⟩,⟨⟨(R u78 Z633 78),(R Z5799 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z2077 u103 103),Z7120,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R (R Z3207 u94 94) u110 110),(R (R Z5304 u87 87) u124 124)⟩,⟨⟨(R u4 Z987 4),Z6022,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2370 u14 14),(R Z7455 u31 31),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3675,(R (R Z5429 u29 29) u62 62)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5658 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1485,Z6430,Z1485,Z1485⟩,Z2698,Z4489⟩,⟨⟨(R u65 Z415 65),(R Z5738 u103 103),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1857 68),Z6911,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2910,(R (R Z5201 u26 26) u87 87)⟩,⟨⟨(R u15 Z706 15),Z5823,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2151,Z7191,Z2151,Z2151⟩,Z3304,(R (R (R Z5329 u26 26) u29 29) u103 103)⟩,⟨⟨(R u117 Z1069 117),Z6094,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 (R u15 Z2417 15) 47),Z7510,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3756,Z5484⟩⟩,⟨⟨⟨Z175,Z5674,Z175,Z175⟩,⟨(R u32 Z1623 32),Z6514,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u117 Z2744 117),(R Z4564 u106 106)⟩,⟨⟨(R Z490 u106 106),(R Z5762 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1935,Z6941,Z1935,Z1935⟩,(R u57 Z2949 57),(R Z5249 u87 87)⟩,⟨⟨(R u1 Z814 1),(R Z5845 u62 62),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2236 u111 111),(R (R Z7264 u31 31) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3380,(R (R Z5368 u26 26) u103 103)⟩,⟨⟨(R (R Z1233 u87 87) u96 96),Z6174,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R Z2480 u64 64),Z7667,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3826,(R Z5523 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5555 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1340 u94 94),Z6286,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2585,(R Z7726 u64 64),Z2585,Z2585⟩,Z3884⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z5698,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R Z1762 u106 106),(R Z6670 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2807 53),Z4636⟩,⟨⟨(R u68 Z577 68),(R (R Z5784 u62 62) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z2032,Z7016,Z2032,Z2032⟩,Z3072,(R Z5288 u87 87)⟩,⟨⟨(R Z964 u87 87),(R Z5870 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7423,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3619,(R Z5397 u26 26)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5576 u29 29),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1393,Z6374,Z1393,Z1393⟩,⟨Z2662,(R (R Z7839 u64 64) u110 110),Z2662,Z2662⟩,(R (R Z4308 u26 26) u62 62)⟩,⟨⟨(R u68 Z365 68),(R (R Z5722 u103 103) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u4 Z1827 4),Z6821,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2885 u64 64),(R Z4688 u62 62)⟩,⟨⟨Z645,(R Z5804 u124 124),Z645,Z645⟩,⟨(R Z2081 u103 103),(R Z7140 u31 31),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R (R Z3233 u31 31) u64 64),(R (R (R Z5310 u62 62) u87 87) u124 124)⟩,⟨⟨(R u68 Z1002 68),Z6038,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R (R Z7460 u31 31) u64 64),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3708,(R Z5455 u103 103)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5662 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1497 u94 94),Z6462,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2714 u124 124),(R Z4508 u62 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z5744 u103 103) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1863 68),(R Z6916 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2932 121),(R (R Z5223 u29 29) u87 87)⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z5827,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z2189,(R Z7198 u110 110),Z2189,Z2189⟩,(R (R Z3316 u96 96) u124 124),(R (R Z5334 u26 26) u29 29)⟩,⟨⟨(R u22 Z1088 22),Z6106,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u47 (R u15 Z2421 15) 47),Z7583,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3776,(R Z5492 u62 62)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5678 u62 62),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u65 Z1692 65),(R Z6570 u31 31),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2750 117),(R Z4576 u106 106)⟩,⟨⟨(R Z540 u79 79),(R (R Z5766 u62 62) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1945,(R Z6958 u64 64),Z1945,Z1945⟩,(R u121 Z2981 121),(R Z5257 u87 87)⟩,⟨⟨(R u65 Z851 65),(R Z5852 u62 62),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2240 u111 111),Z7285,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3417,(R (R Z5374 u26 26) u106 106)⟩,⟨⟨(R u121 Z1270 121),Z6202,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2500,(R Z7677 u64 64),Z2500,Z2500⟩,Z3830,(R Z5528 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5561 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1372,Z6306,Z1372,Z1372⟩,⟨Z2607,(R (R Z7775 u31 31) u64 64),Z2607,Z2607⟩,(R Z4238 u87 87)⟩,⟨⟨Z334,(R (R Z5705 u62 62) u124 124),Z334,Z334⟩,⟨Z1782,(R Z6694 u110 110),Z1782,Z1782⟩,(R u53 Z2817 53),Z4656⟩,⟨⟨(R u68 Z586 68),(R (R Z5788 u62 62) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2052,(R Z7026 u64 64),Z2052,Z2052⟩,(R u57 (R u53 Z3116 53) 57),(R Z5294 u87 87)⟩,⟨⟨(R Z969 u87 87),Z5962,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7428,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3639,(R Z5402 u26 26)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5583 u29 29),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1418 u26 26),Z6394,(R Z1418 u26 26),(R Z1418 u26 26)⟩,Z2667,(R Z4364 u62 62)⟩,⟨⟨(R u68 Z372 68),(R Z5726 u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1834 4),(R Z6828 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2902,Z4706⟩,⟨⟨(R u78 Z683 78),(R Z5812 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u121 Z2121 121),(R (R Z7169 u64 64) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3258 u111 111),(R Z5318 u26 26)⟩,⟨⟨(R u68 Z1010 68),Z6053,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u47 Z2409 47),Z7474,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3726,(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5666 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6477 u110 110),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,(R Z2718 u124 124),(R Z4536 u103 103)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5750 u62 62) u103 103) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u53 Z1885 53),(R Z6928 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z2937 121),(R (R Z5227 u29 29) u87 87)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z5833 u62 62),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u47 Z2207 47),(R Z7229 u31 31),(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3351,(R (R Z5339 u26 26) u29 29)⟩,⟨⟨(R Z1153 u31 31),Z6122,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u47 Z2458 47),(R Z7639 u110 110),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3784,Z5498⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5682,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u65 Z1703 65),Z6610,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u53 Z2754 53),(R Z4588 u106 106)⟩,⟨⟨(R Z545 u79 79),(R (R Z5772 u62 62) u106 106),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1966,(R Z6973 u31 31),Z1966,Z1966⟩,(R u57 Z3002 57),(R (R (R Z5266 u62 62) u87 87) u103 103)⟩,⟨⟨Z892,Z5856,Z892,Z892⟩,⟨Z2245,Z7302,Z2245,Z2245⟩,Z3430,(R (R Z5378 u26 26) u106 106)⟩,⟨⟨(R u121 Z1277 121),(R Z6218 u110 110),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7683 u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3859,(R (R Z5536 u29 29) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19384 ok19384)
