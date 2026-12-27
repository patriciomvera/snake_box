import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s28458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 139652607492186) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980235) (lf 972855591482097678) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 7969849205141493235732) (lf 1941613) (lf 1941613))) (node (node (lf 1646745) (lf 837764097616855084) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 9371981911925203976236) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948497) (lf 1022418281220735008) (lf 16174948497) (lf 16174948497)) (node (lf 2056371) (lf 1044936279357587488) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 1144026463994478599) (lf 10134659219) (lf 10134659219)) (node (lf 3825623079) (lf 1008905279289163828) (lf 3825623079) (lf 3825623079)) (node (lf 1008925627905540248) (lf 1022435875017654328) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2040033) (lf 7969840217733447778360) (lf 2040033) (lf 2040033))) (node (node (lf 14832378011) (lf 131952938975276) (lf 14832378011) (lf 14832378011)) (node (lf 12819308721) (lf 1035951066443415636) (lf 12819308721) (lf 12819308721)) (node (lf 123709890961569) (lf 7674566187574735667212) (lf 123709890961569) (lf 123709890961569)) (lf 3227961))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 6862972516317008347180) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301381) (lf 1130517865612050452) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 7674584207470803320854) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476885643) (lf 95666572001326) (lf 11476885643) (lf 11476885643)) (node (lf 91882494582086001678942224) (lf 1116988373153251374) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 1022435873407041568) (lf 14698569875) (lf 14698569875)) (node (lf 974935) (lf 127558114082848) (lf 974935) (lf 974935))) (node (node (lf 10268876947) (lf 139646903238740) (lf 10268876947) (lf 10268876947)) (node (lf 11511308765289616048152) (lf 8043744288718243676218) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 121510733439179) (lf 127558584074300) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 990896384243122236) (lf 3326217) (lf 3326217))) (node (node (lf 14832607373) (lf 112162266251316) (lf 14832607373) (lf 14832607373)) (node (lf 14161584323) (lf 9372062999808240975958) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594628) (lf 990910674673270796) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342661))) (node (node (node (lf 1613957) (lf 11678031918) (lf 1613957) (lf 1613957)) (node (lf 6862972516324592599178) (lf 9371783753541599313964) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966988999) (lf 1022425977131155478) (lf 14966988999) (lf 14966988999)) (node (lf 1657386792662171696) (lf 990896381692985366) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1215980696489771014) (lf 981883683739484212) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 434227) (lf 9371981913024715604014) (lf 434227) (lf 434227)) (node (lf 103367511432038939215151126) (lf 124809335046180) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130745) (lf 8191327236412815376420) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 9372062984415078187066) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 127558584139844) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 1044949475510583358) (lf 3162391) (lf 3162391))) (node (node (lf 15100813465) (lf 131953878499386) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504384708614) (lf 1144046255204073572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465800) (lf 990883187016384526) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3178841))) (node (node (node (lf 335897) (lf 1089636) (lf 335897) (lf 335897)) (node (lf 130303739076749) (lf 963864884968865836) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1022424877887946778) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 7010501426313609642016) (lf 974931) (lf 974931))) (node (node (lf 5436219409) (lf 1144016568389681157) (lf 5436219409) (lf 5436219409)) (node (lf 11363464596172608782356) (lf 1008905279020630068) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1777753) (lf 1022420481317765168) (lf 1777753) (lf 1777753)) (node (lf 25502253116) (lf 999920074696146982) (lf 25502253116) (lf 25502253116))) (node (node (lf 1269787) (lf 1117019160485757030) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 8486511192379956658252) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 1130525566756962392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309861) (lf 999920078051590232) (lf 3309861) (lf 3309861))) (node (node (lf 99517413531813) (lf 15435874388) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512069) (lf 1022431474018287628) (lf 13490512069) (lf 13490512069)) (node (lf 13355938164704931299370) (lf 6051252713483388846100) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3375461)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 136354475212896) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1022399588717477908) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 990910675210141716) (lf 7584194605) (lf 7584194605))) (node (node (lf 1006739467) (lf 981879285827190828) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904783) (lf 8264952088618760306734) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556881) (lf 1130506871300915232) (lf 123709085556881) (lf 123709085556881)) (node (lf 9224480056518695862450) (lf 990895282852429856) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403111059) (lf 119855827861588) (lf 10403111059) (lf 10403111059)) (node (lf 7986470969) (lf 1035926877187637300) (lf 7986470969) (lf 7986470969)) (node (lf 1117015867454455960) (lf 1130525564609478712) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195139) (lf 990899682509619256) (lf 3195139) (lf 3195139))) (node (node (lf 12684845197) (lf 102266258800686) (lf 12684845197) (lf 12684845197)) (node (lf 1564833) (lf 139646433263700) (lf 1564833) (lf 1564833)) (node (lf 123709622460577) (lf 8191093036038052151308) (lf 123709622460577) (lf 123709622460577)) (lf 3391803))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 7896017206044386557996) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 1130525562193559572) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735087) (lf 990883187553255446) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217707533) (lf 1008901982968873006) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 9150548926545760272430) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1022439171941974048) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 6936804524210208047140) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 117656804687958) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 8265123232001670463546) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 972881979761164350) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 8191246184813662093372) (lf 3260685) (lf 3260685))) (node (node (lf 990895282853200012) (lf 123157382692916) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 55530505150531) (lf 9371954915616207143002) (lf 55530505150531) (lf 55530505150531)) (node (lf 13208400242012121219142) (lf 8191029986742780477454) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260743))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 8265060173910305767468) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040730767) (lf 1022435872735952918) (lf 16040730767) (lf 16040730767)) (node (lf 16175194289) (lf 8191291199919214952470) (lf 16175194289) (lf 16175194289))) (node (node (lf 11745222795) (lf 1035926877187244039) (lf 11745222795) (lf 11745222795)) (node (lf 12550840499) (lf 7896044232040197341236) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1022418281623388198) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712016089) (lf 990888686185218086) (lf 16712016089) (lf 16712016089))) (node (node (lf 5972959257) (lf 123152013983751) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 112156897607756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145255452758) (lf 1022439174492110918) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3162395) (lf 127558114328638) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 117661435084876) (lf 11476967587) (lf 11476967587)) (node (lf 14430036163) (lf 1022399588180606988) (lf 14430036163) (lf 14430036163)) (node (lf 9150666052579047833768) (lf 8191147080333092323342) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359067))) (node (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 9371909854331165917228) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192721) (lf 1130522264061280282) (lf 62128917192721) (lf 62128917192721)) (node (lf 1666396739890462770) (lf 7010510433512864399392) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 1116991671688134708) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769429) (lf 1022431476434206768) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563640414) (lf 1044936280431329328) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1270064576834265106) (lf 1144046255808168048) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 1144026463994675276) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 15571116252) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457327)) (node (node (lf 810742502000967812) (lf 119861129461846) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14027399365) (lf 1022439170599796748) (lf 14027399365) (lf 14027399365)) (node (lf 1941707) (lf 7674566191972782178324) (lf 1941707) (lf 1941707)) (lf 3506533)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 11342766245) (lf 16643981412) (lf 11342766245) (lf 11342766245)) (node (lf 12249124497688531386436) (lf 1022408384810631188) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893005) (lf 7674539171474529533974) (lf 893005) (lf 893005))) (node (node (lf 5033385995) (lf 1080958476085460999) (lf 5033385995) (lf 5033385995)) (node (lf 8781505959783715651750) (lf 918829987132964910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 882793494539173920) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 7969849211738563002400) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 123154362794068) (lf 14161240211) (lf 14161240211)) (node (lf 4228177943) (lf 918836584202731578) (lf 4228177943) (lf 4228177943)) (node (lf 52232909840411) (lf 1022424880169648188) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 8191291218610912624696) (lf 3514795) (lf 3514795))) (node (node (lf 12684894357) (lf 119858445107246) (lf 12684894357) (lf 12684894357)) (node (lf 1548449) (lf 981902373222563926) (lf 1548449) (lf 1548449)) (node (lf 1859683) (lf 7674638245168773726220) (lf 1859683) (lf 1859683)) (lf 3195197))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8855247897879028072492) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132676) (lf 1130491477466808342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 7674674279463350894614) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270329483268) (lf 1116988374160179246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686383) (lf 8855419035764380090414) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522401300) (lf 1022408385884373028) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2039929) (lf 1044936279626022948) (lf 2039929) (lf 2039929))) (node (node (lf 963853893275631750) (lf 1117010364392734806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 1008908577824047162) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 138003474792510) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 990910677894496316) (lf 3211535) (lf 3211535))) (node (node (lf 158331889188880) (lf 139650057355316) (lf 158331889188880) (lf 158331889188880)) (node (lf 97926681079912863791333380) (lf 1035951066443448416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 6125039686479826386958) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244369))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 981879282807242796) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040648847) (lf 1130525562327777302) (lf 16040648847) (lf 16040648847)) (node (lf 16175177937) (lf 127558114000918) (lf 16175177937) (lf 16175177937))) (node (node (lf 2214731791) (lf 1144013270459334708) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 9371783757939645825076) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1022425978204897318) (lf 119311441649815) (lf 119311441649815)) (node (lf 9187586568371679461560) (lf 1044936279760240678) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12416393367) (lf 1144037459580928096) (lf 12416393367) (lf 12416393367)) (node (lf 4094124077) (lf 8043744298613848326220) (lf 4094124077) (lf 4094124077)) (node (lf 140202833862871) (lf 124809335406672) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178785) (lf 1044953873959813188) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 126457528238156) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 1022407284762116108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 990906276760911886) (lf 893003) (lf 893003)) (lf 3490139))) (node (node (node (lf 1187973) (lf 17046683653) (lf 1187973) (lf 1187973)) (node (lf 34637904994343) (lf 8855419034664868462636) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027432137) (lf 127558583795738) (lf 14027432137) (lf 14027432137)) (node (lf 2007251) (lf 7674638256163890004000) (lf 2007251) (lf 2007251))) (node (node (lf 14027202705) (lf 1008918475777507404) (lf 14027202705) (lf 14027202705)) (node (lf 103915996881045) (lf 963869283015376948) (lf 103915996881045) (lf 103915996881045)) (node (lf 103971162662587912732344344) (lf 1022439173015715888) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14093884494345342271550) (lf 7969849220534656024624) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 12550627467) (lf 98967589650476) (lf 12550627467) (lf 12550627467)) (node (lf 8523341871) (lf 9372062994310682837068) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 5903597691702104670220) (lf 123710025212065) (lf 123710025212065)) (lf 3244337)) (node (node (lf 6912532515) (lf 131955757547606) (lf 6912532515) (lf 6912532515)) (node (lf 15638077641) (lf 720654012348891150) (lf 15638077641) (lf 15638077641)) (node (lf 1958091) (lf 7674584206371291693076) (lf 1958091) (lf 1958091)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 139653412798566) (lf 11879653541) (lf 11879653541)) (node (lf 12249124497688531337228) (lf 1022421578950361108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906480301) (lf 7674566193072293806102) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624254603) (lf 1144008872412823596) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 963865983540953134) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 936836690067718176) (lf 14698602707) (lf 14698602707)) (node (lf 8523800663) (lf 990906277968871456) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 131950321729620) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544167936022) (lf 9371864826031473524794) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1558297154224209946) (lf 1130522266342981692) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 127558114279480) (lf 3211529) (lf 3211529))) (node (node (lf 14832607393) (lf 131953073193006) (lf 14832607393) (lf 14832607393)) (node (lf 1450145) (lf 8855446079352376918102) (lf 1450145) (lf 1450145)) (node (lf 811043) (lf 7674692288364302270476) (lf 811043) (lf 811043)) (lf 3547567))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 7896044227642150830124) (lf 12550791339) (lf 12550791339)) (node (lf 8707854107422429315212) (lf 1022420479572934678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718383) (lf 7305757412386998288406) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758505101) (lf 837768495663366196) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 9371954891426951331886) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 1022421580024102948) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693419988264353848) (lf 990896382632509476) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1677910037) (lf 1008926172358901850) (lf 1677910037) (lf 1677910037)) (node (lf 11584834534455803985946) (lf 1035930175722520634) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832853197) (lf 1022431477776384068) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 1044943977952362558) (lf 3227925) (lf 3227925))) (node (node (lf 1297089471455625232) (lf 119859250413626) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112163408068740) (lf 9371981940512506298464) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803303) (lf 1044923084009897998) (lf 136905372803303) (lf 136905372803303)) (lf 3391829))) (node (node (node (lf 204807) (lf 14630838362) (lf 204807) (lf 204807)) (node (lf 130304007577765) (lf 1116987273641623596) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074081079438) (lf 1022408385213284378) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132506789224625) (lf 7010555466210603302938) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288473613) (lf 981886982274367546) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 918833286741590068) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571222) (lf 1022439172344627238) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3113068) (lf 990896382766727206) (lf 3113068) (lf 3113068))) (node (node (lf 14563877013) (lf 126452897726564) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 9371909871923351961676) (lf 12685107373) (lf 12685107373)) (node (lf 17114587355) (lf 127558584238160) (lf 17114587355) (lf 17114587355)) (node (lf 3326241) (lf 990910679236673616) (lf 3326241) (lf 3326241))) (node (node (lf 55528894341157) (lf 14362001492) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022420478901846028) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 127558113935374) (lf 909355) (lf 909355)) (lf 3408225))) (node (node (node (lf 1253521) (lf 783720902088310828) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169894) (lf 1035922479141126188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 1130494776672829472) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 7674674284960909033504) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 1080976069815566412) (lf 1812111379) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 8265123228703135580212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 882806688678707256) (lf 136904298930391) (lf 136904298930391)) (node (lf 2089209) (lf 990910677089189936) (lf 2089209) (lf 2089209))) (node (node (lf 120409073868939) (lf 117659287601196) (lf 120409073868939) (lf 120409073868939)) (node (lf 140200551866543) (lf 1008926169741606996) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025113761) (lf 7674521151578461880332) (lf 123710025113761) (lf 123710025113761)) (lf 3424565)) (node (node (lf 783718705347707014) (lf 14630551642) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107537483) (lf 1022420479036063758) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 990893083023835156) (lf 2056395) (lf 2056395)) (lf 3457387))))) (node (node (node (node (node (lf 90119) (lf 3457393) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 15033204832) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 1022435872199081998) (lf 1663171) (lf 1663171)) (node (lf 7584194661) (lf 990896381558767636) (lf 7584194661) (lf 7584194661))) (node (node (lf 1646761) (lf 918828887084204039) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9372026947921477763116) (lf 131403519221903) (lf 131403519221903)) (node (lf 123709085556937) (lf 1130504672277626912) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 7010609512704666730528) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1144026464598868044) (lf 10403094675) (lf 10403094675)) (node (lf 3825623063) (lf 8486511179185817124916) (lf 3825623063) (lf 3825623063)) (node (lf 1117015867454570648) (lf 120958627897400) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1974497) (lf 990895284463042616) (lf 1974497) (lf 1974497))) (node (node (lf 10403094669) (lf 136350985551916) (lf 10403094669) (lf 10403094669)) (node (lf 12819308705) (lf 1080987063388209236) (lf 12819308705) (lf 12819308705)) (node (lf 15101305041) (lf 990879888347234316) (lf 15101305041) (lf 15101305041)) (lf 3277113))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 7895990184446622285868) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323589) (lf 1022435872601735188) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584210991) (lf 8191093041535610290198) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 963865986695086126) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795126800) (lf 1144009971320127534) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981902380672499858) (lf 1130522264463933472) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114800375) (lf 7969786163542802956324) (lf 17114800375) (lf 17114800375))) (node (node (lf 12147925139) (lf 139647037456468) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 8265105217603160948794) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439131) (lf 1022424880303865918) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178765) (lf 1044939579771568188) (lf 3178765) (lf 3178765))) (node (node (lf 846764701211852940) (lf 12080283700) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161600707) (lf 1008926170010091610) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750594596) (lf 999920072951316492) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3162439))) (node (node (node (lf 1105927) (lf 11678048302) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 918828887621337132) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 1022431474689376278) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510795824) (lf 990899680227917846) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961448974183116652550) (lf 1008905279020367879) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 9372026949020989390894) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 1022439172210409508) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114409) (lf 999920074561929252) (lf 16712114409) (lf 16712114409))) (node (node (lf 3825410069) (lf 1117012563281772634) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 963882476215369804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 1022431477910601798) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 990910678028714046) (lf 3211543) (lf 3211543))) (node (node (lf 1335331) (lf 136351925076026) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 1144050653250650212) (lf 13490512067) (lf 13490512067)) (node (lf 1117024664621465768) (lf 6936768483318561112078) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3211609))) (node (node (node (lf 598041) (lf 15435874311) (lf 598041) (lf 598041)) (node (lf 6936768500368374268044) (lf 8486466138791496826924) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192781) (lf 1022431474957811738) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 7674584212968361459744) (lf 974899) (lf 974899))) (node (node (lf 9731956877) (lf 1144016568860000314) (lf 9731956877) (lf 9731956877)) (node (lf 11363464594523139899412) (lf 98962758074420) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 53332287348821) (lf 1022421580829409328) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 127558114132006) (lf 2089087) (lf 2089087))) (node (node (lf 50031738707987) (lf 1144040758115811430) (lf 50031738707987) (lf 50031738707987)) (node (lf 1548469) (lf 8855446073854818779212) (lf 1548469) (lf 1548469)) (node (lf 53332690018337) (lf 127558584303704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457325) (lf 127558114541656) (lf 3457325) (lf 3457325))) (node (node (lf 6641602578041397330052) (lf 16107044948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 1130517865075179532) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 6789122476433113088020) (lf 1958125) (lf 1958125)) (lf 3391845)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 139653010145376) (lf 3288670245) (lf 3288670245)) (node (lf 14698504331) (lf 1022405086275698708) (lf 14698504331) (lf 14698504331)) (node (lf 893029) (lf 8191327227616722354196) (lf 893029) (lf 893029))) (node (node (lf 1812045835) (lf 1008900880973791239) (lf 1812045835) (lf 1812045835)) (node (lf 105015105872015) (lf 9371756733043346669614) (lf 105015105872015) (lf 105015105872015)) (node (lf 8855446076609772716176) (lf 855771896774901792) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16712114357) (lf 8191201133424225517600) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 123151745449989) (lf 12013723795) (lf 12013723795)) (node (lf 3825524759) (lf 9150620987438333214772) (lf 3825524759) (lf 3825524759)) (node (lf 1794139) (lf 127558584041528) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1044942878038065208) (lf 3227907) (lf 3227907))) (node (node (lf 14832328845) (lf 112161863598126) (lf 14832328845) (lf 14832328845)) (node (lf 12685090993) (lf 1144046255204073556) (lf 12685090993) (lf 12685090993)) (node (lf 15101272225) (lf 7305658327697637818380) (lf 15101272225) (lf 15101272225)) (lf 3440955))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 8264952087519248678956) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 127558583746580) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 8191102048734865047574) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887652990688889487364) (lf 1008901983103090734) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030849709) (lf 8265123225404600696878) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522516036) (lf 1130525562998865952) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783959) (lf 7674674287159932289060) (lf 17114783959) (lf 17114783959))) (node (node (lf 5838659603) (lf 1035945571099918422) (lf 5838659603) (lf 5838659603)) (node (lf 16711622809) (lf 981886980059775034) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 1022435875420307518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7969930291925018607676) (lf 3293453) (lf 3293453))) (node (node (lf 990895282450497676) (lf 12080414772) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55531042054213) (lf 1035947767908565082) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 6125012664882062114830) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342663))) (node (node (node (lf 581639) (lf 13691314252) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 918828888695078956) (lf 33538124849165) (lf 33538124849165)) (node (lf 13624729743) (lf 124809334931478) (lf 13624729743) (lf 13624729743)) (node (lf 16175177961) (lf 990910675344359446) (lf 16175177961) (lf 16175177961))) (node (node (lf 783705509597364358) (lf 1080962875541815348) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170915) (lf 8264979113515059462196) (lf 12148170915) (lf 12148170915)) (node (lf 135804653084887) (lf 1022420480646676518) (lf 135804653084887) (lf 135804653084887)) (node (lf 16712016057) (lf 1044931881713664038) (lf 16712016057) (lf 16712016057))) (node (node (lf 5973155865) (lf 123154362826848) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 1035940071327039564) (lf 1548349) (lf 1548349)) (node (lf 123710025195735) (lf 127558584156230) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195163) (lf 1044943978355015748) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 119860458373196) (lf 12013838499) (lf 12013838499)) (node (lf 15503777987) (lf 1022401787203895308) (lf 15503777987) (lf 15503777987)) (node (lf 1117024664621220008) (lf 7010609502809062080526) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3391835))) (node (node (node (lf 1253511) (lf 16643981317) (lf 1253511) (lf 1253511)) (node (lf 8707709974640019669132) (lf 8265123224305089069100) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632368042000) (lf 124809334964250) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023669) (lf 7674593220167616217120) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 981896877879017548) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447573) (lf 1144013269855010868) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865737) (lf 1130517867491098672) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563640382) (lf 7010609521500759752752) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1270064576834265098) (lf 1144050653720461432) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341807) (lf 8855473095452583051340) (lf 4228341807) (lf 4228341807)) (node (lf 1585320401457315872) (lf 16846225628) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522863)) (node (node (lf 810742502202318980) (lf 123159664394326) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 14564270277) (lf 1130525561656688652) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 7969714097152671875092) (lf 1941675) (lf 1941675)) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 11879653543) (lf 17046683748) (lf 11879653543) (lf 11879653543)) (node (lf 12248998395249496195084) (lf 1022413882368851988) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 892973) (lf 6125039690877872898070) (lf 892973) (lf 892973))) (node (node (lf 9597722763) (lf 1116987274514333740) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 8265060175009817395246) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 1022424878290599968) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 990896382364074016) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 8926298196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986274327) (lf 8265060181606887161914) (lf 7986274327) (lf 7986274327)) (node (lf 50033349713947) (lf 1022431477239513148) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 990910677626060856) (lf 3547567) (lf 3547567))) (node (node (lf 14832378005) (lf 123156980039726) (lf 14832378005) (lf 14832378005)) (node (lf 12416589985) (lf 8855419057754612645974) (lf 12416589985) (lf 12416589985)) (node (lf 827491) (lf 7969786150348663422988) (lf 827491) (lf 827491)) (lf 3244349))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 9371756731943835041836) (lf 12550774955) (lf 12550774955)) (node (lf 8117504253868195217548) (lf 1022408384944848918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958119) (lf 7969822184643240591382) (lf 1958119) (lf 1958119))) (node (node (lf 11610988683) (lf 1144009971790233646) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 1008901980754280494) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 1022413883442593828) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 7674692301558441803812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117657945956486) (lf 1144031962022789206) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638576115739) (lf 8486511182484352008250) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 1130525565012131902) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 8191327249606954909756) (lf 3244303) (lf 3244303))) (node (node (lf 1297089471455625232) (lf 112162668904506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 112713432342723) (lf 1080987063388242016) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 6493974567954688507918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260753))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 1008900880974118956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845455) (lf 127558583762966) (lf 16040845455) (lf 16040845455)) (node (lf 16175177905) (lf 1044957169407737878) (lf 16175177905) (lf 16175177905))) (node (node (lf 3288473615) (lf 918836587491065914) (lf 3288473615) (lf 3288473615)) (node (lf 837768498751226002) (lf 918833285667848244) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122609976533143) (lf 1022431475763118118) (lf 122609976533143) (lf 122609976533143)) (node (lf 2089211) (lf 7010609516003201613862) (lf 2089211) (lf 2089211))) (node (node (lf 14563877015) (lf 1144037459715145824) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 8265105227498765598796) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 138003474939984) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 999920076709412932) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 131955086458956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1022408384273760268) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 990910674807488526) (lf 892971) (lf 892971)) (lf 3162463))) (node (node (node (lf 1253509) (lf 17046741118) (lf 1253509) (lf 1253509)) (node (lf 26941189316623) (lf 9371927868729675431980) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206733) (lf 1022407286104293408) (lf 15101206733) (lf 15101206733)) (node (lf 2007219) (lf 990888685782564896) (lf 2007219) (lf 2007219))) (node (node (lf 7674638256168252850316) (lf 1035940073407561804) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 8855401024664405458996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 127558583975984) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17114718431) (lf 990896383437815856) (lf 17114718431) (lf 17114718431))) (node (node (lf 14698111115) (lf 102266124582956) (lf 14698111115) (lf 14698111115)) (node (lf 12819325103) (lf 981902372551442516) (lf 12819325103) (lf 12819325103)) (node (lf 15101321433) (lf 6493893502061884063756) (lf 15101321433) (lf 15101321433)) (lf 3260721)) (node (node (lf 6912598055) (lf 136353804124246) (lf 6912598055) (lf 6912598055)) (node (lf 15638143177) (lf 1022405085873045518) (lf 15638143177) (lf 15638143177)) (node (lf 1958059) (lf 990882087907393556) (lf 1958059) (lf 1958059)) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 12416524453) (lf 136355548954736) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1130507970007253012) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957301805228) (lf 7969714098252183502870) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 10403045515) (lf 810743599364210734) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 1008901980485746734) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1022431475360464928) (lf 14430134467) (lf 14430134467)) (node (lf 1040503) (lf 990910676015448096) (lf 1040503) (lf 1040503))) (node (node (lf 10182981044251920580612) (lf 131948912214023) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 1008908577555513402) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 120958896332860) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 1044957171689439288) (lf 3227913) (lf 3227913))) (node (node (lf 12684796045) (lf 136351119769646) (lf 12684796045) (lf 12684796045)) (node (lf 855787295642878112) (lf 9371954913417183887446) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892579) (lf 8191201122429109239820) (lf 1892579) (lf 1892579)) (lf 3195205))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 8264979109117012951084) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 1022421579084578838) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958063) (lf 7969840199041750106134) (lf 1958063) (lf 1958063))) (node (node (lf 13758734477) (lf 918833288956182580) (lf 13758734477) (lf 13758734477)) (node (lf 16174686353) (lf 1080959575597547566) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1022424878559035428) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716306915384) (lf 1044939578160955428) (lf 206716306915384) (lf 206716306915384))) (node (node (lf 2214797335) (lf 1035947769988956250) (lf 2214797335) (lf 2214797335)) (node (lf 11584825526706189451290) (lf 1080966172667314234) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 1022435875822960708) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 7969930293024530235454) (lf 3277077) (lf 3277077))) (node (node (lf 15100813465) (lf 123157785346106) (lf 15100813465) (lf 15100813465)) (node (lf 112163609419908) (lf 9372026976508780085344) (lf 112163609419908) (lf 112163609419908)) (node (lf 132506789404873) (lf 6936723447322287325198) (lf 132506789404873) (lf 132506789404873)) (lf 3424597))) (node (node (node (lf 204817) (lf 15033475168) (lf 204817) (lf 204817)) (node (lf 103915728511117) (lf 1144008871808499756) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071978771065159822) (lf 1022413882771505178) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16174948529) (lf 999920073890840602) (lf 16174948529) (lf 16174948529))) (node (node (lf 5435957261) (lf 102263507681338) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 8486421107193269551156) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076770979996205891734) (lf 1130525563401519142) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25502253116) (lf 1044939578295173158) (lf 25502253116) (lf 25502253116))) (node (node (lf 14563942553) (lf 131950321729636) (lf 14563942553) (lf 14563942553)) (node (lf 1548475) (lf 8265123241897275113548) (lf 1548475) (lf 1548475)) (node (lf 17114587351) (lf 124809335472216) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 1044953874765119568) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 14630469716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1022421578413490188) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 5903633724897170210836) (lf 811083) (lf 811083)) (lf 3473761))) (node (node (node (lf 1384593) (lf 810742494416699397) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1080958476085919788) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948553) (lf 792721501991600160) (lf 16174948553) (lf 16174948553)) (node (lf 2023603) (lf 7969822190140798730272) (lf 2023603) (lf 2023603))) (node (node (lf 3422724115) (lf 1117004866700378188) (lf 3422724115) (lf 3422724115)) (node (lf 9002857884217955877012) (lf 981883681524891700) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 1022424879901212728) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089201) (lf 8191327243009885143088) (lf 2089201) (lf 2089201))) (node (node (lf 981886983751221386) (lf 119858310889516) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796044462) (lf 119853479051348) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101321377) (lf 7969669056758351577100) (lf 15101321377) (lf 15101321377)) (lf 3522869)) (node (node (lf 8486285992611741450374) (lf 126458467762266) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 1022424877082640398) (lf 1679563) (lf 1679563)) (node (lf 2056363) (lf 1044936278552281108) (lf 2056363) (lf 2056363)) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 2751782949) (lf 126458870415456) (lf 2751782949) (lf 2751782949)) (node (lf 1794251) (lf 124809334865934) (lf 1794251) (lf 1794251)) (node (lf 925805) (lf 8191210134026410508308) (lf 925805) (lf 925805))) (node (node (lf 7379454317793767374980) (lf 94566926155820) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904807) (lf 9372062976718496792620) (lf 105015105904807) (lf 105015105904807)) (node (lf 132505178579145) (lf 846764697520144416) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 7674692299359418548256) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 117656670355540) (lf 12013707411) (lf 12013707411)) (node (lf 4228325415) (lf 8855446060660679245876) (lf 4228325415) (lf 4228325415)) (node (lf 1117012018962432152) (lf 124809335210040) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139654621692128) (lf 7674701319752812838968) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 12684845205) (lf 139649520484396) (lf 12684845205) (lf 12684845205)) (node (lf 1564857) (lf 1144037459110920276) (lf 1564857) (lf 1564857)) (node (lf 15101304993) (lf 7674584201973245181964) (lf 15101304993) (lf 15101304993)) (lf 3309881))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 9371729710346070769708) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 124809334915092) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735143) (lf 7305658333195195957270) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 963865986829303854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 8043744282121173909550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972369477) (lf 120957017284640) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 8191147092427720228900) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147957909) (lf 981902375437156438) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 9150548933142830039098) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 1022431477373730878) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 990899682778054716) (lf 3195149) (lf 3195149))) (node (node (lf 990879889287708812) (lf 117659824472116) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 8486511200076538052698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568224772871192612) (lf 127558113918988) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3211591))) (node (node (node (lf 122887) (lf 12080685108) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 7896125292435443646508) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845521) (lf 1130517865746268182) (lf 16040845521) (lf 16040845521)) (node (lf 1657386792527724592) (lf 8191237156723686408214) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1215997189164187654) (lf 98964972798004) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 483379) (lf 7527109350565335220276) (lf 483379) (lf 483379)) (node (lf 119311441748167) (lf 127558583877668) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114393) (lf 127558114115620) (lf 16712114393) (lf 16712114393))) (node (node (lf 5972893717) (lf 1117012563415990362) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 981896874993287244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 1022435875957178438) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 8191327250706466537534) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 139650460008506) (lf 2617548835) (lf 2617548835)) (node (lf 14430052551) (lf 1022395190134030348) (lf 14430052551) (lf 14430052551)) (node (lf 1080992019110232232) (lf 7674638246268285353998) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227993))) (node (node (node (lf 598057) (lf 15436144742) (lf 598057) (lf 598057)) (node (lf 8707709976289488486564) (lf 8855401020266358947884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418129) (lf 1130517866014703642) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 1044925284241145888) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 1144016568389681159) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 1035926877187506228) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1022424879364341808) (lf 66526426882133) (lf 66526426882133)) (node (lf 69826975096895) (lf 1044957170481479718) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738707979) (lf 1144040758250029158) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548461) (lf 9371954907919625748556) (lf 1548461) (lf 1548461)) (node (lf 53332689952801) (lf 124809469722718) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 1044957173836922968) (lf 3522861) (lf 3522861))) (node (node (lf 774711505958748292) (lf 16643981396) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270279) (lf 1022435872064864268) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 6936696429023057936404) (lf 1941731) (lf 1941731)) (lf 3424613)))) (node (node (node (node (lf 286731) (lf 3473779) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 15435874404) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 1130491477332590612) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 999920073488187412) (lf 7315693645) (lf 7315693645))) (node (node (lf 1812062219) (lf 94566926286892) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 8264979110216524578862) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 1022421579755667488) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 7231979448788838760480) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 123154228576340) (lf 14161207443) (lf 14161207443)) (node (lf 4228276247) (lf 9371981916323250487348) (lf 4228276247) (lf 4228276247)) (node (lf 52232909905995) (lf 1022421581634715708) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260675) (lf 7969930289725995352120) (lf 3260675) (lf 3260675))) (node (node (lf 14832607387) (lf 11677630510) (lf 14832607387) (lf 14832607387)) (node (lf 1548473) (lf 1144050653250650196) (lf 1548473) (lf 1548473)) (node (lf 15101206689) (lf 7969741114352389636108) (lf 15101206689) (lf 15101206689)) (lf 3473723))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 3959808043) (lf 810742497637990444) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 138004279754772) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 7674638250666331865110) (lf 1974511) (lf 1974511))) (node (node (lf 9887797105876965343236) (lf 1080959577006932014) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 981880382990008366) (lf 11879702697) (lf 11879702697)) (node (lf 1531272257522515988) (lf 127558583844896) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16577781975) (lf 7969822192339821985828) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777027746147745798) (lf 1080981567239487574) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424494424216) (lf 8855419042361449857082) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9224371956933029675162) (lf 1130522266477199422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 990906279847919676) (lf 3326221) (lf 3326221))) (node (node (lf 990895282853150860) (lf 126455917625396) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 55531042086981) (lf 1080983764853358682) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 6493947546356924235790) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457357))) (node (node (node (lf 1171591) (lf 688133) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 8855355984270085161004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966939791) (lf 138003474464790) (lf 14966939791) (lf 14966939791)) (node (lf 132507057856721) (lf 8191327228716233981974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1187857) (lf 1144013270325116980) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 837768493448773684) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1022421580158320678) (lf 122610110881943) (lf 122610110881943)) (node (lf 16711884985) (lf 7674674288259443916838) (lf 16711884985) (lf 16711884985))) (node (node (lf 10268893333) (lf 1080987064931844192) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 1080976068271833164) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101321435) (lf 1022435876628267088) (lf 15101321435) (lf 15101321435)) (node (lf 3244315) (lf 990906280384790596) (lf 3244315) (lf 3244315))) (node (node (lf 11476983971) (lf 123158993305676) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 720652912837263372) (lf 127008023044291) (lf 127008023044291)) (node (lf 909421) (lf 990896381156114446) (lf 909421) (lf 909421)) (lf 3440987))) (node (node (node (lf 1384583) (lf 16644087928) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488437388) (lf 981879283478380588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716465226405969936) (lf 1022439171539320858) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 2056437) (lf 1044926383752790048) (lf 2056437) (lf 2056437))) (node (node (lf 14026940557) (lf 1008918475643289676) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 8043744285419708792884) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 1022435874480783408) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 8191201142220318539824) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12550627475) (lf 1144050653854679160) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 9371981929517390020684) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457250336) (lf 127558584352862) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178801)) (node (node (lf 1368103) (lf 14362116182) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 127558583681036) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 990879888884105236) (lf 1958115) (lf 1958115)) (lf 3408231)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 131956831289446) (lf 12416524455) (lf 12416524455)) (node (lf 12249124497688531386380) (lf 1022418280415428628) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177933) (lf 6789122477532624715798) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403029131) (lf 1116987273641295879) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 8855355985369596788782) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 891800693793931296) (lf 6107586627) (lf 6107586627)) (node (lf 991351) (lf 8191210140623480274976) (lf 991351) (lf 991351))) (node (node (lf 1220629) (lf 126452897726548) (lf 1220629) (lf 1220629)) (node (lf 11437512784544570687526) (lf 918836585276473402) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1558297154224275530) (lf 1130517868296405052) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 8191327247407931654200) (lf 3383707) (lf 3383707))) (node (node (lf 12684894349) (lf 11677761582) (lf 12684894349) (lf 12684894349)) (node (lf 1515697) (lf 1008923970986836054) (lf 1515697) (lf 1515697)) (node (lf 843875) (lf 8191147079233580695564) (lf 843875) (lf 843875)) (lf 3309885))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 7527109346167288709164) (lf 11611234443) (lf 11611234443)) (node (lf 8707800064226900869260) (lf 1022413882503069718) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 990893083158052886) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472331) (lf 1144009971924451374) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 8486511175887282241582) (lf 11879686289) (lf 11879686289)) (node (lf 48934106587207) (lf 1022418281489170468) (lf 48934106587207) (lf 48934106587207)) (node (lf 206716307161144) (lf 990895283120865316) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 117657878806662) (lf 1144031962157006934) (lf 117657878806662) (lf 117657878806662)) (node (lf 11584834534455804051498) (lf 8855446063959214129210) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709890977997) (lf 127558584090686) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178773) (lf 999920076172542012) (lf 3178773) (lf 3178773))) (node (node (lf 158336117121048) (lf 12482936890) (lf 158336117121048) (lf 158336117121048)) (node (lf 918844288368394372) (lf 1144037459110953056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 7010483402019495477262) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342673))) (node (node (node (lf 57349) (lf 14362402902) (lf 57349) (lf 57349)) (node (lf 103915728511141) (lf 94564711563308) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159878) (lf 138004279771158) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16175145169) (lf 6494001596149522546714) (lf 16175145169) (lf 16175145169))) (node (node (lf 5435957263) (lf 102260219002885) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 7896125296833490157620) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 120957419937830) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 7969840207837843128358) (lf 2056411) (lf 2056411))) (node (node (lf 10805780629) (lf 126452763508836) (lf 10805780629) (lf 10805780629)) (node (lf 1423171021246464044) (lf 963882477154910284) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 14967070935) (lf 1022439175163199568) (lf 14967070935) (lf 14967070935)) (node (lf 3244321) (lf 1044957172494745668) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 1022413881831981068) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1044953870335934478) (lf 909411) (lf 909411)) (lf 3318163))) (node (node (node (lf 1384581) (lf 17046683655) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 8855446056262632734764) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948557) (lf 1130493677161185312) (lf 16174948557) (lf 16174948557)) (node (lf 2056439) (lf 6936804522011184791584) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1035940073541779532) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759972) (lf 9150548929844295155764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 1022420481854636088) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114587327) (lf 8191210149419573297200) (lf 17114587327) (lf 17114587327))) (node (node (lf 14698373275) (lf 112161729380396) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 117654455763028) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179297) (lf 7674485122781442850828) (lf 123710025179297) (lf 123710025179297)) (lf 3309873)) (node (node (lf 96218610196643) (lf 139652339056726) (lf 96218610196643) (lf 96218610196643)) (node (lf 8560262142083443769540) (lf 1022408384407977998) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 7674674278363839266836) (lf 1859787) (lf 1859787)) (lf 3359083)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 139654083887216) (lf 15637749925) (lf 15637749925)) (node (lf 112713566560397) (lf 1022424877485293588) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 990879889018322966) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 837765197128482862) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 95664223191086) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1130517866417356832) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 8191327234213792120864) (lf 7986798679) (lf 7986798679))) (node (node (lf 83418980840614172431630340) (lf 136348368306260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 1080966172667183162) (lf 8120639541) (lf 8120639541)) (node (lf 122610379350227) (lf 124809335242812) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260681) (lf 7674701321951836094524) (lf 3260681) (lf 3260681))) (node (node (lf 14832279693) (lf 139649654702126) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 1080981565830103126) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 990896381021896716) (lf 1859779) (lf 1859779)) (lf 3227973))) (node (node (node (lf 1220741) (lf 117656804573189) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 8855274919476792344620) (lf 12550758563) (lf 12550758563)) (node (lf 14966989003) (lf 1130507970141470742) (lf 14966989003) (lf 14966989003)) (node (lf 1974385) (lf 8191201127926667378710) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 98964972666932) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8855234388183685070992) (lf 1144009971320258606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232641470535) (lf 1022431475628900388) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130793) (lf 990906278237306916) (lf 16712130793) (lf 16712130793))) (node (node (lf 3825410071) (lf 1035947770123173978) (lf 3825410071) (lf 3825410071)) (node (lf 11584834533905444192282) (lf 1144016568390025274) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160135155916) (lf 124809335308356) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293461) (lf 990906279982137406) (lf 3293461) (lf 3293461))) (node (node (lf 15100813457) (lf 12483067962) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7674593210272011567118) (lf 136904835915977) (lf 136904835915977)) (lf 3490133))) (node (node (node (lf 335889) (lf 15033171975) (lf 335889) (lf 335889)) (node (lf 130304007577741) (lf 8043744281021662281772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065127054) (lf 1022420479841370138) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 8892402629997261095088) (lf 6789140497428692369440) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3288604689) (lf 1080966174076698682) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 9371864822732938641460) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061472918) (lf 127558583894054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3113020) (lf 990899681301659686) (lf 3113020) (lf 3113020))) (node (node (lf 14564139161) (lf 139646903238756) (lf 14564139161) (lf 14564139161)) (node (lf 12685107381) (lf 981896875664425036) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 138003475005528) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3227941) (lf 999920077514719312) (lf 3227941) (lf 3227941))) (node (node (lf 88255274414891845003001860) (lf 15033172052) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 6789077440436839301140) (lf 811051) (lf 811051)) (lf 3490145))) (node (node (node (lf 1646737) (lf 810742494416699399) (lf 1646737) (lf 1646737)) (node (lf 97318524510351) (lf 1144008871808630828) (lf 97318524510351) (lf 97318524510351)) (node (lf 16175079633) (lf 1022413883174158368) (lf 16175079633) (lf 16175079633)) (node (lf 2056419) (lf 990893083829141536) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 1144026463994478597) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424645268) (lf 8855419039062914973748) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043033) (lf 1022431476971077688) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089185) (lf 999920075367235632) (lf 2089185) (lf 2089185))) (node (node (lf 10805797013) (lf 123156845821996) (lf 10805797013) (lf 10805797013)) (node (lf 12819341473) (lf 1080983764853276756) (lf 12819341473) (lf 12819341473)) (node (lf 123709890961617) (lf 8191029985643268849676) (lf 123709890961617) (lf 123709890961617)) (lf 3424567)) (node (node (lf 1035920284480454790) (lf 131956025983066) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 1022425976594284558) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 7674692292762348781588) (lf 1663147) (lf 1663147)) (lf 3375473))))) (node (node (node (node (node (lf 286727) (lf 3359091) (lf 286727) (lf 286727)) (node (lf 3288670247) (lf 131956428636256) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 127558583697422) (lf 1663115) (lf 1663115)) (node (lf 7584194637) (lf 990906277163565076) (lf 7584194637) (lf 7584194637))) (node (node (lf 1138699) (lf 981879285692973100) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 6862999539014284247086) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353741) (lf 1022420480244023328) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 7969840204539308245024) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 117656804573268) (lf 14161191059) (lf 14161191059)) (node (lf 4228325399) (lf 9371954894725486215220) (lf 4228325399) (lf 4228325399)) (node (lf 9150593986187843141784) (lf 138003474743352) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162371) (lf 990896383974686776) (lf 3162371) (lf 3162371))) (node (node (lf 14832328853) (lf 98967723868206) (lf 14832328853) (lf 14832328853)) (node (lf 1564849) (lf 131948912345172) (lf 1564849) (lf 1564849)) (node (lf 15101272273) (lf 7969732107153134878732) (lf 15101272273) (lf 15101272273)) (lf 3359035))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 7527082324569524437036) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 1022439171136667668) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927727) (lf 7674593214670058078230) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 981880385204600878) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 8265105211006091182126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48933972369429) (lf 124809335013408) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 1044931881579446308) (lf 16712130775) (lf 16712130775))) (node (node (lf 810731505810817156) (lf 1008923973335646294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 9371909862027747311674) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1130517868430622782) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7969885255928744820796) (lf 3244301) (lf 3244301))) (node (node (lf 990895282853200020) (lf 119858847760436) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7305586271203111387150) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 188423) (lf 12483338298) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966988943) (lf 972859989528608790) (lf 14966988943) (lf 14966988943)) (node (lf 16175194321) (lf 8191246163922941165590) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745239183) (lf 98962757812231) (lf 11745239183) (lf 11745239183)) (node (lf 417827) (lf 837768492375031860) (lf 417827) (lf 417827)) (node (lf 119311441748119) (lf 1022413883576811558) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114361) (lf 6936768496512700645414) (lf 16712114361) (lf 16712114361))) (node (node (lf 3825475609) (lf 1144034161046044762) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 1008918473160163404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 124809335324742) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 999920076306759742) (lf 3277079) (lf 3277079))) (node (node (lf 11208532131) (lf 13690896460) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 1022398488668962828) (lf 15503794375) (lf 15503794375)) (node (lf 1117020816129196200) (lf 990888684574605326) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277145))) (node (node (node (lf 79791760605869320014184452) (lf 16107217008) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707655931444491223180) (lf 9150548925446248644652) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 1022435873004388378) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 6789149504627947126816) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 963882479369502796) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 1080962874132299828) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 1022425978875985968) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7674674293757002055728) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1270064574753816586) (lf 1144046255673950320) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685058221) (lf 1035940071327170636) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 138003609256030) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408175) (lf 127558248792158) (lf 3408175) (lf 3408175))) (node (node (lf 810740302977712260) (lf 17046683732) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 124809334849548) (lf 15638012103) (lf 15638012103)) (node (lf 2056429) (lf 7010483405318030360596) (lf 2056429) (lf 2056429)) (lf 3457381)))) (node (node (node (node (lf 548875) (lf 3506547) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 16107044964) (lf 3825606697) (lf 3825606697)) (node (lf 44535388872717) (lf 1022407285298987028) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693613) (lf 7010456384819777716246) (lf 7315693613) (lf 7315693613))) (node (node (lf 2885902347) (lf 1035922479140667399) (lf 2885902347) (lf 2885902347)) (node (lf 7010555477762724118670) (lf 9371783754641110941742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 1130507970812559392) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 7674701306558673305632) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 123151745449991) (lf 12013756563) (lf 12013756563)) (node (lf 3422871575) (lf 9372026952319524274228) (lf 3422871575) (lf 3422871575)) (node (lf 52232909905947) (lf 1130507972691607612) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 990906279579484216) (lf 3416479) (lf 3416479))) (node (node (lf 10805747853) (lf 117659421818926) (lf 10805747853) (lf 10805747853)) (node (lf 1548465) (lf 8265123247394833252438) (lf 1548465) (lf 1548465)) (node (lf 8302034753247350751392) (lf 7231916387398939181068) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 8486313016404165951532) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629901) (lf 1022405086409916438) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194287) (lf 8191147084731138834454) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797121270128132100) (lf 1116988374025961518) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702673) (lf 8486484154289517969454) (lf 11879702673) (lf 11879702673)) (node (lf 1531270608053633044) (lf 138004279853088) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1144050661371723990) (lf 990893084097576996) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 83573018345606) (lf 1080981567373705302) (lf 83573018345606) (lf 83573018345606)) (node (lf 1531963) (lf 9371927876426256826426) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 124809335259198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 8191291220809935880252) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9372026973210245202010) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7010456380421731205134) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 1237127) (lf 1089620) (lf 1237127) (lf 1237127)) (node (lf 90673421238057828838834188) (lf 963864884029325356) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14966907023) (lf 1022439171270885398) (lf 14966907023) (lf 14966907023)) (node (lf 132507057856689) (lf 999920073622405142) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1140973581) (lf 1144013269854748679) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 8855274923874838855732) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 1022424878693253158) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 990893084231794726) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805780631) (lf 1117015861816655968) (lf 10805780631) (lf 10805780631)) (node (lf 4094124085) (lf 1144026463994544204) (lf 4094124085) (lf 4094124085)) (node (lf 15101321431) (lf 1130522267685158992) (lf 15101321431) (lf 15101321431)) (node (lf 3277083) (lf 1044949475913236548) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 13691027532) (lf 12013854883) (lf 12013854883)) (node (lf 15503909063) (lf 1022405085738827788) (lf 15503909063) (lf 15503909063)) (node (lf 893027) (lf 1044943974731137038) (lf 893027) (lf 893027)) (lf 3473755))) (node (node (node (lf 1646727) (lf 16644104312) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 8486484153190006341676) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078722576) (lf 1130525562596212762) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007267) (lf 7010555469509138186272) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 1008918473160097799) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 8265105214304626065460) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 124809335144496) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884026638398) (lf 7674701315354766327856) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14698111123) (lf 95669054717996) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705583) (lf 9372026965513663807564) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321437) (lf 138004280361054) (lf 15101321437) (lf 15101321437)) (lf 3211569)) (node (node (lf 6912548903) (lf 126458199326806) (lf 6912548903) (lf 6912548903)) (node (lf 14564335817) (lf 1022398488803180558) (lf 14564335817) (lf 14564335817)) (node (lf 2056431) (lf 7231862348601457147924) (lf 2056431) (lf 2056431)) (lf 3424615)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 136354877866086) (lf 15637749927) (lf 15637749927)) (node (lf 12249124496039062568972) (lf 1022420479438716948) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177901) (lf 7010483406417541988374) (lf 16175177901) (lf 16175177901))) (node (node (lf 11476770955) (lf 1144008872278605868) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 9371864819434403758126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 1022425977802244128) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1044939577892519968) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801155093) (lf 131948912214021) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245633052694) (lf 8855355991966666555450) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1558297154224275482) (lf 1022435875286089788) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 999920075904106552) (lf 3178761) (lf 3178761))) (node (node (lf 14832377997) (lf 126455514972206) (lf 14832377997) (lf 14832377997)) (node (lf 1515681) (lf 8486511197877514797142) (lf 1515681) (lf 1515681)) (node (lf 811075) (lf 7969822179145682452492) (lf 811075) (lf 811075)) (lf 3350935))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 837764094328520748) (lf 11745452195) (lf 11745452195)) (node (lf 8707854109071898132620) (lf 1022418280549646358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089199) (lf 1044936278686498838) (lf 2089199) (lf 2089199))) (node (node (lf 11611021453) (lf 837768490630152197) (lf 11611021453) (lf 11611021453)) (node (lf 16174686381) (lf 8855446057362144362542) (lf 16174686381) (lf 16174686381)) (node (lf 52232775721031) (lf 1022420480512458788) (lf 52232775721031) (lf 52232775721031)) (node (lf 1693419988264353848) (lf 8191201135623248773156) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1253401) (lf 1008926172224684122) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 9371954898024021098554) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101305051) (lf 1022425980218163268) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1044957171957874748) (lf 3195157) (lf 3195157))) (node (node (lf 158336117121040) (lf 117660227125306) (lf 158336117121040) (lf 158336117121040)) (node (lf 109964384813188) (lf 8855473106447699329120) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 7674566188674247294990) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375445))) (node (node (node (lf 139271) (lf 14630821978) (lf 139271) (lf 139271)) (node (lf 97318390243469) (lf 1080958476085788716) (lf 97318390243469) (lf 97318390243469)) (node (lf 999913480043151502) (lf 1022405086678351898) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16175145137) (lf 7010510430214329516058) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214731789) (lf 102263507550266) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 8265060178308352278580) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191327264458147414166) (lf 124809335062566) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 7674701309857208188966) (lf 2056379) (lf 2056379))) (node (node (lf 12416393365) (lf 126450683117575) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 8855401037858544992332) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1130525566220091472) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277089) (lf 999920076843630662) (lf 3277089) (lf 3277089))) (node (node (lf 55528894308389) (lf 139651667968076) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1022418279878557708) (lf 5436416071) (lf 5436416071)) (node (lf 909387) (lf 999920073085534222) (lf 909387) (lf 909387)) (lf 3375457))) (node (node (node (lf 1646725) (lf 17046757502) (lf 1646725) (lf 1646725)) (node (lf 34637770711055) (lf 9371954890327439704108) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 1022408385615937568) (lf 14027432081) (lf 14027432081)) (node (lf 2023651) (lf 7010591498306157215776) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1080976069681348684) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 9371909858729212428340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 1022421581366280248) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9408965512754617893054) (lf 990906279042613296) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 120409073868947) (lf 11543412780) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 1144031961552699476) (lf 17114325167) (lf 17114325167)) (node (lf 15101321425) (lf 6051198665889813790732) (lf 15101321425) (lf 15101321425)) (lf 3375413)) (node (node (lf 127005338427555) (lf 123159932829786) (lf 127005338427555) (lf 127005338427555)) (node (lf 1663051) (lf 1022413881966198798) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 7969822183543728963604) (lf 1859755) (lf 1859755)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 139654620758136) (lf 12416589993) (lf 12416589993)) (node (lf 121509793849485) (lf 1022431474555158548) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 1044923084546768918) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 95666437783598) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 1080959575597416494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 972865487086747680) (lf 14698569923) (lf 14698569923)) (node (lf 974951) (lf 999920074293493792) (lf 974951) (lf 974951))) (node (node (lf 10182981059645284720644) (lf 136348502523988) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 8120639529) (lf 1144016568389894202) (lf 8120639529) (lf 8120639529)) (node (lf 122610379350171) (lf 1130525564877914172) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 7969849227131725791292) (lf 3293449) (lf 3293449))) (node (node (lf 14832607381) (lf 102266661453876) (lf 14832607381) (lf 14832607381)) (node (lf 13356277955) (lf 1144031961552814166) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 990906276626694156) (lf 1859747) (lf 1859747)) (lf 3260741))) (node (node (node (lf 1351813) (lf 11543814188) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 9150422824656682041388) (lf 12550758539) (lf 12550758539)) (node (lf 14027415695) (lf 1022424877619511318) (lf 14027415695) (lf 14027415695)) (node (lf 1657386792662171728) (lf 7674701301061115166742) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1171471) (lf 98961684070407) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8855473078959908634670) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1022435873675477028) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130777) (lf 990910676283883556) (lf 16712130777) (lf 16712130777))) (node (node (lf 5972893719) (lf 1080983766262743130) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 9372026955618059157562) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 1022439174357893188) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 8191291221909447508030) (lf 3326229) (lf 3326229))) (node (node (lf 1843361) (lf 126456320278586) (lf 1843361) (lf 1843361)) (node (lf 12027664485213765386246) (lf 1144040757645852772) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 136904835915945) (lf 7969741115451901263886) (lf 136904835915945) (lf 136904835915945)) (lf 3424599))) (node (node (node (lf 598033) (lf 15033491552) (lf 598033) (lf 598033)) (node (lf 103915460010125) (lf 8265105209906579554348) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978770662473870) (lf 1022421579353014298) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 974947) (lf 6936714450018637217824) (lf 974947) (lf 974947))) (node (node (lf 5436088337) (lf 1116994971095728186) (lf 5436088337) (lf 5436088337)) (node (lf 11363464596172608782372) (lf 963869282075836468) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9076798001593970114710) (lf 1022418282294476848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 25502253116) (lf 990910676418101286) (lf 25502253116) (lf 25502253116))) (node (node (lf 7969822190145161576596) (lf 139647037456484) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107373) (lf 1008918473428697164) (lf 12685107373) (lf 12685107373)) (node (lf 1843297) (lf 1022439175700070488) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 127558114476112) (lf 3260709) (lf 3260709))) (node (node (lf 99517413499043) (lf 819284) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 1022425976460066828) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 7969669061156398088212) (lf 614443) (lf 614443)) (lf 3514795))) (node (node (node (lf 1384601) (lf 837764092583575557) (lf 1384601) (lf 1384601)) (node (lf 97318524477583) (lf 8855473077860397006892) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206673) (lf 828750299010629664) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 8191183119025716002848) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 1144026464464650316) (lf 1812127763) (lf 1812127763)) (node (lf 4228325427) (lf 9371927873127721943092) (lf 4228325427) (lf 4228325427)) (node (lf 1117015867454570696) (lf 1130517868027969592) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2040049) (lf 7674692312553558081592) (lf 2040049) (lf 2040049))) (node (node (lf 10805797005) (lf 11543543852) (lf 10805797005) (lf 10805797005)) (node (lf 1564861) (lf 123152013983828) (lf 1564861) (lf 1564861)) (node (lf 15101305049) (lf 6493974566855176880140) (lf 15101305049) (lf 15101305049)) (lf 3473719)) (node (node (lf 1035923583082487942) (lf 136354072559706) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14698520779) (lf 1022431474152505358) (lf 14698520779) (lf 14698520779)) (node (lf 9224444023323630321834) (lf 990895282047123476) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408241))))))
set_option maxRecDepth 524288 in
private def p28458 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25405e50c18c4a16aa126c60f03b20932417c6a70c5a166c2dc882ea17f014c26b50bd8c5a0fec22d50bb89fa135a011c06d0046079a85cc5950c4e1a7c85c466386de198a85cc1f30b5542de15b826c8cc718a433150458c16411285ac60b0db53f8615b823304cd1d8e40287629eff08b47bf46638db63f8433147878a8e1ba238ac7150f0d3eee2548fbaa1670b4c34450b1845a0dac19a50ab807a00fc85550af807a00fc164835d05f542b601d803f055608bc13350ab864e42a61b182f2a14f081466e5097a12e019a852c067212e02c23f3c8050fcd409e2a190268e5f011440e872f0181428e31285a88eb31d64237471b90221c6c03347598f6a06cc3cb8758a14311bc83fd07f00cd4206033908103b5427e305859305f20bdc0ea834b0b461b6c84ec7e51032209a84dc15101091d0640e87409013209440486688e3b1c740334fbb89ee046c3e18737903e1cda392c7251f760a9a51dc34f14754266519834f148113de1ee84f6a12f421438c50958eaa06e2849c0f7025942460a9812ea11f06c40b5c16b0e491df640c877ca11b14f40d6480b9032202c33447c590221f12845c7512113207439750878d2e189422d84590a7e0ef437890070b51421640f8724a107150c5c850818eb61c6238ec71d02361fec39d4fd980ce3f643e3507f8e3620443d8475d90221d724afc95d12be021283ec0e9010941ee15d82b901090ce61158351067141e63178294a0ef40d47b850758416076a839d0590a6217fc250849f046a08c4018507185a20b3c804506f86da1f723dfc8190f7d41b607880848f1f1e643c747f1900a1fc27f3c36d1fcd41ae31090698d361baa417c3cf0b61198e41787870dd6198c19a50678fb215aa832cf9d1041418e24985410a2941861ad81752085417e0ba8f94a0bb0d6c821505b8d2e189437450598bea1a0c2985057880a17fa28cc7cb0a31415631d85fea0a711d422c505187f610c2827c3ed01093da636b8f69068e3dac16782d120191d2640e8748a09b1d5c825cfd900cd3da636b85fd047a08fc7b4478190221e023c2c7d50f0941262d785c68ff3188437445e18ff21782805c617080a407a411c6d70d0e0b3c168900b0a651c3e3878822a08f18447f847158e2a411641086daa0871b5c11c83730689410611c85fea07f1f2c3b58518a07b11cc2c7503b8dae08e41bc8639068219ec37b47c98c321f2281cc23306be1f2605d82688ed71dac3e4500590621f2228cc5190a2e175c80250378c5a3f123eec69b0dd91f2e41788330e2a1c3c41087cb206d1c4638887dc8f07019c3c18320a06f146481ac5d10db140ce0848134a0631884817c69b0dd11fde30987f6a05b138c260502b863640a614d839aa04f184c281d0130dd113fe27f80810a05409630986dea0471b5c1ba86f689bb184480d44d789ba19e426b50218c521a6c1b886eaa03f18b42ff501d880e100c018501b8db23fd480cc6970c4a1baa2d6c5950b59405e2cd8633079e1ab42db501587f63fe2809cff50dbd40462cd859f03f51fd62f0882110621fd23e8c7110fa1403e41287caa01b102c805c4090061402620083fd0061401e3f78834a00b198437450038b3a167c018500190521eb640287ac9fff19047fec823104a1ffa7fdcf6f0ff93fe630c8fc49fef18843754ff59fc220ba7f9c6eb1fe320bc3b5c71510421b62389c7130ed51fbe40c87ee9fdf08a414e82789fdb0adc1324feb86ca09927f4c0bb04d53f9e16283349fcb08b4162833c9fc71f247f0c83110411da640287689fbf07e431a81fc9fbb04040934fdb80a207e431a8fb08f071e0c7ecc7fb0e390bf601f8211038e079a179c2f30ce60bf27ebc14101f204640da8fd58e6e05ae40f875282d305ac00581689fa7035c0d84105820e04143444fd185920d027e7c67b0d0e13527e6c4c309961a227e5c03d02ae02127dcc5af07ce3ee27e4c1c703c93f1e109821104c90cfe30a85c4850b0a1419f81cd839a09027e2c6d7046617fa7e1c3fb0bfd399673682051cc93ee60288fb89f83014410a80849f7f14a42ff4fbd87fe17fa7ddc81f0edd3ee60fe802f07a13ede32a848a9f6b014c1f380849cdf0e141ca8e6e9f670fc436586550b911d6e40f875a9f5f01447d74fb184223ec2000c00d0002076c30781dc9f6301440e381fc9f5f07f400d80849f5b014410981fe9f57003c001800100ce0efc38b87a3903a1e8a7d4c48301093e9e194832b01093e961f880849f473e8c37088210e2a1e1c40383350bba19a27d1c5cf0ba619a419a880b10321e2a7d0c0790a013e7e31d845e9f3b20c43c34f9b858a1a6c19e8f999f0a1baa7cbcf890ad1170e2e185329f2b1b5c119835906893df62c9860f1ef93e4e16482fa9f23138c2b44f8f8daa0ffc2984f8d8bae14527c5c32705ed3e267b787d69f0f1b5424c8555080a14aa7c0c6d50932155420285329ef7184c1a986da8f133e0438a88211ef61e2438788330dde173436d4f8590663e0e41287889f031e1c41783370cc61bb27bfc2c306693df60ec85a49ef70ce42e986da9ef31b5c1ad83409eef1f243e587150e1e20844198f758db2173437447f78c5208a437585e1106620943fb4f73858a0cea7b8c4910a293dbe418882e9edb184c36c4f6b8a621a1c1a34f698a62170e24f84a1006117062e080830b85) (ReplayFast.packedGroup 6 0x30ac16e8cc4973f2e7c8418b9494c3182c3098a60a3631a6c8be51af84660d128d6c48f095946ae39b8742a35318cc2ff51a78c1a460a8d2c7290e75105e1fc8416a3471a3c37651a1821204c27c6c6611f19467e41c882b233b1bbc2e686d8a3371a3c8be51998c661ab41e785b0a32f0fcc2e5519583b2168a8c9c2c11015444e248868f22253dfe1a78f7ea3231b0c2d8518f86b244d28c6c6911015462e1178294a31308bc2ff518781ae02c2526c611149929ee305861314f546162488516a3070eb42d2516786ba459a863c2c9218e3f428c0d01d0bfd45fe3b88781064145f636c8ff50dd945ee8638346a2f311cc1fd91218c6644828bbc5db0a2945d60498030a28318e48a051738d4a16da55fc629157d45c61b99162a2df0b048b44f7789ca130228ccf770a3145b60a6812e949b184c526516b8d36448a8b4c5950d3e202a8b3c2c906851f2e3e586eca2cb08fc1a25163847244728b0c7d50d6d457e05d8619045e0aa4134515d8b9e1b628adc1352066042c1a151598e3e20828abc0df209b41340d85155810601fc284502d891e40b27c5c68b1f15454e2fe8268a2a308540ff514f8baa1ba28a6c6370ded452e03c848aa2930b2417b5147880a14aa875c35f21d545161c386f6a287053c097514186ee1bda89fc7370e2d44f68698fe31cdd44ee0ba8f68a2730ffc88c513782ea44ca89ac233068144ce1ff85390a6144c61648688a0ff41fc236512f86b60584821512d8d1e445a895c70f0db144a630586d8a24f08cc88e512583be0992891c4912225428e1ff90a2a2430f3c22a511f8d32138c88a856aa23b0d5c7e8511b86e6438a88cc619017610da88bcf770a2a17442eb86d91fea1ba2889d0dd1eee14544199112a22b1f643eb870f1ede3dd2889c5d70dd144461d6860d091e435a887c4e10d65443631a85b0a217072c0f1510982ea0d6c7b451078f7a20aa860d0c110550cde36d9065066d441631886a907ca0fcc2d851038c621aa42db85b1042e172a880c21703f143fe8078514a1fb0ebc3cb8066a1f7027c22c50f98d6643de3d988128cd31f4433450f58136032a879c70f102943c608490ef82a204ba876c15d0a1143ae1198346a1d3138c833d0dd20cd439e14a8297046e07f2872c7750e31438e11c8340a1c31c643ba82a49fc318347f05073a0e639ba86fcfe30dc14376807870f20ed436e23983fb08a9436615782ad0109435e2d084ab21ab1ef43f450d38c221b62849c405212542de308876b216d43462748568a1831c442b450b7892642961fc8514a14714d429550938a6e14aa83ac2210b890ad615a82b3010941ce25587bb0f993fbe084812e9fd313a435942a78e321dd41534fe589ae135424e812e9fc30eb42d04f9b89ce1aca22bc5f108ad3dc61cf83d09ed713943594e6f87f23dc2418c0332149209636a9072813f013404f45c38daa170a40fc6051fe1207636b8f6a90330db47cd48178b2a4302408c0472125203e2ca90a2901b185c85b48078c2e3f82402c03720e9200e3118fee8ff718647f447eb86d63f923f1c3971cdd16862c985a0823300d408c45a98b2a16a20eec03703b9076e01b81da876300e41d843af80720eba057c033015d02ae01980aa815b00cc05640b1806602c2096c0470259047601a811c8187011406140c1808a0302062c0450189047e01a811e823700d408d43bf80960efa1e0c04b07811ee641287b88fbf20943f1471f90621c7a3d9c8310fd500563fd80148f3f1fec3cf475f8ff61d7a394c7fb0e511dce3fd87728f531fec3d947a78ff61ea2385c8110e151e76408879c8e8b20443a2473990221ce23ccc8110f4d1dee3cc877a8ecb1e643b247bd8fbe1ef23d7c7df0f5d178640285e08fcb201440147d59032205a3bcc8190ef11eee40c87ba8f4320643f247978f2e1e823dac7970f691eae3cb87aa8f2b1f543ca47758faa1dd23b0c7d50ec11c2640f87088f37207c3cd4791903e1e423a5c81f0e951c1e40e87068fa720743e94669901e19a2390c80d0cd11c7e403866880cf1c8403347198e3e019a38bc71900cd1c3638b8066802b1c3400a470b8e160052384c7090029433e1d6860d082e029c13581d50b49433630f85ab8b2a16aa2d1c5930b4516962c985a4a123013c84850bd88ea42f281cc61920713f6e1088fda9fbf01447ef4fdd807a3f72819c04f20653f4636b8fd09f9308447e4428581420a127dcc2171f713ece1118fb283f301440fc41fb80a207ea0fec05103f90806028820087a3014c1e846f78da61bda0ffc05103fd079601f81e48a5f1b54297452d8daa14b21a4c6d7069114ce36a85328a571b5429545318daa14c20e9c59f03a50e962ce83a48b6f166c2db4131809e04c209ac04f026904ce02781328197013406540bd807602f2093c03d024d04be027812e8b6b166c2da45b38b3616ca2d8c59b0b61078e01f81e283d700fc0f541e7807e079a0f4c03f03d10ed602083b4877301041dc43b780820eda1ddc04107750d0636b834086871b5c1a143458dae0d121a3c6d7068d008e01f8022a15b185c85650598daa4162808c05120211c1e3838014813f032c04e809f0bfd432e1e8859d07461a22864c68902260292863c5f7047e08f434490c58936127401840a58bee02927ddc14500723eea052c5f5014a400a861c1ad034e)) (q (ReplayFast.packedGroup 6 0xb9617281e685df088c2e342e7824e0b9c17786889ee33dc48f0c6330b6502660a091e0812f025c04c85fe84230fb41db41e38422078a38ec0350e394bf621f84490bfd47a61f791e88f370f541ce83bf075e1e6c3d252fb88ae0fec22a91ef258f18ec963444b87420ee2141c44b08a217fa13ec27d050617fa97cc4bb025902be05791e723694bde07c82db02314bd6017802b076e020409352f3821242427d0c07d1f414bc62028530a5df009c06552ed83663f5408d4fa581e23e92975cbe10ace2f92974cd2b0ace3492973cd630ac635b2972c09b2005319e633856718c54b6e2fb92da987733dc666830b18754b8e67e85671a014b866078cb519ea0b7460a52df81a22ffa96ec3d325724b4a96dc26b257e09a296ccc0b028a328296bc40f01b602c296ac2d902860462969cd4107b63562853d0a719894b4616e91b4a59f195c2e052cd8292050461152cb8bee166c2cf8fc79f8e07f2964c0e3258f024c06552c5807e00ec13552c381ae4b0604580aaa57f167c8e752bd82b2142295dc0e101a62ffa607d2bb182e0b5c60752bb85b20b6c65b4c1199960b6460852b98b0647ca95bcd130ace345a840c1c521014ad62078830a567035c06f8be0a5631c6c38b872723c71cdc8f152af88560ee2956c5ed0bea1152955c2ed24d54aa66ac85671ac52fd6024804517e94a9e679820719b94a960248cdca4fb0f9493e52a3a5463284654856119354a8e9518d4d0ac63552951c5670aca357a950cc230ace307a94fc0f91f754a7693d8752a53730642548d22a5334224061529782d606ca935c59f24d51dde7ce8776a52b33f467d840f17ad4a4e09d812ca523012c0238c40a51f0374153528d8cee1a0c26d844109b14a2e1f985c6a513329c6a885671ab54a1e2cf9285843a079a86bc60d075a435a941cc9309523282940c5410926145a93fc59d076d49f62cd859d09920f4293dd0850155108621083e9076949e61858c2ea4cb00f49325277998a30ac16d8d0aa4eb0fa41db527387d203b4212848aa4e3166c037806d0b8949be0fe8290a3e703b48f950e5a1ca0a7a936c2fd052149ae10d81e6a4d320d480c5267990231cc16d8c0a9a9335246af84bb189d499608180952005498e040807f0b8949860b9816f0061497e310868f0dd52c8e2a3854316452c865908545165141261f390489fb33f64278525d8bc617ac14a525b8f4e1f1a92cc1cf05a5495e1f28504a093085c8245255873e0eda929c40508b5494610a81fca49f04040a681309fbb05347ee41e3838e078a763c2771d8d49360f382fd043a16ca8c8c2cf047a0d02880c5b7220216c2776c61904d505e60bc91649d6f1a948c886889b37366c75b82471dd9121636086c70d110ece30a8485076610d2925c65b073549260ba85391ed1491e07290f490471a1c41152458bfa08f411f85c2a4330eb490c524387f611d4890524187fe14aa91fc6ad218d48f601581e6a4771a642499116a4733f8c28d52378d26139c91ac6d9246743cc3595231879e466491084df0b6e424410b922f805607e2916c5570ded48ae1de846108a948a60a88132a44f1ecc410522590521f9431f48238a66102c411522389321352910c3cf0d5a13523c3c6990f0d425638d9094a43f118431f454b8a96428a90ec0d9053e02ac842876ea4371bac2ec8334894f1de43ea880b05c2129c35b48018d6a1f5440047cf8fce1f3a90cc5a108221ebe3d787e883d708740f5521787da0eea90ac2c10e3d484e1158334a4230a6c320520f8cf60bd23efc7df0ffd48363ef8814a4170b3409182f6a41309b413481df046a00c2903c6790da148161a786daa4073fec3745201893244ca863c6d7218d043606881b0821704340858688a3130fec31d9188a3ff00ac8a151fd8bc617c421a443b8b8a45cc2e54433887617a4219442f885e107c2ff43b180260ec28fdc2cf047a0d1a8fcc7850e791cfe1ea839d02361cfc1d751f782a208541964fc38bd617f421b445d85da049a19fc3e70b5e0cfc7e1445788ae1172723c04b008e391a3bac6310ded0a8638c877505411e5e1d787970e5947d6078848aa3e7109c24551f18a7244e28f7c5e30be210da52cca5909d2139c5274a5994b2138c53351898c32462239fc7970e7d1c8e07c87228e5f02343974fff8c0a3ffa8f6c5e90bfa099220dc41b085217fa8f5c3fb086d47a62c3848aa397038c8e5410f821e1a223b0c6890e57072c0f34065842207e2031c06300be01940ed87610e7a1cac8f1c119001602aa006c06300be003400891e2a3cf1d8439551e58e4e02aa8f1c0ab234a046a8f0c0f90235477e408874323bb1cdc08d51db8ec21cf28e9c08923a547668428730a35704648d5812ca3af022406151d38182474c39851d581fe059c09687450e99474e84280ac8e47022c05581670e921c8a32fc65f0cca47463758f850669473e10c81e69fff3ffc36c51cd843607923e5c5430f95413e020904ea1430f7c2b380df2141472e04980bca3930fec8e3c53b223144b624c84d89e57151c8964e879e663cac2b28e86a38b173437551c38e3e204a8e0cd1f0ac234528dfc0d301a239c28dec0df01aa36ca6f7c035007200dc6f751bb87be356277bce731df2159c77b51b98d2e4064803880ea36f14ec2184f7187c23dc28dac1c503b546ce12b81e4a107) (ReplayFast.packedGroup 6 0x46362ca918c8ef71b743bd882ca7e719fc3419346a01b40349f8c5f50d113e8e1628fa2a01b0b2c80650b38a6e42ca9f7d3490d114fb6247869ca7d710142974fa3891e3e8a8c1c1d523054fa6353912ca42307dc90852078ce2481a94dd29b1a554f9e35285b0a7cb19cc33d86d0a797163c0d384e127953e8e3508fa2a7c71acc2529334a7c3014402985b6a7bf187c32053db8d2a4f6a9eec61107f210529edc2c1094d200e0f98802a7b3187c34885aaa7af08dc0e953d58fce4f1a681c2c11a054c9e04580d7264d3f5607c811883673f540d953d3806a00e425744838aee120c9c983b68d3b165434e50b3880a1534297402d805a00bc85953d1847608dc01853cf8fce3f829e6c40b08124d2401881df05e94f161ff93c4a797045425647af8f5e105a681cd03094d4f2624c8688a0af18ec82b53c7875a4cd29e2c4730a9a4f0e31d84549ed71a4c7b553c1810201fc2e547df8fbe18fa76ec4af014e04540d5469d8d3a202a244c53b01763b74244538f85964e3a9dfc6310d5216ca9dec4e509594eee08181269dbb0d9c0dd81251db9122630c85f323de3bb496281e109114e3e118938ea77317a42fe826aa76f08dc0fb81d2a73b4e740bd53b5807e00ec13153b3817202d40654f778d263dda9d8c02d02f53ef630a8fbca3271a548c9539f81d602f276ec53b017606b2411c1f3273d10b69228823068d107620e842d0bfd390e24883f90a3519a6301933506271f7c320430f8922164c1d683f91c863b7428d8313061e19a29d7c3eb076d4eb63118640a7571a942d953a9835a03ac86153a78d26139435b53a582b2049a3fec053079a00c20fdc21503f51ece3d987fca74718ec14850fb8be617dc2fe90faa71b4e3429553a18c6a07dc0e981eb0b653c267898df909523c22848c4910a353f3e7e7909109bd4e7e348861f0b5643dc35a539d8052128a87fc49110111dfe922882306911da63c384930a8e43fc4194279845a0b140f9831504f21da43bf520f8cd6483a892c231224905460a88130a42318d49088290a737176437553998c16168a806c687059a403429953978a6e4e569c992610a5a14bc250840b00614e4e24f84090a554e461ff80bb0c3210e29c7c1df03a54e3634185fe9f530b24875448989123ea29c5d38b0d0e14aa8f6c2f323da098c0c18530a71714bc2958671093e0bd40ef9260a713185c1198264a70f088c2e553858c5e08bc155861705220bf4132536d8c160d3c16190b526fe20842ec936ca70708bc30b85fea39311cc8e4513b8a6e44ea81bc617080a40da2a5c4990a95473e30c8eed239e09a2400c8010c814e06307937b241a46523b2c35304520a747bd824d849a1d94416537fa0261baa9bed20520ca3dfa909c2c3069a484a9bdc31d26f31a5435a433f842e0cfa8bdc6d722f5421e2ca9086814717e405150698c0a41a29b8c60526e113ce0a284f2815f081405742e782ae0b9a75bc59b1d6d4b2e2f292caa5db050497650a182924282865c05321953e6634d8f9896471a3c2814b2196462c82086c1470219197e2ea865ea1d315048745073892241ca7ebc0351fad4dce1629372a6af050c9ab52f782864bda97cc13f25f14b4610292d0a6ef050408d52db8d221ad2172c21b05c946d610291b487670ff41d952998bca4b6a22ec15708b946ce10c91b2a37f03548df51bd81c246f2526c605149929ee3028a7aa2bf0d948af48178d2e205a408c1391021203e34b880e8edb034c15292990ed94b1e07192c6a4ab0f8492a537587d649fa3bac6a90ee93f6e0e38fda9f9300fc7e44f9986da3e647f3537384560db419a40a3821e028c0bd50699fe241a29a4c2cd26914026804907102da0d1a9b8d01320d14dbe0b08824a6db3e7419a536b87fe14e429753698c162dfa9b3c5cd0ba647429b2c3f30a114d8e31a85b4a6c30f7c070870ca4b712dc2b0936124b613c29b0c4b7077d4d7e31d8458a6bb00e43ce871b00120eba9adc0e721e94d662f985fd08bd05ae0b58fd2801b0034031535785b6047a9aac5e30be609923b9c7730ead4d4e35384de9f4b08847d25351814602842ff534f81e2088432c82bca69b03bc245534b8b1614229a4c2cb006101960e38064a68f18b41fd86150bfd104630883f9082144c636b9130a68b0b2c166901c9f8b43ac7e2934382e205b480153418c2a0fec85e827d267f039c04f42979ffa190a147c2970be60a3a99ec63906ee08e41cc8294a6770e248a6533985920d5c7c5533790521f9c2d253358c061682999c4990aae14aa998c60524094cbe11688188223421498a410f8222043a996c089019e02b2129c2530bfd4cae1ce9310a65300e41ed904a8e5f1cbc3a85327a52e02b2992c3e501094c8e01980df25ff04ec97f5321881a4c5298fc04b2129477636286bf02151f0e04593168b030b6c190426d8b02056c284426384c617ac13647a78e8e1e9c1df44f389e647743e1531d87ce0f42984d30902314c6e1cf83e107694c661f58500a62f036c20780aca62b022c05653138d56156c8a6531187ae0efa987c2230109474e06791d2a61b17a422f530b8112033c06053098e6e1d4c0d853078ea606e27dac21d1f6921ce43b887301094c1600c802101094c0e0e582d2802f005c00f8084a3c742148f15301a3f2047a97fc04720993ede1f885831f6d))) (q (q (ReplayFast.packedGroup 6 0x1f549ec83050d692ad62479491106a1efc3ea8bb8836f054c9b24015802a06da20bc417137644cc5db8ab5176545de1b182f697670b145d989f6a2671bec5db4f77904e2084405900522ed2ee634a84e5274e0c1c26041b78eae06d60da805b036d2ad65dc8ab50df627ac2479133104e1efc3ea9493274e281418387750a7e3dda899ca072257181436c4bb9956a0db45cd836d06d62ae45dc9069a8c2434c53b915f16c92ee6247836d058a1a54413880b0b262ed255acbb7286e48b437d863106d62adc55a86050db22cce41488270fe21f545994bb786da282a5ccc10b02692e5e30286d916bf489c85c4b5385fe1ad2599d2db060a4f62598c2372421105e20b89ba96533dac589d12b1029254e3588705166e20ec599901910661c3c8698b13103714e488c478d8c4241a234ed4331031105e358841710361c1434a82c50daa528c34e859b12a613fc59486170f1a434c41388211ede527c5cd86eb0c525134553478d8d6213fc3c68b310a722d4c24784e51a525252598c6b109fe3d0c88c84e516a52ca635884ff14be529459849538d62206c38282c50d3a20ee24c8555293a3e023c6cb650a722d948af83650c5602ec9c89139101a495432a80650b691a7634a883b16521a745dc8953172d1a7641d869d0a721e3430890d32036209c9f68b9a8d3b1a54a51883b16522cc435884ff1e861a74272861120362e6a598ca7714be254e247949490771a5441d8bb91f0e14e45b090d310423dbc7ce86eb0bb251fa41dcf870a721e3430890d3203620a43f38fe117691e365b2901b0c162d7a34ec78d16ca2d4c80c848f0d391e3615b836522be1f243c6823504621234250849f231a49a44a9469d8d3a20d23c6d24122661f2429f8161044e0cf43c6878f0fe220ec8378bb921722ae240dc2c50df6519434a931316522cc429c881b16c22e5c869848f22b1206e5cc86050db2206c414882716a61f9c3ea93c729152e665b18b9928b2434a598c6b10b823d22594c6b109fe165469484e5172d105e3588bb70e0a105c5988b28a7a306a40b0881896631a545985113a0de508c41a85d510152cc62488b310b26173c2ea86d910423dbc3758bb496635254405882722522ed2594c4170d2a2ca45d494a314d6185c1b28b310db220a441087e70f5a3dbc37585d70c522aac8af822f16b6433c5d14b318c162e8a20bc2c50582444c5948b3727a22b2c29f8363281a406c36c8b3324862c4c29e8417166150363058b30976f1beca3594a117671a542488bb30c0a1b64413880b231a164ca068bb0976712445d98827231a50345db4bb3a2522ecaa52c4e51a515286a358695174e181436c88272942202c2479313171d528e115835128c2419419a54a18b262e8aa35c2c5166a181436c931328d550363ba94692819527e24784e51a52202a7c2cf850679527635683cf2442526e97984dea933176419e549783e64f62a4ac809101620cc41391c4a9271f549f682ff274d43567bd90d51041524634787f88f0f18843c354238dd220d4a118832a91f0f3c26b481b891e206aa46c2c305c51dde161822b03b20cec3bb82e2a3a30dbc314822d23a1460e3069182a9173dac5ca548990161f3428a4669875a0a7433454879f3a1f82a42c62f0daa1854a08544586a25114812548385620a3aa40c35b223551fea19833ca8fb3e1c0c08f80a8f714e47c354798be609a2920c53924812c8e3148b22a38b471436c547782e6102c2995475a21e4882a39c61704d151c631285aca7a34f4459b546f86a208ac3098662a8db151c4f5546b904e27aca34c7d51ed5519e96d902b0c8151962ac8774a8c714e49c8546186a24092a2fcb99216e2d8aa2ec2c322b24812a2dcfe3230951669f68826a8af084c15e545594f61b62a29c66f1f920bd2a28c611287d513e0ba90eaa89b08bc82b544b85fa0a4a3dccb5316be2d8c27287b8a893485c1dd83e90cb9511e3558688a88b419419c5443949229dc308919a92a7254c4a88030a88314ac0c68532a87f14fc8be543d8932155c299543b82ea3e02a1cc03f007a0beaa1bc639245950d62ac914ca45b1aac916543382c23e02a18c7a11fc150be1e786ad0c664402a16c62926fd50ae33d86f6a8532be486993db104d509e356917aa84b27341d68a02a847202c8079176a84318b423a865ca83f151c89153d19642444a90dc6290dd51e2e82c93d10a61197e3c58835243517762ee865ea08318bc82051139652444c59b53838c5e4e0aa0ec3eb0a11506e05d81a8a8331854020803b2815505e0ba9166a82b129c4135413a76642f2155c367055550461ff8539226641649e8c49f09424f442ff51eb8c2a11d48f5540f830e0bcaa06c55b13d53b76164835d2385105e4109005104e1eec41487ad0922390c1d681611dba105a3a7c0150e9d502e23a940987f610d2155c2ab045e1f2288cc47507f64462a03c367059208cc7e287fb03be4022a02c0a704c5500e36c91290c222d7a81ac491201e1c3c81a851aa8031ff488053ff853648560ea8262a3870de487150d58d2a485240dc69323863daa3dcc6030f721aec18d82f521aa0bda3dcc81b102a1f9c3dc85a3095a075408a82faa1ab04540ea84ad21aa168a9fec263033a0bca9fdc4a122654ef624793bca7f30ffc21b53f7904e1eec25553f582ae049a8e3c3ff238d) (ReplayFast.packedGroup 6 0x1acc45484e103823f92470d199137d22a630286d9104e1f5435a902b1ffd1c360b087fc882b0bfc0d588a9165e06ac381831f967e181436c8821200a209c3ea88290fca1eb40df8aab16320fe473788e511c212cc34a85490fa61acc35a84eb09da0c7c3868465082a03643224ab5a79606a42308d28858f1664163871e9557181436c88270faa1a5429d854f08e6443c2c74aa7816a100421b42ff83560bfc524c1752165152e30f946685ff06ac3818aa70a960bfc59f8b1921a620a43f393c716790bfe4e08371115614dc34a8a491092211c4c489b7104e208424784e5156a1f545d986b70a7e26fc18282ff272e07dc66a871e8a971c0c4e2854b037e14dc36a86b106e227044db8849108e262455a915f0a7e49049cb86710d0e19e411b8473278a163c1f290cb24ae4e84192815905ed2a9e0d588a913892a4e1d590949493434c4d948ab8a6e3e1a454c7030f1a270240ec8291ffe1f9c14d9215273114463ea85930a211fde9b3937e8f7320842ec8f9d1fcd199608a82f28a234f8c40544179fea44a20d5c41703560dd450587b9082e06ac1b9869506d243542488ba30a220afc875451189223e148918ba30a2225f433287f713251ee63dc8fa30356105c1ba8a0b082e06ac1b983750d2a0da43c68ab68f73105c1ad81ab06e60dd434a8389103a22a45ad8ba90f722aaa454ca0b02ea1a540d5836911522e8c24788ab1f022a9a455c93710661c3ca0148a982ea1a540d58369057e513c1a388a9126e20cc3878f6d21a62922454c8ab11522a4ca289244903b0d6c5ca881d17522aac53589370c263fc240ec6150dae05d41ff8539283220740d48f6908ea02e45d84fa3882e0d6c4fb885b10be492200ac5970b3200546524b618e2a0cd220bc417092226ec162869516c1105e20b89f69a07049c03f81e697770c7c9b04bb589222e8ea4a85cf0baa3fca5b1c1610fd52ade5dd8ab70f722d8a20bc41713760b145d18a06974f4ff48f64ba38d2a280c5cdc6050db22acc41488270fce1f549f149538c424dc209ac13520664fea20bc1ab06fe105a3dcd0d31fea24da20bc7b9082e1bec4a94b8f84624a124a9c1ab06d2254c5cd8b07166e0d3c7d14953971e26ea20bc6fb082e0adc30b87b903560dec117826503aa254c1628b8f20d22c1c413831d069e0b7e3bc82de971f26a42eec34f0bb9254e0d5836912a5105e0d583691376105c4be481b8a72506a3dcc69503560da44dd82c5294625f440d89cd0c221ee44f5848f16c32acc50147b986d21ee480d883b14091ee63dc86fb056e185c59b837b16ca41a4117882904ca2ed43f391828f7314e41ff82ab26660dea20bc2c5294506ae20b835b035519a634a831d1a0506ae0d584170cd2463c33d914d082e06ac334918f0d0a1bec3dc853f057e1a549898637171e40544fb945f15133ddc8954669974e1ee47f18669082e06ac34a8a89068a0d0c2f982bf0cf644cc37b853f09223ddca2a4a8982c206ac5d1853f0eea5154414882710421fc43ea900516c2124484885db23262a2485c8b02974f1ee47f18669082e06ac81d90430a7e05845d1d455104e20843ea9005230a2d869bd8af88f73105c0d58175068619eca1a4669882e505c8b3816117463f8c0b69191249a061c0c18125025e3f0c20b816117460b248b88669092240d44c987ed16c21ff43dc4b61882e0b24a1c8fd1047e17dc2f99171232206ac35594012262431c100844b16c2252a334cba70cd22aaa7e1c417232205845d1924d022a3f442fe85f70bd606ac7e1843907d20e9c1db83a122621aac5c79455220e12ba926d1491f260c8c0f25133974e49345554fe38df606aa5d8c05321f52d8618790b916c12e8e20b8fd10be645c40d5866b0df61bdc29f8bb1226519a63118a6b174619a45ad4bb19fc62ec4926c62314d6484614e8ffea2672ec45554fe3974e2ec6a2d9454973f01e415e451ba01e124428d85db21fd2e5615b9038835706ac5054ab38b26456489447fda1a63f8c72141ab8ffa142c5cf853d172a1a5420b835b1566435401d803d03552e7e35887050ffa50645ca8695082e2ace1ad91910922142c891854722660afc33d82d121aa0d142f9823f1566164c2ca8b9f28022ec2559d49510160dc44138ab2a2670d6c1a190d582c23e125cad0d52266457c5ca5133a80620a450193cf139943563fe841706ae0b241a1816122e21a547c2507187920e927c2d035132620cc49b417785a205dc1a14b95940625f49c089a895af142426d4ab3a2522aca3fec7fd13ee105c1ad941702ea3e541a28343208617f43438533226e14fc56b8bb5160e29dc5cd8593091e435256bc69515ae0c747c28371126e2e54a21883506a64f6a7c2cab3154e2e945494ad795de2c0456b8ba589ca444249bc37124351ff620b86b10e0a3e1420b82c928762e8c57c87fd0b260c7430a861716b629ac1a994288ffb105c1648ba315f20c743fe860b174a2c4c96d47fd9746164c20b82c915f219ec1ad91910c5649343fe8b5b28520d4c53582b727111ff633d862b27c20b4434386850dae44dc49b9071208217fc880823f0ff93e161ad834302ea27da694c0a70829177618e836d058a1a3c32f85dd27b52ee61b682c50a5614c429f8161176f3e143764b8f8922123c5c74b958d6213fc2c98d2909ca2e525d9c6950fde)) (q (ReplayFast.packedGroup 6 0x5962e78163955a1b62062c695058a43fc40a8fe8802b070450086b10e0a124425981c10d2a0b1400a853b155e209c4108f770f761df44059169200a3e7416393d30bb642440b28163063219a4276819906c60d9406286950092011c467831d062d03162af80c489db157c2c28c85036a1d443e985488633165c0e0853b155e209c3be855f0d2a0b1419883190e161c1c3aa81b5037e322c2bf8583070e0e1464f8c9918f631fc2768bba8cd30b14858401594fa0d2c2af849103821a5416286dd104e20843dd880b200a4f4c2ed9091071a05940b18363037e19a44678014955f1b64869860516dd29f62488695058a29f436e8d1b22b129f61628695038206fc2af8491155e2acc1a78a7d16d2434c41388210f76202c80284ad194a3f5c7214a7d83821a5416291c9156a0d4453e4aaf858a1a540e081bf09222abc55a8bc116d2181486983f91052209c4108f770f5a1eec802853f14aa390a55ac49115652abe27081bf154b153c81e4a7181ee46aa537c22d066929560b08ab494a31ab45d4465f8efa197a523d09d0db1291631684589487118c30386429027188431f47a58116092490e450f87f610e20e0c50f202a0db434a82c50f4a2e8c0e085391026174c2e686111032290c0b0848f1f0229120e0c7a50382157c52a853c8f4b291c34a84050f49204e2028812948f29bc287901503820db434a8a470c22182c5254a478e621b645238a6d15562942537c69514aa0ffc3d2c36d058a1e9252ac50f202a0704537860b14da3fcc52a4a6f8d2a0db40e090150a1e29c43988ff106da41bc80c853f0a8a29bc9218a5c94e34054538893794f63fc2409cba3091a45f436c853f104214cc7b78f9d15e11e965d1848d177214ac2e9943e8d3b44542b445d9902a204c3878f6f238914b63b981b08a1f2adc0e08d2906da1a5416287a50a1e182c398852d21a613745d1917d10522084246853f0a8a1f9c7b78f9d0dd6176419e816111ca24dc4fe82b70c2e449434e8aa5285e2aba34ec22f04ca07542d1452d8d2a0db40e0850f0c161cc455b82c50a5a2e8c894917d20361234410853f0a8a3dbc7ce86eb0bb20cf40b0869d11ca2b6234ec9370a72457c55789fd24862a92296c50f0c162adc0e0836d0d2a0b1434e8ad915c614fc36c8ba3104212347b78f9d0a5a2bc6375816129312b8e34a836d0a1e182c8be4ad98c161cc45a28ab1a2522ab627492328d3b182c1b6869d22724e441f483b7287e4e4a34ed15f06da182c34e8ff1126d1a7639891191561143e1b68695058a2b64287861121a645f45d188210a7e12347b78f9d0dd6176419e816111ca27e2287cad90382157c1b68695058a143c5d18aad0a7a2d242478b5515c6174c2e6869c95c7406c41d8b66955b1a5429c915f16f62ab42748937106a1f54359450f95b22adc0e08d2906da1a54162850f09d22e8c2478ae316ba3e1c5aa4ae3858a0db45d1848d01762b8c8be91150ad6174c2e681af27a12b8e29f924122322eb256cc1c11fe6277a54fc62d23011e9666a834f03820db434a82c50f4a182c3988ba3225245f424688210a7e3dbc7ce86eb0bb2269c19e8a9d82c2239620285328f4b33541a7836d0d2a0b145718fe315f62e8c2478af11f0e14e456c84dd10762c22398c54322f9143e2878b4916f608b41ff913927222ee41f4849f076d0f0636a9056863301240238318818b16642cb87090e161e943a987310e4e0f040da80c5192a2fc42c1931b2396326464893171799143e5a4915f153907061b6878d0381105636a840520ae14c40b79002838334a41b68695058a40540e088e5153e2e0c9b48a5316fe4db428782b70b262b845a387c90556089c54d8629126e105441b88352056178254fc36d0d2a0b1454f870314ae47245a64a9f953e1834287d17d21a62e8c28788211ede3e745ca4a9f8e062e1a472c1c106da1a541628bb483834054694832f03822e044728b8316f224444868a53168e0adc30b915f07fe14e43e48a9b0be64dbc20a48e59a520cbc0e081bf0e062df452b8b4d22be206c4728a9e970334a419781c1202a0db434a906917062de45298617208e1b5480c893717022a6c2cd944ca0d334a419781c10e06278a815c513101540561a88cd48be317c421c4ff38d2a3f8a7f3c22b0c1217827f1c2c50a8612448894fd181ba41327e1c4630ad12e0e0d58b829f4708bc1324f8589ce15a27b4c5fd0525047689f811c9a530d2c66ac6950fed2ec62a190a494e30db492f906f0a8629c25d4c3cf09bd1fde162836d0f734d9c36d87b90fed2e76039812527510966117829284a3094412c85fe972b4e6c19e4b5b9f9606b2579c1032749177631585b483831b8c0d581c10bba2adc38189fc91cb058420a45dd8dc607040d58703115623942ee8ab786da1e322eec36d058a1a542ee8ab715e523960d586e3038222ac1b681ab0f1a0b141b687030d2a239455bc48f17452396162836d294624b44978a6511ca4e5c0ef82310ff62d5c8698b9d155750c441348e5858a0db4a518a650a6e14fc2bb906f227220cc5ab88a98e1e434a20ac629265d0c7ea17899685ff153c8bc41c185fe07044e286951372448c2a389b683830bfc0d58703082a070418f8b2e83830da438186951382188430289b922461b6429f88271766181436c88270faa1a544df83cf0d5a) (ReplayFast.packedGroup 6 0x8bc1fb90cf13a941de1d8860b16561b644108f6f0d1645c482b5069965640f4345853f0a8641044ff5057a042266a82ac4e3235940ae0c58430965740ac59547f786a21fda81ec68b207a28225b3c8330e1e2d9a81ec7031671104689488270f7620a43d68491075a44f42088561095540ae37d8b38a02b11d41fd862d217a11549d9925515c512be24883ad095d3fce337866d268d1ebe1d687af234d3f9e34589c29fc71b8c3824fd78d363f8a7dec699283d2eb61b8878c96731a2c59c8bad1f7a0dc44e1917113353ef659c868b0f1a286a5d6cab714352eae2c983511fce20a485a4b638c421bba59cc3b10c162ce4595868b0ce219ac50d83fb175a266c37e8a090db22eac41089ff1f3a50d42ac83750a662d8c4e14bab8d162794248899b0c6e0ec430585930ce219ac36c8829104e1fc45d5837513860b1485c880b142e1a844f9855b24612eae1d8860b0d16279436c882b0e22208480288270f76124416a866b229a4c4c29f89f3230a138c8748f91175612b25d6c68b1436279459c8b2b05aa19bc336866b231245c41bb91410dfa260c4e19435262614fc504946113fe27cc86e88271042124427190e90fb21eec8028569095a46145d5c46914f12ce659c8b918d16279254ac6710cd650d454a8559070a0dfca07853296cf44a41d84b3987621a2c4ea8aab955644a2595c68b143d2c56a2d86d894f303e4536c1412611292e2ad914087630ec43458a10941b1a6c3fb43b18762277a241c62f16990ec681589950762120c0d5868f20ee0dc41d844838762120c4108f6f204240f24acc67128e9120e3388fd712b20ec43478483141a292c595946114d928364ac90d323922c524acd0d312b2090c50644898c3212224acc3b121a61a3c2418a4b1eda25645364a4ba1a6448c2a386d91eda515429f8a612486292a3e6c36922390ec650983b10189172e1f3821d0b950ec67f98a1314f2208436c86050f9a29e441087d70f6e0cbc274848314260b5424884ad167214fc2b5856902820ec253cca790a7e284c2418b3986ea1dd253cd005142619cc335835706ea0d0c37d912702c251548c2882728d250d49898b90941b273c8e4897e89131224a0349598ce619c482a479386d2505a241c793207a19c44ac8a0d17562efc59c868f0c520dbc375883310721c3c38890d328c22d9c53c924123e2120c29f846121a206aa5d5d03d0f2625645d58703035613a45d64d1b809601245784bad83e63ef464f4bab92b21e4c81e81f3193e346c9ec9007204128364ac8793207a00544df8bad03e606ac66a87031675256681e905720d225645d59021106e1fc485c4959a0d20d5c3c9903d0d1628343828959204220dc3f89497141d25664ac8955227528365068703035640f4834868f202a0da483bc5d91fd140568938371202a406a834c7931425415e3c98a13207a1a3c5d481ab0e0618a45068a0f0c0a335480d82711ffd4156a27913714952eb659e8b2b0d1e2ea23c9c79301891f3637d905517591e761ba94168f2713a45068d290df6283a1d8d13d09221b747b6907706aa1f343c987bb0e721e7425684ab02320f6c1d85055a82e1bd4820c6730ce20d740ba83470bfa14ca81ec995205745c47f950158c2625fa7f9c01513793f5e2a690929f7b1a4487c88169f4718bc158865c9ee7133427f4d298d22181491a4d1b802a2cea66ac60527b2489c36c4ca5a4aa116258ac0151629327e00a8b3c8a6b3fec37544838a6a471c241946299330f941e84c958c0a4e649ff864499230adca39476b8c2219843b590a49917411c8cf86ed0fa219845d84c85821231fe04d817a98f70fc49874bf18a8a1a643fc4bcd8c0a2f067f887f8977708dc1e04bb98d362ea62a19122972b150c37790dd10652e4e2ae8454965318145944b87840a4202085c133025e1a9c085411d828a03e408e4b839fc20eb43d74b8187f611d42184b7d87961aba5bdc3d924b50b7e7bd835303b20b7c4134b6b847241525b4c30123192d7e9cc909d22511c2684b92c2892b12543844b578d0a514a5aac6d720812d3636a8fbc95f7150c91d4af18d2e51c2571c61528152b66307919485cb072c17248ab864622aa55dc2a91f452ac60a0871c955f0dac4ce49ed88ea1152455c21d05e5173e0b081a2802b22ac37d8015155d0b1e3888fc2802b173c29c82c7091e005434a82c51562434c413943113d92ac65ab8b9b16a92abe45586fb0b9e0b1c2468a958ab2451a2e7c2c7091e124400a8695058a2e4c5cd8b90858f2a5416386950b9e48d2163c695058a22ac37d82c6952b22ac27480c49157070400a88ab03821a5416288cf9566284a455c48f13e9005655786fb002a20ec45581ab0d2a233c45581ab002a2abc2ab849924821aac8a08695152a283c89487d3104e50c45b54a95952a2ac455d4aaf83822abc86988272862284a557c1c1155e275a55ac22b06a251848328f7295633f849068fe8955f51ec00a48ab91560052556c7d90ad129f68328668862f187c31f416586d62a2a00ac0150df61a5418b81ab02ca233e302816282cb0c5c0d5801502ca1a545588bac8fa72d7c8944549a1ee3fa2276c0bb04c50c661bb9312862f1bf400a41658df6124434a82c50dfa06ac0b282c79566202c41386d90c0a283a062c6fd035500560e0801514021a5438181ab018a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc28245b98b724f9a7dac03f1f6941a6027805309bd3f3e33d8fcea0cb1584747504184fa027a81dc10122d9403602993249fe71a5435089f295af04bc56b442587f610941cf84589fcf0dc44cd4fb786b649227cdc2c510153cee7fa86dc8cc70d4411586629dbb0e3c81d4c95819643d48b24817a032401c40b4bbd87c60f42205c0a10daa17d420593ee97431b549f885329723028436a84990aae1aac806943c970f1a5c3784b53a342069a20cc0ed1f6d104e20c85d108252d462cd85c6969f434c84e91a696970db4835482d8c0a1b6a3c7d2130f1e20b47bd4b438c0a4df254dc21d03c92a56206853c9523076465c4a4b8926151c34c9116948f025401849ed8c16406a481c6d52791207633586e08feb1d645de84e317411e6e050803f007a0be23aec0a1059250e491f470b802a26da2d9c5b70b9616ca335d065067515462b28f3a8a931a4c35940598e721c2c02c811887630fec4f642ab8d2a152485c4163802a26e2050c1630dfa0aac1d880a10aa206aa276c20b053e1dc43ae871b090f001c0ed43f780922e1a17fc3ab0b41028648189e305fe028415583b10c16058c33592371496276217fcb4313b902865a183b10c1620742c98a9501422de458d8a9b045a188c17f8b4722520fe43fa42ff8c4644a41fb8fff1052294c14d87e727320d840ea84ec81430ec4155860b148e44a441488270fce1fc43f287d5266a0bfc5a8863f08c62a440508b4b0f36121a523ca47169e0ec2523ca4713192d46311898c969f18641b380bb225220a43f387e5266a4e6464a83a703aa11849dc8434952b0ec40b184050f3a2a525a2d06521692d0e37e8162903b058c37e83b10c16240c0b18edd055619ac1ba911d224e17cc37b8b43153648dc40e4b4393c6291e1fb897692b311041d249038df6058a40ec55b15311f3640e91288f3b07545af42ff8d263e6a0b1c16305fe279a345c62b2201121e34886270b510bfe1d8912905561f343ce88270faa3dac243868b0e0a058c48182ff1431240e0b189f48f9b121c0b187cd0c3e28723e6c3b10556209c3ea88290fce182c34885a10d66129455992db0fe20c042d5479d876220a43f388270faa1fc4555848702c60aac5b780a116da1a4486692db06021442243c48702c60ec489488290fce3f844eb479383920902243c3b10c16121c332ca470b41121e7f985fd0c2a0aac1d883a706c6199424391b68bb3176421846658eb206ac30586d91052209c3f387bb0faa4e647f486bb03aa198418d8665095917660d084348143271c05082ab002a26ca2a8d129104e105e3ea86951fd10fde3119210814302840b189d681430ec41fb80a106ea1dd429f91291042401420b918481430dd41fb80a105560ec434587752252209ca34941716a215443ac853d1e86441426486fb22050fde1fb879d16890fde1d883750eea14fc8948821200a0fda050c16307620da40508b4f0eea44a441090050a7e505c5a283f787ee105e0b0916687ef145c2499313168502861b482ab07621e4c05087750a7e44a4413882128d240145c88161230a4c4c5a840a186d21f342fe9167082e058c47f8903014205b41fb8030882f0da411e911c87ef18cc338866b07960e9490b85b082c70ec40b185d9082e0fdc84082ab0ce220ec5a945d99fce105c0b1853f05561a3c2ec89589fcf0fdc0b1853f0ce23f9c8209241139141067f382ab0d1e434c4108f6f0dd618a48524fe7a1020aac34784e50bb21aca5b3c70313a5105e1fb908102c60aac1d88671082e410429f868f1fce406441b88350fce1f547f08f6b1fd22d9c4e44fe78a7e3f9a820c41707ee42040b182ab076219c45a94fe793de13942a291110356428c4e84b538a7e07041b88fe709ca151488881ab2146262c8b889b2882f0aac20b81c116a52d9e85181aa96a70dc45b382ab076244a4595c829104e1fc43ea8817060a4b6a20bc3f702c614fc1558417038241044df441782c614fc155868f0ce219ac83443f7a102058c155868f07620fdc2a184910a8e06ac8948ab3104e20843ea8f6f05561a3c20b826f22e2429459581c116a626fa852c1c11fcd105e0b1853f05561a3c20b89592042263a20bc2ab20422d4c4cb43f787620fdc20b899087ef45c41fb89b896a71a3c5a99018a12f4f1c84e90d2a12720847b79020a1030ec41fb9129136a20848b88f6f2042263220bc417204141de0e08b1aa0d346e480c83bd106a13543ea910ea07b276c2a389d88eb313a40d5466d8292037c3ac41638762058c20b905a82c70ec40b188272251058e1d884170faa19b4155868f07ee058c0d586e90c522d9ca3482ab16563f9e4db9171131d2d9e4df9171132d2ce61e484549657153c4ac466d87620aac347866d0c160db48be466d936a0aac34783b1225220847b786e90c5219b20b1c3f705561a3c5b386e9204217340b189b50cdb45c44c643f783820aae3368b2b07620aac85a88211ede2ce41fb868b1386458c1b487dc96731a2c7f3466d96720fdc1d8903d16560aac85a88211f3a1a2c337866d20d2150c4ff840527064dcc4c1506987622cac15590b510423dbc8374fe7a0d2270a5c8c36922cd0aae15583f78762182c59586d910423dbc3459056855741dc7f3835117220d2c345898316720ec430586d910521eb43f3868b0cde19b430b82ab2706) (ReplayFast.packedGroup 6 0x23461e991a725a522d60ca8d10913317d42f2910123951fb611086570b891cbe0a081188dd743dc12180aa8a5b0374296829e8c4f034406e8bf685e318843128a7e85571a1434d82ab05e252042cd89bf159a1894375919510650bc618991191f920144313872f05e20dfc65b472f8c4e0bc465c46278bda17dc342837306921cbc14a42f192e607644de42ab8bee0da43428f7922323f244b989bd0fda267a13dcc350202304a100c0dd0361043608682f1142608041b482ab13622714557827b0c4e26143f6c1d90fd9189e086836904020bc44e28aaf04f617dc2f282a91fd50bc608683690bee1a147bc427b8bda17dc2cd8fb1257e0a42100c899055604341b485f7223a22d44688abd05e222642cd859f040217dc0868369223a09ec18283071866013c468862719950bc6342866f05e2427a468c10d0fe70dac4e2427b916a07542fb810d06d244742cd859f113208041558cc921e21fcc13d90f68fe722642cd810d0b3e080415587f30b3622642cf8201055633245e19110916b0aac342866f116922660868369055617b42fb86850b3619bc44c82911f6222d61b182f4913304341b482ab05520e3c2f685f70d0a19bc5ab82f521ee0a423f9cd0b060a33723f6ccb5198a0c140a68cb08fa7166c38087030b811ebe30f8ffe876b4ba464643138b36167c10981fc861f0c4c640410d821a0c3c1b189b0861f0ed416a810d0b3e0d6c1b28b3d03d229040ec830e8e5f451c389c03d0b3e167404d810300610ed60868365130a46ac509433d858a08ac5b0430f86fe32e20a6c59b0b3e085c0fe410d821a0aac342866f061e30e40a6903b05ed030e09980c2829b05344d8430f855633d42cd859f06160c3a0a6c59b0b3e0534187cccb03fa085c690414d855633d416a859f061630e4187812f00fe05340f38c0e861f0b541558cf50202303c9438d20826742243a881b0821b0aac19e810d004201ac01188d1024e4b82086c33d021a17b42fb86850bca166c2cf859d0e5e4b1494c871322360aa413281d51f62079c149808300fe024c01889b1014e17942fb92c50d061a142ce80bb076a0c3c1a78b3d1632182c3e9811302663e043d747d3967a029c2fa8683033a14c43d7cb1f0f5e2cba187c59f0b3a05840c58fef24c20d3c59e8b19165e0c3c58f47138bee1a14545834f0e262a3a397c5f70d0a426488d8713a3060d1a19ec10d05561a1433782f5067a189e33782ab0d0a0bd431390f70e26166c33782ab0d0a0bd47d8879b0bda17dc542920b151e400c06482928e27189c1a889848c4f19bc155868505ea07542fb85e504f609a4342879b0cde43a213dc59b05360aa415b8abd1586182c560827a867b166c7d885ed0bee167c036804d116a07941548292862749e463b427b86264e62086c10d0b36167c137820104f607cc666838706fe0cf43e98b3c867b332c66385f70d0a0d1c313833d17a6092444c433d99960aac66486850b3e19bc19e818305ee07a451982451961189e34285f7068e0aac66485e504864b14134833d0d0a17dc1a382ab0cde3f140c19148867b060c608427b821a166c4b28963137e09ec2cd8bbf0bee1a142cf911d231e2c3454081e9152109ee1bf8a84821b29bc11682c50b36167c13782010556189c0f990b9199233343f687f3070e0e247c18713198e31dc19e827b01ba1cbc0864a6f858a166c5df860b26fa2c348dc8b4514dd46e62cd8bbf05561a14337834b0f3a0bd2878c36b137e07cc54742ab8d0a0e342fb8385068217b41ca911905220aac66e8d2119e634d41388a8f06620c4463890f118a546de8dd8d628843167421051ad8c164cdc89451198b36167c92851038492092c6594c9f97ba2f942548bc6978725940f988b496834a0c6054ad1a20633b2155c6cb05552a162fb8685223105960b28ad08557166c2cf822303fa17b42fb86850b82171c86883f3071a0e543818397070a0d0414882ab150a3fb40ea8b5f1786327c5c44a85950a290400a8a5a8557166c5c2911306a22a3c4df8b4105562c7a8d5cad9290e484a8d3c22116a143de2cf90f6a34332f45e8840f1975467e63e8245190d465638790b4a133465484c4fed8bee17947f6519586a60d445684fc58bda17d434285e515a223447e28a32a30b2f64688840f1a25460e45988b52685226644c8897268546061398c76a2f331cc64082d7190d45de1f98b50a2db084c808516599be32d41238bd6a2b308341078cb2a28f32e467b82db183144e633b866f0caa1b4289bc59b0b3a13441e851339ef648145205119a6860d1a889d2b7190d4446342879b0bee17942cf866f06c60bd49058a9b200602cc134510f8d0a19bc8bb5105806e083484a50f98b3e167487c4ac18c46187c5605103982612a46725101832e10c287fc07d00f6171287cd26120b109562cf825521ef08640f244378bea17942ce83e9086e0ee2384cc9317ba318406b81410e1143a690580b32005435608492e49d6b0b6416d8eb4970b2e1450450d187e22d42863c0a12872431a867c14103612e160d58b84a0fb0fbc83e5007a0b6401c57850cd83562822865c1ab121942ce3ac86b69e57124c79550b18c22489486950a58bc64c32851c6ab093241a2556c63707f6117a454c8a915594206037806b0a01414e3168053009a0fec82946318c621aa49f0506b80d6)) (q (ReplayFast.packedGroup 6 0x445488011017e17b42fa8ca4955f17b42fa84588cb3166c32c4a9187d249fa32cc65920e92a062ce821094ff356c25d8c4a94df16741dc4a47848a46d2519cd651a8e12fc62546658c16199245acd49116a12dc25c8c40916b351425f8c489133013c08487328f634764055476f8bea17b422d40fb87ca44da008c011183a40ec07d476d8cee1a0c027805309b503ee61f8d3d002230740c3819318c203ec649472f809a45d207dc13b002230740cf819d1a222f7406b80fb211e4b0a389c3ef0a011c2632d91f48d9f09d43b6437d87de4af212fc3ef0a0d087e0809002840319542e041db809a1c4a07ec59b0b3a2ef207dc2430496092465d90f719c90046008821f19f60454107820d19ca095465d401181f634e410f8cfb0286004461f80f703b62f7410081190e7603f43af86ce8403087c67d859f05aa0b6c16c8cbb1a22097c0f441db802230fc07b80fb1a72087c67d814301b603f408c82d505b632ec17e830b199d03f6023821f19f6050c01a873b20964b4c185814d199d004607d8d39043e33ec0a18035009e08041be873b0e121cbc5fd80450e2e1d6c07e8cbb05b64bdc08c8c6101ea00440ed873317ba092c5618d108e67167c2ce803b148d03f610f8cfb02860df439d81150d0a19bc07e82d505ee046407c8ac318c11cbe1be873b009e087c67d81430e5e32ec01f90d518c203e408c82d501f91cbe1be873b0e5e339407d8d390e120804027821f19f6050c01a82db25ee046463080050022435438b803b0eb62f7412381da8e5f013c10f8cfb0286045412a8cbb05b64bdc08c8c6101ea4354039812e8e13038406f8ce50732324a1bec0fb1a721d7c1be86cf81c203545578ce517f6333c275c21304fe40421bec0fb1a72080410f8cfb028600d4825804b1a6e0df41f38d4086fb00d407d8d390402087c67d8143209601145fd804b1a6e44dc2278d3b1a7e15840248ccf043e33ec0a1859106fa0bf465d82db03ba230c0dc81bf19250df608a86850b3619bc7d882f884030f4c1ef83d714de34ea07dc21f19f613ac08a86850cde0be417b859b1f62333c1828d2301f60df464940fb81f6318407c821f19f613ac16a81150d0a19bc17c814302321cdc3a98255040113ae07d8c6101f2087c67d81430d9e046439b87530e12324c275820184023392275c21f01f6318407c8cfb02861b3c08c873d0f0a13ac1908a331a811c261cc8709197603ec63080f9043e33ec0a186cf02321cec3948ce50e5e2f7412386ea8e5f33943848cbb01f6318407c821f19f6050c36781190e761d7c397824511691cbe8da8ccf029a3502384c21f19f60bf466783050712348a375c08b01b202aa367c21f19f60b6c07e8cba81f703ec3978c9281f7087c67d8143022a03ec06e80d701a233945ee8bfb04aa00ec0c4804d088e43549708d3f187e2a0453840fb843e33ec0a180fb036113ae2cd8203041e3504672865907e2171207dc21f19f616440ee8cbb01fa0b5407d40fda50e350207dc21f19f604542c881dd19760954672820f0eaa1e043a98737028600d408c811f0642001407e80fb0d2a1c6c40484eb05ff205435941dd8eaa1e043a9875b0e6e050c01a820d05b64d5c08c8321000a004407e80fb0d2a1c6c0ed81dd0e3e183c3f082fe854b167c54d8361250d087e2cd8a91054a1d6c01a9119199e0124557821f19ca081c3998c9302821dbc137827317f64b243d887332232333c10f8ce5040e0124367803517ba1bac38447b1843e339488c8ccf006a0124152875b155e081c3998c93028234e4367876f04e62fec1378abd0e361ec487a807d00f242842378d3b0abe1b34284476f957a1b3c8704733843e3394152875b2232333c55790850e662f740cb8d3c8e671bac9608c610e5f060469e46eb8b3e090c12391cd1975087e152875b2232333c5579085043e2fec3978bdd01121bac64980ab048643dc53f8cba8dd7087c5fd872f17ba0224152875b2232333c55780490d9e421401a81410dd632ec102871b0e660302397c38b0b3e46cc65d9119199e0a943ad87371a220b7496882430e5e025463080f9023205043b7472f8bea17949cf84310316065c6308c9301f21cba10fc2a50eb644646678aaf0e6e013410f8cbb1132324c0a08ac10076024c80180f504b63444566c2dd0231096e2fa85e504b6068421891ca9583446466782a50eb62abc10f8cbb17ba2b041c58d109587063469e421f809a087c15290850b3e00fc93581e523660b541218bdd23c64b0409c8c6121aa30fa44cc2a50eb644646678cbb11322f7453fca7f1a222b0612592d094ff066469e4899832a226453f8d10955f34e42cf80e101aa036c06f8ce517f62f746498195236622646888cbb14ff090c96846cf87a61b3a152d11905491dbe1c98c928d9f166c3678d38854b0a94691876f070233923b7c2a51a4629fc06e876e94ff333c1038a7f0d96350253fc2a51a46333c02480350b3629fc38b83d305de350253fc1410edf0e0c64946cf87be4b4c69d86cf05dd0a966678a7f199e1dbc1ca8ce5040e2abc69c80e1054a2af62cd863d1a821b2c2e04aaf8b362a467d98d4094ff09c453f4a8b87ce115253fcce514fe3502540c4b30b36167425c84bf1a76326469b4a7f8b361b2c9674a6fa26e34da12ac6850cde095417b92be94671ac44b1c59b259d) (ReplayFast.packedGroup 6 0x24602d801109521cfc5ba8b730c1a1b6480093dc80bf000402d8011074e17dc2f2805f01b2024410f928d01fa09ec6738c7d186a33b425d8cef032606646098ad104d203dc39f80a9149d09ee10f800108d609ec1c98cac84f700041898399061d096e66e830b1a15087e10f805e8123017c048821f81b6000464d80d9073233a2048c27b00be03640678bf70886087c0ad83ef0122096a13dc399043d096e33b8683088e137c280421f80be03640008c7d000202fa048c05f0002024410f85890afa329a10fc0db0002162c64d40918cee1a0c048854f09b1024602f809101b200042c6815598fa02fe2358cac8123024402f80db000217b42fa8c9b1aa215c422a409180be036c2cd859d01fa4c746ac405f80be2f7c05f815500022f3c2c586770d06166c2ce84d9012105560008bcf0af20552094d28d01f902fe0008bcf017e064c5f340bf80be2f7c05f8be9025203f40aa412980220e9c02f8bdf017e2fa493e8c9f178e04a45e44155889e2f8406a8bc4825312cc07b805b23bd02fe5e3805f17be2f240008bcf00b619dc34186850b3e14fc05f84b309b2056c1f2850917ce06645ec8f8b253229c40f482dd17a102fe2cd859d01234c745f6405f979202445e380f7017e12fc008839d00bd02fe5e480bf178a04a45f080e117aa13ac5e98001179e0e4c1858bd682532fa405f8447178902fe0488bc9017e2f9c0008bcf01a62f545e3805b03322f6453882d505ba4afc5e840bf81aa2f845f48001179e15e425984bb17ca056c3894091979200045e78155017e12cc25f84bb17d22f942ba8091178a03543898be0812300045e7809117c203841cc8bd4817f02fc5f080e117aa00041cc8bce817f04a45e280d3017e2f52094c011073a2f240ed8bcb01fe017a000c0d704f6000495980bf88d62fb2048c44317be12fc2238be8800309ec06f80cd00220e9c2fb86850b3e19bc01d91b3000228b412d8cbd009a024c2758d1319a602441998c63068e04a410f80bf05f6307c69282dd0662267a199c59f236632f400883a70bea17949328c1f25a2090c81580bc8253037c0008c4301be000413d8a2d012613ac66980cd062202fc692409181be0004008859f04f646cc65e8a2d09d6334c026803b0126400c07a83a704b6016c3af873b0122310c188830b1a4a0e0467e40919a2600ec10f8acd183d017e02d805f08410006068827b000211ac60340018002062c02688990076024c80180f50772312a047c2dd14e10006094804d0076024c80180f504f613ac235859f2366015c02d805f00ba033400880390cee17b42c88447088635b46a58c5319ba31c4662839d043e02fc0e28c2b0dee34d408686e50dce0e2c08c87350e761e8c3a487070ebe0efc048808f000212f42a385e102d20ccc390438b9856167c8d98cc505ba49dc1c58d2088d70fc432c41298126013401d90030d061a14094811301ea06741dc44218f4e04b21dcc12900b6017c0088447088628cc6a3812d073a1e9a13dc0dd01be1a0c3428627178633a402680930076400c13d812919de062c0ce811284f7013401d8093200609ec61a889918b60ee421080990e6e1d4c0da4421986a2264342866f0cee1a0c2238ba1009a00ec049900304f6045400883a715a233bc213857d0a790ee661a844711321a1433786770d062e842af8cef0403109c29e41b38b36080208fc0d70132469498a411181f24bb205fc281019501860d9811e802300449ba801115020182033c59f254e46cc85340618222019c030805d04062cbc0088bdd084202fc2cf92a918562d1493581e505aa090c61c8bed23c64c1a088c067165e4aac5a240679ac62cbc0088bdd084202fc235856700ce03741ca8ce880cf02fc2358b2f00222f7421091b7183a31840a4859d022200d438b8067210a1cdc3d583b900222f742108c1d017e159c6a1840d08562f84056800b001e4ddc27183be822302fc2358567165e00445ee8421236e307463081490636167495783b9187e2fec5f0840d02221c5a235c0110b3a2af45ee8011084246dc5978c1d18c202fc0a4831b00221084020859d24fe0ee4037842b25662fec38b8067210a1ed42358d4317c24c5463180ad265a3eac5ff84bb21aa310a5fdc035006e00cc5fd8bc698c344645de4c3980222f742ce92ae965f00445ee859d18722cbc9578bec988303e438e4c398406166c2cf8d0b041207f466e4b2f987202fc597801117ba10848db80bf01ae00cc0089255263e352a61fcc1f030e318a61cc0bf00222f7421092a8983b49540084c0f8b36303c5a84c118416083c66292ab1a15303e89c85c497f72f449558bd6843f013c10f4bdd802216741088d68840b0814663477383721dcc14f4bc381ba035c5ea4bbf829204ec6244bbd809601246684a7f94fe351a5a2d119214d2cbe0a48b0d828e3402537c2032022429a516c0df25bd10de50481ab15c102fe0088b0d017e28b42f685f70b36167c537927f010610dc9d98399071249ba516cb0d00222cbc2cf81970326066493f808307320e5c88781e719e62fb46858d21198a09245168c2a817f2cbc05f8c06965f2a040084b0d802216741088cac8fdb166c3f64a2d8bee1a142f2866f03aa0b6c17c82670cca28b2561cc8d09d631dc1888c2e9583133422a4abd881a0ee2548c13914e1198e3078662817f))) (q (q (ReplayFast.packedGroup 6 0x10403a82d51ef61bfc196833d11f6518c449433d906a1f5401e8041063a1adc27087590a6e3c220bfc019007600fc0bf833d0dfe15c445388c1128640840e0883311b21c3c4038f7b110d15c634d8ba90e06433219ec17f0d360064456893f11960dc419e451186be4ed219ec2c117690cce05090ae82ff42ac0668613067a1a6c00c817f06960d5c44e8371285905fe050869b003200f401f94391f260afc44e88d906e22ed2066c0a1007a00ec01f80cd038205fc7c98881101a23720bfc36106ae2202066c03b007e286c44983611019006600c817f10b502a630890df1cdd006600c80a90a861442054c0cd00320ccc427803b008202a45718bb9127d02a60668019109e02a42888fbd175244f42b8869711ee20bc4794511819a0ccc05486ff127d033600c912b10423dbc41487e50c0a18842af83330a2218fc23180cd206115c6199884f124a44f4473451ba25620847b790308a230fec89588290fce02a401d80410a2210d430c90ab108a20fc56c88608a23006489588290fca181423088128a0b0eb41554333a0c20ccc41f8847097a0062272c8370fca204a25ec69b0fed0e4e3108640867b0db41a8833c85573dec84e8f7c82ff1c04054c01910da02a40bf82ab0382235c8b8938111790aae0bf859301520064436868f07262114155834b10da00640e0817f0d1e02848b89439057e12f45cd88dc897b02a44368019038205fc01d804105622b8c46983ad169e092c1228d8e855700f401f84bd063642a443680190d1e05fc2c990b5104e12f4272880b092220a43f3851101520e4c0e082431172232c14082390c5e0dcc158829105562d3455588ba89cb21b418d817f00321a3c05485930726070415f879b290222e225ec86d02fe006485a88270faa129e34786b487273dec1a9831d058250520bfc0a9003221b43478073008201d41c988270faa05fc1968913118a0c741a986b705c31de418e82c1094e0b842548cf882ff21b48b8817f12250e4e7b680a990da006405488850726070446b40a981520e4c41f40a990da006425e834b0152070444044bd807600fc25e8881045e42b415488dd04ce20b430c882911a64f5446d44bd8032070443644518c421814281442f87f21da2210c3632871105e1248ea4877f139c34986b68773182c302895a87270d6405440c59cba0b7473a401980321be40624379831a3e02062c0c5119a25741bc838b8c260d4c370882907031f9c56c4379912e0cce1b280a8818b42ac00cc01902aa21b437d8019109e031400a88dc818b213c0628333104e44aa199c417109d05fe00a88da803300640bf427b8c16184c446401980e601dc8b8827b0a7e41741ad817502c21bec37e8509003214f48af884f00ea01cc1968a7b162a23044a1888705021d641a98f00803301cc03b835b0dfa142488d86870d0a19ec82e816102ea09ec29f91710c7208e436b803d007600640d6933d089e113456b85ff0c020ccc48e890d246e2412199c07500e60cb401e80411e122c54140c8c1063a250a13dc63906f208e4039807100ea01dc3ba8edd1f5e0a420bfc96b124201cc01e803f00ea01dc8b8832d119a0c740bf89330a0a13947568df705ba0d6c780417f92d624848b888cd063a01d4039832d007a00ec020807706b605fc784934b035905fe490905d02ea251c0b0896b22e2233418e827b05821a540bf851b102a15bc859427b80e60064097417f80e601dc1ad911b0cf61a1c26c857f0a110556490896b002a238a094c089019e1ec48eb40cd91da150c47540bf858618441a7833681530aa49da40578c0a406a02ac0491c8e38ac02a80570c2a02a202cc0e728ad015e7238057025239240248e2b017e01540668fc91c4601646be840f1106091c717864f1ca504a602a80cd0c9a394a066c0491c5602a472340bf80aa012471580bf1c8d016602a80491c56391c02c80bf8c2e02a67298091842e0f9c2d785c480b301146d480550bd6178c6288c4f239610bc7274057a636391202ac0451b520244063809100f601247158e4703fe16bc729400780aa002400380050006015c16e805923c902467238c51008a36a40488c4f08a2027a048c0451b5201247158e4718a2313c1438282811f3f7c8c581f880bf183490c405b8002017c02d8c2f032e312a02dc05f0002016c0c7819d194d016e02f800100b605fc0c58ca680b7017c00086830d0a044c054805b17e6035406981551935016e34186850226024402f805b0b3e056c0cb8195017e03540698d510b120fbc28084b319de46cc6128d1d011e330205fc19701523012048c05f0252033413d8197180a017c09480cd017e09ec34185f5032e14c406a8d511ab6017c053928d01fa11ac6128d4b01ee024213dc00100b600446508c0b17e612a407b80d50236326c39a928d01fa1d0410fd2f9192d02fe000817f17e6035405f8c9a819b017c00080cd0d061a14054811302fe43d41408ac282531a0c02f80a700021a140948c7d1942302c06980e101ee2fcc64d844301524a3464b811302de024625d80908253017c2fa86830d0a065c0bf8531022602a410f827b180612ec094427b896603540698ce919da03f425d8ce6843f087c09480d319dd04a65fb8bfd02524aea10fc68300be029c33b83bd09b633bc0698bef01ee300c0708090815300ec2cf859d0e5d) (ReplayFast.packedGroup 6 0xd433348ad85a21e82453c0eb0579228e7b4935e913f04149d2489d806e00d41a7948c8ccf1eec3bc93d30cce0b8a44dc22b049e1d8c4149024912f4b4416e875f0e76006a00cc01920f9224e00c8a84911b006487c488780322e42205c0190815221600c900c910700647db477f80321dfa244c0190911105600c84149103006454f442d803210b243cc019284d1e2e00c878a90ef0064a42486d80325042433c0192799218600c93a890b700649ca4857803244ea429c0192715213e00c9008908f00649a2484580324d22420c019221120fe00c9260904b00647d2482380324822403c01922f5200600c90c48fef006486c47cf8032430a3d8c0192191029600c80a4856b006415a47ab803220923d3c01920f51e8600c901c8f37006480145c38032170a3c4c0191f8100c600c8030810b00640424777849209146c247758c1644a4595901a8ed31b4ca23476580321a0416882cf04662a7a3a4c6830cf219fc3388b988e7f00641f7906c8cdb0f7c33647358592431a397c6871f9d0fde01b83f68e4306ac83b47158a86322a326c5fb0c991c4e36b8b6a8e1b0fc460747098c1a2e0a1a6c34d0eed1c1e2a2911e803704e400d427f81f24b5202cc27f00b1001e12580068dd7126c83846e781424522372c0a122611ae6050920a85eb028417a42fb81420bea17bc0a105ed015602380548cc7155c8514659856e0d649c4464f846e4e82326c5eb21f519161b38ba68c7318b49a0462b8daa4e32051c5f50145189e2a19116803703dc08c400f881e4d7439380ad0006003c00d45d3881e0a0219ac70f1f060b0c90285d30669178684990d28b5f0134029845710ee16bc2ae885f10aa014c026840508b218b421088688b5f21dc026805308ae14fc7c385af109621643b5904720b61ba4432861d0d5a4f822d7c053009a0fec22c86331f0e16bc43b45b9a0b621922d7c85f10b2219442885a18d2e2ea22c4c34f0f1115d6029804f09324d4a288c47321b6115c96391ee894b39bc3e78fe0884344ac7fa8bf085f3028417c440188021d6450484e313e510064ee89d909ce27921b0c2490dd50cce00c8fa685db006463d411181a204420eec14301ae07747e942e184360bb491e845c852f0fbc38440af849602ba140c0d7262909ee1ed8f4a84f309d41398ed8849b371c6e082711b9908b6154918b051e3f6c9aa41559712183c121832f15b21e84413913280ef04fc09e8f1280eb282c1b689ba80e71d6486684e3164901c60a78fee8083098c13481c903cd00fe1c2918e807b0064027909a807700a42008aa724ea10e200ec03301ae4bfa00dc039081e0f6c87e4019803a028400c82bf0841006601e801906a200fa00cc019007a005401d80411109006601e803b02aa006c3058019115e08b41b58b6106a2224c020c3950ae900fe01e801b216a20847ce803f104e1f5401d831b26f100fe0aa80190cd222ba01ec03d2252006a01ec24d02aa237c34a803b0636006c30585931052209c3f387d51016168435c84a511ad00ee00e803d007e42a200dc24d11b60074020801900e601c401e803b003600fc03a8077050209ec4af83610aea07e4179880d05360dac18d8327270e256c9df862304f2255213dc88d04f60d4414087150cd10a0600c8840849b0ccc00e42299b7209cc7364155a1560072066c5fd086900764228155008200744b380cd11c64cc40208019003a22cc06688e3108a20847ce836b1efd03360208155003a259c3028845003222cc3118229019a2544126889705c223fc8698463052d0936020801911661d944ae422980820064459829b053a144444b40cd8082007400c88b3108a01cc038807500ee033447f82e1112e0d4c1148f7b049a257a066c01d008200f401d835b037e03340d189210e1a251a00ec01910820a042c4801d05360a74288883e8b130a0442280191082181442383b986d64df2140c15510cd00760aa88670df2181400e884500320a041dc8375113a005444f43b98c0a188c18e869510010a061b48019115e4df41ba88de803b1bf42d786a300ee0554354801d26260f441dc88450c6e0a042ac840508aa1b642308829104e1f943ea864526f6286a140c15500321624453893f0502250c411893a8b1316240aa86d9104240142dc8a1b246e24b22dccfff0032175c3119063114516be8a6853f286a4c4c37c884502aa219c42988571fe60b042498a8884f31a7c13c458ba1e64dea0aac6ff0b160d6c02086fb02a9162e37f80410b161bec4b5458b8082162c37d88cc8b171bec01d803f101a010444b804106a601cc038803f00ea01dc196831d1d5207644af4589a196253a2bcc0a11f2515d61b293b485c300ec01f823306b23bb2020c041103e0064810884082ff1a640bf404185c2010400c889f0aea010444285790082244c020858906a622f22c4d093216915e602085750666006444f88851226198c46b4575807600fc1b2880c8ae31a642a28502867b18ac2dc42e1808224620bfc5450dd1033601e803b037e14dc0d6404180320104456902110661c3c894895a8083006434d80cd0dfe22bc0e0889d003222bc039803b007e010403a880710f20ccc196889b1ef60d4c18e882705c24582066c6ff02fe0cf481088330e1e434c01d8041019a2b8c45d40cd9eda033219ed02110661c3c869869b00e6)) (q (ReplayFast.packedGroup 6 0xf8404243af9af238844698e1085033d7c2b38f628163091c058414f808a369a099c0d301b235c2096c55b0a0d046e193870481ff051409c8e1a818304cc06040f7827605246ef406182820182072c0ed0915026630a8b808013050404c8c410e7600243cf83ae80e31b542af8a8100e2039407b85630aca053c6a78c21033a061c1f281590a7a14045f18c65081a12cc2688281188a1c9c07f8745252503de07280711502157c6ab8c290ace35841f280f7257903960388a810abe03940968d570ace046c6b0412d8abe158c2b28d4f02370f9436690ec81cb01c40728d090aca33fa072c0710abe039408d8565029e17ec0d0818d025917ee08a86d50da61a0468a82f705b21432096c56517c6035c36a855f029e31940968a95262904b60a0908e82370394038855f1aae159c6b084ff01ef1b246b740e580e2050454084b301ca355c06f85671ac2359c2688c5101ee046c68f82d92611046e07b8141034206345f58c6f011604b48ea8743210a1cdc2e988c520e6046a072c4b30daa157c2b18565029e353c2688c4514422a443a182d9210a34540d0818d17c6319429e80d7264101c654080710abe32740728a848a1b253c4a340e587ca039461884d102a61402072c0e5195e07ae364936481cb05740ac8c83181a039436985ef0bce1c14286865d03d62a4418584b31f7231e20f5c2d505b60b6463a8c8906ca07aa286c387060e323a19ac1530a0d053e2b28d5281cb1b24657407180e21b54369855f128601c43d2855f066a053c0728d61081a359c0c08193032e06646378c2917d6470407c80db011602b4393873925aa0e5c68443359ace1b542fc85e70a7a065c21a414f82b64c62072c6d50abe14f46b385611ab901c61c485f90bde116c0728455078a448433f867520d21e942af8335029e1584546807109b2056c0428a9f0bf62a3436a86d30abe0b141b589051402286446f8a1d0d3e457c30f898514262eac2868ab28bf71b4c34085fb0bce1b5c698839107321c140c981971a1e235c1349098953f039436986810bf617bc2f386d7057219747da895b05220e5c1c882f504ca426468786d30dae23fa546c6d30dae27120a7c5f90bde116c0728455078a1b4c2f3855f1a660e5c6848399151a1c1432e8307060a314466d814f12b52a3633f86751ade1b2426c814f12b60c1466d43358bf217bc22a83bd22421e9419a8d3306da34cc36b89bf200e0e5c1828d08866b12cc36a86d70ac2150c4fd89b900e22a3461e90191a6220cc0c983351522306a546c6d50dae0db44dc407189a234b46ae8071033231a41988d188f4b1e946228389072e349c1838cfe8f4b19fc33a8d570daa1b4c49090690bf217bc0a7812f004a04246328a8901ca032c137845509a20f146a793050fee080c6758d530722065c8e087a517c52a262fc85ef08b52a1e2f285f508692a16655856119452a062f785f908a929ee31d837a94e7095c9cf4a71809201146d84a6b84163aba52fca5f14d6081c7684a6b9dd2297e104820f1d9529760a391048b0308342c04795842607e239ecfd506621cf43ca83548e5f0b443974a4f86e2262a456c6ad09b5004e1b9911b0e264644456400b9f7612a400580130f2d003e1ed800e8bab1754a114a3787d2122a00cc04d003128ce1f491f4945b17bc2fc8458944b00d4958415182120542510c0f7252513ce25d80f709e527a603f8b9e92d73ae478382db1c05246631d8b9291d723ac48c4967839e07f24afc143028e376a23fc6e312ba11fc535495d92ba150c2a28a5c92bb29cc2a08a689233246452049439242250c505495b80a2085c042495584420af2492cf9716c5072e0e581e88eef1ddc492447f8a8e297a23cc47f08f202124a8c5e90bc60134029845e929f253c2a1854515d9253e57c854715dd251e5838aff0a822bda4a1d46d13ed24fe6cd8417882e09141258d94882f105c6c4493b86da2b3a499c36d146d24b603e80830579249675982471b3105565758a5b02aa2c7a490c921140215044fa49218a8a150c4f448df91be282a48ec371130d24661b88a2091d70db4475491392262cdc1b58ab892270db41b88a8c91ff24341b588fe921b2624482c36d133923fe1b889c4862b1a6c18a48fb907626fa47bc0f901ee383a479c08300fe1402476c289087e17fa475c36b1449239e316925291c70d3c50647ef85960792349c4990ed1102e10790948813102420544b58d261fbc3ea918d0b5212d435948df93ae118c50e48dd863a1a5435b48db899213fa46cc0812295088e10e822305f1181e3038463062d235e1b18f8a91ab18943108abe91a7091c96148cd87da0e861d083b6820f14c4083812682cb05941b68371150d232e17a82cb03f1231606d93148baf0d1c8fd868505a2220219ac34f066917562eb85d5291122f698981308f2f4c5c207879682cf03fc0b3477f82ea1dfa39ac3570e691bbe2a188bd0dda1bbc3e88f8c9183062c7c3423984720dcc14a48bd907220ac2a1919c917718945c348b9a17a4b248f548b787f248e486948b3a19a277244ec11506360bda44dc097017921fe1f8848a90f70a749d643fd87fa0e923bdc6bf113d199e1a5835b06c60d94333887b0ef621fa333c033006e184c333889b116d199e7bd88270ef2199c44e88d48ef71dec44e48af8c0a404c5f84667806e) (ReplayFast.packedGroup 6 0xebc01683b70c0a1b7c46b827b10522e7c3f885ee8e8b2cac0d8904d0ea6012c0248003210a02b46c543af837a2bbc3a280f5075d204e37c846106961f7e1b183650ecb2fbc36f88290fce1f9440987de89a313445e48b2489a32fbc31d828f052a07b411384d10a7e117c1de86df10521f9c3f887650fbf284c4d88ad913091d963108af11f3226fa2f7c8751a36218a268cbc70dbe20844158f6f0e22416c2b48a0480330064071c63d184100663648d691f0e0d6c1b184fd09f6006437c85af0d9a0e441bf8b2f0d4e1b1436487df0eca303c26684d10bde038c97d91ca8fbf227c7ee8bfe8ecb3a8459581a514ee31fc64287de8cdb1a143b2400f81b6003a01dc0b5007512262b3866c86cf0d9c24440b181b202c22c0c1430b011bae1b589048c1323047c041cd8c1221ea04ec09d0399198e557876e87cb03741f240f7828203da1d8c62d07610a5e2c3829689db198c443440388061baa01bc03709d9047601a811c90a70d9c429484f8c3e42c23c5c6d50f1517f636a886c84f3028443341338bfa213a00cc01909fa07ac6b440198c7a04cc074827909fa07ac1c886cd1f0e23b41b1836506b63f7464281a50852024c6b5801891db3e1c27e81330c7a03a413c8443088e0e4436281eb0d9a1a9c26f867f093a23b41b1836506b631fc0d2842901260062099c13309fa07ac1bf86cd181e17be27e84d10bde47740974b7390b221444328697224504ce266837f09fa07ac3668c0e8033112400c92fd013e04cc0e68b7298533a0470f830b1cd917be2f785f908bd2bde23b80848ea30dfc37b4741843a074a24dd3af24aa126c26f43af82722bdc0d887510ea61d048429293075d1c865048721170930861bf93130e0906260c4850e902320443a08751219d059e0468166860b0c1c1828e2894ef033c75081b11b4a1d44844930b1bb11f7e5ff810e81a3034406e8dc688ff1f7c2d1441d88fe257453b42878d92465a0e6c28703990a361d38011051a0a2420e405580aa2bb49948f54983f178c2f58290983b03740688dc89837051c09d8e34981f39447a483071e312f1e5098bc71415303698182d303a20992603cdff1bf20b5c6f94c05828237e2601cdcd23a636725ffcc4d1a620c1c6834a9180a647841e58a9097f703bc8f44bf78c421a6c901864297df180c304897e97d726c44b8899f28de261a5eecbdd1c0d2f8e07490f4947f0d4c51f48ed86c6227a099c8ed013d033e09980ce97c314ec27f48c58022425446283d51a852f7e293939c97bb3c3c2838ebc97af25ec4d389b9235627e25e4c61f0c46265a5e3d0c121692f1633786850d061ec25e1d18117e504ce06e8132950b186413445f18bc617c2378c6f115092ee619382f49733496416981d105251136226904084f30fbc245424d84f209345cc8ef28147494c0514bb5880a0fec29e4095812a02f2066c5eb01992eae28f853c974f2e6c0ce8a86800b06c43aa87810eae0c846fd8f0b14da00149944b9f8272455c5404b9b8bca17d421847ef85ee1fbc1794b9984ee3b2254ac6850d062a525c9c2310b852e4642282f697131be437e84fe970f0bdc179868504a5053e023814e97070b2c17c494794be1e7c38d43a187d60e8246bc8d7128e3ba2094cd9f0252374213cc27904992abe93e8aae8f07051c3c1426b8bca17dc1354b818bca17dc1344b758bd2454a3a1c5e328f104e63a1813896e7089414881c903d12dae3d0845896c3009c04e926e969b0d4451747458e8a38b2129c26104a52d161a78972947f0d3c51f4b2b8282051c6fd40c5818a37846f182d71bc92bfe5958aff1bfa0b6c7594b2f86ca0ad41cd4b2b95fe0b6416b8df0964b1814912882c95ff3aac6fa82dd1dfd072e1b281ca953f009c54f4af986ca0e6a096c3ef02592b3610a8966837b06f4566414f8096053a57bce8f1cf20c1c70c41398272376c09e8de295df496455c48d7928e235a576c13b028e38da56bc63d0b36170465641bd81ba06f2566c1bd01c203646c04ac3806a00dc0198d76805300a49d84abfa1ea117a13dc3d704f52af678c820d1d892ae655c8f051c7e0c2c76b4ab9957238c41828e2695730c1c1888ecc95670c1c1888ece95570c1c1888e66953f00ac0bd4a21944239c473182451d092a56089879a805b16740164a91839e00c2462c03901be23123cfc0470f3d1bc606e86f0951b0c147094a8587ca1bc23b9c0dd0ee51d0e0a0874295033a0470f83071d2d0f9607083e4944338646f48e851cc6225c73549478416083c4a38eb092bf3f4c845930a853b02247e980c30ea60a7493d48d7928e235a4a7d3510061072e0e581e90b3e1a224a3c2fd14bd235e1068ea6918b0f6c84a4507841a0b6c28347a5841e0b64283479f80960124712421380a2084c04240c5818a0b6416d8e5e8147028c22d41398286050409c8e14802f005c05e41bd837a035c06f8d90837b35fc06d8e70819f06f46d980cf1afd03563cf87a501b603546b847a59b02033c6db479f81ae037c0688d748e8b3b9c1838eee8e87051c09d8ddc8e73013407180848de346fc8de8dc4837b035c0688d72837706ec0de80848da71a6c37845358c42204c34d85348a1f143c24540f3818e03ca340c20f053e04f44af45fb841e141a07fc14101fd141e0a1930106410a7e8bf829e87cb034c6db43e180a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce2039c2e7015218549fc80b900e6027643b83ff0daa12c2039c0a905ce47c44a790990dfe18549fc80b907fe10c436a862d268e12c41588483107e0a34212839b013a05445618ad90d5e01cc76f83111c9512c69a386150862495432642e788ea02a637f80a90352069c25882e688130bd49078687081214c204bc5ff012e1e4a173c6d5080a18b417391cb0b12137c1c28ac30fea49743c544df8daa18b41738589080a472c29884a10d0e241429f894f0736137c1b482f5024e426403c8a3f1135162615d891089bf0e6c26f864b0f160dea26fc65d1f9217ac33344b1815206a436a864705cf18b420286170f5502a637f816f0b1202a4482894f17be14a43168af109be0e541c2832315861fd417385bb0c02192c92e8ad32396113c0d683f5022a0e9c44f86af0db2209c3dd8a6b09611abe4998351136916ee31683c10cba08dc41f85bb07962b5422c42e7a1ce1abc8e582e68feb0aac44f44df8b1202a44828af1014214a40b78bdf0a7e05cc36a84df05620e6c1b48aaf082a180432591b10fea3d8a585c1f705252abe1b489050c5a14a40b78bdf0a7e058436a8227051208dc22c883f07961abc34482bf113e2abc34d8bb7137d137e31684810ca617fc26f879305e92bc6054894f0b122bb2577c35316892b568e580c716b52b4e92e8c1f2396031c10a8b5a89030dec1cd40a98b1205bc054847b09021f3c54bc1571f960c8c0934a6190721c44419870f0db23e4453040a98b1202a424087cf08f618b4202865502de1b5409287a7010a194440e8a970392216c41f944915e102a6202865524960da4230858902c21b54569837b103a0a1411b885b0a7e11049b180a895a71fd484c8f308b1305bc36a8617056e2bbc569890517be14a4443862d0462197441f858907960f9c1774ad388f60eec5884589856e185c316865d242e0e92054cad30b1202a44df80730d2e1a72569cad32346416c5854ad3906620e4387871121a62b547c88ad2962305bc202894b0462216c41f8af197be2562577c2b707361b54202938306f52bb656c899f06a625ca56cc34f06a225c2561cf431e7a159c7494a3f8c02466c51f89ae83eb101422c83c70796021441f823703e92abe3169086952f0e6c142822495032c641a78adc94ef43fc43f434d938a284c4d8834d130929d603e8081024e1f3a3fac7f516ee139c2718b8c94d729641a88072940b493c5a94483846e120a146c62d080a1b5423a861508624fe4146842480ef306c03b8e1c92fb3cc474485631e69253e7988e890ace3cb2482c905129e158c2b28f58920b3a6c74f85611d31191e323890485cf1b540b782e70359253e7ae85671ec1252e36a900a9223194c44d49058ca203b444d48ed96422cda40ec647103923060e089c0913f287c4e2801513cd221e30b901e90f7263400a898890db15947a3468b8d5a1a2a433c86704e209d46d548679b5e09cc72b436b952e0dac58c486385b6091c51345d58a8612442ea485d841e29aa40ec6510bfd204e54f80290212253a115c613045520461f983ef0cb908ae115881c8f1f26a44dd878f12f91f7e316845e8ecb0564a0e41f583ea0a4a3abc01107aa352a3a2c40f023d1bae488894b075a23c236fd42513b919ae0f080848ccf0a4c1bd45ef8a3e15d22d0c04d00a6115a26fc2cb059a090444044d193820dbc4cc44bda08e416a24dc6c900ab1854a1040058df200141b1836506b61b2437f84d1097a126c00284df00aa2c72268c0051439126e002834b0936134425ecb35097a29d2268c34b000a126c26884df86962832268cb1d28f6466459685a11429126e5878b3f17162a0c24d82c31ef605844139201175e12448cc9169142902a658884dd137d01561a58b1700aa2cb42a180a880ab01547c344c993ae1414509449b961e2cfc541822b058619ac81243d7967e511454143af80220e9c9698cad1ab22fb49918c5287430f2401843798932510213dc605207d00161c780048033188430f8a18800b00640c6800504f60e4431e866f0b36179400c9375074232b400092d3071a004401c86770bea1a0c3428379099a13249488aed06c6235c82643a18d9217021bccba10693176429e427b8032063413d42ab8dd60dc44c4427b855600142fb868506fe0d2400c846126ea17d42cd834b06c60d941bc804d088e09ea1bcd31309c21342155c00506fe118433b85ed0696133437b87de84f719dc34186850cde2e8429e86770bea1a0c33e85e509be067c0d085d908862f12002c63d000a30820f1ca0903562d1a002c6c90009072e3d093c281c73e0429e4005800a038a02ac3790a79001600c81990df200640d088130696138413d80050bce17e436a80710a7a27744fb84350c0a1b7c24883a727ed001636284fd021609ec00c835b06ca0dfc1b18813034206f40c6819f0d8a1b3435386b1096604e40f184c50d12072c24d88d7075e2a0400281b10eae01542b2885d140625f499482aa83c71a9c00c84df093214f4206834b0c0a1b7c41487f103c60e8456191fd11ae16c43b285ef07ae2e7a0f1c1bd03c6297c3338ab907ae1d1461443d788ce0f5c03a8f3884f7006440981a1037a067c25984cd04f630b4657881118a909ee3668019033e130c1ad837f06c6204c0d0818d0d8a1a9c7e681cb099a132426186a709f60d2c25991990cce) (ReplayFast.packedGroup 6 0x71e1408ea0826b10941cd41319eb23d345ee84a91c0d0346039870480b301cc06880591f1e069c0d484a1017204c40ab8127064611c40424131a6d606a47c784290cf219c440d88410e0a1b4422285fd269e120202cc0d100e604c422380e90886216c92090f508e2112438286710d0e19e48af823706661b4409a805905160e6a09ac741087504c609883950262034403981c7035a04d442d92410e0a481c41283f1024a19e434388cd20ea518c32789e8826b071c0d6813101e203440398471050a04d4165812505ea08640424135870e0ffc238802f088a14fc0d68115053605bc0b0846110820edc0939463087227a42f5829903ee0d3409a8a150906416c4198f830e1e0a747bd893a850b01cc4208131038e149c41f8705035a1b5414288250d861af4092802c850b04c4039884101a2071c0b984410a4e0c44211870507fe111436a85ff044e11c429f81ad022a0a6c0b0846127ca3adc17382410fee04941a68135142a189414242e7870e14fc14d840d22be300c17387f313390b9e268860517ed0a1640c89c0849b230450d41c7826205cc068884100e61b5493980bb030610a4188802f1722071c9208705240e2eec9a741c7830602ec939829b02c2118429f8445083608dc0e48387038e05941268155069a3ad4784424d826a13420e3c96b17d504d65f78bf6826304d406883ff108201cc36a847108ee04c49c992410e0a19c433c83330da20e6c10884390be217ac22f833f0ccd04c6068847708e204d40d6813102c20ffc230884100e614fc293844508820a1421c83110bd6180412681150daa0e6c1b487050cce071c0e78eb705ea0d343ee88331f061c3c29a829d89060ce47bd8ace850b110422285270a7e034423b8471026a04c41ff846100e61b5421185ff035a05bc54b8227074e06b40b7816110821b541cd82850e0a0b9c8b983690a5e2fbc29a829c85e32fbc7f88b6285cf493c17381d508ba0bc429882491df114c66cb8d7b06163632297ca1507ae416c312883310321c3c8948b3a85e346b44bf42e786d2493c178920f0b6e1174173848317de14d44c24483942a2a0c52b8a6120b50bc61bd8369249e2e6475b845d21320b9c3ee82f112fe20dc40c87e7266a28f2173c2e71b26092c751445d9e023b541858e3a85cf09241228d86826b034403980b9030610a4173885b0e0a04d40e4884108e20f041998480826b11c442092410d0e1c1442d8333240e117409a815e88bb256c9eb848085cf034403992730daa11142388311083608dc05c8841090209361998704826305bc3e49463017608c41f481ad04c611dc68181250cd50346039840511b2118406881a7035214bc298810701ca03b42228447088219e404183f10b6204c41ca82e6826314c4297853f0352210403986d50262226c1738327070a4974200889f11aa1a6c0e9cf970dd104c6298849f09421a1c297853f0352210436a80b30f56094c01885eb0c0210240e9832722a2439c1b491b1113d0346068807302de1014420824d088e1124074844310b614ac51b887f091643d41e98131072a481c32284011ec904c611b897d11b204c41cd8291038e11742418095064e191420b8a591ec91176137897d048611740c187050d621a743238e9b1df23afc70480f70bc51a7634e8e4f1eae38347a984f3895213ca34ece0b1df63a7476081410bc7037416e8036849b034403988d902de09348fa8a33072a020c18885e309060fb4165863b046e0bd40e382988bc7101436a82a90462178c0e388cb024e06b412e85ff0c6607fa2f1c231080a1b549c78127035a095c12e81d30bfe1a1c222852a849b0344039816f0736093408d84828623101442d883f0a4e2562126c0d1073601cc46c816f0262101422e80e507e209341f1885b08be178c9aa912505fa0c447b186478ac63a821d2cf430ac63a4a188cf471c9e0c44770424d80e605bc068839b08ba49cc20286d50a4e1114220918b049a0e9441f81cf0e0a3adc8a8445d835a1174131424d81a201cc222918b048623640b78131080a210436a818304a6191c126890c8c8f3ae47908e411db2225c70140d180e6101442080d1088e03a4295887f070a481c7b38645913e15142ddc9d90e1627ca068c84106f618ec20280d12726216c22f8387046e0f8c58583d081a30e1c1c280730a7e034404a884102de0da446c813102c216ec067c3d700ee033c14ec9e709c62c9ca228a68819f033c6d08dd31d360a7477c45bb8d361bb4419870f149a1b622c4c0331b490256076809489bf04f470d44b1896213a42718aa889632a842738a988907236453a812701ca06b2068c073080a034422380e90a5621fc1c282e7a40e1c12068c073080a1b5421282a90c7608bc2ff82930c0203441738527088210c636a83850e0a19141308fb1035a0ba475b42e7870a214a068c63b055208bc149840511b205bc0988461024e0b9c17e927301ca37bc1e983e307e23e7c0a7853f070a04e4068442590820dea068c6d9157a20ac388856d01a241321f6c92d23e90c9678c8ee306163942173c2a9045e512c1314073908201ca146c7930482074417a415188023d82054c68f09d21a7204ec3e907c60e92039c0a90c2a0b9c9fc80b900e6027430a93f9017247c41ff84310daa060c31684b10562120c02a883f07da22ac21287ef064a)) (q (ReplayFast.packedGroup 6 0xd4c51d40d795960d4451540c1806e0302061d0cd16360d4452940c18dfe1c8205cc9bb069e26a204ac6ff1165024e09f814b1c2901de0a3813b1c6500de01b8077249e069a01bc0370252024c1c3839501ae03aa049c077035204a448280ed034e02e40498443089203041cd80950196055c17691cb045e0a4410a878908f61c1408d86c1221a07f40158126818304a41c28077035202e401b8905012603b449080cb0516393c78b830b1dc102e603b8129006e248472d8e9f1ec2375c0468c1d0181022601c904c80ef00dc0728089025240cc4be840d0172060c03b80eb01860e5406bc9211c9e0c1c78b40c3812a241203bc131070a0e1c03b816b049225740a88e9e817306b405c80c301d624142388095072a057c1098825060a3c62061c905035a25f41c3838508ea04e4382409588ea0e6c07987048113039401b812912fa241404a81ad020604c4083817112420224074843f01960dcc871801323221a1c3288031013a122a044ce9f1ec2052406b89051bae04dc0448249018605ac137865b07d9041e09480e5120a02540d68103006e31fc083416b9dfa3be42b18e72820f04a40728905012a06b40818037020d04de4ae8e9f1ec2375c06b814901124a740d841319b4636842b18d82820f24840bd8e9f1ec2368c6eb808701ae03060a480c081cb00dc098803701ca02ec0d6810702520e1c08180bb081a090c490816b024e04dc74f81511b4505ae30c9127007605ea0a8c16b230d041e05d81ad0206186481c87c916ea08d411884390062157463f839f26b10396083803711b20394412812902a1039608380370aba1c140a888d907e221fc07280e9035a2dd43a1826308be040c09382e914ee0f2c25188230bce01ca0a8c9211ecd04e6358818324e6248477e8f611e2e38347a9813585b212a42fd41318aba2412094c0370ab9041e01b855d0dfe24840a840f388ee11c419940eb874a3d1a068c0dd143901ce36186bd0d1101662728b62806f01640398705006e069c978840501a2055c08d810681a3127c25086790d0e10140d381a9120a14fc4a78841240e03448f880b9016a00c4075863b0bfa1804079840903aa04a41cd8ac30536031406e869b07263fec3fc412986d246c44c2835116be2cf2079c1070c9e498a075c37b12aa0e6a068d207093e128434381a70352253c42080d106f60e6c56180eb0442033c15e825708110346202863b0f161b5430d80b304a600c420493b724c6041a01bc059006e0e1456189050a4e05cc0b7894f00e60e141ca88410daa1c1408d86c10d8e1a2416981d1039e033c60f8414819f05941558091869e271201bc09100e6210402c8037019e0abc1568387158647c44a7870501a242643f78183024a10cc82781c681a3241429f894f01ba2fbc06880a10fde060c0928433209e1b443468bc081bb0db44e040d195b203441a98421159103462108a38819f0e1c56191f101a2253a048c39b06d2016401b91f1120a14fc4a7884100e6024417880c5819e2612048c16107ae24dc3ee403780b200dc1c389050a4e14a40b9853f129e210403986d501220aa430d841504fa08dc9af80c5107e0f0c3fb8b9d21321a6c5e68a15149a3fc482d409180b200dc1c38ac3129e210404880d1855623ac067c35113890246039884100b200dc1c38ac301224d6c06889050a521b5412180cf01ba18cc22c83cb107e08c42ff836b04ba118c3f9812881bb0acc4208387158602440b980f3249e07fc06e40f39586024435881ad14e603cc50280810776237c09840f39f5a2b0c06ec36b08c62ae2067cac30122181414d89050a7e2fdc2318a4e818b18ec9af83cb107e08dc0fb8298817f093450e409189a2287201bc39b06d20164482852702e6058429f884100e600dc0c1924f01a204d404880bf018a186c20a8289019e207c5b140c580e601644828037249e034409a8091024a02841cd818301e618ec13785270a521b541218263045e07840ef82e90bfe021441f868907a60f0c35e84310f3e297c0de8077018a3bda05fc1250736060c079863b037a0da448285270a5205cc0b0853f108201dc77b80bf0c361054113828903ea14ba05fc12501420e6c31d826f03061b541218263045e078415181df05d217fc0428771107e1a241e983c30d7a10c42c489468123034401b818300b22414293853f129e210436a80bf0122146c84c409184c6071c35e8090818b162487240bf873604d41b48059120a149c294817302c214fc42080730daa02fc30d8415044e0a2411b852f26be0f2c41f40bf8c7614fc11785ff0c0202fa01bc39b06d2016448285270a5205cc0b0853f129e210403981ad006e472c3e7861b00f61fbc84c8481082a4d7c1138237107e0f2c3ee881f0a5d00de0d6839b00b2241429488410daa00dc53d8b86806f016448281ad073614a442086d5006e29ec12940918d8608743b04037835a02dc1218059120a03443588529108201cc36a9355026a08bc2ff8601073640cc137836902c2241429f894f0122113c145879f017e00dc0e392170262118c54040378272241429f87dd106e1f9401b92170a6a0e4c6f7846908ce217487240378c42057c1128a5f010a0f4c01b846905020e4c74080c50d0100de09c8aff1442190c06e829f006e3aaa05fcff10fba2dbc58780bf167d024622c82930122) (ReplayFast.packedGroup 6 0x1c04224890f1116252447785051185002620d84330d6200449508c67081200242548d0125ee47e42c04017802e1b2c6b440ed9fba02be37c928d0051005e00b80af033a1b2c1ca8cf3182232b488c903b027e1134008803901d90bae5e88a4717a502be00b92ab02ae1c0400883a70b36167c2ce82eb030a040c9dd82d524a2114c5cd928903061bac01880871aa233045f38d1d19ae103c0574453802e061c175c01708fe114c94481a905d611767ee813f0022329c6a88c6b17ce103c99344538d96120400b92ab08fe1b2c380819f195a000413585f70d0a0d1c219832722320e5406b92a508a6117223fc6cb1ad2067400b4409997e159c65e40178d9632b41ca843108fe005c00086cb002200e4204832b22323fbc076d28d082a03b213fc5f50b3e167429e8bab04fe20fa25cc59f0b3a14f4129883e81db03f405ec2bd2099005e00b838d034d005e23f8431071a068c1ca842701da17dc3428347064e49ac19491190656004401c85e504ca005c8e580bd07a60fc45fa8025214e43bc02d8aed209a321a25bc6770d061a14337853d0ab22e8208fc011184e357c636811f17d111360008c7d01b22f3a08fc4a9023d109648984248017002c00886eb0d621ccc07a844d1ab512d695184a39756062c0e3434980220e9c2fa85e5069111fe1ca847e8913004496092d718c5120e9758bce88ff10cc07086cb22324a9c23f8481a55232b223fd2a5089111ee2cf91cc81c3000464d80e118f911de00888e9120e0eb449442bd857a0042238c01100721c5c84a90851936315c3e18bce88cf00441d38c87230a2f649938c5c88bb004401c81b9212a1d4c1f6908517aa33a42e98c5a88a7321c0a48d16889b3eec612444b8022345c60b929f18b9112621886b1002200e482590950f8e328421484f6887f31dc1048c808837106c8ac820b196904fe5df813e883b10745868ca0808b012c0228bfc886700441ed83dd1a9910c696692d880171ac40088d5b1aa230940058be6885300441d38b40884b1ac40088d2b18324a7c62f4321802200e438c87850642337c8b282a68833109c20c44238e1a04da20ec14b0292320220dd15919bd04fe650813f185d105602480471865102688c92a687db082c1038cb087af18ec451425380de01a4245409784a6025a1eac4ff00510f2e50481ab170a4da48cd432d8bda179419643c780de01b45a8413d878e320409e8c2e878f04ec0a38c36878701240228a711b7a159c6df43bb9436139c4f842418f262e0c120436b828e0daa196c4cd06590ede36a8fbe874b113c26d439383ce098a1b5c13d0296386a19ac6950d36287a196c811066908d673b830b1cd1009e013801f004a08d444040838102020c196434d8dea0e6a15ec3d507ba3512049d3af057901de049807709be39ea19fc59b0daa10148d4433984c62e3c134432385524b22182c3cf11590a8e4eb89d5038226ca138c27105450ab65e18c7c853f2acc1828e348287050c0a38c04828739f40a18dec84eb159c741427184e209d2139ced31dd609cc6e540ff9d0e0ab414f40f781ee03fa089c2d102250bc60088c2518d64a7c6ad41f5941206ac485890f056503fe07f81f5027e376a176c2f105da3d6a188c04b008a373a178c3df05e1024e0a4809285e30f6c7a842ed87ba3d3a042c4fd09f60212174ca8d1c290b9e7a0877711d509d613a8dba857b495426d42b387be3f62157c3df09e90ab62b185611d090aae79984bb1c790a8e7638dc280831864020424f83b2183c12742a19236245c150429f9e5e159c745429d892615047bb429389ce34a2144c68f17990a1625b84bf1c750a06301847e84ff013402987de84fb058445b42798c6a4f9a12ec633078e16f49f342579e523c9c25c8e38849b441c9de42318cd22a8a10ac21519a90896a4b87b30399088618084b4842b2da496d42118c664eaa107c2c50cbe0c520fec6a11f3507d607b80ff1bd5041e01a913f04fd00ce019820f0492041a0e4c9b9069e269a0e3c011074e2a1a0b7c16f09d2138c57a416f95be139c574416b90f6266a09cc22f24d9041e070810708c60a9a09bc66f0cee1b42098c0d9041e046a094c08d0d9d046e124872506c1041e070820f106103ce158935a81d7092496b40c388a6039c329844c813b1b542028b93110d00ee04e91f2806f082c2964029805200dc4a1855d1ac900de44680298052210401b803a818308cc64840b986e60aa488d839b05ca098a014c037018200a49f5803a805303ac0b08037005202e44768ab5083902e60608f35006e00a405c82d50182030c35883271d3e3d8478b81b502921d543c08321041208347708fc91d8500ee4ee8a0b13d63ef44fb402981d600dc0148a9f01e602ec30c81ad0076040c01840f3928627dc4e689dd094a280a05cc0eb1286030401b80b91e6903ae0609393006e041c08d80f311660c9c202852b0d0e481c7c58211080a14ac34382f5043a216c0c18125039203ac30d843307e22bda075c4050c562eec319837b21fe03aa079c03701e6046e06080371166046c193816f04f2214a08dc03701821014295885b0172046c22586df1e49046e05d946325ea06b2083c037012903062ae80c1108200dc03a8a0b0f1a281a079c0750f1d030642080c081d70af41cd40e98ca60e6a072ce831e3e122478e40d781ae))) (q (q (ReplayFast.packedGroup 6 0x2ec23d413b800a00441d38685174e0bea07ec023038e167c07e80bb03d103f60058005004604ec97080fc827700441d38ba681fb002c00486c911ae0014358839b0df20da408680ed00220e9c96980e1007232b43c18d0a81db166c46389ed1191008e00486c9004635a206ac011007200040198ab1054e304a011c7010046002437f853d23d212e47c08fa08047002436480050d9a1c042fb85e50b3e008c0c3819d0a7a09a406a81e51f0223ca06ac6850cde1a0c33b8ba124fa00441d392d301c200e417a841b195a3f7409e929120990166008803900b1008e002868500121b3417b87010cee1a0c2cf859d0cde14f406a81e903ce008c5c080b311e620fc54a84cd1741035600480050e0214f42f285f704ca0354304853d000a02bc2f781a281ab420404480ae817b09141248bd0815f167c2ce853d107e068a044d1cb0cc501fe0a0813b1811018e000813d00b900160028009002f1b246b44005833e0e3c0d0844d0b36167400480170afa001464c86c90eae0fbc005910f11ae32b4019850102a64a4402e40598066413200bc38f01c2005c2cd859d0012002c2bf80051932443c46b8cad00b2012e0258d4a80b300cc00883a725a60222019c141028e305200bc6c90011002e366800980220e9c3808017026e1074004800b0206076c01980630e1a01645cd92890dd6060c3cd80d5010e329c6a88be7252e4c5a031c68500fe087417a93ba80b3002c0c380088067002c0c280088017002400b81370e0200441d385e5001600cc02c92890e1a44e41f8806d00f6143c44c80ae80b3005c01981370d0a0bdc94392e10016002420e87010bee17942cd859f0b3a02f4386913908d610640368203042e29dc132844d081a20fc449839b0df20da4086805900c6150c5eb406399b22fa46138cc3127e01240e280631061016609b870d042e080c23584610d6214fc223844117ea0af41908bef00b102f600580090e0212d2019c00b0012005c09b870100220e9c2f2818d00664a22005c017026e1c04342800b05ee4a1c97089a88017002400b8701031a04dc00883a70bca002c019c70d22720fc403d8188801700441d384331736002a004c017026e1c04342800900661c34036821d01fa0bd407680bc81fb1c0400b8137001200cc386913900220e9c2f2807b07e2143c0cd80bd802e04dc019870d043a002435880111ab634146608c250952141a019c009002e04dc2cf8433251202f43f683e7008a00cc0d491b3194e3414660800114b902f6380801100124a241d38b9b0dd6005c20e86b101c200cc6ad8ca71aa21be40dc80290eaa12cc3e282ae806700cc1b18009251211740d2403380124a24358819b05e1002600b841d026e004401c868500120774019870d08d6106403f8203042e087422682f51fba049c946841501ea03f415e904b0e8e0174617821f194101760448010806717dc34281dd068e002400b813700220e9c2fa85e50b3e00cc3f683e700ba444c2248435090602f454d82f5070e0ed400e8c9b18ae45e420783311589007600883a70bea179421a8c6708120074198824b041a4a5451a40bd890600442198243017a328464d8c57192e4b5c045839d0e4e1e5c3cc84e3262102f61218483083a00048478488808b01142758bbc80bb17dc34281dd068e002400b841d026e1c042cf819d00ba2a6c17a80d708cd0176380801700120774019819d026e195c938841d2532048c05284eb017a017421f82430bee1a141a381b90ea61be41c382a9210a244c2448bda817b005c09b80330fda0f9c32b9271001207740ce9299024602942758bbd048610cc20e8011017a326c5e780db256902f600b813700661fb41f3865724e200240ee819d2532048c05284eb177a004420e803900022312019c4330bee1a140ee8009002e107409b85e50b3e088c889844904d2120c54d82f50836007464d8c8122f231cc8cf8c7d10fa00ca00ec433003a3f7405e4449833a0022212c209040e337a111c01703ba03842198009083a04dc3808011074e17dc34285e50b3e2e9c0ce826915360bd420d8471111623bc461916523420b5c8c241dd833e002205ecc430ace3122004c017026e002405e8419034502f60ee8017026e1a1417b928725c217dc1a387010d62088c1c380bd076a444c08f8c5708520cc4563411f8002047a111c017026e195c14d868505ee4a1c970841d0e021ac412182230232302c2148c810a0e31ca08cc433002200e400092a118ce102407c81190e761cdc3af8425041a4b8a212c4870e2d088e2cd8b030f5e2c120eec433002e04dc34282f7250e4b8438080e1083604740ee88c3089104766508c0b18ae10a408e41dd81c2047e9508a7918cd02f62fb8685068e035c2254009802e107409b870100221a14004870d08d61064101821d0446113421280bd1942302c62b842924ce0f7408ec8bf023902f609b859b227229dc206870d043a080c008803903ba047c2238441008a02f20eec5910ac6308c6808cbf03ba2f92212c017026e085c38085ed0bee0d6c37c837f05221092004c017026e0684152838f0011099e00092a10e46319a004c0170d0a0be420e80110bee179407082670836114c2418009193610a4007400980220e9c00492a118ce102494a840f25ee33a439d872911a5114e0708011074e17d42f284350866) (ReplayFast.packedGroup 6 0x142f285ed00c2197438280e1086602ac44981a3070a10c400880390bee49ac13280eb027602d48fb879b254e0a4407a92c9010a2fd406b80090e3a413421440eb8cee50d429e408399420ab42584061886202ac001800500220e9c34281b308660384251808305ee4a1c970841b00c210dc08c92b708120024633824501f22b4445f871c810700142cd85c1000602ac44986fb070a06cc21886850b3e020c16a82fb15361c841219113001203ac1da4083800a166c04182ee810b321c95b808481d71cf408f8c568157000c05581a103321134075844106c60e3465688d7009603c207dc005096e1c12078c2bd00b103ae00286770bda179432e83490e0a1bd4a1a40ab800600140d984330692142c28f81a103320a940de8431071a106c03080ab090600242048267023e0b6c8b240ab800a4334487847080134a8460540038b0615fc0df80090006067c0c388930156019c1ca8cad083a157c342800103721d4c1c390850f22119c07590f705ea2bb2075c2432532122416a8bcb17b60cc41aa40ab8006067c44981870012157c00287d3015603ac5e78c8718ae2b5c63e8131190103ae20e85f70bca09a4070843303721d4c84280fb01d62d5c52f847100922f4c663836118b103ae7ee88d7075d02ae2f285ed0fa617dc134855f00224aac6798cad1a42304437e8385075e44647ee829105aa0b9c0da8753210a1d6c07582ea80170fb41028cb28007002434280031126002c033839505ee4a640a14067800a258a005c5f70d0a17942cf826901e217943e985f704d21a1423d8d2105f62bb2001c38f031a10c400484330abe00441d3859f01c20d8c1b281e9071a1f4c20d8cad00c6002c0dc800315a2327c3a99085015a02ac12391a080c31a1417c92670239002e0088d5918562fb43a28c708013157c00280110b36167c0d0819d00124b3c8d9839525c2358c6568c2b000212a403040098a7615bc2af87d30e0600248e5876e801303840ce8431034210cc008803904864b2c033800b259209bc00490950ee6012466341118e7a3232005c0e1086210cc008803900162fd484a40ef88f60bda042c011190e345c60b8c5d17f212a40884063802200e4000909480170ab4004c4310866001456b8429054231f2002c0050012014402786cd0d92096c62940058012014c02780050d62004415e800b00c6063c6ad8d47189613cc6124063801600441d380090bea179421c80848017002403680630016108a042c76d00a6013c53f8476802f22d423b400980121b240428d68801300242f28085000a005c07786b100220e9c2f685f70d0a04d4449800b026e1c3489c846b07e2085c10e850f05ea063c97083890df20a440b28d0d19c633dc94d87a5183104d600b858d0009021600580050326002434282f7032e4a6444980850d92050a042c00b000a005c00486b1002217b42fb8685026e1c342358217043a0bd4449819325c20e2437c829102ca34346718cf71a5604d460c401782a2005c04241518012224c0028085073200140cb81930bee1a142f2859f04d21b34078c2f703d2039e5768022810b0024002800b00c6224c1cc8011074e2e6c2f280050d6217dc1c48d2f1ab634746a88d0519de04d4612818f02fa2f9c1348c6b0492103c1988a3480c70024342800b000a064c17b8197038e04dc94392e12532060400285850bea1a0c29e85330a7e1bfc37c810d28aa20a441087e71ede416c2cd8ae516123f8456d40238d0a0bdc94c81c700220e9c6708c17196e2f648c2886319e9002e1cb800480130e44002c00b00121b240028051030a014c3ab8043009e018c656400580121b246b4800901e2056438086c90016008c00284e1002200e41d386770d0617dc342859b0cde061c1a3819d02a20bd435c821921ee029439f84eb01ce4b4c0e38085110a14f492780451742016c09e853f0dfe1be41c382a9021a30ec46a8913205e20e4388856b031341340c2cd0b041233720a8c0f100121b24002819d253217dc3428187068e050e5768d2081f700446898bd90ba63172078c00b0046095434282f9000a03ec07885f700120a5c3fd889315da3472078c00b00460954004800501f60a5c21380f107de4b8434282f91126068c37c8387028613f410987f702ca3fbc61d4143800a008c00580090d921c0407d829704aa1a1417c92e10df214e4286855d1ad903ee005802304aa001497080090d9200441d385f70bca166c2cf92d301f62e6c0d38861035a22641218fc71982050c66b805b07ed03ee00883a70bea17940a884350016008c12a80050e0200242f685f70dfe1be429c87fb027603ec56085f511e6246445341518012008c0028701015e198c19191ca827702d407ec18b1529008e00486c91ad2008c00285f70d0a17942cf80fd084e09a4005813b05ee0bd40c381e5068e01b409180a50f360e6c37c80c906f504ee00486c9000a002c01180fd084e10346568cf31a4204ec7ee813d17da09240a8413b8dfe008c07e8427000a113400580090d92235c2cf85f70bca09a40f492e10a7232b4019857d08c213841cd86f906d20434076813b028e15a449287d915fa43745734147821a150c4d3413b802200e45708a93160102c65f68c2b198a3374058824923ce4b4207ec023000a00441d3868501fa04ec5d382f6827703f401181c70276)) (q (ReplayFast.packedGroup 6 0x14342859f15360bec0d98397004600ce4498aec803b065c003400d8332001e006804b0006002400380450cee17b4342859f0b3a068c41f801d04aa0bdc9708cad00664514656800500220e9c38280f30562196c8b68a6f11a22fd403181471ad9012e1c78006808b00142f685f508d62a2c8d3400d800e06840c5800c803b0e54003400d8b3e46cc033839525c232b46158c71000229e2005d1450e09001e2fb85e5001600740228269089a01fc6568cf31a4202f44bf80bd002233146158bed2106082c0038141144a0eac0064045803a002400186770d0617dc342866f008a01fc0c587c9174214f2022c00b0cde0114342801d0012000c33b85ed0d0617940c58ba100964b842fb85e504ca1a1417b8011074e4b746798d21198a0184122887c808b1a143378683001219dc0c58ba10016000c2f685e5008a012e100865c808b002433b8003000a17b41c286f70e0900762fa80090d0651040058003003a015429e401d800a19dc2f687510e09002e0048003000a167c2ce81b30016224c02281a3107e1a142cf85f70bca09a454d82fb000a166c2e0863d002200e400e802325c2106c06b86fb0736051c0868369195233c46aa841701da00cc1ed928e808b002c00480030cee1a0c2fb86850b3e19bc0c58ba1008a2a6c3e4853c808b002c34282fb001200140d9801d25c21a143378683001219dc0c58ba10006001429e8437027606dc951401d800a166c17783e72559002e00281b30012000c2fa868328820d22004c00907320024001800b009600742358cad000200141be841d08821d5c022801100720c4c0c4401d80960024005846b08821d5c0228255195a342c6628001041a0162005c0090732002c004800300220e9c025806700ba06740c38ba7003a4afc87b81250d720ad429e80a5000a00441d38555089e13fc1fa401d80220e9c00180090016224c025805d174e061c0ce8067000a0e1c00e80e309fd00761358cad0d0a0bd469080d7090600741da405d80ce02ac12a800500220e9c468818b00ba49f402280619a4232b46858cc5185631c40008033041a041a02ec25525c2017408f8cac80bb0014342825505ee4b8421b404b872a0022005c38f001300240c980090006001400883a70bda17d42f2818700160df427f92bd174e204429e943d0e09002e004819d089a01842fb85e504d2061c4498003000a167c005808308820af402e841d010a18f402581e90246111c052404b802200e4679841b1a4202f402582a680bb000c0048061033a224c0c3800b010611346568cf31822110463082bd01120172041c0050bda179432e80850bca17b432e85f704d20014955815719e6348460880bd0e0a1bd40578083027e040445e40af800a166c0248891111e335444a400b800a166c2e086550bee17940ce82690b3e2a6c002859b0b82061c342800b083a0bd420d808300920e6c37d8369021a205c07689bf111e46ac4ab400b800a166c2f285f7033a09a42cf8a9b030e0bbc1f38c610016020c044d03b027d002e2cf8a9b029a002a041c433089a004401c871708e24214889848322061222030c19f0013002400180050bda1794030808311260224408826c811317dc2f2819704d2056c0d784e10a7e0014342859b0b8201fc17d8cf31a42035c05e856b0e0a0e5c3ed812d25c21f940e38a31144e181c51740618012000c002808301120cb4030807f170202cc07e407f8d0a167c07781e880c30024001800501120cb40308083112600441d3807f15c602ba03fd27d2522016c3ab818b00fe04f420d8059190e302c62b8107190101fe2fb85e504ca1a1417d927d2522016c3ab9119254e2bb4643807f00b9022600480830006001404280b1000a000c0048705010602140ae812d011202ae25181a28113002400180ab0bee17940418265001200140018f7302760222058c47b170202cc0c58f73152902ae1f791f28107018400180090342063400286770bda1a0c342867d0bca19bc041865d065a111c3d8408386fe0014382808326262f82041c0050bda13fc916853c80c3000c002800907e645545a840098a7e000c05588930012065c2fb85e504d206bc00286850b36167c1cb82f703d24b8421b80611a420e2404184610ada1f643eb870f1ede515437d810d20b62d344df4083800a10dc00883a70bda17d42f2865d086a1c1429e922d02de358a030c59f0bee1794134868505ee07a400281b301cd00260558003000a00441d38009010a01840c58ae304fd01862f285ed00c2001400180ab0012021432e8441057a1a1417b88d70346109c04191cb062232b40008058810714fc00180050156002404281a30bca17b4030865d084e14f437d839b06d20f2c22082bd0c7a1a1417b88d70862090c7f680b305fa1e6c5de80f5088e09642aa8083002200e41d3928f15a20352042c34d0e09002603080ab000617b42fb85e50b36167c004818b1756128c134840d088e11ec6798d21070a0a540fd80b08013018421880ab0006068c1c280090882109c15e8c6101f602d423d926b04860b5496592a7010a321c605811118ad02d631e85f70bca09948e5907914de021463e8c57191a04a45f940858862004401c80012099002600180ab00c2068c1c280050bda17dc34285e50cba1c1400482fb08f61f24059853d152a48b491440098006) (ReplayFast.packedGroup 6 0x56c48f84e7120d056e3ac84e31261055e80b855c82a71014295818111c902ce059849a82a306a457981ac829b05340a3c703028d05360a68a5102a646649b286c9233105368cc81eb098e127433f90170d5a18cc9f08079029a11543d081f708aa17a404f8456829b42ec8cc865502934f048cc4147a332405c10b84f9232d050e3738240825b29f436e408b81422114045409d809a014c2d08aad04a5009e30b86d5004e027204ac0230b1d01d645986f9012a01d4505878d0dfe281a04ac12d1416025450386e314161a6c42f878d22560dc441089931ede41843fc853f00b6250a00dc01b23b6201209fc5671e2904f62b285631e1904ee1af813b20720e1c8c8413b86be02ec11991ce826f0b440b690ea826b285c00a89e08237046c2c74131809e42fa096c6f9116504a635380ea824718f47f1411f86e21a6ca16411d943a27c42a389fc802312740fb801082371c0c01140bf8c22182c5ae40238dfa008a019c9e3002a2702011c0230a6e00cc4fe405b86b60dcc82e911b232205b40b883a10e5d00ce01980230a6e1c04895882710421f547b789db13fe497c044806322e201269bd89a6808b02244ed4033804614dc50040238a7615bc2c180330092046c02d8701017e3ef431090d310423dbc41487e50c22008c19a85bb1fee0da400b811d244244845988044823b434c4108f6f0072209a02dc701136a07044f240498066160c2b785370a76157c380835b00923ef402d89d313aa2724302912b1052209c41087e50faa3dbc92f83692322152c4e89221008a448202dcfbd06b61ff48698161104241747b7833500b60446810899880b747ec7fb8369068a0d0c11f82d10062016c1e4872e8093271c4f1884d13ca0024795903d009244ac4f088270d5a1f54088937b134500ce0198701113d011624e87a0806714ec38089d706b6434c41488270fe21f544f387fd02c241748fd8a1d143e2674a4b8a19285e287c02289f5022a4e9c019801c8237274c3c6836d1365046635388010161044605082c90162201c246827c821f095c14282aa800300041db40278002009a04ec0010139030e00080c280e70004039410d80022072085c0011295041e0008886820b000424240978002025a080c0011025004e000801281fb000434940fb8002226a07ac0010ef503c6000871281df000412840ed80021da2075c0011205039e000810a81c3000444040d980022d5206bc001267d03560009188818300041e040bd80024e0a05cc001206d02d600093468167000431c40b180021b92057c001021d02b60008282813f000404f40ab80020412052c0011ff1026600085fe81170004344408982c627fa043c7d5042902160e089b6810710149e1407f86ae1b9a002c61704660012033c6d3117618a44cb406386e2264202dc371131d012689588270faa20a43f286051a52335442793df25b60124103846500b5018624b849480bb1a44025405b82960aca02cc1ef0b55015640189848097187c2d4404593ae287c4fa89e7049a434a01ccb4b176626fa019c357059215e417b821b070a00fc8c881e480471fd419a8ff6803b26c418e8a1e802f0db44e140118b42072a007c3590171003630b866c80170d640604009a08e1dac3fc400796c2439a002c6d70bad000e33d8a908003002c0008003000d000600480031ad2000c6ad8001000a00442cd85c10c7a003c0c8817d031e31ac5f3808b002e354420780db262e1cb43da800c802f000c68e80050b36170431e846b21a233bc10180d90235003e0018d5b000a00442cd8c250952051400b8be703664b3c6a88cef081e003c5a4820b16bd005e0018d5b0022309425480010d0a065468e83971a0a0bdc16c89a2801b00441ee846c8013000c00883a701320022000c0030002002c003c00522aa35a400291768003001c001800500220e9c2cd85c1013200140d9800b000a000c94481e30866166c2ce8ca71ab635440008149001a4c741f390490966469c1778cd7084a07d2006c0030022002c0028a090356329c6ad81491a8e003427887c10f464caa006c00b000a28240d5800300222dfc1d48ca71ab605246a38b7b081e2f9c53f889920b242dc5bc400b8e060026002859b0b82001e6b48003800a000c037800904da000c3b68009000a0f1c03685f70d0a17942cf80070326065c0cc8181068e0e6413481e505f633cc69080bd01ae29646b140098006001c002806b00de14240018007000a0f1c0298757009e016c0288043002200e43b6813f00120e540c28401209a3282004c003009e04fc00283c700a61d5c02d80510086004401c92a7209a32b2003c00300a6013c00286770d0614ec2b7906920d6005a001c0090cee003400180050bda002c003819d0039002e32d800a801b001c0c9800d000e00240018005002200e433b86830bee1a142f2859f0b3a19bc226819f030e09a45d0801d06fa008c01992ab03ca07a47e4841d0406048c29e8031014a103404384430eae13545de8717249e35b438d90850eaa02b418781b90ac62f92019c5f70bca09a40028cad19e6348405e92e7141206ac5294023801a007400281b2803b1a143378683001219dc00381871742000c0e3853c801b0674003c00d0732001a006c00d0bee1a142f2801d04d2008c03f82fb00663482011c00d0bee179400e8269000e)))) (q (q (q (ReplayFast.packedGroup 6 0x20a441087e70ec64014053853f1286405492180ad00e23e8c05991552515029e24885150bbe030c1d38ae3014e26c412789848187124428a85d102aa169205ac3fb0c2a036480a855d0186027636b80b5047e08f404e84750c2a49541e484d320a22b8c018819d0316044a061c6d7016a08f430a83fb01b2405423a862d148a193437f80c300fa01ec32e868b0b8d033637f8b84815b11d431683fb0c2a116c1d88071015a495406690510bb2065c07f4155936207644c24117a13242d206ac155022e017c09d80d5167d05564d8838b130903561b280d5022e017c09d8a8f0c4602ec3e640d59362045c02f80d522be0e2c52040d59362017c1c586d701aa261208bc9b1022e0cbc06f9099130a41147ce92130922164c161871f06120b7a08bc05f13622874301915f0772267206fc0df02aa017c8af8aa3163e2bac30583b881bf2bac06f838b14b5037e09d805f93ae017c84b89e681b7153c0a3922080bf06cc02f8b8b138e0e2c52d80db069e2c7c3ce865881b70e2c52d83650c2e1834370882910421f9c7ce939903aa196455d8231163d017e06d805f0e062dba06dc05f16de036c3ac86ff16e1036e02f8b6f01b62d9447e8901092206cc8948b5f0cca419c86e882703ae0eac3ec87bb0ad212b406f811720fd036e0d98b6501b615045ac849122522d7c41387bb0faa12b416d86bb16e220bc8b78b6c81b72d942a08b5909221d645b8882f16da44a48b7882680bf3f8438487e1200a390c24884a521ae0fe402f856107be036c0da92c10e5a1ed423741b58a0a06ce56e8aeb07f212440d9855f036a14fc3848fe121ae017c06d87e10fd213841ef8461200a1ef472184af036e3f5439d87a908de18f40df8094836f12441d684af028a12aa0dac4a515d506ce56e8aeb08222c1a078c3fb01e106be11f8171068906ae2a18074834b0b1c41541498d5a156c1e7814d02923f920d0c1c1133d067e46c89048337198428a41998aba134c522404d809a39ec73c85611cfd049e06f8a6c815702ac0934195879202a20c9c703032105760ae813a829b0f3c0a641918ade160c2c2857f0129022e05593f4803f007c0454027803e009a04ac01f0129046e00f811a8233007c08c4023803e008a02dc01f00b5001600f8004831f007c5b5418d803e0f52014c01f0051040600f81008027007c0094189803e06ea0c2c01f08f1060600f877e801b007c006417b803e1cfa0b7c01f1105058e00f875c82bb007c1b340e1803e03820adc01f0859055e00f8878827f007c42b4133803e04ca09ec01f108d04c600f88408153007c41f40a5803e201a04ec01f100101be00f87f680db007c3d3406b803e1e82034c01f0b8500c600f803080af007c1994053803e1cd2027c04f155608d2027c2e91c2d013609e813f1e21012e0258f450ace3cfa025c5630aa1010e79e886d1d25008630f804b245618fa00fc021008611f4434806d0042010c239804f0d32007c3fc88330e1e434c425401f803e01b4026854710a9013642c853f004201b40218053009a11f4524840512a24d6443488491f3e0cfc421886506de015a010c07500da013c2a2804300420274230886520b620e43888f9110a1014630183168043007c459806d00861184010853f00a2241c054893080a301b434c80210a7e007c459815b0086118402882530ad2074c3eb86291ede1bb41b4816f116202a4450405180da1b8c02184750e090086459806d009e1514010404f803e2152010c06d0dc6007c459815b00d6010c12f87050caa3d9200fc0430262014c027801f09ae01ac037815d00ea014c027801f09ae1384036804308c201a4028804d00de0294010848b07f6405c22f861d10ca1a5c0e9402180da0294029804f003e135c270804308c2014480b90530ad23e2401040a58a862162010c06d0086118482d88a911e9007e021854f030a111421e818102ae007ca3d802102f60294028901702c214fc03686e308c2014c02787050d4e16e44198839201e1c3c388818909b6123428b81631211062629f84e10ad244ac4a64185808611d40c041578a9e14fc03686e300a20604900815716e5060629f806d00a2212c80b84bd10c904c62c3857702610276319805300a245ca036c06d0c621bf437d86f9013a156c03a886510d22154149886e82c71c3c86e8f6d1111010e02181630df221ba0b1c16300db01ac034806d00de21ca0b1c1630b4221a429f851a8087010c2d081630d621c14379853f00a601342ac855b08b20fec0c0912b10561c440c288f1127242dc49341858c62061447a829313910616231884f1f0a24aa0c0c8f9128242dc497416f80a20134a41416380861bec029804d0b5e2ed452240438b42058c0b787010a7e416c41a87d5106e1f943f886970b4e15ec2b9855f00a60144021804d009e01b403781810c7a18142e4854d0a9e061440793d925b64f7c1b586b305360f941eb818907b2229441e840b045106263ea92db0c4a08820c2d05b1066251486e891e830316840b1816f0a7e416c0c0854f125e414c82388e8830316840b1816f0c4a0604217854d0e0625020c0c86920a6212a0b7c7010dfa16840b7854f126905be4b6870312d22ca449141638e061c042d0816300a60144036806f0c6610ec2da41638a7e25842a9854d12ca24f43479123122905762ba850882b7) (ReplayFast.packedGroup 6 0x2de36a810506521cac05b4191821e064205bc0570df20e541c286cb016d06460a3898e816f06040c480b704c62bb205bc0b715d9062647f8f22805b1b5424f802c830b253c28f80fe82f73c7413a8f1e811b023438e41498c7a1c120a2c37702d5005600a899e805f00bc60340dba25227e2008c0db202e0f3c2a780108283280408eca0d137103e634890b2815f0c6c859408d82820514748407b8aaa4fa2031c11d00f501267b7914f0e3d00564d78015134500960158025015e01a201cc039140201244eb804713ce227c30286d910561c44098817506b614dc0ad80750eb214fc7e1404982de227a01cc0470c0a1b644108f6f104e0124031804724be1f540e08039107616ec7b589b480c72d2c4dc404990423dbc92f8369292214fc41387d50302018c8b180488007000c2d840478c0a011c50f86d910423dbc04689c301f227fc830905681f3011c50f817b1412150c19a8bcc811b181436c88211ede011c5a58a1e808f011c31e86050db220a43f883191336052485c8a16808f181436c8827030a270c4f98189032205ec50489f31712181436c8821200a209c0c289c3008e27fc24990630bb607f2023c16113e61eec504886b0a1610142ac943513ca10048a0853326760dfc82a848f0e92045407c81fd011a311c0238c00832305ec50489f30c0a1b644108f9d200a06144e1928113fe0644a1a83770fd6266a0c8c9f30c0a1b644138185138606263548a17058a4fb44f241858c0a05ec504835b06ea1b644108189200a19ec3558343030a27ca0c4c37503124c4c4f94189904240141ba835b02f628240c28343057e1a84a1a829d13fd06160b08175250227fa0bdc6fd143e05ec5248ab7138505f629f805a82f727fc37e8a1f02f620b44108f6f0f0e27cc2a78a0d0f1a05f44e1417b8dfa287c0bd898306a60d444d789c322e23f9c3c6417b869618f437e81bf0c0a064450f817b13c905f602d8fe682f712447de89f30db220a4413854f23921eb43dd89d502e30fe452a87fc82cf100c0184155a39226020a3c27104e504de2a289f2823b219c72a82771b5904663ba89be8207153c1e78147285e135c8ff811a81c31b5c070823f0061036629d88b88137209c41a8f74812b1edc3dd8f6f104e3dd203dc8671cb101ce14792c7052101960fc8fdf047100be75a8eaf05ba3c0a007c0650046003c1198a850e0214f2007c09b001e05441198a85001e51cc5fd8b750e86098c36b809b0712037c8d7924708b5008e0ba815a801f08cc131802f05ca008c1198263005e0b941a3800f28e62a1404a817505c24232017c00f00ca08cca398a8500e600bc1c4809501360362017c2632322449c017913480e7098c11991fb1f520d1c017c393043a4f92007c065046601cc007802f27ca0e241a0402f84c608cc00782e500470e0c1a0400f80e601941199473150a055490393e5068e003c35380b109b204247ee802f004606b2017c8d9025d003e032874300e6098c0aa920702064eac11993e5068e51cc5428b7500f6026c0078be308be0f8c1e8802f0915040e17e80b10d4a3ec203dc70100c901ce131821d07e208cca3985c500ca01ec5428b750dae026c3958341068e01cc0c4934c80e71c04039810300f200a2081c5230a79026e032807b16ea1d0c1318fa903be4ce48b8809b0e02040c0c38171023200a2081c1030d7e02c40b8803102320e8c7d08abe8137019499c817d1f510196131813700ca0554373807b0466047433d83470e862dd40ef810322e2026ca39817a8137026c5f1816700622df422a417ba076098c5ba87430e0a064422f85cb0649059e04d8be3167200c209bc233023a19ec1a3815500f6098ca3982fd02f604dc81d8167064904de9e093ba823b08cca39807b023a0d141c48167035104760cb817b207604dc119947304c61d0c0c282fd0b6617040aa807b04d218040ea817d02ea0e6c00783690e0a4e9404a84d908c206cc08e853517920a0450941b39e36394c1858ee4832f05ec81d815504c6061417e823328e61d0c2d985c10d0e0d1c0c38324830b05ec03d823328e62dd43a182630dae02847d481e103be02c4057812502fa05c401887050746065c0c24065a2e201920cbc58708a906160c2809482f708cca39817b00f606fc382417b846651cc03d81ad02cf064c38241558466098c1728385068101ee3a1837502a900be03d802f072503660ac86d7035a4eec06c88d9120a01d20acc1750a790556a1591348273185421a40e381c61c0c0ac806d07d60ae40bd82bb110a0adc37f839909fe0e3c324865308ae41445168a450806132c26180fb080e007c0a840e381c605640ce806d07d62b8a071c6ff0e0613fc0c380e2826b04d44df41178c2a5022025c04b1d22419474a40d381a636d2089c51d00d1027e316809e81df1a6c07740598d3e016207ac14d244101e68cc9017042e0f3c0a6863308be0a2c0fc86ad1fca01e497740ef86da083a06fc0ef0271036636280f481ab068c5d581ac80bf017c50940cd812226c2061c99f06da26c2059c29f016502d6347836f1e76486a059ced9053e39041858f06811b4b240d14047808e16642cb8167011a1d3a056c4a91d21029e250803080bf0354381805f01aa18543168475014e02ec1b282b706721972053c05f01aa142c05a80cd08ea037c30a9099022e)) (q (ReplayFast.packedGroup 6 0xf400085390dfe1c0c45986490cb60e3c1ca86fb0c2a0adc15882b9070e0e643fa802f26b6010c08085f9033201c2021c2b1007a000429c8399070e0ae437f82b70df60e541c7865b0c921c0c3fa802f26b6185415d90bd176a116405888db02be0f82017c63d03464b2420f87ef2826116446d8aed01c9000601e838f0c2a196c553839505620aec06586ff0e0622cc1cc8001120a038c0d3838700861bec97987f523221e54059400185620aec01e86150cb62a9c06586fb0dfe0e641c78703031a195c1ca82b9070e00041fd9199033202aa000c03d0c2a196c55386fb0dfe0e641c78703031a19241ca82b705621b54900813107fe4fe400080970306050c0178014807b00f41c3838f00d6464436b865b056e0ac415d8399192a013c324865301f606a40b680e10792063a027c06b070e00f4381853d0aaa060201ec387071e01ac8c886d70dfe1c0c01e86e3056e0ac415d8399010213fca0b817502f20d0c9cf80cb0f2a456c339867b0346022c20080770cae013c298895f1ba901ae37f803d05621b8c0b585e1054500f601e806b0daa14fc15882bb0c5a196c329809f24a501ae01e853f00d5020629e818c80d71c0c1c782b705621bfc15d8399116614f4430865b0ca601c4482809f01c500f60358703072a196c32486570ca602dc1cc838f056e14f443083870df61bfc45982b105720aec04080e32332253c062803d015503160d480fb0dae031205bcf810ca60aec15886d5013e192437d838f056e05d405b8099000214940628f34816f05cc0ba8653056e192415d86d501f6195c32d83950dfe22cc37d838f05620e641469099030a038c05b8f3681030e3c15b83992396031a035c6ff0df6284c4eb8a1f13ea2e944f3403d81020424316806b007a1554269924b01d2063c51680c8810302047f7406b8c5a042401e924b01d2116c4738a8900d603268c88100818f03cc0d4407f80fe0dea05bc1510a720352058c18b281214f2056c943029a523a02bc057229902ae0ff80b2804714fc011894280cb0b3c03240a78192059a048c3510455023e4cf89bd071625ca03cc55f01ea0f3c0a68079093a135c0978bb507f6450c0cf40418176010200dc2370476006a01dc03b1eda45ac05381aa807700ec29f916a80772084802808f1ede124402d8111007602ac5d8870300e900ee24886e3007601d437f83350c4d023e4108f6f06b6023c05580ad0a9e0242056c1ab2061024602d88211ede209c3ea81bf08e614ec38080910d36046c28880471fee138426786b701620c7448e40ab8d364084891817d1315023e4109005104e1eec41487ad09222ec489e80750a7e06fc0c9808e814f434c8958b6700760552048c511098a2a92047c611092205c2010c691004102369de889d274d01f62ac863700ae408a03dc3ad169e104c0ea940480e71c3c36e40338066286a032c68705a20ff401840578dfa1a8c459837506b619ec1a1911b0d521bec0ba805713fa27ec5cb899080af1bec0b0867b00ca015c94087d110565152033c4e7008e0eea032c375231d015e35486a30d5619ec1ba918f0df6015c5338a6314ca18145cb8a23238645c41a58a290b161b6a02bc6a30df6015c031c0471435015e35486ab13de1bec02b86ab13e21aac112898e80af19ec1ad91c2807718542a780f101b100de3038ffd21a500460088102806b20ec08c4029a2562ccc3c6402591c626e200fc35d02b5006e36a80a7003d001e193838d0daa142c36086c70d9a1b2c37f8385072e0e5437c870106560ca400380e7080a01ec014851f0a3a041401280f700360cbc8c8817702f2410c7ca834503f200c488585f300ea068c01d92c90de211641e18f7105da37bc015806302d21d343a5871b0ea606c4732402b931e2674210899880370cac01286d50656039c03d80290a3e14fc29c81a3006a00ac15f853f06520c6c03a801b03da259c9178279089e023c576803713ce261426489b0806f03bc4db88af1381006e108801b2592472c1178072803701d4147802d028e006c0668067106a1df418a81f3142a10844f7403585a649640e8821100e64b24016814700362bb46068601019a3fc4033402d931226744718986804b1b54055401b95da08b4067400786561c0437c8397070a1bfc36a86c10d8e1b34073912d0052009434385230686022c0d18075000e034400d80ff25720f8c08789f5141a26da00dc0c301220db421089b6800f1bfc36a832b0d8e039c36686c1225a00941cb87010df200a429183850d0e0d0c045802d04de01d407b81a30a420ca41ca86cb0096019403e92b9084e0f8c31d825d1f3e001c8e581130486037c0e1803500363a0a01ac0371d75006e7308e1705ba006a016c701070a0e5c03a86cd01ee068c37c8029072a1b2c96480b725720fa41f183d304ba053c8a88191019e019401a807d00ae00b47e880d280fb0e541c287e31de2158c77a402d80ae00b2032ce011c0a158c6f3402d91ee00b202bc2071db500b601a8fd1011a02b47464025872e1b3438086f90d821b543638395070a1b2c0828057005a01f40c09477019601940128075016f03fc067804a804b1b5420283e3004a4294606406595da0622016c181005a09744728acd015207449d140578daa041436086c706520e541c28057016e031c36a828f039e0194202802505a5) (ReplayFast.packedGroup 6 0x3437186dd10423dbc80c88ff00ea00340098003000a2bb436e88211ede416c00384050daa14fc312817f0d2e165431d80250132180401689b712f20b0ca2e8091091a2a72016c0750026000c006800515da189436e88211ede05fc82d8007004a101436a901906d214fc41487f100121b8c7c080270106005c35380390171009e31d86970c4a1b8c1de83c50b5a07b4148829900020e3c1cc806f0886052427e80fe804b101436e88211ede416c29f8f9d044e08dc11d806902c201e44db81950dba20847b7905b0a7e101411b823b00d2005c35389c30eea26f200bc4992936488a003c003000a2bb4004811c800b00240018013004a00340018013000e416c419870f0dba44a40024007801a1a5c2ca8003002601d429f8545080a001c0138f810a6618144db848d28b9001e03a84050a7e1b5400686970c4a165400986e302c2005c1a782c323a21ee436e83691052209c41087e510163e74246833b02a6490411380b30292001c57c829b0552290c4c5401780ea10142a286d5001a000c37189b728f626cc26e8017006e01d200bc09711fd003600180170025002600180130012003200bc8e3137d0036471808e801301d400980030356003436c88211ede1bbc020801700ea06ac00980030082010c004800d0db220847b786ef06d21b8c5918365011600b2020c8e3001a1b644108f6f20b62bec4db8081137d002600686d910423dbc82d88270faa20a43f28afb06960d3c4db89bf11c20f3c80b8217137a2d7c16b84a7138602ac31080090c8226cc14d804080870a24023400d8b9a17443058043000b0d3c4de4003800a01c4009835b00ea1a6c00181ab15f614640b0905d23f6013c006898e809f1a6c28c86270a260b042ea862900860d4c4bb400d92de0c7c1a98625204d000e371897b0c260d4c7bd811f104226447b780030a7e016c490400386b6416c818800313f5001634d804f06b201c409d8bcd000a00340b0918f0a320da405f917c809f01c403a86e30a7e06ac490805b009e4084419870f21a604ec4e5407380ae1142038c01306b641840ba816f02b614fc0388073149e25d430991b080e7434c4108f6f204226344b78505132901c61ad817502b614fc82f836900e218448d84071a0be0da41ad817502b614fc0b791b10c16273a009c013130e01c481088330e1e01cc09d85e1134101ce7b6897080e3004c371816503421e3403b89ae8027004c371807500e22bb4117915f1342030c38a89a70f1a02da038c0130696410c0b090610d36269c0d58518802702d4038807300ea26ac85a88211ede004c4d781ab15f6416c4d289ad010340c404040b5941a267a039d061134d01c64c38f3b2041004e05e80010026261c31480c50c22184c4d08971207202d44cf4013817a031c0628625135a06841ad800380e241741b98013223606bc0b680730005031e30886131342457c4b840c5817a000434780750db64dfc2b88503104e0da44d2853f03561f544d3840528fa20ec1bc839b134626b418d80f8817b1ac4091407985862bbc19d40578c7a015a017c63d005d00c631e80788003000401840678c7a019a015c63d0055009e0138030800b0014018400b801600c205cc10d006102de08580308167041c01840b18c7a0a1a006c00d006102ae19e8030813f1774018409da02a00c204bc0bd0061024e05c803081174e140184081905e00c203ec80d006101de37f803080e7192c01840718c5e00c2036c617006101ae37d803080cb1c0c018404d82ea18f40268a0113ce058403290350ffa26743ff89d702ba07344c2406582ea18f40268a0122e2017a031c6fb0099015e02b806300ca50ec4c8406580762632031c04d1339015e026899d009a015c4ce8547131d015e4c8898f0a8a292403a404f8a862642026c3750df21bf401880472626181420086952469000e33d800280971c0c031401f82ea007a021c5430dba01cc4108833200a066c37440318062278a01ec70f22ba2022019c09b0092202c410915c806300cc50e8031065e037434d82c51746123424789f1007a20847b7906f203214fc07a8a14807b44a45074031806600c450e89c10d362ea44fe803d10661c3c869816f13a500f60198a1d00621a6c5d489fd1382418408840338062157c37c8a1b00661d6434a837500ae01f429f89fd21ba0bfa018c07500621bf41ad8a1d027e27f43808a1b1e5600ec4f840318e0200ca017c55b00f1000615886ff05760e1c1cc803d0c2a1bec32d86490e0622cc0008539005e061c0ce80310086459c09287f500da0134038804b01ae038a026c3b30c2a15745da9409078a291432680d727e619d404940438062000401e85390dfe1c0c459865b072a1bec1c38399008613fc2ae89430096013420083071c99010e0188001005e067437f87031166192432d803d0c2a0ac402180d7022e19d433f80710eca0e92021c001005e00f437f87031166192432d838f0df60adc15882b905760e1c1cc80e3008646440ce8615176a1164a0483c907c2048407040438fea2bb40bd4031a07600be01e80010a721c0c324838f0df6185415882bb070e0e6401786d7232204cc64a8099047e00c40d183430856019485e809d0ab900c601786d70c9200f430a8387071e46440998099047e000415882bb192a196c0c5816d027200c41cf8a44805f))) (q (q (ReplayFast.packedGroup 5 0x1be44fa86a1000a271416289e7091e233a002c0032672045437c800113ea01d44f3912b220e4152001c6f900061a9c30280a100022714164917106ae4ce402980a501d626740c1903b06d20e1c0b089e714022c5481a853f015a1d9c00780551431000e19386050002000c002912b1052209c3f386f914020b142489169143246642df8a130b460754058836317720bcc343903b0609001637c800113cd000e0508129059a0b2c35386f9065e000489588211f3a3e040b080030fd62672001c0a10002284c001883b1431000e89588290fca1f9c028933508c20e9c0538f810aaa18ec051400180022adc0018005000207041b6832f00ee28444f6883b0269000e000807503820cbc00182d500ee27942dd813700110006001800122e2001c4c6800d2041001e03a800322e21b8c0038013175a00aa009c077000e01d400280030d360b54200801f0a7e026c00487d50d6627ca003c005000645c4164850b01421b8c09480391f023e1c2aa809d02b10006003834b0d3600140018075136a006c29f8545136e20ec4df80131052209c41087e50faa3dbc80c8369000a20ec4df86250932142c00180750dc651f492089b3000200e45218327205100060008077073602bc4e1401b85aa00244db88fb20b620cc3878013a25226f2004c69b01361efc04a9115205a1c1c7c890550256049a003c69b000a01d400389b50dba209c41087bf1ede002482d86ed137e20ec4db902d091e0c340194009800e002403a80050a8a26dc03b89c3006a26f2004c0750dba20847b79021131220a43f8869b000a142c00186e3115e00e42288953136e1a9c29f836910763e044df80170792006c01340078d36000c03a91710dba209c41087d51ede408403991712042263434d80771fd2266a002c075000a0cbc003800901120db43c6807680133f5c03a400793b60db400686ee800b01d400480070d360012003c009000601d48b880070d362ea44c640078006001c00481ab00ea18a403b827b02c2459c1b486ef172a0036419870f2252277a004c003000e26e48b889912042207c03b40078006001c4dc917113224084419870f01b5001e00180750dc60cd400380091f52449c0b083690f9500268b886e3066a2ea44c6897706e2184c39840078dc60cd4002cba91369000e3718003001200140e48140800b01d40098003000a001c36e8821001a0b0434d883b136e1514024848f136900364718012800f0014001801300ea0d2c577834f000e26cc006842128f626da006c0bb0c32518c000807d06720bf492a809e800f1b5486988211ede101441d89b717e205fc04b862913110016001800515da) (ReplayFast.packedGroup 4 0x244e280cd0259002600089e700ea50ec049816f13ea008c89589d709c60692003c1d5000226c4160906122be271406689d70c22434c413877905c6045411786d50182101431d826101be0da41c485cf066d00160008a010002017c001c001000a000c00389c500ee0cd4000917100ee287c16489e70eb200244c28fa9224e002c01f818300fd00263099234800f00040028003065e01dc44f400580d6000e002800300c644ac00380750b76011c41387d500ce1522003c00500c6000c0038009008a1aac05084ed01fa155c00b82cb079a02a2004c063262604d45cb8144800f00140318003008e01d489588270faa001c989802f042a04d2003c00500ea001c0179312800f0284002848d01da1244001912b10521f943f880470c0a18dc2ad813d00422782002c003008e01d4302800110ea21c401c8335225620a441387f10fca1f5400284b3000e286400c8cd525b634a402e80590c7e07c40a5830109de11a47d5918d00c21c5a003c003000200e419a912b000e00247bb849113cd0026001800100720cd400286ad00ea14fc0188053113d001e001800100720cd400280750c0a028415f82c5138a0d5c0b18157006205844f3853f1629001602380752256209c3ea87bf0a1600044fa894300ce124c14e83bf06061302001c0010006)) (q (ReplayFast.packedGroup 3 0x408402b400b8c4218140008085026a487c008400980ca0002003c0010006001c285803900c9001e4f38a0109220004001804b00ca44ac413808714321f543dd80a1113e0b241ab808d13ea01340ab40059362268c4d28fbd134d000e380800180060014000806300ea00540048605008e001c2c5882c800f0d3c00384e9136900260358000800f2c4c46e40058df200060008005130a000c4d88f7b10520e045094005800a0d940048003000226c41b28007138a002c4eb915f0176267447f8b4300f9002e00080750c22434c1dc8829133a1eb41548abb00da118c509807b13cd001e0008003000a0d94003899d0002) (q (ReplayFast.packedGroup 2 0x7401c82c1092200f440a86b4800b000c01c8005000e268c00080030096162c89540058a160004001804b0d1e001c7de8491224644ac414882710421f948028f6f0052002c8108057007600148c985db225e4242003c0010006012c0038009007244ac525882910421f947b780290d1e00243fc800b22e2) (ReplayFast.packedGroup 0 0x437e800100ca001c0008003009600144f389b1066a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28458 : (runProg 6 (evenMask 217) (s28458,get4 s28458 0) p28458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h27 h46 h52 h58 h62 h64 h78 h79 h91 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s28458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u91 91),(R (R Z5035 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 Z1907 117),Z6081,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2753,Z7140,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z172 68),Z4134,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,Z5186,Z1163,Z1163⟩,⟨(R u103 Z2066 103),Z6306,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u121 Z2941 121),(R Z7442 u52 52),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4511,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1343 27),(R Z5397 u114 114),(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨(R Z2290 u106 106),Z6514,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7692,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4917 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 Z1637 96),(R Z5769 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2493,Z6787,Z2493,Z2493⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),Z5059,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1961,Z6148,Z1961,Z1961⟩,⟨(R u53 Z2808 53),Z7209,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4216 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1205,(R Z5274 u106 106),Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z6330,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7484 u46 46) u52 52),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4586 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1420 u32 32),Z5551,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2326,(R Z6562 u52 52),Z2326,Z2326⟩,⟨Z3359,(R Z7737 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4940 u15 15) u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1694 65),Z5815,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6874 u46 46),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4054 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,Z5114,Z1070,Z1070⟩,⟨(R u103 Z2008 103),Z6206,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7261 u46 46),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4282,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5306,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2212,(R Z6386 u46 46),Z2212,Z2212⟩,⟨(R u128 Z3085 128),Z7558,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z5585,Z1495,Z1495⟩,⟨Z2402,(R Z6622 u52 52),Z2402,Z2402⟩,⟨Z3422,(R Z7785 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4975 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1791 u39 39),(R Z5859 u114 114),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2713 u114 114),(R Z6967 u46 46),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1121,(R Z5159 u114 114),Z1121,Z1121⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨(R u57 Z2921 57),Z7402,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4417,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1311 u58 58),(R Z5375 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,⟨(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R Z7627 u46 46),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨Z599,Z4700,Z599,Z599⟩,⟨(R u96 Z1537 96),Z5688,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2459,Z6680,Z2459,Z2459⟩,⟨Z3495,(R Z7843 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z901,(R (R (R Z5016 u15 15) u79 79) u106 106),Z901,Z901⟩,⟨(R u68 Z1848 68),Z6006,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7068,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),(R (R Z5039 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z6102,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R Z7163 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4160,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1169,Z5201,Z1169,Z1169⟩,⟨Z2071,Z6312,Z2071,Z2071⟩,⟨(R u121 Z2945 121),(R Z7449 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4560 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1348 27),(R Z5403 u114 114),(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨(R Z2294 u106 106),Z6524,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3319,(R Z7708 u46 46),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4923 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5778 u106 106) u114 114),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2498,Z6803,Z2498,Z2498⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),Z5079,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨(R u53 Z2821 53),(R Z7223 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z244,Z4226,Z244,Z244⟩,⟨(R u96 Z1210 96),Z5282,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2151,Z6338,Z2151,Z2151⟩,⟨(R u121 Z3036 121),Z7512,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z493,(R Z4600 u114 114),Z493,Z493⟩,⟨(R u96 Z1438 96),Z5559,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2336,Z6581,Z2336,Z2336⟩,⟨Z3376,Z7751,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4945 u15 15) u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1718,Z5822,Z1718,Z1718⟩,⟨(R Z2634 u52 52),Z6914,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4068 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z5131,Z1090,Z1090⟩,⟨(R u103 Z2013 103),Z6214,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u128 Z2894 128),Z7280,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u103 Z323 103),Z4295,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1268 121),Z5331,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6406,Z2220,Z2220⟩,⟨(R u128 Z3095 128),(R Z7574 u46 46),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4651 u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R (R Z5666 u106 106) u114 114),Z1499,Z1499⟩,⟨(R (R Z2426 u15 15) u39 39),Z6642,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3441,(R (R Z7792 u46 46) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4993 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1802 103),Z5962,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2717,Z6979,Z2717,Z2717⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4108 u15 15) u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1126,Z5164,Z1126,Z1126⟩,⟨Z2050,Z6276,Z2050,Z2050⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),Z7414,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z5379 u106 106),Z1322,Z1322⟩,⟨Z2254,Z6470,Z2254,Z2254⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7641 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4720,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,(R Z5697 u114 114),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6694 u46 46) u52 52),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3540⟩,⟨⟨(R Z915 u114 114),(R (R Z5021 u15 15) u79 79),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1857 68),Z6018,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2740 117),Z7076,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1945 u46 46),Z6118,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7182,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u1 Z193 1),Z4175,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1177,(R Z5248 u106 106),Z1177,Z1177⟩,⟨(R u57 Z2089 57),Z6317,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3001 57),Z7456,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4564 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1358 27),(R Z5522 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2310,Z6538,Z2310,Z2310⟩,⟨Z3337,Z7720,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4929 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5790 u114 114),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2507,Z6823,Z2507,Z2507⟩,Z3599⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5084,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1971,Z6176,Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z7242,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4244,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 Z1217 96),Z5288,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6350,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3052,(R Z7520 u52 52),Z3052,Z3052⟩⟩,⟨⟨(R Z543 u91 91),Z4612,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R Z5566 u114 114),Z1450,Z1450⟩,⟨Z2346,(R Z6588 u46 46),Z2346,Z2346⟩,⟨Z3384,(R Z7759 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4951 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1735,(R Z5838 u114 114),Z1735,Z1735⟩,⟨Z2660,Z6933,Z2660,Z2660⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,(R Z5149 u106 106),Z1103,Z1103⟩,⟨(R u103 Z2022 103),Z6224,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u128 Z2899 128),(R (R Z7288 u46 46) u52 52),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4312,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5339,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z6422,Z2224,Z2224⟩,⟨Z3102,(R Z7586 u52 52),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z580 68),Z4670,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u62 Z1509 62),Z5672,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2433,(R Z6658 u46 46),Z2433,Z2433⟩,⟨Z3469,(R Z7810 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4997 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5974,Z1815,Z1815⟩,⟨(R u53 Z2724 53),(R Z7023 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4117 u15 15) u79 79),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1134,Z5168,Z1134,Z1134⟩,⟨(R u103 Z2057 103),(R Z6286 u52 52),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2933 121),Z7428,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4488,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1331,(R Z5384 u114 114),Z1331,Z1331⟩,⟨Z2264,Z6482,Z2264,Z2264⟩,⟨(R Z3237 u61 61),Z7655,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4905 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u27 Z1571 27),Z5706,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2484,Z6716,Z2484,Z2484⟩,Z3547⟩,⟨⟨(R u27 Z932 27),(R (R Z5025 u15 15) u79 79),(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u68 Z1863 68),Z6041,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2744 117),Z7089,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1008 68),(R (R Z5050 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1950 u46 46),Z6134,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2789 117),Z7196,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4188,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,(R Z5268 u106 106),Z1181,Z1181⟩,⟨(R u121 Z2121 121),Z6325,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3011 57),(R Z7475 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4574 u106 106),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1367 27),Z5531,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6552,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,(R (R Z7728 u46 46) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4933 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5798,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6842,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),Z5106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1975,Z6194,Z1975,Z1975⟩,⟨(R u117 Z2847 117),Z7250,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4258,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1226 96),Z5297,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,Z6366,Z2196,Z2196⟩,⟨(R (R Z3076 u52 52) u58 58),(R Z7535 u46 46),(R (R Z3076 u52 52) u58 58),(R (R Z3076 u52 52) u58 58)⟩⟩,⟨⟨(R u4 Z548 4),Z4624,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1471 u61 61),(R Z5572 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u78 Z2383 78),Z6606,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3415,(R Z7780 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4971 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5846,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2697,(R Z6944 u52 52),Z2697,Z2697⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4092 u15 15) u79 79),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1115,(R Z5154 u106 106),Z1115,Z1115⟩,⟨(R u103 Z2026 103),Z6242,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2904,Z7334,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z346 4),Z4390,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,(R Z5357 u114 114),Z1300,Z1300⟩,⟨Z2238,Z6438,Z2238,Z2238⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z7601 u46 46),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4676 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1528 96),Z5679,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u103 Z2441 103),(R Z6666 u52 52),(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3475,(R Z7833 u46 46),Z3475,Z3475⟩⟩,⟨⟨Z882,(R (R (R Z5012 u15 15) u79 79) u106 106),Z882,Z882⟩,⟨(R u4 Z1827 4),Z5990,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),(R (R Z7032 u46 46) u52 52),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4122,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1151,(R Z5178 u114 114),Z1151,Z1151⟩,⟨(R u103 Z2061 103),Z6300,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2937 121),Z7438,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4500,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1338,Z5390,Z1338,Z1338⟩,⟨Z2274,Z6501,Z2274,Z2274⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7678 u46 46),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩,⟨⟨Z645,(R (R Z4912 u15 15) u79 79),Z645,Z645⟩,⟨Z1594,(R Z5761 u106 106),Z1594,Z1594⟩,⟨Z2489,Z6758,Z2489,Z2489⟩,Z3566⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5030 u15 15) u79 79) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u53 Z1879 53),Z6062,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7124 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3829,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z970,(R (R (R Z5036 u15 15) u79 79) u114 114),Z970,Z970⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6082,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2754 53),(R Z7141 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z173 68),Z4143,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5189,Z1165,Z1165⟩,⟨Z2067,Z6308,Z2067,Z2067⟩,⟨(R u121 Z2942 121),Z7444,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4512,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1344 27),Z5398,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2291 u106 106),(R Z6517 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7693 u46 46),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4918 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1638 96),(R Z5770 u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u128 Z2494 128),(R Z6789 u46 46),(R u128 Z2494 128),(R u128 Z2494 128)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),Z5064,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1962,Z6150,Z1962,Z1962⟩,⟨(R u53 Z2810 53),Z7212,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4218,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1206 u32 32),(R Z5276 u106 106),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2131 u106 106),Z6332,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3026 121),Z7507,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4588 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u96 Z1431 96),Z5552,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2328,Z6570,Z2328,Z2328⟩,⟨Z3372,(R Z7739 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1700 65),(R Z5817 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z6878 u46 46),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3642⟩⟩,⟨⟨⟨Z88,(R (R Z4056 u15 15) u79 79),Z88,Z88⟩,⟨Z1076,(R Z5128 u106 106),Z1076,Z1076⟩,⟨(R u103 Z2010 103),Z6210,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2883 u64 64),(R Z7268 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),Z4287,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u57 Z1242 57),Z5309,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z6390,Z2216,Z2216⟩,⟨(R u128 Z3089 128),(R Z7561 u46 46),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4638,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5663 u106 106),Z1496,Z1496⟩,⟨Z2404,Z6630,Z2404,Z2404⟩,⟨Z3424,(R Z7787 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z811,(R (R Z4976 u15 15) u79 79),Z811,Z811⟩,⟨(R u103 Z1792 103),(R Z5861 u114 114),(R u103 Z1792 103),(R u103 Z1792 103)⟩,⟨(R Z2714 u114 114),Z6972,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4103 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1123,Z5160,Z1123,Z1123⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨(R u57 Z2922 57),Z7405,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4418,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1313 u58 58),(R (R Z5376 u106 106) u114 114),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2243,Z6458,Z2243,Z2243⟩,⟨Z3211,(R (R Z7628 u46 46) u52 52),Z3211,Z3211⟩⟩,⟨⟨Z618,Z4706,Z618,Z618⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5689,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2461,(R Z6682 u52 52),Z2461,Z2461⟩,⟨Z3531,(R (R Z7844 u46 46) u52 52),Z3531,Z3531⟩⟩,⟨⟨Z911,(R (R (R Z5017 u15 15) u79 79) u106 106),Z911,Z911⟩,⟨(R u68 Z1851 68),Z6008,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z7071,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),(R (R Z5041 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1917 117),Z6110,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7164,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z180 1),Z4163,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1172,Z5207,Z1172,Z1172⟩,⟨Z2082,Z6313,Z2082,Z2082⟩,⟨(R u121 Z2976 121),Z7450,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4561 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1349 27),Z5409,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2295,(R Z6526 u52 52),Z2295,Z2295⟩,⟨Z3321,(R Z7710 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4925 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u96 Z1643 96),(R Z5785 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2499 128),Z6811,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5081,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R Z6162 u52 52),Z1968,Z1968⟩,⟨(R u117 Z2833 117),Z7224,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4228,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1212,Z5285,Z1212,Z1212⟩,⟨(R (R Z2157 u46 46) u58 58),Z6340,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3037 121),Z7516,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u27 Z509 27),Z4604,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u96 Z1439 96),(R Z5560 u114 114),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2342,Z6582,Z2342,Z2342⟩,⟨Z3378,Z7754,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z703 78),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1726,(R Z5823 u114 114),Z1726,Z1726⟩,⟨(R Z2635 u52 52),Z6919,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4076 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,(R Z5132 u114 114),Z1093,Z1093⟩,⟨(R u103 Z2016 103),(R Z6218 u46 46),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u128 Z2896 128),(R Z7283 u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R Z328 u79 79),Z4298,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1270 121),Z5333,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2221,Z6410,Z2221,Z2221⟩,⟨(R u128 Z3096 128),(R Z7576 u52 52),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4652 u114 114),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R Z5667 u106 106),Z1500,Z1500⟩,⟨Z2428,(R Z6646 u52 52),Z2428,Z2428⟩,⟨Z3443,(R Z7801 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4994 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u103 Z1803 103),Z5966,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R Z2718 u114 114),Z6992,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4109 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1127,Z5165,Z1127,Z1127⟩,⟨(R Z2052 u39 39),(R Z6278 u46 46),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u121 Z2930 121),Z7417,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4482,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1326,(R Z5381 u106 106),Z1326,Z1326⟩,⟨Z2256,Z6472,Z2256,Z2256⟩,⟨(R (R Z3233 u61 61) u64 64),Z7643,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4726,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u27 Z1564 27),Z5698,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6696 u46 46) u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3543⟩,⟨⟨(R Z916 u114 114),(R (R Z5022 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u68 Z1859 68),Z6020,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z7077,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1002 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1946 u46 46),Z6122,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7189,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z202 65),Z4178,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,Z5251,Z1178,Z1178⟩,⟨(R u57 Z2095 57),Z6318,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),(R Z7457 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z436,(R (R Z4566 u106 106) u114 114),Z436,Z436⟩,⟨(R u27 Z1361 27),Z5525,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2313,Z6546,Z2313,Z2313⟩,⟨Z3339,(R Z7723 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4930 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1649 96),Z5792,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6824,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3601⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),Z5087,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1972,Z6182,Z1972,Z1972⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7243,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4250,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u96 Z1219 96),(R Z5292 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R (R (R Z3073 u52 52) u58 58) u64 64),Z7525,(R (R (R Z3073 u52 52) u58 58) u64 64),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4618,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1459,Z5567,Z1459,Z1459⟩,⟨Z2347,Z6592,Z2347,Z2347⟩,⟨Z3385,Z7760,Z3385,Z3385⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4967 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1739,(R Z5839 u114 114),Z1739,Z1739⟩,⟨Z2661,Z6934,Z2661,Z2661⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4086 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R Z5150 u106 106),Z1108,Z1108⟩,⟨(R u103 Z2023 103),(R Z6226 u52 52),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u128 Z2900 128),(R Z7290 u52 52),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4374,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),(R Z5353 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2233,Z6426,Z2233,Z2233⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7588,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4672,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u62 Z1518 62),Z5673,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u103 Z2435 103),(R Z6660 u46 46),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3470,(R Z7812 u46 46),Z3470,Z3470⟩⟩,⟨⟨Z859,(R (R Z4998 u15 15) u79 79),Z859,Z859⟩,⟨Z1818,Z5978,Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z7027 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4118 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1135,Z5171,Z1135,Z1135⟩,⟨(R u103 Z2058 103),Z6294,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2934 121),(R Z7430 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z384,Z4494,Z384,Z384⟩,⟨Z1335,Z5386,Z1335,Z1335⟩,⟨Z2266,(R Z6486 u52 52),Z2266,Z2266⟩,⟨(R u128 Z3245 128),(R Z7656 u46 46),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4907 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u96 Z1581 96),(R Z5753 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u128 Z2486 128),Z6719,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3548⟩,⟨⟨(R u27 Z935 27),(R (R Z5026 u15 15) u79 79),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1864 68),Z6042,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2745 117),(R Z7091 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1010 68),(R (R Z5051 u15 15) u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨(R (R Z2805 u114 114) u126 126),Z7197,(R (R Z2805 u114 114) u126 126),(R (R Z2805 u114 114) u126 126)⟩⟩,⟨⟨(R u65 Z212 65),Z4190,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5270 u106 106),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6326,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7479 u46 46),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4575 u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,(R Z5544 u106 106),Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6553 u46 46),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,(R Z7730 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4934 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u96 Z1653 96),Z5801,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6845,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),Z5108,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1976,Z6198,Z1976,Z1976⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7252,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4266,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u96 Z1228 96),(R Z5299 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z6370,Z2198,Z2198⟩,⟨(R (R (R Z3078 u52 52) u58 58) u64 64),(R Z7537 u52 52),(R (R (R Z3078 u52 52) u58 58) u64 64),(R (R (R Z3078 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4630,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1472 u61 61),(R Z5573 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u78 Z2389 78),Z6610,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3417,Z7782,Z3417,Z3417⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4972 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5849,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2698,Z6961,Z2698,Z2698⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4094 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1116,(R Z5156 u106 106),Z1116,Z1116⟩,⟨(R u103 Z2027 103),Z6246,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u128 Z2905 128),(R Z7392 u46 46),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4398 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,Z5358,Z1302,Z1302⟩,⟨Z2239,Z6440,Z2239,Z2239⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z7603 u52 52),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4678 u114 114),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5680,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u103 Z2444 103),(R Z6674 u46 46),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3489,(R Z7835 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z885,(R (R (R Z5013 u15 15) u79 79) u106 106),Z885,Z885⟩,⟨(R u4 Z1831 4),Z5994,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),Z7038,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4125,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z5179 u114 114),Z1155,Z1155⟩,⟨(R u103 Z2062 103),Z6301,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u121 Z2938 121),Z7439,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4502,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1339,(R Z5391 u114 114),Z1339,Z1339⟩,⟨Z2276,Z6502,Z2276,Z2276⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7679,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4913 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R Z5762 u106 106) u114 114),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u128 Z2490 128),Z6759,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3570⟩,⟨⟨Z966,(R (R Z5031 u15 15) u79 79),Z966,Z966⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6070,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2750 117),(R Z7126 u52 52),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z973 4),(R (R Z5037 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6086 u46 46),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7142,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4150 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1166,Z5191,Z1166,Z1166⟩,⟨Z2068,Z6309,Z2068,Z2068⟩,⟨(R u121 Z2943 121),Z7447,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4554 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1346 27),Z5399,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R Z2292 u106 106),(R Z6518 u46 46),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7699,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4920 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5773 u106 106),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2496 128),Z6800,(R u128 Z2496 128),(R u128 Z2496 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1018,Z5072,Z1018,Z1018⟩,⟨Z1963,(R Z6154 u46 46),Z1963,Z1963⟩,⟨(R u53 Z2817 53),Z7220,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z225,Z4220,Z225,Z225⟩,⟨(R Z1207 u32 32),Z5277,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2138,(R Z6333 u46 46),Z2138,Z2138⟩,⟨(R u121 Z3027 121),Z7509,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4590,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 Z1432 96),Z5556,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2330,Z6578,Z2330,Z2330⟩,⟨Z3373,(R Z7744 u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4943 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1706,Z5818,Z1706,Z1706⟩,⟨(R Z2585 u58 58),(R (R Z6879 u46 46) u52 52),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4058 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,Z5129,Z1087,Z1087⟩,⟨(R u103 Z2011 103),Z6212,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7269,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),(R Z4290 u114 114),(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5328,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2217,(R Z6394 u52 52),Z2217,Z2217⟩,⟨(R u128 Z3090 128),(R (R Z7562 u46 46) u52 52),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4640,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5664 u106 106),Z1497,Z1497⟩,⟨Z2407,Z6634,Z2407,Z2407⟩,⟨Z3425,Z7788,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4978 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1796 103),Z5954,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2715 u114 114),Z6976,(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4104 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1124,Z5161,Z1124,Z1124⟩,⟨Z2046,Z6272,Z2046,Z2046⟩,⟨(R u57 Z2927 57),(R Z7409 u52 52),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4419,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R Z5377 u106 106),Z1316,Z1316⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨Z3230,(R Z7630 u52 52),Z3230,Z3230⟩⟩,⟨⟨Z619,Z4708,Z619,Z619⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5692,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2463,(R Z6690 u46 46),Z2463,Z2463⟩,⟨Z3534,(R Z7846 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R Z913 u114 114),(R (R (R Z5018 u15 15) u79 79) u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1853 68),Z6010,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),Z7072,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,Z6112,Z1924,Z1924⟩,⟨(R u53 Z2759 53),(R Z7167 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4166 u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,Z5228,Z1175,Z1175⟩,⟨Z2083,Z6314,Z2083,Z2083⟩,⟨Z2999,Z7453,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),(R Z4562 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1353 27),Z5411,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2306,Z6534,Z2306,Z2306⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z688 78),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5787 u106 106),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2500 128),Z6813,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1038 53),(R Z5082 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R Z6164 u52 52),Z1969,Z1969⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7232,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4238,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 Z1213 96),(R Z5286 u114 114),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6342 u52 52),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3039 121),Z7517,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4606,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1444 u91 91),Z5562,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2344,Z6584,Z2344,Z2344⟩,⟨Z3380,(R Z7755 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4947 u15 15) u79 79),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1729,(R Z5824 u114 114),Z1729,Z1729⟩,⟨Z2639,Z6920,Z2639,Z2639⟩,Z3675⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z5134,Z1098,Z1098⟩,⟨(R u103 Z2018 103),(R Z6220 u46 46),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2897,Z7284,Z2897,Z2897⟩⟩,⟨⟨Z334,Z4310,Z334,Z334⟩,⟨(R u121 Z1271 121),(R Z5334 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6414,Z2222,Z2222⟩,⟨(R u128 Z3097 128),Z7582,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u68 Z574 68),Z4660,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1505,(R Z5668 u106 106),Z1505,Z1505⟩,⟨(R u103 Z2429 103),Z6654,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3445,(R Z7804 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4995 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5969,Z1805,Z1805⟩,⟨(R u53 Z2721 53),(R Z7005 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4110 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1128,(R Z5166 u114 114),Z1128,Z1128⟩,⟨(R Z2053 u39 39),Z6282,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u121 Z2931 121),(R Z7421 u52 52),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4486,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5382,Z1328,Z1328⟩,⟨Z2258,Z6474,Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),Z7649,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4728,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u27 Z1566 27),Z5701,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6702 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3545⟩,⟨⟨Z917,(R (R (R Z5023 u15 15) u79 79) u114 114),Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z6022 u52 52),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),(R Z7078 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1004 68),(R (R Z5047 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1948 u46 46),Z6126,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2782 117),Z7191,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4179,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,Z5254,Z1179,Z1179⟩,⟨(R u57 Z2100 57),Z6321,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7458,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z440,(R Z4572 u106 106),Z440,Z440⟩,⟨(R u27 Z1363 27),(R Z5526 u114 114),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6548,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z7724,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5796 u114 114),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6826,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z5103,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1973,Z6186,Z1973,Z1973⟩,⟨(R u117 Z2845 117),(R Z7244 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4252,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1222 96),Z5293,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2191,Z6358,Z2191,Z2191⟩,⟨(R (R (R Z3074 u52 52) u58 58) u64 64),(R Z7527 u46 46),(R (R (R Z3074 u52 52) u58 58) u64 64),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4620,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R Z1469 u61 61),Z5568,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2376,(R Z6594 u52 52),Z2376,Z2376⟩,⟨Z3412,(R Z7763 u46 46),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4969 u15 15) u79 79) u106 106),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1760 u106 106),(R Z5842 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z6937,Z2662,Z2662⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R Z4088 u15 15) u79 79),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z1113,(R (R Z5151 u106 106) u114 114),Z1113,Z1113⟩,⟨(R u103 Z2024 103),(R Z6228 u52 52),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u128 Z2902 128),Z7320,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4381 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,Z5354,Z1288,Z1288⟩,⟨Z2236,(R Z6433 u46 46),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7592,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4674 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5674 u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u103 Z2438 103),Z6662,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3471,(R Z7815 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R Z4999 u15 15) u79 79),Z864,Z864⟩,⟨(R u4 Z1822 4),Z5982,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),(R Z7029 u52 52),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4119 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,Z5174,Z1137,Z1137⟩,⟨(R u103 Z2059 103),Z6296,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2935 121),Z7434,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z387,Z4496,Z387,Z387⟩,⟨Z1336,Z5387,Z1336,Z1336⟩,⟨Z2267,Z6494,Z2267,Z2267⟩,⟨(R u128 Z3247 128),Z7657,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4909 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1583 96),(R (R Z5755 u106 106) u114 114),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2487,Z6725,Z2487,Z2487⟩,Z3550⟩,⟨⟨Z944,(R (R Z5028 u15 15) u79 79),Z944,Z944⟩,⟨Z1865,Z6050,Z1865,Z1865⟩,⟨(R u117 Z2747 117),Z7122,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R (R Z5053 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1957,Z6138,Z1957,Z1957⟩,⟨Z2806,(R Z7198 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),Z4198,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,(R (R Z5271 u106 106) u114 114),Z1186,Z1186⟩,⟨(R u121 Z2125 121),Z6328,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3013 57),Z7480,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z464,(R Z4578 u106 106),Z464,Z464⟩,⟨(R u27 Z1398 27),(R Z5547 u106 106),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2322,(R Z6554 u46 46),Z2322,Z2322⟩,⟨Z3355,Z7735,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4936 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z5803 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6852 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3938,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5111,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2005 103),Z6200,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨Z2859,Z7254,Z2859,Z2859⟩⟩,⟨⟨Z277,(R Z4274 u106 106),Z277,Z277⟩,⟨Z1231,(R Z5302 u114 114),Z1231,Z1231⟩,⟨Z2200,Z6378,Z2200,Z2200⟩,⟨(R u128 Z3083 128),(R Z7553 u46 46),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1473 u61 61),(R Z5576 u114 114),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z6614 u46 46),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3418,(R Z7783 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1765,Z5851,Z1765,Z1765⟩,⟨Z2700,Z6965,Z2700,Z2700⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4095 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1118,Z5157,Z1118,Z1118⟩,⟨(R u103 Z2028 103),Z6254,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2908,Z7400,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z351 4),Z4406,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z5362,Z1305,Z1305⟩,⟨Z2240,(R Z6442 u52 52),Z2240,Z2240⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R Z7608 u46 46),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4690 u114 114),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1532 78),(R Z5681 u114 114),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2450 u79 79),(R Z6676 u46 46),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3491,(R Z7837 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z888,(R (R (R Z5014 u15 15) u79 79) u106 106),Z888,Z888⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7042,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4127,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1158,(R Z5182 u114 114),Z1158,Z1158⟩,⟨(R u103 Z2064 103),Z6302,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2939 121),(R Z7440 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4509,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1340,Z5393,Z1340,Z1340⟩,⟨Z2278,Z6510,Z2278,Z2278⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7682 u46 46),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4914 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1635 96),(R Z5764 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2491,Z6761,Z2491,Z2491⟩,Z3575⟩,⟨⟨(R Z967 u91 91),(R (R Z5032 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1903 117),Z6074,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),Z7131,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z976 4),(R (R Z5038 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6094 u52 52),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2756 53),(R Z7159 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z175,Z4158,Z175,Z175⟩,⟨Z1167,Z5194,Z1167,Z1167⟩,⟨Z2070,Z6310,Z2070,Z2070⟩,⟨(R u121 Z2944 121),Z7448,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4556 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1347 27),Z5402,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2293,(R Z6520 u46 46),Z2293,Z2293⟩,⟨Z3317,(R Z7701 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4921 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R Z5775 u106 106) u114 114),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u128 Z2497 128),Z6801,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨Z1965,Z6158,Z1965,Z1965⟩,⟨(R u53 Z2819 53),Z7221,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z4222,Z228,Z228⟩,⟨(R Z1208 u32 32),Z5278,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2140,(R Z6334 u46 46),Z2140,Z2140⟩,⟨(R u121 Z3028 121),(R Z7510 u52 52),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4596,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1433 96),Z5558,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2334,Z6580,Z2334,Z2334⟩,⟨Z3375,Z7749,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4944 u15 15) u79 79),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1712,Z5819,Z1712,Z1712⟩,⟨Z2613,Z6910,Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4066 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z5130,Z1088,Z1088⟩,⟨(R u103 Z2012 103),Z6213,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u128 Z2893 128),Z7275,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4291 u114 114),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5330 u106 106),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2219,Z6402,Z2219,Z2219⟩,⟨(R u128 Z3091 128),Z7568,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u4 Z563 4),Z4646,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,(R Z5665 u106 106),Z1498,Z1498⟩,⟨Z2413,(R Z6638 u46 46),Z2413,Z2413⟩,⟨Z3427,(R Z7791 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u103 Z1797 103),Z5958,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2716 u114 114),(R Z6978 u46 46),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4106 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1125,Z5162,Z1125,Z1125⟩,⟨Z2047,Z6274,Z2047,Z2047⟩,⟨(R u57 Z2928 57),Z7412,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4478,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,(R Z5378 u106 106),Z1317,Z1317⟩,⟨Z2248,Z6466,Z2248,Z2248⟩,⟨Z3231,Z7637,Z3231,Z3231⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4718,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1543 78),(R Z5693 u114 114),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2472,(R Z6692 u46 46),Z2472,Z2472⟩,⟨Z3538,(R (R Z7849 u46 46) u52 52),Z3538,Z3538⟩⟩,⟨⟨(R Z914 u114 114),(R (R (R Z5020 u15 15) u79 79) u106 106),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1854 68),(R Z6014 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2739 117),Z7073,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨(R u53 Z2760 53),Z7179,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z192 1),Z4171,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1176,Z5234,Z1176,Z1176⟩,⟨(R u57 Z2086 57),Z6316,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3000 57),Z7455,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4563 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1355 27),Z5414,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2308,Z6536,Z2308,Z2308⟩,⟨Z3331,(R Z7719 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4928 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5789,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2502,Z6821,Z2502,Z2502⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z5083,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1970,Z6174,Z1970,Z1970⟩,⟨(R u117 Z2836 117),Z7235,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4242,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u96 Z1216 96),Z5287,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6344 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3050 u91 91),(R Z7518 u46 46),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4608,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1447,Z5565,Z1447,Z1447⟩,⟨Z2345,(R Z6586 u46 46),Z2345,Z2345⟩,⟨Z3382,Z7756,Z3382,Z3382⟩⟩,⟨⟨Z758,(R (R Z4949 u15 15) u79 79),Z758,Z758⟩,⟨Z1734,Z5834,Z1734,Z1734⟩,⟨Z2649,Z6923,Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1101,(R Z5148 u106 106),Z1101,Z1101⟩,⟨(R u103 Z2021 103),Z6222,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2898,(R Z7287 u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z335 4),Z4311,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5336,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6418,Z2223,Z2223⟩,⟨Z3098,(R Z7584 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z577 68),Z4662,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u62 Z1507 62),(R Z5671 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u103 Z2432 103),Z6656,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3446,(R Z7806 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u103 Z1808 103),Z5970,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2722 53),(R Z7020 u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4112 u15 15) u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,Z5167,Z1129,Z1129⟩,⟨(R Z2055 u39 39),Z6284,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u121 Z2932 121),Z7425,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4487,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z5383,Z1330,Z1330⟩,⟨Z2259,(R Z6478 u46 46),Z2259,Z2259⟩,⟨(R (R Z3235 u61 61) u64 64),Z7654,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4904 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1568,Z5704,Z1568,Z1568⟩,⟨(R u128 Z2483 128),(R Z6704 u52 52),(R u128 Z2483 128),(R u128 Z2483 128)⟩,Z3546⟩,⟨⟨(R u27 Z926 27),(R (R Z5024 u15 15) u79 79),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u68 Z1862 68),Z6030,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2743 117),Z7087,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1006 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1949 u46 46),Z6130,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2783 117),Z7193,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4186,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨(R u57 Z2102 57),Z6322,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R Z7459 u52 52),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z456,(R Z4573 u106 106),Z456,Z456⟩,⟨(R u27 Z1365 27),Z5528,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6550,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,(R Z7727 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4932 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5797,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6834,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5105 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1974,Z6190,Z1974,Z1974⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7246 u52 52),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4257,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1223 96),Z5294,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2194,Z6362,Z2194,Z2194⟩,⟨(R (R Z3075 u58 58) u64 64),Z7528,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z546,Z4622,Z546,Z546⟩,⟨(R Z1470 u61 61),Z5571,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u78 Z2378 78),Z6602,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3413,(R Z7766 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4970 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5843,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4090 u15 15) u79 79),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1114,(R Z5153 u106 106),Z1114,Z1114⟩,⟨(R u103 Z2025 103),Z6234,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u128 Z2903 128),Z7323,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4382 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z5356,Z1299,Z1299⟩,⟨Z2237,(R Z6434 u46 46),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7599,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4675 u114 114),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),Z5676,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2439,Z6664,Z2439,Z2439⟩,⟨Z3472,(R Z7827 u46 46),Z3472,Z3472⟩⟩,⟨⟨Z879,(R (R Z5001 u15 15) u79 79),Z879,Z879⟩,⟨(R u4 Z1825 4),Z5986,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2728 53),(R Z7031 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4120 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1146,Z5177,Z1146,Z1146⟩,⟨(R u103 Z2060 103),Z6298,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2936 121),Z7435,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨Z2268,Z6498,Z2268,Z2268⟩,⟨Z3263,(R Z7674 u46 46),Z3263,Z3263⟩⟩,⟨⟨Z644,(R (R (R Z4911 u15 15) u79 79) u106 106),Z644,Z644⟩,⟨(R u96 Z1588 96),(R Z5760 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2488 128),Z6734,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3563⟩,⟨⟨Z956,(R (R Z5029 u15 15) u79 79),Z956,Z956⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z7123,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R (R Z5055 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1959,Z6146,Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R Z7200 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4214 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R Z5273 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6329,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7483 u46 46),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4580 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u27 Z1403 27),(R Z5550 u106 106),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2325,Z6560,Z2325,Z2325⟩,⟨Z3357,Z7736,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4938 u15 15) u79 79),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1689 65),(R Z5806 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4050 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5112,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2007 103),Z6202,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7259,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z281,(R Z4275 u106 106),Z281,Z281⟩,⟨Z1235,Z5303,Z1235,Z1235⟩,⟨Z2207,Z6382,Z2207,Z2207⟩,⟨(R u128 Z3084 128),(R Z7557 u46 46),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4634,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,Z5583,Z1487,Z1487⟩,⟨Z2401,Z6618,Z2401,Z2401⟩,⟨Z3420,Z7784,Z3420,Z3420⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4974 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R Z1787 u39 39),(R Z5856 u114 114),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2701,Z6966,Z2701,Z2701⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4096 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1119,Z5158,Z1119,Z1119⟩,⟨(R u103 Z2029 103),Z6258,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2920 57),Z7401,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4410,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1310 u58 58),(R Z5373 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2241,Z6450,Z2241,Z2241⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z7623 u46 46),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,(R Z4692 u114 114),Z595,Z595⟩,⟨(R u78 Z1534 78),(R Z5687 u114 114),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2454,Z6678,Z2454,Z2454⟩,⟨Z3493,(R (R Z7838 u46 46) u52 52),Z3493,Z3493⟩⟩,⟨⟨Z895,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z895,Z895⟩,⟨(R u4 Z1836 4),Z6002,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z7048,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4133,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1161,Z5183,Z1161,Z1161⟩,⟨(R u103 Z2065 103),Z6305,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2940 121),Z7441,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4510,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u27 Z1342 27),Z5396,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R Z2289 u106 106),Z6512,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7691,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R (R Z5768 u106 106) u114 114),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2492 128),Z6781,(R u128 Z2492 128),(R u128 Z2492 128)⟩,Z3577⟩,⟨⟨(R Z968 u91 91),(R (R Z5033 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 Z1905 117),Z6078,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2752 117),(R Z7133 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3827⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28458 ok28458)
