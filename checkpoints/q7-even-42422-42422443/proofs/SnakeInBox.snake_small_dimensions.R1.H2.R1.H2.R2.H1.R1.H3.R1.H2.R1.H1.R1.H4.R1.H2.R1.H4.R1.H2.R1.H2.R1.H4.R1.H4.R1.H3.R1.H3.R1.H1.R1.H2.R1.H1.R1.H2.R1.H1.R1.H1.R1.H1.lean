import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38673 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1121531563521933496) (lf 6125057704176870785044) (lf 90117)) (node (lf 87421510402190) (lf 98964972404780) (lf 87421510402190) (lf 87421510402190)) (node (lf 139100906021045) (lf 9150503881753393463326) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510305359) (lf 1117024657037197396) (lf 6510305359) (lf 6510305359))) (node (node (lf 1384601) (lf 3195163) (lf 846761396367786010) (lf 1384601)) (node (lf 7046766631) (lf 1089590) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 13690830892) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1130500273559961622) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940557) (lf 3178821) (lf 6936804524210208047140) (lf 14026940557)) (node (lf 1071953480082866318) (lf 1106010) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 43435743043599) (lf 8486421107193269551156) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 6493893502061884063756) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877013) (lf 3506539) (lf 120959432949822) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 1035926877187244060) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623812) (lf 112162668904506) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056437) (lf 990910674673270796) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1204359) (lf 14020088513050675347516) (lf 990893083023835156) (lf 1204359)) (node (lf 2885984291) (lf 136347495268357) (lf 2885984291) (lf 2885984291)) (node (lf 12617973936) (lf 1116979577060278302) (lf 12617973936) (lf 12617973936)) (node (lf 53332287299617) (lf 1035953265466703962) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11476787339) (lf 3227941) (lf 107762474844186) (lf 11476787339)) (node (lf 15637881001) (lf 1116994971095728186) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 15301640236) (lf 15638077641) (lf 15638077641)) (node (lf 136904835916005) (lf 15235055652) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14161207443) (lf 3211601) (lf 96768163708966) (lf 14161207443)) (node (lf 16174686353) (lf 15301910628) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434573) (lf 8412724202890844700724) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211047) (lf 693631310576697356) (lf 7584211047) (lf 7584211047))) (node (node (lf 85231410240267290920763402) (lf 3309943) (lf 127556637229126) (lf 85231410240267290920763402)) (node (lf 93696104730989123407855638) (lf 12482723868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9298167921729048674362) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389599349) (lf 84671925010446) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1351813) (lf 3482023) (lf 107762072190996) (lf 1351813)) (node (lf 55528894308389) (lf 11677319173) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042086981) (lf 95663149137964) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 126459138850916) (lf 1876069) (lf 1876069))) (node (node (lf 112159649513604) (lf 3260721) (lf 120958090608672) (lf 112159649513604)) (node (lf 24741897609229) (lf 963883579015348302) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 9150503890549486485550) (lf 44535388921869) (lf 44535388921869)) (node (lf 8855486620552901755048) (lf 1130512370469748792) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 83572884127876) (lf 3227993) (lf 1044931877553029168) (lf 83572884127876)) (node (lf 12550824099) (lf 16912523388) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595529) (lf 138550545711156) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 6936714439023520940044) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537051025421) (lf 3383707) (lf 33537051025421) (lf 33537051025421)) (node (lf 136901614280857) (lf 123151745499164) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769431) (lf 1117004865827717196) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 8560117990604973473806) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 335877) (lf 3244303) (lf 120956345647126) (lf 335877)) (node (lf 56628540203047) (lf 1135006071070359604) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 5637586988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427989127207) (lf 1130512367651176462) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 7600842271574514024582) (lf 3227961) (lf 14764458016) (lf 7600842271574514024582)) (node (lf 34637904994319) (lf 688135) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306960662733) (lf 963869282075590708) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 16845930564) (lf 1941731) (lf 1941731))) (node (node (lf 963857191810515078) (lf 3391845) (lf 127555697705016) (lf 963857191810515078)) (node (lf 93091568025198314593222676) (lf 5637505052) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855446076609772716176) (lf 1026938369496236086) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919390896) (lf 990895281510252556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 34636831121431) (lf 123151744991237) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224218816401005428890) (lf 927828389891768350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117015867454570696) (lf 126457662455886) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 66528440164409) (lf 7969669061156398088212) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 155655) (lf 1121530463204868280) (lf 990882087907393556) (lf 155655)) (node (lf 10671538318) (lf 102263507337260) (lf 10671538318) (lf 10671538318)) (node (lf 34638576148511) (lf 8265069173412979130398) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510207007) (lf 16912449620) (lf 6510207007) (lf 6510207007))) (node (node (lf 1138699) (lf 3440925) (lf 10335027226) (lf 1138699)) (node (lf 3825606697) (lf 918836587491065914) (lf 3825606697) (lf 3825606697)) (node (lf 7047028805) (lf 123151745450028) (lf 7047028805) (lf 7047028805)) (node (lf 62129454243881) (lf 124804905025562) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1543675923) (lf 3293509) (lf 7969840206738331500580) (lf 1543675923)) (node (lf 26941189365777) (lf 15033475168) (lf 26941189365777) (lf 26941189365777)) (node (lf 114912858267791) (lf 113261777895476) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 5682263784414951669772) (lf 7315693645) (lf 7315693645))) (node (node (lf 32437673631771) (lf 3408241) (lf 15570108478) (lf 32437673631771)) (node (lf 34638441930803) (lf 112155286749212) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544308434414017740820) (lf 102260621869114) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 666610812324053006) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 1139548161054703836) (lf 990895282047123476) (lf 1335435)) (node (lf 11208532131) (lf 360455) (lf 11208532131) (lf 11208532131)) (node (lf 97322144410151951708749891) (lf 123155906297886) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101296856) (lf 15435874394) (lf 15101296856) (lf 15101296856))) (node (node (lf 1155085) (lf 3227943) (lf 118757591285786) (lf 1155085)) (node (lf 3959791659) (lf 12483354682) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 16107044908) (lf 6107537483) (lf 6107537483)) (node (lf 132506789404873) (lf 1130512369261789222) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29139004465171) (lf 3342673) (lf 846767993571999782) (lf 29139004465171)) (node (lf 3959857203) (lf 15435874309) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418129) (lf 8486529193584326639668) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 7969687071156861091852) (lf 7449927727) (lf 7449927727))) (node (node (lf 102815008776331) (lf 3449251) (lf 14765719640) (lf 102815008776331)) (node (lf 31339772813353) (lf 1026932871938015260) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415255) (lf 9298239979323086733370) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 936826793187606542) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 319495) (lf 3211529) (lf 1044956069761974292) (lf 319495)) (node (lf 88255274414891845003001860) (lf 837768490630152197) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342723) (lf 98959670804524) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598382910851810972958756) (lf 131956831289446) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 81605370651179753903570950) (lf 3277107) (lf 120958627545120) (lf 81605370651179753903570950)) (node (lf 33538393350157) (lf 13825531982) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 11677630510) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909421) (lf 1022424880169648188) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 3359067) (lf 114361021104176) (lf 1237015)) (node (lf 31339638579237) (lf 86865042718748) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085556937) (lf 1080966172666970166) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510795824) (lf 6494001588452941152268) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 33537050976269) (lf 2953019397) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 1026943867054456860) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 125358016593996) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147447) (lf 9529966606) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1106053) (lf 3195157) (lf 91269531746326) (lf 1106053)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023060679) (lf 442412) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214755541699262988326) (lf 1022407285298987028) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473615) (lf 3391803) (lf 13153894432) (lf 3288473615)) (node (lf 91277957880799342247591950) (lf 1117010363385823239) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629901) (lf 7527109350565335220276) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958115) (lf 15235416144) (lf 1958115) (lf 1958115))) (node (node (lf 3825410071) (lf 3539301) (lf 1044938474622795836) (lf 3825410071)) (node (lf 103915996995749) (lf 131948911886364) (lf 103915996995749) (lf 103915996995749)) (node (lf 5704933443) (lf 15301640246) (lf 5704933443) (lf 5704933443)) (node (lf 958563) (lf 891789696731430924) (lf 958563) (lf 958563))) (node (node (lf 4228128799) (lf 1089564) (lf 4228128799) (lf 4228128799)) (node (lf 33539064504349) (lf 7600869293167915466782) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187843141784) (lf 14362001492) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 7674539170375017906196) (lf 13872496543863466033208) (lf 13872496543863466033208))))) (node (node (node (node (lf 286739) (lf 1007675) (lf 990883187419037716) (lf 286739)) (node (lf 53328528777241) (lf 9060384812) (lf 53328528777241) (lf 53328528777241)) (node (lf 1432179320012783646) (lf 113260301500446) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 5839118367) (lf 125358687682646) (lf 5839118367) (lf 5839118367))) (node (node (lf 1812062219) (lf 3211553) (lf 96767358402586) (lf 1812062219)) (node (lf 11879653543) (lf 1008908577555300357) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 14362001452) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 811040) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 3227975) (lf 11006361636) (lf 1812127763)) (node (lf 11216124826914795094032) (lf 1080989262411497477) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071971074416656582) (lf 1080962874132299828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7315497005) (lf 666609714825691148) (lf 7315497005) (lf 7315497005))) (node (node (lf 32437539397643) (lf 3539313) (lf 990906280384790596) (lf 32437539397643)) (node (lf 34638441930775) (lf 126450682740764) (lf 34638441930775) (lf 34638441930775)) (node (lf 7986683991) (lf 1116994970223018042) (lf 7986683991) (lf 7986683991)) (node (lf 2056419) (lf 5682272792713718054926) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597603) (lf 9335178535360133824700) (lf 891794094777942036) (lf 1597603)) (node (lf 12013854883) (lf 95666571755566) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 9150620975343705309214) (lf 13624729795) (lf 13624729795)) (node (lf 827491) (lf 8486529217773582450784) (lf 827491) (lf 827491))) (node (node (lf 42334217707533) (lf 3440941) (lf 747687700647411744) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 1026932871938015237) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107521035) (lf 810743596478529582) (lf 6107521035) (lf 6107521035)) (node (lf 132506789388489) (lf 96763667529776) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190542357) (lf 3424597) (lf 882796790993633318) (lf 46731190542357)) (node (lf 3691405347) (lf 16107044869) (lf 3691405347) (lf 3691405347)) (node (lf 101553901283135817486237712) (lf 125356405981236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194287) (lf 846753699786391564) (lf 16175194287) (lf 16175194287))) (node (node (lf 102265185853578) (lf 3219847) (lf 102265185853578) (lf 102265185853578)) (node (lf 66524279136281) (lf 6040485916) (lf 66524279136281) (lf 66524279136281)) (node (lf 972895731106496662) (lf 113263388508236) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 738668408375377934) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1368199) (lf 3326217) (lf 6936669408524805292054) (lf 1368199)) (node (lf 1026913085091496068) (lf 98961684070407) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 963869282075574316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 138554572243056) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198713999) (lf 3473717) (lf 972880879511109664) (lf 113811198713999)) (node (lf 90673421184014633310388236) (lf 123151745449989) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 123156980039726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909411) (lf 120958896332860) (lf 909411) (lf 909411))) (node (node (lf 84023517546408279848181766) (lf 3490139) (lf 990895284463042616) (lf 84023517546408279848181766)) (node (lf 33538930286629) (lf 1080950779503951900) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579089) (lf 1117004865827602486) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507191877809) (lf 990888684440387596) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10478020865789331144716) (lf 98965106622492) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550600218) (lf 1117018059967332380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297449857048) (lf 136353133035596) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13798705064517816729654) (lf 990900779202691086) (lf 13798705064517816729654) (lf 13798705064517816729654)))) (node (node (node (lf 1646727) (lf 3326229) (lf 846759197478977558) (lf 1646727)) (node (lf 8486285992611741450374) (lf 117653515976709) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 1026922976333217836) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143297191) (lf 1022420479438716948) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957261) (lf 3522875) (lf 14496235552) (lf 5435957261)) (node (lf 97318524510351) (lf 123151745499141) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 8264979113515059462196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 15235481688) (lf 1859787) (lf 1859787))) (node (node (lf 5972893717) (lf 3457383) (lf 108864268189756) (lf 5972893717)) (node (lf 134702859493557) (lf 11677319196) (lf 134702859493557) (lf 134702859493557)) (node (lf 6107586627) (lf 16643981366) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 1044912086343729164) (lf 974931) (lf 974931))) (node (node (lf 34636696870927) (lf 963857190736281630) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860061) (lf 10603642910) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218701) (lf 1026943867054456916) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775456473) (lf 846758097832902676) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 1204357) (lf 1711436586065756268) (lf 8560081965106489327636) (lf 1204357)) (node (lf 10625756950164884652056) (lf 125351036813317) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12617973936) (lf 8265105202209998159902) (lf 12617973936) (lf 12617973936)) (node (lf 1843297) (lf 138552827412566) (lf 1843297) (lf 1843297))) (node (node (lf 10403029131) (lf 3326241) (lf 990895282449776666) (lf 10403029131)) (node (lf 12416524453) (lf 1035930177802911802) (lf 12416524453) (lf 12416524453)) (node (lf 14027399365) (lf 1135030259721961516) (lf 14027399365) (lf 14027399365)) (node (lf 108807456308923179341512744) (lf 1022418281489170468) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12013707411) (lf 3440973) (lf 114360215797796) (lf 12013707411)) (node (lf 11879702673) (lf 1117018060839911524) (lf 11879702673) (lf 11879702673)) (node (lf 1071971074416623758) (lf 1008905279020679220) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16980484325) (lf 990873291277369356) (lf 16980484325) (lf 16980484325))) (node (node (lf 50029859659787) (lf 3473779) (lf 114362497499206) (lf 50029859659787)) (node (lf 34638307581975) (lf 918836583665713180) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 1080966172667232314) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859763) (lf 82472901722126) (lf 1859763) (lf 1859763)))) (node (node (node (lf 303109) (lf 3260675) (lf 1044916484390240276) (lf 303109)) (node (lf 29140078338083) (lf 963865986829303854) (lf 29140078338083) (lf 29140078338083)) (node (lf 55531042021443) (lf 136350046027806) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876195) (lf 9298240000213807661152) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3359023) (lf 91263626166304) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 13691297868) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1080959575597170734) (lf 13893198019) (lf 13893198019)) (node (lf 136905372803273) (lf 11812167728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 14765309990) (lf 83418980732527781374738436)) (node (lf 92484965266054652776169490) (lf 16644087928) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 123709085573325) (lf 9150666023434607001652) (lf 123709085573325) (lf 123709085573325)) (node (lf 1080995317645164718) (lf 120955674558476) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143888236557) (lf 3441021) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622761) (lf 117653784674332) (lf 12416622761) (lf 12416622761)) (node (lf 1108003719927611542) (lf 13690896460) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114357) (lf 7969741115451901263886) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 204807) (lf 3260685) (lf 828744798566613014) (lf 204807)) (node (lf 1368103) (lf 1026919677798285319) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1035926877187244076) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 16845471756) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 6420178585566483398790) (lf 3408183) (lf 107756703432736) (lf 6420178585566483398790)) (node (lf 1433647) (lf 136347495596037) (lf 1433647) (lf 1433647)) (node (lf 121509793849541) (lf 136351119769646) (lf 121509793849541) (lf 121509793849541)) (node (lf 811051) (lf 16845865020) (lf 811051) (lf 811051))) (node (node (lf 711652314142883974) (lf 3440993) (lf 12348538936) (lf 711652314142883974)) (node (lf 93091568025198314593337380) (lf 98959536521244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8265082710607389065360) (lf 117653516222518) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 132506789224625) (lf 101164465455116) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022454287) (lf 112155286536197) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399583387) (lf 1117024657037197340) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043081) (lf 13825163342) (lf 136903762043081) (lf 136903762043081)) (node (lf 136356019618006) (lf 14765113358) (lf 136356019618006) (lf 136356019618006)))) (node (node (node (lf 1646725) (lf 3277079) (lf 990900779739562006) (lf 1646725)) (node (lf 1384489) (lf 125353251864630) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 112155823800364) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 15234924564) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9731956877) (lf 3350935) (lf 8560036937906308562980) (lf 9731956877)) (node (lf 131403384938639) (lf 136347495645189) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465223) (lf 7600977391653600460852) (lf 5436465223) (lf 5436465223)) (node (lf 1663147) (lf 2056412) (lf 1663147) (lf 1663147))) (node (node (lf 10268893333) (lf 3359083) (lf 990910677894496316) (lf 10268893333)) (node (lf 134702859460757) (lf 927840484519739420) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 8265060181606887161914) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8560172032700990390284) (lf 811059) (lf 811059))) (node (node (lf 2080563215) (lf 10603446279) (lf 2080563215) (lf 2080563215)) (node (lf 68723570745373) (lf 9297996769550045495326) (lf 68723570745373) (lf 68723570745373)) (node (lf 138553499295948) (lf 1117018059967332436) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905641238713) (lf 972858889278324756) (lf 136905641238713) (lf 136905641238713)))))) (node (node (node (node (node (lf 155653) (lf 1121531563521802424) (lf 6936714443421567451156) (lf 155653)) (node (lf 87421510402190) (lf 3624239109) (lf 87421510402190) (lf 87421510402190)) (node (lf 16980091061) (lf 112160789856286) (lf 16980091061) (lf 16980091061)) (node (lf 6510305311) (lf 1135039055815114836) (lf 6510305311) (lf 6510305311))) (node (node (lf 1646745) (lf 3244315) (lf 84666556350490) (lf 1646745)) (node (lf 3288670245) (lf 442375) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 13825065004) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 1130512368188047382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14027202705) (lf 3195205) (lf 990893084097576996) (lf 14027202705)) (node (lf 1071953480082833550) (lf 1026943867054456837) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5302181903) (lf 112162266251316) (lf 5302181903) (lf 5302181903)) (node (lf 7584194637) (lf 7969633027961332547596) (lf 7584194637) (lf 7584194637))) (node (node (lf 14564139161) (lf 3539307) (lf 120960238354494) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 1080962874132037660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544182333624451366932) (lf 927843783860142138) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007267) (lf 118756651761676) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 1711436585663037500) (lf 101165002326036) (lf 1335431)) (node (lf 3422855203) (lf 136348368306220) (lf 3422855203) (lf 3422855203)) (node (lf 1597507) (lf 1134993975838195742) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1080989262411497562) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13624270987) (lf 3309861) (lf 990900780007997466) (lf 13624270987)) (node (lf 1400875) (lf 12482723845) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1080990361923141676) (lf 15638143177) (lf 15638143177)) (node (lf 128108608659657) (lf 16845668388) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013756563) (lf 3244369) (lf 6936804525309719674918) (lf 12013756563)) (node (lf 1080961229026295952) (lf 15301640199) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 6936669403027247153164) (lf 7584211023) (lf 7584211023))) (node (node (lf 85232590831888008332066826) (lf 3375481) (lf 118761215164496) (lf 85232590831888008332066826)) (node (lf 93696104703966975552176150) (lf 963882476215304220) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 123157785346106) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 792711602964267022) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1613957) (lf 3514795) (lf 108861583835156) (lf 1613957)) (node (lf 55528894341157) (lf 11678031918) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 95663551791148) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 131956697071716) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112159850864772) (lf 3309873) (lf 11811553312) (lf 112159850864772)) (node (lf 33538124898317) (lf 13825064965) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 112161863598126) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 12348842040) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 810731505810817156) (lf 3277145) (lf 11811668016) (lf 810731505810817156)) (node (lf 12550824083) (lf 16912449543) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353743) (lf 918836583665713206) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 738667308863750156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143888187405) (lf 98965106622469) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 125351037190172) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 13690945612) (lf 66526426882121) (lf 66526426882121)) (node (lf 2023543) (lf 101164599672846) (lf 2023543) (lf 2023543)))) (node (node (node (lf 204817) (lf 3260687) (lf 10066591766) (lf 204817)) (node (lf 88858040197222780681601030) (lf 12080021509) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 117653515976748) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 15234875406) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 3277113) (lf 127550328651808) (lf 1187857)) (node (lf 34637770743847) (lf 1106004) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301325) (lf 98962086740020) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056429) (lf 15235334214) (lf 2056429) (lf 2056429))) (node (node (lf 1253401) (lf 3424613) (lf 936852081955291196) (lf 1253401)) (node (lf 103916265447603) (lf 6040158236) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 14362001462) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 8560136003903971360780) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2214846487) (lf 125351036682245) (lf 2214846487) (lf 2214846487)) (node (lf 1126002723126591642) (lf 1116979577059901470) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627905540248) (lf 131955220676686) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 66527500640313) (lf 82473304375316) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 548871) (lf 2056315) (lf 90169885884436) (lf 548871)) (node (lf 87421510402190) (lf 112155286667269) (lf 87421510402190) (lf 87421510402190)) (node (lf 34638576082975) (lf 8412643126002923978782) (lf 34638576082975) (lf 34638576082975)) (node (lf 6107619407) (lf 1026938369496268886) (lf 6107619407) (lf 6107619407))) (node (node (lf 1006739467) (lf 3490077) (lf 6936714446720102334490) (lf 1006739467)) (node (lf 7046832169) (lf 927843783054671877) (lf 7046832169) (lf 7046832169)) (node (lf 5973352521) (lf 126450682986540) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 137999044558874) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812111379) (lf 3342661) (lf 103365099356196) (lf 1812111379)) (node (lf 62125695688749) (lf 15033171975) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 98962086985780) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693613) (lf 666609712812425228) (lf 7315693613) (lf 7315693613))) (node (node (lf 50029859676187) (lf 3441009) (lf 7674737355146901635140) (lf 50029859676187)) (node (lf 31339772796967) (lf 113254932594716) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308436063486509076) (lf 1008908577555513402) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 7969660050658608447502) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597579) (lf 1139548161054703804) (lf 8560136008302017871892) (lf 1597579)) (node (lf 11476967587) (lf 1105964) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 8486529181489698734110) (lf 13356277955) (lf 13356277955)) (node (lf 15101296848) (lf 16107044954) (lf 15101296848) (lf 15101296848))) (node (node (lf 42333143932939) (lf 3309863) (lf 1044956070164627482) (lf 42333143932939)) (node (lf 3959808043) (lf 112155823800325) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 16643981356) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 1022435873809694758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190509587) (lf 3162451) (lf 7674692302657953431590) (lf 46731190509587)) (node (lf 3557187619) (lf 15436128358) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192777) (lf 8855464075059188760628) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 990876589812301836) (lf 7449731119) (lf 7449731119))) (node (node (lf 837756402512576650) (lf 3473785) (lf 127557845188696) (lf 837756402512576650)) (node (lf 31339772813337) (lf 13690830876) (lf 31339772813337) (lf 31339772813337)) (node (lf 118211661586583) (lf 131953878499386) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 972855590743441422) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 581639) (lf 3227913) (lf 14765162516) (lf 581639)) (node (lf 125906229436579) (lf 837768495663366196) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 837768490630152236) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 136354877866086) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81605370723237347941498886) (lf 3375413) (lf 12348489760) (lf 81605370723237347941498886)) (node (lf 33538124849165) (lf 117653516222469) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 117659421818926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 893027) (lf 1022425979681292348) (lf 893027) (lf 893027))) (node (node (lf 47832447049751) (lf 3391835) (lf 118759067680816) (lf 47832447049751)) (node (lf 31339638579221) (lf 837756396002066460) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579145) (lf 12482723894) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488242360368) (lf 990883186882166796) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10477894764999764770828) (lf 8925839388) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 32439015923739) (lf 1080987063388209180) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426865689) (lf 9150621000632472748108) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 7305793436785970806798) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1187975) (lf 3227925) (lf 96767089967126) (lf 1187975)) (node (lf 127005338443943) (lf 102258474139653) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211393151171) (lf 918836583665713196) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 1022408384810631188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 5435957263) (lf 3440955) (lf 13288128544) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 14362001413) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132676) (lf 7600896326860307644468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 13959651408) (lf 2056431) (lf 2056431))) (node (node (lf 5972893719) (lf 3359079) (lf 12616974396) (lf 5972893719)) (node (lf 99517816152213) (lf 136347495268380) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 15435874358) (lf 5704933395) (lf 5704933395)) (node (lf 958547) (lf 936825693676224524) (lf 958547) (lf 958547))) (node (node (lf 17044242358287) (lf 229383) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860085) (lf 810734799982854174) (lf 68723570860085) (lf 68723570860085)) (node (lf 1117015867454455960) (lf 125351037190228) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 113643491687329514818043960) (lf 990876590349172756) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548899) (lf 2072827) (lf 91269397528596) (lf 548899)) (node (lf 53328528777233) (lf 6040158213) (lf 53328528777233) (lf 53328528777233)) (node (lf 1432179319744348190) (lf 1008893184392724510) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1576312652178309150) (lf 126458199326806) (lf 1576312652178309150) (lf 1576312652178309150))) (node (node (lf 5033287691) (lf 3244321) (lf 101165404979226) (lf 5033287691)) (node (lf 12416524455) (lf 1026922976333217797) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 136347495645228) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 1859616) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3422773267) (lf 3260743) (lf 990899681167441956) (lf 3422773267)) (node (lf 11216124826914660876304) (lf 1080989263820882020) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 936862535504150670) (lf 12080283700) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175177957) (lf 7231790286609372577804) (lf 16175177957) (lf 16175177957))) (node (node (lf 50029725442059) (lf 3359091) (lf 114362363281476) (lf 50029725442059)) (node (lf 65425170178103) (lf 131948911968284) (lf 65425170178103) (lf 65425170178103)) (node (lf 5973401623) (lf 12482936890) (lf 5973401623) (lf 5973401623)) (node (lf 2056403) (lf 675618011578810382) (lf 2056403) (lf 2056403)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 936830091722735636) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 837765197128482862) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 126454441230366) (lf 14161600707) (lf 14161600707)) (node (lf 843875) (lf 8855464099248444571744) (lf 843875) (lf 843875))) (node (node (lf 42334217805837) (lf 3457325) (lf 846766893925957664) (lf 42334217805837)) (node (lf 11745452195) (lf 1080976068271767557) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 8855247898978539700270) (lf 13893214411) (lf 13893214411)) (node (lf 132506789388457) (lf 1130512369932877872) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801155093) (lf 3473749) (lf 1044926379994890278) (lf 46732801155093)) (node (lf 3691405331) (lf 16107217008) (lf 3691405331) (lf 3691405331)) (node (lf 101553901350691461298454544) (lf 8855473082258443518004) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 76969974956044) (lf 16040911055) (lf 16040911055))) (node (node (lf 102264984453258) (lf 3375485) (lf 102264984453258) (lf 102264984453258)) (node (lf 11511025036863824265240) (lf 123151745450012) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1108004270019068054) (lf 112156226519116) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7852433461) (lf 990882087504740366) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1630343) (lf 3178765) (lf 693636810148102166) (lf 1630343)) (node (lf 8412526037914533249156) (lf 98962086723589) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 98962086723628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 138555109113976) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 96217938911371) (lf 3506485) (lf 120958896013344) (lf 96217938911371)) (node (lf 90673421238059478307651596) (lf 125351037140997) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531337228) (lf 125356003328046) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 909387) (lf 12617277500) (lf 909387) (lf 909387))) (node (node (lf 118207768879251) (lf 3539291) (lf 103366441533496) (lf 118207768879251)) (node (lf 33538930286613) (lf 1116979577059786780) (lf 33538930286613) (lf 33538930286613)) (node (lf 132506252353737) (lf 13690830902) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 96766418878476) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10478020867438799912972) (lf 3624108037) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 94905178115550791936065562) (lf 15301640220) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509769) (lf 138552156323916) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712130791) (lf 108861181181966) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1187973) (lf 3162391) (lf 103364159832086) (lf 1187973)) (node (lf 1035920284480454790) (lf 117653515976711) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7896134315035445444742) (lf 1080966172666970156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 846758102060990484) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288604689) (lf 3309885) (lf 1802272) (lf 3288604689)) (node (lf 97318524477583) (lf 125351037190149) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 8412553066105004310580) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 16846094424) (lf 1859755) (lf 1859755))) (node (node (lf 3825475609) (lf 3178857) (lf 7969930291925018607676) (lf 3825475609)) (node (lf 134702591025317) (lf 98959670804508) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 16912449590) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 9395748876) (lf 974899) (lf 974899))) (node (node (lf 2080595983) (lf 1008893187010068510) (lf 2080595983) (lf 2080595983)) (node (lf 33538661785629) (lf 7600896314765679738910) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295948) (lf 1080987063388209236) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905775456441) (lf 81368021467156) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347516) (lf 96766955749396) (lf 1335429)) (node (lf 10625756950164884652048) (lf 125353251864620) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1540280) (lf 9298122870339612098590) (lf 1540280) (lf 1540280)) (node (lf 6510288977) (lf 1026943867054456922) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476770955) (lf 3359011) (lf 103364428267546) (lf 11476770955)) (node (lf 15637749925) (lf 1080966172666970117) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 15033172012) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 1022420480512458788) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14161191059) (lf 3457357) (lf 1044956070835716132) (lf 14161191059)) (node (lf 16174686383) (lf 1117018059967332359) (lf 16174686383) (lf 16174686383)) (node (lf 1071970524325265550) (lf 1035926877187555380) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906676941) (lf 8559955859918876213260) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 3506547) (lf 990910678565584966) (lf 50031738740763)) (node (lf 65425170161703) (lf 102260621656092) (lf 65425170161703) (lf 65425170161703)) (node (lf 5839052823) (lf 1116994970223067194) (lf 5839052823) (lf 5839052823)) (node (lf 1728691) (lf 693632410088325134) (lf 1728691) (lf 1728691)))) (node (node (node (lf 565253) (lf 3293443) (lf 9932619796) (lf 565253)) (node (lf 55528894275619) (lf 95666572050478) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 138549069316126) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 131956428636256) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017453136398098436) (lf 3408175) (lf 120957419438112) (lf 81000834017453136398098436)) (node (lf 837765199679471754) (lf 13690830855) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197963) (lf 11677384750) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 16845766704) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980840614172431630340) (lf 3424599) (lf 101166881374256) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 16643981319) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 9298239976024551850036) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 1044912086343483404) (lf 1974385) (lf 1974385))) (node (node (lf 33537319477275) (lf 3473789) (lf 33537319477275) (lf 33537319477275)) (node (lf 12416622745) (lf 1008923970718318620) (lf 12416622745) (lf 12416622745)) (node (lf 1777753) (lf 117661435084876) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 91268994875406) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 335879) (lf 3293453) (lf 846759197344530454) (lf 335879)) (node (lf 30239321546787) (lf 1080962874132037637) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687948871) (lf 1080962874132037676) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 1130485979371716622) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600770206283894702214) (lf 3424567) (lf 108856349278240) (lf 7600770206283894702214)) (node (lf 26941189349415) (lf 136347495596039) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510062301381) (lf 138550143057966) (lf 121510062301381) (lf 121510062301381)) (node (lf 614443) (lf 1859646) (lf 614443) (lf 614443))) (node (node (lf 7895918115861830975622) (lf 3490145) (lf 114361557975096) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 3624239132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 6040485942) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367919587536) (lf 846753699920838668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636831121435) (lf 113254932381701) (lf 34636831121435) (lf 34636831121435)) (node (lf 1126003273486450858) (lf 16107044892) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 136903762043033) (lf 123159127523406) (lf 136903762043033) (lf 136903762043033)) (node (lf 2039929) (lf 127552879132686) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1253521) (lf 3293463) (lf 114359276273686) (lf 1253521)) (node (lf 2751782949) (lf 131950321729590) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 112156226453548) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 16845537300) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456911) (lf 3547567) (lf 91270471270436) (lf 11879456911)) (node (lf 792729753094504590) (lf 737285) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 44535523106831) (lf 918833285667848244) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 15571116136) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12416393367) (lf 3391851) (lf 118759872987196) (lf 12416393367)) (node (lf 134702322458773) (lf 98961684070428) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 8412634134196832010298) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 107761535320076) (lf 679987) (lf 679987))) (node (node (lf 4228112407) (lf 10604306462) (lf 4228112407) (lf 4228112407)) (node (lf 11658900734477227884572) (lf 102265185058846) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16913244364) (lf 15301640276) (lf 16913244364) (lf 16913244364)) (node (lf 136905641107641) (lf 120956211429396) (lf 136905641107641) (lf 136905641107641)))))) (node (node (node (node (node (lf 548869) (lf 9187586568371679461560) (lf 738671706910261268) (lf 548869)) (node (lf 10671571094) (lf 8925921324) (lf 10671571094) (lf 10671571094)) (node (lf 138551150198964) (lf 927828390294700062) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510272591) (lf 16107044948) (lf 6510272591) (lf 6510272591))) (node (node (lf 1646761) (lf 3277083) (lf 936833390257373210) (lf 1646761)) (node (lf 3825541157) (lf 1105974) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 117653516222508) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498697) (lf 16845553686) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 936845489248256140) (lf 3227973) (lf 101166076067876) (lf 936845489248256140)) (node (lf 1071952929991475342) (lf 1026943867054456839) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858300559) (lf 927840484922605620) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194605) (lf 990869992742436876) (lf 7584194605) (lf 7584194605))) (node (node (lf 972878684850667668) (lf 3285391) (lf 14496235582) (lf 972878684850667668)) (node (lf 9002857884217955877012) (lf 12080021532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 8412643141396086767674) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007251) (lf 14765096972) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 139104664395965) (lf 846758097967349780) (lf 1597575)) (node (lf 2886000675) (lf 360453) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 10603937822) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1117018059967332442) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 11476885643) (lf 3162407) (lf 990906277566218266) (lf 11476885643)) (node (lf 3154485291) (lf 12483338298) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 1117019159478976556) (lf 1663051) (lf 1663051)) (node (lf 128108608659625) (lf 1022420480646676518) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161240211) (lf 3260753) (lf 990893084231794726) (lf 14161240211)) (node (lf 1466419) (lf 15301927012) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 9298167918430513791028) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 693631312589963276) (lf 7584210991) (lf 7584210991))) (node (node (lf 85232590957989897410068490) (lf 3408249) (lf 14765654096) (lf 85232590957989897410068490)) (node (lf 93696104730988573316399126) (lf 112156226453532) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 125356808634426) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 846754799298019342) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 122887) (lf 3383707) (lf 114359142055956) (lf 122887)) (node (lf 88253503491431971867082756) (lf 11678048302) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 1116988373152940076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 136354743648356) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3162419) (lf 101159230963744) (lf 1171471)) (node (lf 33538393350181) (lf 13825515598) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 113261375242286) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052579047833768) (lf 15235219512) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 98966046916740) (lf 3293529) (lf 107763951239216) (lf 98966046916740)) (node (lf 837768498751226002) (lf 16912539772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573265) (lf 102260621656118) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510992432) (lf 7231862344203410636812) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 33537319477269) (lf 1105925) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 136347495645212) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 123158993305676) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147495) (lf 103363622961166) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598057) (lf 3293455) (lf 7305658333195195957270) (lf 598057)) (node (lf 88859811084653856798556166) (lf 12080685108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 6040240172) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 16845488142) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140973581) (lf 3309881) (lf 507936) (lf 1140973581)) (node (lf 34637770711055) (lf 117653784674309) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 1080962874132054068) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941707) (lf 16845946950) (lf 1941707) (lf 1941707))) (node (node (lf 1677910037) (lf 3457381) (lf 972880879511126076) (lf 1677910037)) (node (lf 101716973740197) (lf 125351036813340) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 737334) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 103363488743436) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 34636831121423) (lf 131948911755269) (lf 34636831121423) (lf 34636831121423)) (node (lf 1548349) (lf 10603560990) (lf 1548349) (lf 1548349)) (node (lf 1117015867454570648) (lf 136353267253326) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13872496543863466164312) (lf 693635708623208468) (lf 13872496543863466164312) (lf 13872496543863466164312))))) (node (node (node (node (lf 155659) (lf 1024123) (lf 747678906165018644) (lf 155659)) (node (lf 18144022470681) (lf 112159112134700) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638307647519) (lf 9150512888952648220702) (lf 34638307647519) (lf 34638307647519)) (node (lf 6107619359) (lf 14362034262) (lf 6107619359) (lf 6107619359))) (node (node (lf 1812045835) (lf 3522845) (lf 90170288537626) (lf 1812045835)) (node (lf 7046897705) (lf 102260219002885) (lf 7046897705) (lf 7046897705)) (node (lf 7047094345) (lf 136347495596076) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 10335576090) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422724115) (lf 3162439) (lf 882795691482005540) (lf 3422724115)) (node (lf 62125695688745) (lf 15033491552) (lf 62125695688745) (lf 62125695688745)) (node (lf 113813078204559) (lf 1008905279020630068) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005))) (node (node (lf 32437539397651) (lf 3457393) (lf 990900782826569796) (lf 32437539397651)) (node (lf 31339772796951) (lf 5637586972) (lf 31339772796951) (lf 31339772796951)) (node (lf 1761367) (lf 1026922976333430842) (lf 1761367) (lf 1761367)) (node (lf 2023635) (lf 990873291411587086) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 103364025614356) (lf 1335443)) (node (lf 12013838499) (lf 810743593928343557) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 9150611968144450551838) (lf 13624713411) (lf 13624713411)) (node (lf 15101264080) (lf 16643981402) (lf 15101264080) (lf 15101264080))) (node (node (lf 24740957921293) (lf 3162411) (lf 14765211674) (lf 24740957921293)) (node (lf 3959775267) (lf 112156226453509) (lf 3959775267) (lf 3959775267)) (node (lf 5302214667) (lf 16912449580) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 15235072038) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46732801122323) (lf 3375445) (lf 990895283255083046) (lf 46732801122323)) (node (lf 3557187603) (lf 15435874311) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192721) (lf 9150611980239078457396) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 84671790792716) (lf 16175194343) (lf 16175194343))) (node (node (lf 86871821664394) (lf 3539321) (lf 15571058792) (lf 86871821664394)) (node (lf 66524279136309) (lf 1035941170838618140) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116066455) (lf 136351925076026) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 120955808776206) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1171591) (lf 3260681) (lf 127553281785876) (lf 1171591)) (node (lf 125906229469349) (lf 918833285130780677) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840344261) (lf 918833285130780716) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 138553901154406) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 96217938927759) (lf 3391797) (lf 103358254252064) (lf 96217938927759)) (node (lf 90671650296583557193433100) (lf 117653516222471) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827885064449117683724) (lf 1026916379263713326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 1022431477239513148) (lf 893003) (lf 893003))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 14765391920) (lf 84022336846697872777953286)) (node (lf 33538661834773) (lf 86867055984668) (lf 33538661834773) (lf 33538661834773)) (node (lf 132506252353741) (lf 927853678659469366) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312604388730732592) (lf 7231916387398939181068) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10478020867438799962132) (lf 98959536390149) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 94905178124558541550665770) (lf 15033171996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103971162662587912732344344) (lf 126457528238156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986798647) (lf 7674728318260832927758) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1253511) (lf 3277077) (lf 990893083158052886) (lf 1253511)) (node (lf 127005338427555) (lf 102263507337270) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486173379) (lf 927843783054671916) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 1022418280415428628) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214731789) (lf 3473723) (lf 120960238354464) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 14362001415) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 837768492375031860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 16846028880) (lf 1958091) (lf 1958091))) (node (node (lf 2214797333) (lf 3408231) (lf 8560172059089269456956) (lf 2214797333)) (node (lf 103916265447589) (lf 360476) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1135039055815114806) (lf 6107619411) (lf 6107619411)) (node (lf 958515) (lf 972854491232059404) (lf 958515) (lf 958515))) (node (node (lf 34636696870935) (lf 1105948) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064438813) (lf 98966650126366) (lf 33539064438813) (lf 33539064438813)) (node (lf 6107521051) (lf 136347495645268) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543862660726840) (lf 84672327663636) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056379) (lf 6936768486617095995412) (lf 77978150488493595035746308)) (node (lf 10625473221738958618640) (lf 9060433964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 12685090993) (lf 1116979577060229150) (lf 12685090993) (lf 12685090993)) (node (lf 1576312652178243614) (lf 131955757547606) (lf 1576312652178243614) (lf 1576312652178243614))) (node (node (lf 2885902347) (lf 3277089) (lf 846761396502233114) (lf 2885902347)) (node (lf 15637749927) (lf 1026922978548154426) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 737324) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 2056224) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3342663) (lf 107763145932836) (lf 10134659219)) (node (lf 11879702697) (lf 1080989262411497479) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 9150548929844295155764) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517101) (lf 7674512144379207122956) (lf 16980517101) (lf 16980517101))) (node (node (lf 50031738724379) (lf 3391859) (lf 14765555780) (lf 50031738724379)) (node (lf 31339772698647) (lf 138546787041308) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 117660227125306) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 675618013592076302) (lf 2056371) (lf 2056371)))) (node (node (node (lf 106501) (lf 3195139) (lf 972858889278570516) (lf 106501)) (node (lf 8338730055520019054755) (lf 927837189810274350) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 131951999451166) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 125359358771296) (lf 811075) (lf 811075))) (node (node (lf 80999653353768227677749252) (lf 3506477) (lf 90164114522144) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 1117004865827602437) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 98967723868206) (lf 13758980291) (lf 13758980291)) (node (lf 136904835899593) (lf 11811971120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801187861) (lf 3490133) (lf 11140579366) (lf 46732801187861)) (node (lf 3959840803) (lf 16107044871) (lf 3959840803) (lf 3959840803)) (node (lf 101553901350691461164236816) (lf 9150620987438333214772) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911023) (lf 936825693675978764) (lf 16040911023) (lf 16040911023))) (node (node (lf 837756402512576650) (lf 3391869) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289750265880) (lf 136347495596060) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 1026932871938080844) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980582645) (lf 90169483231246) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 57349) (lf 3195149) (lf 990876590483390486) (lf 57349)) (node (lf 1026919682161262724) (lf 1008905279020367877) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878448541828) (lf 1008905279020367916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1022420478901846028) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 113810124955787) (lf 3522869) (lf 1044938474622779424) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 125351037140999) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301387) (lf 126455514972206) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 15235252284) (lf 909355) (lf 909355))) (node (node (lf 118208171548823) (lf 3162463) (lf 882806686598283320) (lf 118208171548823)) (node (lf 31339638464533) (lf 10603446300) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353681) (lf 113255335444534) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 828739301411323916) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 102258473926661) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 1117019159478976540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 136904298930391) (lf 13825114190) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130775) (lf 114358739402766) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1253509) (lf 3211543) (lf 120956345892886) (lf 1253509)) (node (lf 1035923583082487942) (lf 9060433974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486430125394151096454) (lf 1116994970222805036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 120956211978260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436088337) (lf 3162431) (lf 15570108448) (lf 5436088337)) (node (lf 131403519221903) (lf 126452897726554) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898083468) (lf 8855274923874838855732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 1802339) (lf 2056395) (lf 2056395))) (node (node (lf 5972959257) (lf 3228009) (lf 990906279847919676) (lf 5972959257)) (node (lf 134702591025301) (lf 837768490630152220) (lf 134702591025301) (lf 134702591025301)) (node (lf 102157552558725185994768402) (lf 7896125300132025040954) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1007667) (lf 7674728317161321299980) (lf 1007667) (lf 1007667))) (node (node (lf 4228112411) (lf 1080950781048127518) (lf 4228112411) (lf 4228112411)) (node (lf 68723570810925) (lf 837756397747126302) (lf 68723570810925) (lf 68723570810925)) (node (lf 15034196172) (lf 15033172052) (lf 15034196172) (lf 15034196172)) (node (lf 136905775325369) (lf 882786895388737556) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1597573) (lf 1711436586065756220) (lf 828743699457835028) (lf 1597573)) (node (lf 10625756950164884619280) (lf 126452763508780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1540272) (lf 117658348077086) (lf 1540272) (lf 1540272)) (node (lf 6510288929) (lf 1080987063388209242) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624254603) (lf 3178789) (lf 10335272986) (lf 13624254603)) (node (lf 12416589993) (lf 1080966174076698682) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 1080989262411497516) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205353373736) (lf 137999715647524) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403111059) (lf 3490125) (lf 14765293604) (lf 10403111059)) (node (lf 132503030849681) (lf 1135032459483644004) (lf 132503030849681) (lf 132503030849681)) (node (lf 1712209) (lf 1116991671688183860) (lf 1712209) (lf 1712209)) (node (lf 16980484301) (lf 81373255860236) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707987) (lf 3539315) (lf 118760544075846) (lf 50031738707987)) (node (lf 93694038668630720082395158) (lf 1008908577555300380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 12482986042) (lf 7986667543) (lf 7986667543)) (node (lf 9224480056518695862450) (lf 693632412101591054) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1155205) (lf 3416479) (lf 990899680093700116) (lf 1155205)) (node (lf 29140078370853) (lf 1026916379263352837) (lf 29140078370853) (lf 29140078370853)) (node (lf 55530505183301) (lf 810743593928343596) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859779) (lf 136354475212896) (lf 1859779) (lf 1859779))) (node (node (lf 79174300680324) (lf 3457327) (lf 11140382752) (lf 79174300680324)) (node (lf 26941055131685) (lf 13691314252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8855274920576303972398) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063176) (lf 846777891659677752) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840616371656237060) (lf 3178841) (lf 103365904662576) (lf 83418980840616371656237060)) (node (lf 12148170915) (lf 16644104312) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 131953475846196) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913489) (lf 9395503116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 3506557) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 1035945568885194780) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348821) (lf 1008918473160212556) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 7674638246268285353998) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 598023) (lf 3162383) (lf 82467533094934) (lf 598023)) (node (lf 56628003282983) (lf 1116991671687872517) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 12080021548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 1130494775464869902) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3473719) (lf 114354578505760) (lf 7600842263877932630150)) (node (lf 34637904994343) (lf 688133) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 918833285130797108) (lf 130306155323589) (lf 130306155323589)) (node (lf 109412288176133264657432618) (lf 15235317828) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 963853893275631750) (lf 3514795) (lf 1044956072177893432) (lf 963853893275631750)) (node (lf 93091568007182266614972436) (lf 102258474057756) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8855446076609906966672) (lf 123151745450038) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919587504) (lf 7231970430594467725324) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214846491) (lf 5637373957) (lf 2214846491) (lf 2214846491)) (node (lf 1126003273486450842) (lf 16643981340) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 136904298930377) (lf 8486529207877977800782) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528440295513) (lf 675621310113693716) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1384593) (lf 3326231) (lf 14765178902) (lf 1384593)) (node (lf 3288670247) (lf 136348368306230) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 1035940071326973996) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1022408384944848918) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940559) (lf 3359043) (lf 792723698531827748) (lf 14026940559)) (node (lf 1071953480082866342) (lf 1089626) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 7449747535) (lf 918833286070501428) (lf 7449747535) (lf 7449747535)) (node (lf 1941613) (lf 16846225512) (lf 1941613) (lf 1941613))) (node (node (lf 14563877015) (lf 3441003) (lf 14765490236) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 1008905279020367900) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369429) (lf 8855355991966666555450) (lf 48933972369429) (lf 48933972369429)) (node (lf 111830139851395718072385586) (lf 108861046964236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4228112399) (lf 95666437472300) (lf 4228112399) (lf 4228112399)) (node (lf 12685107381) (lf 7600977379558972555294) (lf 12685107381) (lf 12685107381)) (node (lf 138553499295948) (lf 1117019159478976596) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 1044916484389994516) (lf 136904835801273) (lf 136904835801273)))))) (node (node (node (node (node (lf 90119) (lf 1121531562716496056) (lf 7231862348601457147924) (lf 90119)) (node (lf 10671571086) (lf 102258474057733) (lf 10671571086) (lf 10671571086)) (node (lf 34638576148527) (lf 927828390697353246) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510272543) (lf 16643981396) (lf 6510272543) (lf 6510272543))) (node (node (lf 7379454317793767374980) (lf 3375389) (lf 120956614082586) (lf 7379454317793767374980)) (node (lf 7046766629) (lf 918836583665713157) (lf 7046766629) (lf 7046766629)) (node (lf 5973286981) (lf 6040485932) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642343) (lf 846761398985261082) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1204243) (lf 3260741) (lf 846766894060372004) (lf 1204243)) (node (lf 1450033) (lf 1117015860944044039) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 8855364995867386429492) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501029) (lf 78074720927756) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269787) (lf 3375473) (lf 1802302) (lf 1269787)) (node (lf 9002857885867424645268) (lf 102258474139676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 113262180548666) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 127552744914956) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 139104127525053) (lf 7231970434992514236436) (lf 1204363)) (node (lf 87650737709102135901454371) (lf 1089580) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5570601027) (lf 8855446048566051340318) (lf 5570601027) (lf 5570601027)) (node (lf 123709823844560) (lf 15301640282) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 13624369291) (lf 3211559) (lf 114359544709146) (lf 13624369291)) (node (lf 3020251171) (lf 12482723847) (lf 3020251171) (lf 3020251171)) (node (lf 5302231115) (lf 15435874348) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1022425978204897318) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1220629) (lf 3293521) (lf 101166210285606) (lf 1220629)) (node (lf 3691421747) (lf 1080990363332509798) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 123157382692916) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7674539165976971395084) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776339) (lf 3424633) (lf 127557308317776) (lf 102815008776339)) (node (lf 1515577) (lf 1008918473160097820) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 126456320278586) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 78069486583822) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 188423) (lf 3178761) (lf 118757188632596) (lf 188423)) (node (lf 88255274378863047984037892) (lf 98964972421172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 11677319212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 138553766936676) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81604190059559036492267526) (lf 3195187) (lf 972878680487821344) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 13825064967) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 1080959575597416494) (lf 59928820162573) (lf 59928820162573)) (node (lf 9150666052578913616040) (lf 16845832248) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 98966248267908) (lf 3342681) (lf 108863462883376) (lf 98966248267908)) (node (lf 1482805) (lf 86864371630108) (lf 1482805) (lf 1482805)) (node (lf 132505178595473) (lf 1026922976333217846) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225344864161882050265136) (lf 90169349013516) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 33537319477261) (lf 86870478536732) (lf 33537319477261) (lf 33537319477261)) (node (lf 1116994424494424216) (lf 737308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 66526963769429) (lf 9150611993433217990732) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147479) (lf 1044913185855356942) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 79791760605869320014184452) (lf 3326223) (lf 990883187553255446) (lf 79791760605869320014184452)) (node (lf 88859811120685952419553286) (lf 12080021511) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486189767) (lf 136347495350316) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 675621314609987604) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731791) (lf 3359035) (lf 120959432949792) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 1026938369496236039) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 12080037940) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941675) (lf 13959454800) (lf 1941675) (lf 1941675))) (node (node (lf 2214797335) (lf 3506533) (lf 120958896029756) (lf 2214797335)) (node (lf 101716973740181) (lf 126450682658844) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 15033172022) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 882782497342472204) (lf 974965) (lf 974965))) (node (node (lf 2214846479) (lf 229381) (lf 2214846479) (lf 2214846479)) (node (lf 33539064504365) (lf 95668115193886) (lf 33539064504365) (lf 33539064504365)) (node (lf 1117012018962432152) (lf 138552290541646) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13872496543863466164280) (lf 6936669407425293664276) (lf 13872496543863466164280) (lf 13872496543863466164280))))) (node (node (node (node (lf 548875) (lf 1007707) (lf 7231871355800711905300) (lf 548875)) (node (lf 53328528793629) (lf 5637505029) (lf 53328528793629) (lf 53328528793629)) (node (lf 1432179320012849182) (lf 9298086841542593069086) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 6107553823) (lf 123159664394326) (lf 6107553823) (lf 6107553823))) (node (node (lf 2885787659) (lf 3178785) (lf 990883187821690906) (lf 2885787659)) (node (lf 11342766245) (lf 102260621656069) (lf 11342766245) (lf 11342766245)) (node (lf 7047159881) (lf 688172) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227497) (lf 124807186710560) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5570207763) (lf 3211591) (lf 1044925280483262500) (lf 5570207763)) (node (lf 62125695688721) (lf 1035953267547095140) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532684431) (lf 1026919677798547508) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389500973) (lf 6936642381429482881036) (lf 8389500973) (lf 8389500973))) (node (node (lf 50029725442067) (lf 3482023) (lf 8560181070686570725444) (lf 50029725442067)) (node (lf 34638441930791) (lf 125351036895260) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401671) (lf 1080966172667183162) (lf 5973401671) (lf 5973401671)) (node (lf 2023603) (lf 81373390077966) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597587) (lf 1139548160517701820) (lf 882786895388983316) (lf 1597587)) (node (lf 11476983971) (lf 95666437537838) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 125354929586206) (lf 14161584323) (lf 14161584323)) (node (lf 123709823844560) (lf 16912449626) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 42333143965709) (lf 3375405) (lf 127553684439066) (lf 42333143965709)) (node (lf 3959775243) (lf 1008918473160097797) (lf 3959775243) (lf 3959775243)) (node (lf 6107521091) (lf 810743594062610478) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 16845684774) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 29139004497941) (lf 3391829) (lf 103365233573926) (lf 29139004497941)) (node (lf 3959873587) (lf 15436144742) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9298185932829023305780) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194319) (lf 792710503452639244) (lf 16175194319) (lf 16175194319))) (node (node (lf 102265185853586) (lf 3187075) (lf 102265185853586) (lf 102265185853586)) (node (lf 66524279136297) (lf 13825064988) (lf 66524279136297) (lf 66524279136297)) (node (lf 1108004270019068102) (lf 138550948364346) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 7852564565) (lf 9529720846) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1237127) (lf 3293449) (lf 693636808134836246) (lf 1237127)) (node (lf 810740302977712260) (lf 98961684070405) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 918844288368394372) (lf 98961684070444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 136355548954736) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113810124972175) (lf 3424565) (lf 882808885621522464) (lf 113810124972175)) (node (lf 90673421238059478307651620) (lf 6040485893) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 11677679662) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 892971) (lf 1022435875286089788) (lf 892971) (lf 892971))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 127555160834096) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 1008893184392282140) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 963882476215304246) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 7674638245168773726220) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10478020867438799962124) (lf 98964972404764) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 94905178124558541550665754) (lf 1035953265466703900) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297584074776) (lf 131955086458956) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 107761669537806) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1384583) (lf 3293461) (lf 101165136543766) (lf 1384583)) (node (lf 783718705347707014) (lf 102263641554998) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023044291) (lf 1008908577555300396) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 846758100450377748) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 3506491) (lf 13959299104) (lf 3288473613)) (node (lf 97318524510375) (lf 14362402902) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 837768492777685044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 14496325720) (lf 1958059) (lf 1958059))) (node (node (lf 3825410069) (lf 3424615) (lf 107764756545596) (lf 3825410069)) (node (lf 103916265447573) (lf 927837185984806940) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 16107044918) (lf 5839151171) (lf 5839151171)) (node (lf 974947) (lf 120955674804236) (lf 974947) (lf 974947))) (node (node (lf 2080595991) (lf 86867055984645) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860077) (lf 837756396002263070) (lf 68723570860077) (lf 68723570860077)) (node (lf 12765696388194831515674) (lf 737364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 13872496542763149099064) (lf 828743699054985236) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 990888684977258516) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 123151745122309) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12617973936) (lf 10603888670) (lf 12617973936) (lf 12617973936)) (node (lf 1576312651909808158) (lf 136353804124246) (lf 1576312651909808158) (lf 1576312651909808158))) (node (node (lf 9597722763) (lf 3293473) (lf 7969840201240773361690) (lf 9597722763)) (node (lf 11879653541) (lf 1026922978682372154) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 1080987063388209196) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 1022408385884373028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3375437) (lf 108862657576996) (lf 10403094675)) (node (lf 132503030849705) (lf 1117018059967332357) (lf 132503030849705) (lf 132503030849705)) (node (lf 1071971074416656526) (lf 117659824472116) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16175177933) (lf 7969660049559096819724) (lf 16175177933) (lf 16175177933))) (node (node (lf 50029859659795) (lf 3424627) (lf 127556503011396) (lf 50029859659795)) (node (lf 34638307680295) (lf 442396) (lf 34638307680295) (lf 34638307680295)) (node (lf 5839151127) (lf 1026922976333479994) (lf 5839151127) (lf 5839151127)) (node (lf 1859795) (lf 990874390923231246) (lf 1859795) (lf 1859795)))) (node (node (node (lf 172037) (lf 3227907) (lf 120956211675156) (lf 172037)) (node (lf 1351717) (lf 95663149137925) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9298275992726942973982) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 126458870415456) (lf 811043) (lf 811043))) (node (node (lf 81000833945388945089052676) (lf 3522861) (lf 11006148640) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 13690830853) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 837765192095285294) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 15235153968) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 118758396592166) (lf 83417800140907063963435012)) (node (lf 3959840787) (lf 16643981317) (lf 3959840787) (lf 3959840787)) (node (lf 114912858317001) (lf 126455917625396) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040714415) (lf 972854491231813644) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236565) (lf 3416479) (lf 18143888236565) (lf 18143888236565)) (node (lf 11511308765289616048152) (lf 688156) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270018969750) (lf 1117004865827668044) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114405) (lf 747675607630135310) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 139271) (lf 3244301) (lf 84672461881366) (lf 139271)) (node (lf 1026919682362613892) (lf 1026919677798285317) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1026932878649892996) (lf 1026919677798285356) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 15234859020) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 113811198828687) (lf 3359031) (lf 12616957984) (lf 113811198828687)) (node (lf 90673421238059478307602444) (lf 131948912214021) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 131953073193006) (lf 114912724082829) (lf 114912724082829)) (node (lf 811083) (lf 12617474108) (lf 811083) (lf 811083))) (node (node (lf 118208171532435) (lf 3318163) (lf 1044936275599540280) (lf 118208171532435)) (node (lf 33538661720085) (lf 95660598984732) (lf 33538661720085) (lf 33538661720085)) (node (lf 8855446076609906966728) (lf 13825065014) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507057660081) (lf 8560117989505461846028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18144022454295) (lf 102263507337244) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399648923) (lf 15435874332) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509721) (lf 117661569302606) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 118756785979406) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1384581) (lf 3227927) (lf 10066837526) (lf 1384581)) (node (lf 1035923583015338118) (lf 123151745204229) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 12482723884) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 9932922900) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436219409) (lf 3309887) (lf 747687702258040868) (lf 5436219409)) (node (lf 96218744414351) (lf 131948912263173) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 102266661453876) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 1859804) (lf 2056363) (lf 2056363))) (node (node (lf 5973155865) (lf 3309929) (lf 114361826410556) (lf 5973155865)) (node (lf 103915996881045) (lf 918833285130780700) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134467) (lf 918836584605384762) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 990899679556829196) (lf 811091) (lf 811091))) (node (node (lf 34636696838159) (lf 10604290078) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570810909) (lf 9150422816960100646942) (lf 68723570810909) (lf 68723570810909)) (node (lf 16913268957) (lf 1035953265466703956) (lf 16913268957) (lf 16913268957)) (node (lf 136905641238745) (lf 936830091722489876) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138823) (lf 1711436586065690684) (lf 7969822183543728963604) (lf 1138823)) (node (lf 2617548835) (lf 131948911886341) (lf 2617548835) (lf 2617548835)) (node (lf 1507504) (lf 1008893184392773662) (lf 1507504) (lf 1507504)) (node (lf 6510223393) (lf 15033172058) (lf 6510223393) (lf 6510223393))) (node (node (lf 10403045515) (lf 3195173) (lf 990899680496353306) (lf 10403045515)) (node (lf 15637815465) (lf 1116994970222804997) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 1135032458745249836) (lf 14564335817) (lf 14564335817)) (node (lf 132506789404901) (lf 1022424878559035428) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013723795) (lf 3178833) (lf 127554355527716) (lf 12013723795)) (node (lf 16174686377) (lf 15301640197) (lf 16174686377) (lf 16174686377)) (node (lf 53331750412365) (lf 12080332852) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 50031738707979) (lf 3252619) (lf 14765572166) (lf 50031738707979)) (node (lf 93696104730989123407855654) (lf 1026922976333217820) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 8412724206189379584058) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007157) (lf 990876589946519566) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1220741) (lf 3449251) (lf 8560172037099036901396) (lf 1220741)) (node (lf 55528357437477) (lf 1026916381478387758) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042054213) (lf 95661135872044) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 138553498501216) (lf 1859747) (lf 1859747))) (node (node (lf 918813498284261508) (lf 3178801) (lf 936845484885409824) (lf 918813498284261508)) (node (lf 26941055131661) (lf 113255335444485) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 102266258800686) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052579048063144) (lf 1022420481854636088) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 810731505810817156) (lf 3211609) (lf 882802288551772208) (lf 810731505810817156)) (node (lf 12148170899) (lf 16912449541) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 136351522422836) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856716849) (lf 6125057699778824273932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537051025429) (lf 3539325) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280873) (lf 14362001436) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426882133) (lf 1026932871938129996) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443547829) (lf 96766553096206) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 204805) (lf 3211535) (lf 972859988789952534) (lf 204805)) (node (lf 30239724199971) (lf 1116991671687872519) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 112155286749228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1022420479036063758) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574581174406) (lf 3178809) (lf 118753161887776) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 1089620) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 98961684086836) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 13154345028) (lf 1958125) (lf 1958125))) (node (node (lf 963857191877664902) (lf 3375461) (lf 14765457464) (lf 963857191877664902)) (node (lf 93091568025196665124454420) (lf 112155286667292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8855446076609906933904) (lf 688182) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 7969840193544191967244) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18144022421519) (lf 6040027141) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486385306) (lf 16912449564) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 136904298930329) (lf 125358150811726) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528440295481) (lf 6789077440436839301140) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1646737) (lf 3162395) (lf 127553416003606) (lf 1646737)) (node (lf 3825541159) (lf 442373) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 1117004865827602476) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1130494776001740822) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3490115) (lf 96768029491236) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 737287) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465167) (lf 8265060178308352278580) (lf 5436465167) (lf 5436465167)) (node (lf 7584194661) (lf 639588115048153100) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393365) (lf 3457387) (lf 127555966140476) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 1026919677798285340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 9150503897146556252218) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 114358605185036) (lf 2023669) (lf 2023669))) (node (node (lf 87421577519247) (lf 98959536521221) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 8265060166213724373022) (lf 16980091067) (lf 16980091067)) (node (lf 6510305367) (lf 15435874388) (lf 6510305367) (lf 6510305367)) (node (lf 1121531563521933528) (lf 9932374036) (lf 1121531563521933528) (lf 1121531563521933528)))))))
set_option maxRecDepth 524288 in
private def p38673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c7074e9d9c3e181670686051bb1327e64f8e9d083d4ad60be8158a44b085442ad22510a94ace2ef92b18aaa021a74ec6eb193e1d8458e8e9d168a1bdc37592b1060203f48fa52b1902a4abe6b98daf080e336a74ecb650d762a5c1de864104ae350465682431d394ab63e68d7291b726a446d52ab8f62265e4d489970ef923364db88cca553267c4a052a7911e21764d7885ca54b085c951c941253f267c449528f9c5e34be6f3860b1c31327e58e8c9f0f121e0469788029dfb49fc4764d2f968a0f149454c9f96ca1d6435d8c9f1c7e38bc37a86eb0c0217fc6f38e190a22145c2ed80fb2415327e58e8b650d762d1471787590dea1bac2ef85d5010e386407d85170c16379a638c9b110a92d9654b8b1d0dd61d743ad8b650082010c77e8ea30c863b8262bc3ef07d628025b2c1030f021e24400829d253e1e4437580872422014c33b8b2f1dfa3abc3318ee4952f2c743c887890dd61e049518a970d5e1d743ad86551002195c14e81030086021c011829d077a093a58ec7890dd61e0435c875b093e1ffa54bca97251e20547238ed9077a2c746388cf2963b0fac62b4a97a5464a3c3c4878110021ae476c8a97163a0f9c1f58c9e952f205454b8420963b1e543c08c57070200fc5b28b1d251610825b2c3ef07e22d9262bcc571a5d4a8e94787950f1220543c0929f0d5e3b641e288031d8e06041c08e7b06a634bc6798c5787de315a94fc7890f021ffc0c1880098e30fd463852998be63be2947c7890f024a64401928f0bbe17dc77c528fa51e1e043c4929910021aec35c92911c4e2c9459088030dd64a7c9458e350ec2151c950c6011bbd4a7e5928b210dd6177c948928b0aaa1d8294ec92d0b092a5e54b8a9525154a6e8df88d8a5330ef440a8404909b019c4268942a52b4a54425529792824a564cf8922a52710543ae48a1933e2282948cb21164a021a947c7890dd61e04357875d082a2002946c0fd010d06c60c18086835f06c401381aea5170c8418f8086a5130aa41f783d0a50f0d0c1a0924c91e323c447d8952a50b0aa41568244927726a449d52838206021a8fdc811032a47ea940c8fb11e149fe4c78970a4fb2044197840907993b8e2ae89b288b7116c77152398c6648e293dc0fb01b549e622d8664a4ef027c0d6482b8e2a20aa93ac71101664782939c0b308821342938c53b0a29475e25984ea905f1274043482d902a20b4417878723ad21fe4d7887ea4df2254936c84d00cd49ae44988e1933e2382472c95711c949a633786c2908b211445752678e2e1d6a4dac7310ec125fe4bf86dc907b20f44da52658a421d22931c815056a0f7a930c2b50df5497e06b8516929327044a4495b8e5e1d6a421c84312b548b6033922d076d497608e81aca4b704740b045e5874e0c1c20b45e18bc2020c2f245b787fe17da1f1c81507c516c62db878d0b61496625d84b9006519ae319866aa4af18ec39984710fae19f2411c7ab1045495614a828f0cad25e642289790db9494e41092518dba26cc4e08978a49f0c6c20e4951908625424a5c9b71295493625b84b50065492e01781aca4931a0433352478c7a18fc019491b931e246a922c5f10e3a20ba921c7050a42129c05984cea4831ea440d523d8e8a261e4da89b7131122e6382923d0e8a22e44e08986a47f1c6c37d48e98c721eec38c86569177439481d81c31ee5210606b82b50601140631988e911da20f442088bb12da25fc176866b0a021b724b7c9a912dd48f6152830b05cd48ee37786eb07fe0f6a4bdc97b0db948e622d866aa46f1b744a7898f12fd48d6155832f07a948ce4a489c1136522f64c788bca46309bc39a8272a45f0ed4033922d91c621364c2884ca45710ac23a438780820a3c114825286fb0df43c38386a45305b408581370432489e434922593622242911c0ed0429046e08d81190f39488619d83daa43f1e3c3cd85aea43b00fc0bf8086a41b19bc24b920ca43708a4128824f0f7e0e0290cc22904a1485e0298431096611ca90ac733242712cc37d520d80a24832908c0510526021a09fc117027d483e08b817f027d4836139803108ed482e0298497010d482687a874121dd02f601e80bc913f26c444f520580a24812903c28f00a208a4139520584e6006c043520380a20a4413a4007801e001c000806708ba211c486c9af121948062a48086a3ff21148fec9b3104147ee1e9877b0bdd47e612183f3107d47de40987190f7620aa8fac3c3078a021a8f9c4a1010d47c68f88821136621144738993079a1b643be51f18d961b3c3be83cd23df265c4d488eaa3db04540a2483f88821ebc05986310c96258c41f91eb916224648f4d1bd23cf1b6c26851e580f6178a4c0c91d0dba210c4c051e38e6e146a2aec9c111cd155e2ab807f0ab9478628f91df894e133a8eec46b006546f638891bca36f18c43d8870b236d476e09a8584a3b320541ff882b23af1b9c1ed51d58e3a17d28e9c33b070947464a48567088221144968580a39f18e432a51cd90ee267c43051cb87e6090c09a9002a3930ef41c051c789361ffa8e2c8131059470e2258032a3831eb438783f5103546fe4db88e8a37b02cc16a51bb86520f328dcc813105546de121864a92f726dc4bd51b58f421c3440d51b3865e0f4a8d8c34104e546be21584910f6e114a35fc0b3039d1af635e80850d7d) (ReplayFast.packedGroup 6 0x10c22b43db902a0f6a1eec81507b90f7e40a83de87c320541f051c1901a470232cc6390cb1197631c865c9063204c4184829902620a296ec04d25b94b5e40692d6952f1c4c54b51af808646ba162c2c9058a3d1a419c83300294ba606c80a10147028c37d52e780ce04dc4348848a5cb1bcc15c82b70f3a4b8e2bb857900654b8686b91770c4245ea96ec0fd0a0a4b7296fc43108e94b7605180daa5b71edc35787fea5b31c2c12182cea5af203c717480990124b5602985b0a53f3f2416f91348cab1edc8e38654a48342440dc8f52a45f408c0db9092a1c31f542d98785100520263ea85b10b6610cc23a4807900e1dfc40450379ede40dc0e190e0a40b125424d84349473177451c509f836e070c7954f7782fa05ec4014f3f8bbe18b2757c72f0966145a587c5db0b6128fe2208a3e83d7421c83081eb1f59292e00f8021035928fe81e909f037a3dda4b8c72f0a761d82410c72f0a8e1d82034c07900ee010401f807300ea2d040348b1d0d4e25c441083e5149628be1de837c904301a458e86a71682010c54b8a2f0f7239641928a2716421c3c3d48a3f05522082473c80d253d208640689e9104226cc4e088e707a62a660ca8afc947f01e403b807300ea25c45524a2f80d22d040218a97144e2c8458e867f0f5218c4387880d14ca090c757497186361cc415a920505f901a65a08043152e00fc034801b008201dc5178f3f0f720ef472c837d064a1e3c13783e510024b0c33f897113fa2a645218407150127f650289fd080e28224b8c80d143a1c3c54c82a9079a239c47689c1131e26cc4b88b0f248228fa587d1ff14f22c3c776c6331dd947fe40692409ddb1ca43e6922e95331c3c4068a95146629b454c86310f52098439487cd0cce47fc4b54a1d943a28144fe8a090c661ca43e6826105563bb279fca6500862a5c5908b41145e292c79f8a8114864b54020824322213cfe54089fd145e3cfc96ac40715493cfe5178f3ea45f09843334a4b98ae292c1fa8a08a16305bc9174845908a239a79fc7ad101a010c54b89fd14123cfc50d50018f0a168c4014f3fa3761c1c94f4a2f945e1ee419d8e58945f01a403b801b04de4b0c0218a97145e01a403b801b04de289c01f803d0082290c5328b211656090c13090011e7e27a40e190b0945f29e45238a2f140a1c1c12182a507ea4b5c1678a2f00d201dc00d826f00824b5416e90faa5af203445b88fb137e470296ac04122214b4e318895f1196191c1ac867f074e20028fec7a90e0e20348fe52d18f521c1c40dc80d10354b0e31d92c2a59f0c1c3ae52cd91a222ce4c788b2a597442c816835522a54b2601e80430a9a13d2963c72f0a861462280c7290f9a0984280481d901a20728ddc2ab23754b167ff81bd1e794b0e35387d31cf54b067ff8f3d037a422295fc24322154aee39785430ec14a8e353872d0eb93cc67918f31037a4202791c1b703863c8a94fd1ff11cd4a662d0879c9cb300fc0208e58a52b0d143ce51ef90220aac20383cca2ab0d644b2c965131e234277ec2cf1de7258c4d488b09ddb199c77e83cc9dcb1bbc3b04ee1917a23b2763d02f06aa4552759d1ef0ef93a8e39785430eb539ee396867696cb1f542ea87fe963b1cc418d875c952f18e43db86af0ca909c61388b65163a2a5a72cc3bd07052c763ac8a27007a010458e4c9f931e259258ecebb1d460b1c72c4a9784e200f402186f509de2ae401e80431dda3b842628e58946b225410e4a318a66250610e8925130a2252425c99f1096019a405c929042e23e444c47918a66174694a806684e33acc3c08b1d16ca1aec3758a310ec22a5c64f8a350d4e19fc320880b0f2a1e4437b873b0fb63bb474a80f50ba21ff419080870bb605f40c08e7b006e2504772847f1d8e0c6c12b8271240608d2763c7a90e0e18c41c18381046e0f94757c64710363a164b189a91371250673d803701ea11dc018842b1dc2121418d82719d0a011c763817304e23abc1ca827f245d174677687810f123a5407a87db10063bcc24581750c4214cc491899f128217442e7858d253211dc017842b1dc215fc73d817f02814a662c78ee49d8305ec0434eb389ee2d945188a350dd61d8458e87890f020c8494591f51006176c2ef92b89d53169c1044e83843a4a8c2e74ac1927a21ce4d788729473177c0434a358dd61bd402680530a2a28d43fe8a391d062b024cac9b7132a1df2741ceed1dca13ec7324ac18f26013c02987890b6a2b0477985951dc928e60278e84946b013c5428e85146a0e547634a3580a23aba518cb65163a28d43c487811462200c3ac8a3923e93a0610b8e7fa53e21da51ccef31d761e4c3c486f70dd6013c026805100a63a147328eaf05fe3b942da82df0b2a28e2434c9b110d139861f58c6e9cbb31741f58c769cb7019c05a8c71109128c65188a358aaa154494c48658622031c461895710c928c63fe87590d761bdc37592bb0bbe150c2ea92b32416013c026805105fe39745188e811cb63a0c16f8503146928c60268a311cfe3982518ce5d146239fe2cd8aee9463014437586f7009a0bfc7598a311d813976028804d009e397473f8ea90b36140c56052bba53214ec95d86eb009a1bdc02882ff009e3b1c75d8e851cca3abc518c39505be28c295ec109029d4aee04385db25733a7495bd2b70bfe18046eb52b79bb6)) (q (ReplayFast.packedGroup 6 0x4e2e0c483cea7130cec1c0538780f617aa9c2c71b08a54e0e3668818a7030ca41e9537f85520f429bec7370df54dee2b28580a6f30cec3ce537785520f4a298c5d10a614dd641e8818a6e71c1c3d4881881c302840705371813602f29adc7d326b54dbe4de936d9116073a9b5c4710a214da61fe9220a6cf1a843ff53658f3a10bc22753638f66265a9b0c3bd10014d7e47d8922a6bb00a41a2535b8d424d4633a867b0dbe1cd492a935104dd4d6633f85bb0fc94d5e116824ea6ab04d41fb858910364d4e49a89bca6a308a432b534f885611ca9a6c4410b0213249a5c91b12654d262f89308a68f177435587fea68b075c83b5343804e03829a0c29504dd4cfe1fb881aa67b1eac97948f9888623e4033533b8e321eec414533992ba268a32ac6b50ca9113638d844d239d4cde15a8304a66b2544464530b8e324c2a999c09f01b14cc63da92850946200a997c83d13494cb608e932b82f60562994c5450c594c9e15086c0a64b1e8c34187e6a6470c0418182b304e54c860bf8142a63f0ad41ed531d8486269a98dc09f01c14c6687a90f10fc6432a98bc84911860c42800c70920014c5629c93138be218aa988d23310354c3e387881aa61b11048ca530b8f76473a8d9c7d50102176c40391b310054c2638e8828a60f027c93d5305813e036a981c53909661442980c319062a021a97fc67f25fb16ec40346bf841e1afa97dc64525f3160497bc93512cd4bd62fa8828a5e71c3440c52f187fe47da977c0fd01bd4ba638e91b8a5a719fc22c8664a4a7203415583f124a54af61a58584a5673ebc0f08f98a5130a5c12b52858f6a200293cc29f0d8148d6498894ca45311d40178158a4371e942e387e4a3f721244618312a3e316c42d7857902b146ee33f8644a3671edc360500188821912791c5c10fc9287614f86c493fb03ec06f49c1854a255a289c6ed0a2526de89b8663233926c62158476935f20cc41c49a98b7e1f924d3c7b125a526864fe8a1c90cb03a4432499f901a47c24cec04d25d1266e2a992b2933312a48fd48b9861622e24c9c1b72451263e020921a8cab18e432a498d8f9649e241fc711107d26163c6900093070714791497f902246ea4bec047257925de01c928492eb2044944496b880e48d2334c6330cd10f4640883d08c8b18c43224137806e04da332c6330cc9091e01c8246849300e4124424580720912222c03b0889110e01d8442888f00ec22340b9806a02e205ac035016902de01a80b6817700d405d414f808e053a0a8c04702a10536023814c827700dc09d40c7808a031a065c0450195032602280c884cb012413242638092098a09ec0370279099e0248266827300dc09c4963902246ca22fc04b08bd1186025846088bb012c22e44638096118a333c6330ccd24be4db892e92c326dc4b048c59382231244dc9c11135089e4e0822692bb27044b54939938224e246bc9c111ad00564c28014920f26144834859930a2162460c9851181218e4c28862924b26144924913930a244a41bc99f106d24464cf8974920b267c48248a9933e22a243bc99f10ed21ae4cf886a91f7267c48848d591f6235245bc8fb116d223647d888c88532574214493592ba24d248ec95d1239222e4ae888a92af263c4bf4955931e26324a3c9a9134d233e4d488ce926326a4498490b9352258a47cc8f9121524ae47c8946925323e4494491591f224523e8c9570fa1240e4ab897691ef255c47b48f392ae23ca461c957118522ae4ab88aa9147255c451484f9362213a41ac9b1106923fe4d88902910326c44404575935e15d2428c9af10a10ac64d782b0906726bc41948fd935e255247ac9af11e922964d788a48fa326843e8477d933a1df2464c99b0ef9231e4cc877c918b264c3be46dd93061b72456c97d0db915d64958574885323fc214489b91fa10a219cc8c9067121464628338909f231c19c42b1915a0ac2113c89b044d019e42880669093213c03348479092019a41cc84700cd005641c8014907720ec00a4837906e005241ac83500294926390863324910f3640883cc87ab20441ea43cf90220f3a1e9c81107a520664068818903f203440f51b5901a46d22f7c80f0bdd191e31886468c9318c4324464b8c62192a8fcc71123f14b7e02992dea40b18f490252b5809e4ad272cc7b91cb149ee026927a9cf718ec73d4eaf8a763aba4b8c71712e14b2638b92c884e3204c138482b902620aa918c05124614bb607f80bca4ab18e492a522b80a648aa420c7371081496e027925aa48b204c9225221902a488290cc28f2431483e01f920ea41b0a54906413f807e04fa975c099017909be028826e84e70144139427780a209da23bc05308ed11d6029847488e7014c239447980a611e213ac05104e909460208250a36301448d840c1807a030211ac63f046910d631e8434828b00fc0a24141807e050206ec04d01b9038602680e08cfb18ec33e51ed807e47b20adc04f02b50576027815c82c3013c0b0415f809e057a06fc04d01bd036602680d881b7013406d40bf807a02fa061c03d0185050e01f814282b3013c0ac4147807e051a32bc6390cad196e31c865a8cf718ec33d46798c7619e233bc63b0ced19d631d8674849f010412742578082095a129c04104a50956020825488a3010c228444f8086113a22ac04308a9114e021845288af) (q (ReplayFast.packedGroup 6 0x548c7ed8b3b0fc63f0c0bd949902b20d1c1b1836703aa3f147c7821d038a2b9e4488869026d016e7eb80491f76012c7e98ae70cbe19bc339952300b63f6a34dc8930439016e7318e65294a18740248fbb00963f4c02b805900ba016ca948fc30fc62b6c0ae8161010605e40ea8f8f043a15fc4498fcf122210ac34d864108a554a60bd949902ba0cfc090879c95cf3f5c0248fbb00963f4c4d88fcf2a52481c9068fb50cb63f6c3218ad515ce16fc58d5529a41a54a40bd8806aa530574906802d100e549e1498272aa4b04540bc815caa4719bc33987feaa4308a4127551f85220a7c33d551d84a60e1c14d8676aa370d0415b83daa68319f49a08674aa33197414d91ceaa2f060409f54bb8f4652eaa8ac1030839544e07f810309dd544638b854b089213baa87c7570ea21beaa86c04f009a082aa85c44129b54dae259853b26d5542614c8256a79b1f5c9e653dd8e5a1a9c3ad440188024f72a83c9a30fd11d9694587638eca1b7c3b155058e2e15343ad498d8c662632a81c7b51055540691985eea9ff206499787e4a9fb0c9c3e788c4a9f719943f284590b7616baa7cc47127d253c42dc867d256a0a54016826ea9ef116428e8510a9eb25744d954f3937625543a154f188e21f5c2d754ef8d161f92a76c09907bd485631d9214a9d752e432354e9a9721f92466c8cd134915f64678947132e0d6c2be87e8a9cf1f5c33a54e58d3e1cb43ad54e38bae18b2a70c979115d537e4ab88c6a9bb327c4a754db8c8a1324a6cc91d12cd471e22b849d238d535e14d8256a9ab127422b54d3864e2312a68c3a70b76200aa67c403238953362938742a9970aa41e654c98e3a4f5aa63c2a916ad475e29c91d6a98b1e3c1bf54c38e02207aa60c33b23a60dfc0bf8140a97f25844c454bd8d16191ca5c87e6a9771a2c32254b992c226924c8c8b7132152de3408644a96b1c0440c54b38f5a0fac40d54b18e021eb440c53cd902a4f32a57c7ab103152b635d8069010d52ae2ab856101fa146a23cc55f0d4e11e2a54c11f0242504e3fb87f10f39054e016802702a650aa90bc47708e6485ca0954a782f61fec3fa815d294b048408f879ca947025c07c80bc90cf245443354a184da1cd417e549f821204ea27ac6df0dda13ba276c4f50dca13b2405c0f5101614baa4ec341056e0f82437c13707662394437549b8cc60992a4cc17b05260f1a909c453089e1c6c90953b58bc217ac04093b50d89525e01a80f110715256336850f08e9524e37386f909e1524601680290365523e08581b7027152363fe947b0e261b0aa45c6250ec152263df865c8a33245443e45138a261462a43c1030ac126de4db91aaa90b138c2b054838202157aa40c29f100d51fe36f86ed09e151f63408444a8f71ff43625479823a4ad2a3bd421028217ac3dc811aa47b1c0491e54758c3e4522a39c483109551c61dc8416a8df1ef4418546d89ae139437d546b8542128c3fe86c6a8d3142406e5467824602641eb81b2a8cb49fc463546382461e72a30c1090271517e31285e2a8bb0a3c137545b8b4e0572a2cc58d0bc5515e08b8140a8ab1ff41e354538baa0572a28c099017d513e21589b10d42114aa26c08b019202dc42fcc7110bd512e09b9415029d220e08881a3029e21dc44154498c9e114aa23c09701f2036a8eed2e3285616bc0ab91dca88b0a5c129523da47a2062a21c29904a145ce0ef8167286a04444308877029d20be021882ea1a345cc30f90d0a8833acc4bf543f918a268aa1ec32f133d50ee7428644a87304440a6543781d2039c85f543581220322a19c0f501d63e8a481c84912061a72a18c56d0aca37baa17d42f1a7e1ecc703542f8f4a1e9c689542da65e2072a15d2e30b654d563d69354a8530aac17549b1892226c2a13c67f100d50961fc94238e1e207aa10c181028d507e7028dcf1a7a390c8fc8ca884730cac11c835ea83b0d0c1f0541b8b7a04d4a0cc5650b09505e09b941590d221d2a09c7330df5504604c81aca81f03e4061540d919e0d6aa05c7bd08020cec8dc86e707c1502609a835aa80f0c9c9d2540587c60d0c0b05403850e49b2a00c7a110394ffe1fc930f8f564c3a9e7c709279d4ff615a83e2a7f712a426853f9826a16229fbc949110d38ce6918e330486325a9fac7b50ffd4b9697283daa7e71c3440f53f1823a056a9f7c237086e19729f6c07b02814fae19482a927a94fa639987d708e219d29f3c4a30d8d4f9609a8bdaa7c7090c3d88646a7c30c9c4cb53df8f6e19729eec7bd23714f6e3da8802a7b31f144cb53d78f7a100c8dc53d583360f4a9e9c24306b14f46383870f19394f3e220864aa79b0cec9729220a7970f5c3ce53c9a4b21bea9e3d2e507c14f162ea93b6a78714e49e0c4b326d71ccc9b553bf8e364ef63df91cea6b71edc9ad53bb8e1e20629dcc7d327594ede3ea93aca67f1eb499f53b58fae19f29d9c7c91c9d4ec619387ad27494e5e1979396a75f16fc2c053ad8f720ef440153ab8dde4da29d4c17902b14e9e3eb8676a74b18cc3e68996a7470cec1ee49c18e5627029d0c2b907bd4e7e15a9368a73b0fdc3d6881c9c031e843d58e00a73723144d9526fa4de08529ccc085010217aa9cbc32719e947263dc91c8a72b05f40af5393a72634ec1f48da8a7270fdc1f88cf4a72323543be538f852609d29c6c07b0ac1) (ReplayFast.packedGroup 6 0xbee18186ef05f50bae39282eaaba318cc3908978ab9f0cec1fe91c8ab9b1a9c4035385a70a13c2ae5c9bb193e192aae4c63d0c72114aa5bc6ff296d0f3e1f483ceab8f1c04a5955c58f1a1e143ff5577890a109427c9576a8c30594a3055c3a4da250c2e7442d889e56442168510ab831c4c32b546388e6556423b4125824a518aadfc08b01ca02daadec4252b0d56ee27c9586ab7300ec242926ca2e70244073816703ae45cc44186011d01006601080190302127c043485590aa02daadbc621043956d624a8086aa9f0244aa75569837200d407a81672ad156ce249850908e556c625e852eab5f118c48a8066ab5b49b4ad5c895042d54be080952eab5306dc0eb8216ab4f4cbc3f555a58a321182ad1c027017951560c19454ab4319bc1394ae795ce085aacfce632b3b39fc10e559b837a5622accc49d08a5565e27380beab2b060c3fe84a30bcd3bc67788214ab2704dc9138214ab2310ac248844eab1f137c2ac558d8936178aac5c0f1098a02daac4c08d016d561e23f845c9d03059c0eb8e81029d5616150808690f7239443d55838dca146aac0c08b01ca0322abfc6af2afb1c4c3ae526b842a49ac1da557b823a05725d1c485098a070c5d2880b0c162e8aabcc1ff0a1555de2cd845c93f7045409d49f793f627dc0435575890a14baab9c1172a8151ce0259472aae300640108086aadf005c00f8086aadb046c0a0556b88fe13e42975569808e075c9375567932a25b43355565801a02daab1c4e7089d55863ea87d308ed0d961b28252aabf0a84361436782860d9c1ba879caabb078c731555b8a8a28e2aacc7330ced523e0b6948eaaaf0dbc90755558136027437d555389fe079c0645521851e5482aa8c8930429553e27d80c8aa6f00dca9b53f1884a198c22f450b82fa4fc2282c5050a161beaaa6c7a11035552e2178454aa931c4c751450f8a1a143c37d554785e20bd437d42d78b2a053a05cc2c701710b3616686cf05ad5516024884911ca0ecaaa1c1670222075c740814caa8306040a051e580fe4792a9fc27b043e0922a9ec2a10532195a002c91324da001422e487181e621c2a9dc4e10ea6156aa9cc71709e547ce05082f101b904e610b922702713c2608191f29d7f126426d844e9d330244063498393063c240dd8f0e9cdb039c8b94e699cd23a6475f83571cd937de3438df68177131407880ba9a5b0594084814c9a5725544a74d298c7218ec6948d2d0d0e34aaa9bd26d10da04e2a9ac0ed2a67023405a54458c7218fca224e71830217aa69cc179022a050269acd391a6939a6a998e7106a239a2a99c35306aa3a6aa98c0fd012e54be27180be9d3f00ec01c8e9eaa5b025c06e552b924614baa94c183092a17aaa8ec879029d52163ac9326a8b7255c47683d2a5f70734934c88b11dd37f66fc86811bf93f0e0b585931f6b053c56085cc9f33045c0a24bcf8d0e1a2c5e74d398d0234e27c7c85d018d215642a82169de3223c439814c8ce718e431f86729ccb1574465486580920b7c4324e6382ce053a5ecc0f323f52f563c587970b652c6e77d8ef10fc63b12583c0cf0a2d2c161e98ae98db617ba56dc6390c7e0a6c12949d18e12110497d49cf939e27440434ad59de23ba43108e92959b12642284a5f8c8637e252ccbd117b21a045ea4a5182fe051a4c9c4990202137c2b0490782025212438c84b0d35213608085588ce70a6412946538f62190c1ac432d82520cb41ad464f8206157a02ac04700aa3e62223c84d0b990dee36f86e706010dce1188344827705f4a2d405d805e057202cc17d0b4e015e24a85e680ab015c0258fd300aa169c7eb844706f63e3c02c8fcf235e10ac33887bf0c9e194c7ed405986f63e3c0258fd300aa169c7eb858d00ae01247dd857f00b2294402e83730c820e1c7da864306aa3f6c7e187f92931017630e8fae80b315fc2c6800b0012016402e83470f7a04ec4368871120e24ac22185cd097a18642fe8fd886f7111c0258fd300aa169c7eb805700923eec8f6837b06ea1ee43df8fb51f8619c47e786731fb60a5493446738fc6190c58d46718856114a223c04b1fa601542d38fd70b1a015c0248fbb08d2125c2498491240e3f6c7ea8fcf1f6a186c32183730afe3e3c8f687bf0c5a2c121b9c00b00b201742e68447120e250a02ac05700923eec0258fd300aa48347ed86731fae0dcc04180850922057c0ae8fcf03aa00b408e811504e63e847c786710afe2b6c56687e30b823f0ca4c834713263eba1b9c6731fae012c7e980491f7648347ed837302ba05e40bd8f8f1f86201c3f18adb15d215fc2de8fcf1fb22c1c215844f09b618b21b9c05700963f4c017802d022a11dc7c786710ca61efc2298fcf0afe2b6c56a87e30c863f0c1b98fb48ca7015c0248fbb29323f0c3f18adb14be15fc1aa8fcf1f6a194c229467180963f4c0248fbb0ce21dfc3dc91af0f6e54747e78fb50afe190c56a467380963f4c0248fbb241a3f6c02b817d092a05742f381150f7246bc3fd87b71f1e3f3c7e183871f6a0d543218a5880af01247dd804b1fa63994731805702fa169c24a815d005e5294339847680af015c7d7405b8b5616b43ce405780923eec0258fd31cca398c02d85ab0b5a1e74118805704e60a44149841e80af012c7e98e631cca16b4a5285ab0f3a3f5c30e80491f76002402b80590cde)))) (q (q (ReplayFast.packedGroup 6 0x5bb6154969eadd724c42c456e98b025b9e49a88c8adcb18cc3938956851f0a3c1be56e3832a5b4c47883d0adc31c9c4bc56df8062112cb2949a98f4a26a2b6ec5ef0db60f42b3ac7a52ce94ebe2b293aead671e94b5956db923a234ab6cc6db07a55b5e22094baadab02640d956d3832a5a3a867d0cf0386409a582c9490aba2c12b68c7370a2126a63e389a8932326443a456cf824a06cab66c0832d97020436356c98e0a090c34594bd0c8e1dcc8aa5015a02a5a1478753f7ad1e4fdc0e856c78a421d0aa5fc7230d161bfc2208521297652fc3a156c5ac2e5a3ab61c88b11695b064a485eead7f23acb5ec5ef0dae265ab5dc19518495ae6b56968ead6f06f42c456b58f96265ab59c6330f8a595ab58c8a310755abe2df8584ad5b20444a68953132e4a0436c83d48afb1e942be56ab8936113ab54c567095617bab4ec4a92d395a4e2599692ad4f127422756a5896613c20dac12503695a8e3bc8956a7c31f249f056a1a946081ab4fc0b30e220b4ab4ed2372d1d40a68148f610386434ab4dc71112ad5a660e490d2a0c33eb40fc9060ad2f05fca2b52658e464992b4ac6870e895a4e29c8516a3871efc8e15691813213baa6ec7af08825374b47c5672d1952f637f94bc9e3707140e38f1aad1b12a42f7568ba97e1d12b44c8c512bd5376a6e864aad0f12cc92f568581fe030ab41c6df0dda13aa8ebc71d23ad5a063d786ff0d16159c22084a90c8a53742f7567f8e4a1d12b3ec6a12cf71f4c33b51c38e36473c8e18656acbb594cb2e844ea49700ac925567980ce24a429744918f6e1a849ad86570cb61244215871b089d59de5ee8bbf2ceb1f1c2df87e8ace706040a1446f80a611bc0195671a46e17bab37c10125d559b63408e4ca60b0bf417d8737260959ae3438e40acd32f748fc8dd0accf159c2f75665809e01341045663ab22473c24b9518a7cb4f9469e56618c16385ab2fd21f256a16e2a8cd5190d8a473ab2ed653010a12741278656acb71c141695659934a595e40785671329595606b8206a387092c8e156538cba546412756518e2e1cbc2598eaf0a22528c33884eea4bf1cdc92f564f89661c5c75794a309e11b7625486dd12ae4a044a78998ac9b1ef419d91d8ac97026406048318be220c2a21c33b2c96045c8e994430701592e19d94c104a2020414c814107012376155832f04c20e7c17388bd11b953163bf94c4ac93357c2048c1682b705ec0ad56478cfe1d12b22c2b52441590e0678512ac8304540ad4db7976a36dc0598c8cac7f19fcb1ec3070ec558ee38387a90c8d58e60a48202a403153c900563790363b8c93e563587e20fbc5b05633ac525272b18c2ab0e52516e408945aac5f0a9496c562d8d063bb2b15c7b10d1656a2b14c029005a06b2b13c7251c09538618582a529c20b4a7a0c0b307e63d02a76c0c1013653b2b12c3f5054a0c2c8e09623a5b2588645b89bea563154c958561f8d023bb2a65c32907ce532a6fbc68b1bed56a61d687c90fcd559e3199566a76b128c9da54ad8d7252b29e3c815278d4b9640a92e488f3127c23c430383ca0c0a09cc16d02710d9e0bf8366800b012c002486f82de21baa53c63b294d4dee3d5937aa2e704448b94e8182223a029d4c1672b51054e03a8152a36704549d4498f810646ca45cc72511710a3e147898e827b05bc09e402589320092aa7c0eb2a9d02e607780b8aaa703acaa953f189124fc216bc16b05ad54ee250953aa89b0394a26549b8502526aa46c4a3291951ee150947aa89f1274a2753478fa64d1a992c7c52649226e31a889a844f18dc11344298c6a10a2b05c17d2c1519be24b866e89bb128426e55eb894257aa1b2c29906c951561509454ab430a54ad055638936558aa88c4b52a2152ee37f94baaa6b06e4a9a5495892e52524c6c7271319539638994e4a8931274a245437852e0942a19c0eb286d4f4607b94329f1f1c049e8497d82ca25f24b5c81112d522fe07483111f1e22fab01c0f92c0547ce07d91f280ab011402a4671892219c2a96c0f92a594d3e248934e84e31b8c138522b892248aa90cc0412431587639b80d7060957a619f95e8ac3723bc4a885ee889b1ac42265619ab2219d2b0bc8f107a558562718760ac27128c2f541b1853a06c2b08c297049d583e25087592c1b0a7c363560b8b5205721bac17f028e0dd4ab65609891603dc41c56078202030ab02c49f0bcd20c638e8830ac07025ca23873701b158060ff9304abff093c9de8250abfb1edc32b40a381f603748f980a28197003c065466f8cde11d2afdc6e50a2d57e62ea85b0abef1cdc28a55f5ab460502af9c0ff25d557c607d933291831bbc37c851a827b0d5409e447980f6176c23c44518202138ca284019830200640a040258086040426f8087004a1142326c8c11129137626e864d08ad3c2614f8f08abdf029c05286fa96af0b7c5ab55ed82060a7c3ac8322abd71d6450e55e9867a00caa2ec22928b9579e2158ebeabcb03f42ac55e38e5e12ccaf0c7170df54a6e38684a909910e9619783a525360f329bcc81526f1577e38b84b31d5e551c07d899cabbb129c26455db930e1d22aecc7b52691575e99f8327273526162d887d5130a16baaeac49308e9574eae98c1d1822182c61255d3aba6375c3078e0caba718443068dd88607039c34d400d90ba21cc064800d0299) (ReplayFast.packedGroup 6 0x3b444dc899707120e5c8a8912d077209bac17c63127364dcac16c21b273e6092c15c3ad064e0fdca04582988d610d2c12c7a51c7e2f3469383ad064e4e7409a83f7281b50344dc421b8436359ababc5bf0f4a5d5a10dc21b1c76387c6d185670f9220443d28bcd032a609436b86d10bde253c4a992812d46326ac12c567065e2044c125827ad662694b855351a39e56449a85825932e23ac4a68567179a06542f786db12c60fb464d5823ad125b5ac10cd390b61607e09a97e2b03b1a0c38597e2b037098447588db073d086e10d871527ae368c4088d671a4e1f2470f97cb179960660aa978ab00704d44629802b02b2434ac3581181ae6042bddc07d019a4c8ab0cc7150f76586210dc21b1b45086600a82188437359c3d287c91c7e5eec70f4219912a018e10c806304355eeec0a8567065e20444dc89b3132e252436b97bb2ccd605e389869f16396056bd98bccb02708dc16a52678a76499ac08c73727d211c48f188c10a2612cc18084a10636521ac07c1552c25603658e980b85f60a549915507a9a6541a9bad375134960260bd815cafa31c4cbe84ae9832a0f5657483d4b00f1b444cb57238f4a1a2cb9157b185520fbcbd88ee3079953a634594e9297560167cc814506860f72c01c8cb06b55a6e253969ab0030a5413a57ff84c25c6abfec409065e066cb5657fb8d0e1992bfcc9350b095ed60ca8567101e04d4bda57f7abde06cab28c53b2ca15a8e1f682a90e0a5a8abb5c7a50aca5daabfac63b0d7a3beabf9c6ff06164f8cbf8cef325b15d662b29758afdf0ca41af57ed860e5fae1d3841eaeaf231449689a32ead5fa6497896cafcf09548e557e594a2106abf1c24327c65f864b2835e9af331bc8fc8d78afbf1cbc29d97750ce213aa732c3290552090c1e98e6506bd5f7605984410e16327c48d88b32002134cb4f867f2c7b1474b1e500384860fcc80149b5863626d2934d26903a15f6e1d387eaafb31f1cbebc7a50aca16fc94ec8c525395f5618587448693191c1a487e6afa715744af5237a46e5aa2be8c69f0eb95f3e39584a712f125d61f78975261d5c9e2559726af9b206c3669666af97159c09a87a5065206541f497b50bde1b6c36b8eb307a55f2606b8208af8f39fc0a857c5851a49babe1c713239d5f064dc89310b095efe237844b889610d29acd3e926b253c2bdec68327c55eee0ca8bcca707252c41e93832ccd5ee64e089baaf6f0ca415583d29c631a2c71857b586521e944a6895312a224c446792810b0a0d6c1e987e10db22322bd9c3f110395ec61f7930eaf5f0ca49cd94b2a7ab15749ea56318c6658c2bd6c29106455eae7c78818af53255446357a78f76195abd2c93511695e8e0598f52af43581cb428760ac6f0aa4b1b49759dc625d2bcfc041007e0e12bcec55d299559060bc9640af3711c43eb873326815e668fc8e1aac331cb4b0c57978d3e4fa2b0cc69f2c32473abcac0d105f55e4e22096b6af23412c8d4857f23295e3e397853b0ebd5d2640891bf2e915dd629d97512ee95e366148e1f0c1e376abc5c209040a027c06e57899f8a079c86b52618e624982bc3d17b22de15fc8165785893617aabc1c4970b615e062d985b10aee11d2b70c63309565b82aefd5df12e106d6af781b4aeff04d4816577d94a2412abbdd0f32096070c7c2457d8afa26e2bbcc18921115dde1ec86faac9f14ecb275749ae922652bbac7170a765a92bb9c53b2ee312cc277576f8932115abb6c19b2d1d505e0848165282d5b3eaf796ce9e4307247904ca388de4d0264ecc9d0d06328ab65d61309465b2aa69c7c929a55dae3e3943f13515da624d845693032604aee56f1ade2053abb3c7190cb95ae62b396b8aecb010c020865caec710dcbb056af8f4a110497c96d6a1bf19fc9f450358aca5aba573c1b715cd3db67b690df038640d2bb0c9310b015d7e3e48d4aaebb18cc39384ab12ad5d6e6e896d317b94f6631993d8aeb316fcbabc9a92e775cec2c0575592621eac4068631200211044cb87dd0b015d4e46a89beaea3528c28a56b793662524b478567137224c44dd891b2d6e4fea4cfc32f0f56267aba7c48f2b855a8eb5183d2ae9b06542f7574b8f5620342b296b4ae931b643bc83cc933f15944cf57478a3a189aba2c19b03122f1aa29c5df28a5594e3db9652ae871234425574188825772b9fc13514c95cf639b8516ae7719fc21b91ceae7318346ca5737891a14bab43c5392d0d5cd69d28bd6ae67116434087cd0cc95cc63e98674ae5f05bc2c2572d8b761612b95c67f2e531c6cafe57278e56255a4cfc7cf133d5c960ca96a8ae471f942bd94baadbb15744a48567032a5b72b90c05100a619f2b4ac7212d2950f63e4943cae3b1f24b8e571f8952133ab8ec3270af95c6e39086870f8a199ab8cc6d3099d5c5e01d803509a55c560649713a54e085a42ac08d01da06e442a57118e36473aa0bd41702992b9e085816d15cd5c3e01b803b0b115c36491890508895c2e34387c50fcd5c2638d8658ae0f1c8c3a256b58c665ad2a6fc7cb29bd5c1608d8144907722ac41d5703926a234ab80c5212bb95bfe97b864aadfb1ebc381968b20011cf622087af0c6212a43818c9f1236255c800873d09915bee0938584adf3033408256f78e161912b7ac7c50cc95bceb4f8bdeade3005443c56efa9b24feab2cc6312cb1)) (q (ReplayFast.packedGroup 6 0x374cb698ef526693a36351821b0b8e3a342fb8ef52cb13a3610d85c70f921e942b383d5065e204438e8e8d2c5650fcc138ae9032a101cb9d8cd2b04f1c744098b71314a2f5c3eb8601312e2ebab15c7c9065e335c5ed92a1880e2ba2746c5c70ace1e944088e8d032a60c44d2921b2e764a8461a943f185d4a86b1592a0ae77159cb9d894d0bde1eec36b98a0a543390c3438e4130224a82b15c68b0d063924c0886011bc53a362e385670f4a2f6c5aa943f17a61eecc50863317ae1804c088bae8d47159c3d287c9065e2044c55840730fa1a8c368ce5117be374c0ca84a92da6253c4a68953132e4a0436898ac8d471f243d2856707aa0cbc40886a50d46335c5b88cc32f96608c65a8cd31af31c649eb46a58ace20441e481af16aa300c0ca96d31d1a4cd2351c7c9065e2044b3298892c5662c43dd871923ee5d941f298b3075a5f2c5ed8b6d1756609c1548bd72d8a35e40c386a50d4608141038155019a021ac59cb851a0631740ca98a8b16320445e997cb1a6158ae2b387a50f920cbc40886312cae23144d288cb316260fcb158bdab16334f4c118d02b113159c408840323ee106c20e9889074e0c6415498b117a637240ca83ed2d8962c63d286312cae26943f487e7264a16ec33f868b1c9218b46cf93e908d2156ac3ed8ab080e1f243d2856707aa61f461d8e5117be62be66d8811032a5a1c6f3872309565c944a78953250262b6b518cacb0fb1f243d28567065e204438e85f127ae3bd499d9657118a2694465987d307e56a45ed868b17a561f6c3e9886b157159c3d287c9065e20445748bdf17b662acc4187bb0e3247dc9eb83e5170a5d241d689a5304e1f9c5eb867f1af162ae2f89186b1530aa4b624e73832a159c40897b3137226cc7398996b14f23ac1e9532fa65e486ac52c7c90d0e5ffcc51d33924355cee38c87bb0b8e1e9449889472e7562862e385670f4a595cc48542d8f920eb41f5942d0fd1627ec2a8762a77b4ef431886331c8e3934bcb98958c02379a9dec7c90f4a159c2e3832f1022595c46289a5312a486c72686831c8e1c4c9de589dadd211042dd989b8992147431658998fd20eb46a055dd8ac61e942dd857b0c4e147426495dd0da63764c2694f10d0e38a21eac40907a9625e2388733242a5e6c117867cb12b1f244d1921b0cfe18049f48de6acb31f2419796590e364ef28f7c32f23dd4ef62b387a50f920cbc4089657118a269449687e50fd2160433f83ad086e4ef46a0589390324bcc3808dceacb31e947288e472cb253bac48c8c5134a24b4b9dd73b2435623e69896e91a05623633f86871af238a2a66c7a5311a486c4d589a512aa595c31886cb0da2390ca668dc8b11b159c2e3867f3116390c34386011c824fa46ef588b8f4a1a2cb748dceb11332a465098231901621e69e8d31287f18c4a1f94eea8970424a25588585560f32c13c7a5304d49963819264b1072f4cc118baab0d71f5cc3558818cfe486a9e4c72f27913ed60b58fb4879f06541e7425f8c6a097ac3fc0631d2161661d383b907766162c3ec5bb0c515bc63d395a884bf1f241cf83a10fd2097c0b596f0b0f74fbc8de587990220aa4382895695d3065457454ef8f4653bac3bc3ed16fd5ac62a1862a95d320443d2856715d1091eb588246b0eb013c0aa92b0a91b0a84a464c5b8f461c243234b69b0ea316c1f48b68b0eb0f9c1f68b82b0e70c6c20f58618a9a61828efc0b30e22477a17fc6f905fd61c638a92bab0df1ddc2f7586d832a5a32c35c4710b71499e3979266b0d31c5458e56bd832a5af2c1fc7a5065e60fac33d02d1ffe06ec0e38fed28a23c72b02d605030618a29b6d36d11dd61963eb87350ced618e03e807b078d618638b89b4ac0b18a4b02862ab0bf070479e5859b0b21f9ac2ec7450e8658243f2585b8a9a1d8aa32c63328ca3bb2c2bd85530ae15342eb85fb0c51616633f92b10ec5615e18f92b130ab538c31685d325151aa635487d70e5a11a433a5853874e1082c28c54d0c555ba631884412dd1179638088191372251c3f385e52479613e0698206866318dc19888c4b09b1f943a185bb2e8d5efe971924d2f7e00cac25c6f7060159de3d287db170a0eb4b3b58498cf611642cf5847adae1a2c4d48dbaa9735b5ca5c962ab03301ecc0c57598f4a5d62c22c3f330870a94185969eb083062cb4758238f4a18c4c1154e7928e1e9431894e691731a1c13088b8afbf12ccbef56bf87e250f28eac4030f7a4f5c8ea91c495d35ab4b5f8ae8b057049c1be57238f4a60aaa73d723132d367e39a94e69af31f5c9a84b9d973a35e46cf583f875a60f609a83e906b560ee2b28996abbf1cbcaef41438042050abfec155078d0f56197880f03365ff4b5f83d4b073239c1e6563787de58dabe8c72d2fa160de777939aa9d31e9422094e8b06b1c0440687a5103260bc4dd89b9193e251cb91582d919e0d6210dc21b1acd40d61fc917c9da31e9481a414380da050a739c6d71292599a10dd82d1a4e0c9c1d6821b1da20ffc3d28c9b179a601409a83f31ce60d6c73788cb29a6159c70f583380f60c8aa60c33b070a045ca6058319296159c2f786d72cad60b610d964d1da111262a5844909d56096388969ca2a30eec1dc928b010e15443b04ed19c3e159c40787c904361e9471f982d0bee2f34c1283fd1936546c1fc93ff22ce) (q (ReplayFast.packedGroup 6 0x49142f883e51dea265c4ca88c511d6269446591ef2cee60fc65a49598da2086438b824b0f4a1f243ed832f10222efc4668d1712b217849eb8e19130360dcbd949598e2e61849eb8ccb1c32101cb5f46d18432092c3e4832f0b8e16fc10d8bbf30c2332c2038ae91c1908661259659043118de38e898084331e943e4832f102208644cb86d1137218da10cc2190436171c3ed824b0bc23bba368d4cf0432086c2e387a50f920cbc4088997132a2314bb588b1134a24b433f87e90b020eb421b89591ca23504a1f8e470da21c6c3df94e892b3086410d85c70f4a1f24408832f132a26943f483ad132e2564a6797d72ed61f6c12585e12d66622c7af87bb0e3253a27afcdc9310e2f4c72185270806188c0db81c3038a434484b8f5f08a245e2b59c32f0f4a20443e488c5125a26544d294cf0432086c38e96b30f765d62b59c5c70f4a1f2419788112d6650fcb5cc5ff1c4d5ace2ff8e2aa99f086410d85c70fb6092c2f087a50f920cbc4088e15177e533c70c98370c6d533e40887a50b8e50fc70894cf1c1953a62e387a5132a6242a67c71910220654b9d46d19ca22f7c6e98e471a821c0c3df8cad0cb60aa405983ed30251a8e3de94ce8c6f2064bd9870117b5179639285e487ab012c023859e8433092c3d287c9065e2044b2c8219102e0f54c4985fb13723bd44cb43d58f4a1f24125965910220cbcc1786a31c1a2f1c71385bf2f66233438d89b91a3e1efc49889472eb1086612596590f4a1f2419788112d6608643688e2e8433092c3e482191c1a38ac6e18bc70b7e53a44668e271af2347a10cc24b2cb218643d287c9065e0f54b5c86310db21b5c31a86371d225d2410c98310bde26944a9967525020e9c1e983e5083508660ca819f033a27ac4f38218ae9320445df8e112f961c64b8ed3d71a2d5ae63d28811132e2654462894d134a257c49696b9308e5c74ba487bb0e325d62ba4c8111b925b4cc41571d977e5b4c6dd56b997b65b4c6e756b3849659643d287c9065e5acc7178e5117be0f545748c3b080e62bab59c24b2cb21e943e4832f102217c438e933b13023bd44ca88c5134a232cb3b983f1a2e16fcc4356598ace1594706532fa65e4dcab2bc7192ec958ae7718962abbb1a7c32c55a98e2a4f5c62e82a923ee0f9458e97a7196a08dc8f794cd908a46f2a5fc71527ae340a997c683265d51be419985ca70f01fc9c3538b81ae478a4c0c40328dd097e25389808497097c5e387a50f92092c39d89ad0436171c3528e2f07e25ecc4dd89b9136626f448d88b31262251c2ae884324361fa48f786130cfe0ec41d78ccf184a0c6c398938b0c4614743af86e50e2e325492f8dc324ea37629c5c3f123de2bec57f8213192a0aa43878963036e06e42c582d309124c5a4d6cb0115fa1e943e486a51c5e0fc4bd989b91366233c4a3855d307e47bc68f8ccf0636616420f46a58f4a1c549eb8d1f07d260fc46588d50aba26b48f795a9199e19fcc34424b84be2f1c3d287c90fb638ac3528e2f07e25ecc4dc89b3128e15748f78ccf0496086c2fb85c7243646a48c387e90cfe1a1c1c88e2920fa01646cf424b84be2f1c3528e2f07e21e94bd989b30aba184c61289b91376255448d8e2b0f920cbc38088110496370c2fd938b0cfe1a1c7148c9527d2490c6ec538b928e1e943f2984d2bba601a309c32f08124e2a125c25f1c561f2419786a51c5e60d4713871b0c322f1c1f887a52f6626cc2ae91ef199e26e4467983f1a3e251c4dd89550e022bec57f858d03aa5a1c6ec872304961f943f385cb075e617447e861284971efc8f78ccf15fa19fc34386571c5232541258d9f0552258c0c38207040a034c0ab846e8d4b1a9412f8bc70436171c46694b9a3aa347a466c7a50f920eb4c1f88cd0fd14ef639185230e854a8639087428d4b097c7158bc70f4a1f243ed832f10221a946e192a10e32389c64a9823297253a434594bf07da158c68f85bb1bb2100c8bf94f10d794a8612f87a50d4a370c5e393d71a3e60fca5c88d51c4e26b43dd988d2b511a9638e85f1248a4f5c99d83e51a3e389c64a83ad2d91097e3d287c9065e20442b3825f305e39cc5e986a30e264a8410d86a50f7e62843198bd72f2e4cd63008baea5431e9473989e913da159c408982f17a6205cc2b97d117ae5acc9ec89a5137220741f283eb084261645c246a3865e1f243d28e730ace0f544f389eb1022205c5ed8701103226e44d9899712920cc436b86352cce067c0ce883511221a8c2fb8ef48d471864c3f425f8d46097c10d93bd0e2a1e943e4832f10224f5c3528ae9032a5f2c2039831196a2694c408b1c8d4b171c3d287c9170a0eb43f489a52cae5acc300863117ae2ebcbcb8bd284bf1f243d2856707aa1a8c2c6832f10223a34352825f17be17ec99a425f8f920cbc408871527ae4a8412f8ae92f9623662038cb484bf1f243d2856707aa0cbc40889eb13ce2dc45c28bab080e0eb425496b9033e0674a668bd323ee0f948f7974911d623644d2825f2e3953363188709132e2464c4e52a18e2a4f5c3d287db06362c7420f867f074e0a841e387e702f62694102818730613a363e4832f30c21c5c7468bdf2542336a746c5670f4a1f2419788110be249149eb8ef507ca265c47591ef16e25f2c65a46a38ace1e943e4832f10221a8c10d8e8d0bea533499d8bdf266b) (ReplayFast.packedGroup 6 0x1dfc2dc58b38a3e097ab77c4412dde4f3a618c68118610dc61b8841cb16318c41f7987913764b42c57c6811319623e081855aaeb75d6c3dc87bd1c0e394c61c8e2d311e3744c579232b11f1ee4c478dad273e33643cf8b251c0e1ef4729975b187238b43018e3d1c9e35c45ee818b26e64e0c4d9896d1292587cb548e4b1bca4f0c3068e16b15f062c5ee588f8f721ef4729988f0f72393cbad87b918721ee43cf8b250f7a394c37f881b136615746b8861317b962b68008e8510354a8634092a0b1572034318972713764dcabadc7b90f7a5d6c72958a18216564e0b69592aeb72c943dc8e2d1c9e381c9b989bb13662524c508dad2eb61ee47168e4f1c0e2c949b989bb314236b44d9894931563794b928bdcb1571ee47168e4f1c0e2c949b989bb314236b42b38d71164a4dcc4dc880d0f721e7c3c2832f305e4e943e78e4b1c2e4f0ca7c58a1a4fe1ee459e8b39164a1c1c40686310f0e1dfc9cf83fd07b6546c1ee8cd905461bbc15c81a71ae25c9c019961f1bca392c2369340b13b2f749ff8caab11f0fc45ee588db11e493ac45d6510bf52c963dc87bf1c8a2c943df8dfaa6b31e7c3c29358b01f1c04a5754f9a7d253c4c07986aa7771ccca7c5233ad1e48cc99e4b25964a62343df877f277636949b486ef185e0ff4a8d989d1c4d4eee3df93ab87926222592c7bf31124eac3df988931161efcc46879f19424eec4d989490f7e2c9459087870efe4e7c1fe93692a360f7415c9341030e069c71396a9006611b46ef589da73e4d043068e110c1e11c46ef589b8eaa1beac4cc4591276167ac0ac7290f8a18cc2b3880d0e021a1ca7a94ff103248f49ba804904ba172c4dd89b905b649fc4aa972712ae24c44a386650e8612bcb87981530b9625e01b803b0b156236c4b83fd311a0b64c4587bf2a36626413b8d691942098489783f917a562663df8e40b12f1efcc4458939a720df2c48c3fd07b962363df8cd30f7e6232c47c37130e562369cf9888a9ff1f14380868729fd53d6380971b29ea2062c45c7bf0f7a391ac44cd6904323692c43c7230e4a33126fecdf71bf9620e04180810d82201ac40c6af0ec561fe16084d0b0fb0c9c467835eb0b31444c2bc49508ed61363ea880485930b247c2558589425612b75d6eb1299611e2a1862cb07f0c9c3d98994b06f17dc275583589424c9ac18c83d103d60b6399877f0f0219dc90a9827852208bc177826ea6eb1e9438093751351608e04580c6b037057c0ac87d52949605e3da8828b027126c021804d01f606c2c03d14b203615fc8a257f9a1d243c42bf8ffeafeb12a438880b3099e12149fd57d786860f8abdec30705995ed680084412ddd47ae059871123d55ece2b38d9caf635fe446957a78b7615fcc4d57738c023422bb5c0c12c960ae41f05287802a22140d052618e2e4ff43cc928724c15d8e8e083f5048660b44dc537d856a4df2b8cd7190e855d5eb1d8e8526e5073e0ca971f0c3e073a591c71716455d262548956ae7723a4a908676889312d4224571d8e165ef2b70c6392fe95b7e40796e0a4c3205493056bf8f565ecab4cc1c32d315ace38d96de82a701b40a953cf8f5e4f3ab3bc7172ee540063d79000a7c71c2c9f1547b894651eab1bc71527ad0d961168364abaf482c043804d0a252e8e30f8ba2ab531eb4aeb554580725512a67c67f0d0619d472651558e164f8c1219154a98f1a0c72154bfaf1603ec104543d87d20fb462e542d865e606c8f7534b82ba009c06e5179893e1562868c2ab298d13c62a684f109da51fc25a95992a0939ce1548c5c964715343b04ae9880e267a4d6d4a313625dca4c0c94d12a6265c94086d907a525ce29d8510919b1c3cb1b46d187ce32b2352c1c328991a7e2fb91a88d330a5c21043af860e5a7a125c7bd26910866125965904321cec3d287c9065e204435289810d3e60bca1686d1137226cc4988947132e4e942ae83312e1e16142c087e90fca1b6431a843709120ebc33f869912e626b438991cf0f7e2e1453388cc935b2f4c59188cd87e204ac1e9819110651b4697997b317551a7e4c086a504321e943e4832f102226b45748bdf1ba61b4446696e90db218cc6a08e471c9a1efc389869f0cae473c6568237086e0fb48de97a50b012ba64c086a50432092c3e487db0e2a4f5c57486310c663bbc77a85e10c4a39cc8fb94e507ca38a469b8dcd17ae5ed4b694e73b162389a574c2190e2a4f5c4c086a504961e943e4832f10222654462976b134a232c33f9677307e52fcad4988e935b092c5df8e19119a1c54b8e49818432092c3d287c9065e20442df8bbf13023864c1797b307e238444dc943d274a101c70998171995260610c824b0b7e2efc3e488110e2a4f5c68b97cb1c1925669a584d08da308643d287c9102216fc19786a51ba65ba47238713132a5d5c4d287bf31311a9610c824b0f4a1f243ed832f10221c5c36889590d4a50b44d685e113021e94c178b8517a61efcbab86330d962f5ca57869f13725d8c8e749ad8f4a1a943e4832f043261845748e7313592ba61978b71080e5ec45b646a58d4a2564574821b212f17fc7174f5f8c761cb43af8e8daaaa4bb2574c2191d1a38ba352c9590da2086438b824b0f4a1f243ed832f10224f5c574821b0bc23bbc4ca89a52cee17fc3524ae984321c5c9eb824b0f4a1f24197881130c2))))) (q (q (q (ReplayFast.packedGroup 6 0x459c254870726e626ec48d84cf0a3a0d1c160869323c237d433f860b1bd261243b14693964a04ac3cf91e70cf6533cb3a9167068e0b0433f87bf0f7a37549f48de90bfe622c6fa42c18e0e203434986910cfe18c42b38441267a636c91989bb13725e4c64f891b12624f3cbaa929b27f662dc2c0970f022603c4046817125ce04dc576886d27d2216456380b509fa0b04b4d56758d261a0c34883471b9a2cb45948dff25cf11042b38707267a48cc4dd89b92f26327c48d89312eaa4a6c9fd98b70b02044c078817125cd533e59291e70d0638a48f38def299e3674a89c2191ac9533e3bf867f1cf60ff49cf951b31553b7e10c8d56851f544cc4c412b964a479c341868b0cfe533c0958e491c5638ec3008de327d217fc70a412ba3ce3b7c3e48717299e2c9433d8707101a1a0c33f86310f3e1e0c3c0877f051e37bc71498c504321cb473d94af1b3a26ec4dc83fd273e251c66787e902560e9c70693e91bb232544e084a50df6609c20b428f964a479c341867f051e37fc6fa85ff1bd24fa43afc6011ba90a3e8f387c9164a19ec38386830cfe1e7c3c3877f043663142b38219295e26ec4dc88b31262251c2c085850fd2180421b8643024e0e9c3af8de11b0e39ec1fe828e8ebf1c5c3c187810e5e14ecaf196770ebe0a8c0548307305a0b446534edf964a479c3418d6b299e35943df877f0cfe1cb433a867123ce1e046af821b0c023b7c6ab54cf8cfe59d4c4e91e7164a1a2ca678ca8b1c3378c3078c34a99f479c592868b2cea3814c708cd7054a533a91bc4ab246d62ae13783b90835533e8f38b250d1619fc70298e119ae38ac33d8707025662aca678e14b1c34e7ca8258df8c1e378ac6ed1450c8643fac4fc19517b562663c1878109de61feaaa80bcb0932b7c3bf867f1cf60a4439697210cea2c9433d8707101a18c49f484691baa12acba08087063a5bcaba0c7850efe175c0aa85b2ade7323c4e08cc8aceb2c948f386830d1619fc7248e2916562cbc2a696751bc2182cc4f8e12aceb2c948f386830d16630c72455059ade08646d554cfa7d2378a9d7cd950432358a7afcdaf043235ca76fc7170a763d7cb3b467ba3ce1ef4704867b04362c943418e4d0cfe38bcc4a886fa7d217fc70c467b8efe1ef48f38b250d16394433f8e0910de1d8c1838cad0f7e19ec338879f0636336c3458e510d063934396867f2a0a374c3848edf12ce2474b3a94ce9dbf0a943458e510d063934396867f2a0a374c2208709279e3b7c499891b11664ebcb3a987f09a159d62548e2ea75f0f94b794edf88823b7cb3a8de727d24ebc70c5675854a1c2431884a72f9e245ca67d27317bd21be59287bd23ce1a2c728854d1ba61c242a18de70a3a1efc3bf867b0ce23824318886f2e82245c76f94cf19b60a94be754cf8f7a38248f38d7304324e7c6d74edf88823b7a437c7bd195919ee341868b1ca2393439694ce871b18246ec412b901a0b642b291e70f8e16fc592879f0efe63749b9982f137224c449d89471da226a4b3a94ef024e19fc1d3886f02560ff41be945d0cf639ec22c8d6f071a167a095d1e7164a0d1c3bf9899025521be8f38b2526e626e44a389a90cfe2e841fe880d0aca479c3e385bf164a0d1c3cf877f26e660bc4dc89311276251c76889a92cea049c0868693074e0df4437838d28ba6122095c5650f8e16fc9b989bb1372327c498893b128e3b444d4967529de05bc095867f1b56635c396989d11be19d410d887308b2181c0a6859eb13320342b291e70f8e16fc592879f0efe36ac3969373305e19d44dc838d3131637659291e7043235943e385bf26e626e44a389a929de19fc6b785ff313a086a8b3cdb923ce459c6c094d58432354a8b3c7bd1ba653543de8c81175617ec1fc83fd22cd53566dc98dd164a2af46e18ab918064dcc4d9894931be061c0d381a92cce5aa42528db129aa00cc15b9368b1bf1e1cc4858ddb1ba4e7c66158dd881a354a867c5cb0262162a7aed0cf1eb9535639987bf0f0a1dfc236843529aa19d2c6dc5bf26f7110499e935326f5636638480b32f69635ec6583b2b1ab5b5cc69ce852679622ec4596b0ad8f1a2cb6358d18e5e1442c67c2d501de0b3ac66c2130399632e34982852c755d6e07b80f105a55446bad89a4a2a30e2c4cb4941928214d21b8c7170f0e0ff4c48936905720adc1b8841b034e57cc37780332a2245421b8c371083d63260598f84b18b171c10d4a3182ea03d451858b98e162702c4ec72d2a0960de4dc9372aeb720f49b951e7b1721ee47038b250e0e52bcbad87b9313a374438b91e70c321ef4c6284371c5a18046f2853b096660daa0cc5bd2831631e1548962b18b1ee43cf91e7317226ec64f8b250e0e191433f975b313a37449338de50c0238b2c4ec7b91c0e2c948f398b90f3e62ec71651e78f7232ac3dc8bdd31721ee4c4e8dd107f2479ac4ec7b919561ee471e975b30c2336415298c31bca381c59298b90e0e2034318989d13765c9c71658c38f7e5942c3fc2cb22dd5ade36d987ea46b110438393fb2d6e206c0e081c92d1e48d4c5b58c1854a25ea8f3cb2531721c1c3dc8e070f3e206c4dd891b2eb6110465597dd0166479ac5fc2ab2e4d62f63018c14b1774dcc4dc89311376246c2b384412536186c2c058b388821c24c5958b98f721ef472958b78ace11042c458b58f0a) (ReplayFast.packedGroup 6 0x14943119359275e19a69cf8cca8c47369c9cf8cd48a4b1c8cc43939f1b0d0e2e04d812b0f3e065c8f389b9128e1f94c62828f135235bc19cc7231aae358c9e18d6a8333637c7154197851e2c94383812b0f3e26ec64f8645087258ec01c91e71372251c4d9894924fe203404d8095068e1f1410993250fca086c2bd982f04461494369871f0e421c9c59a8c351bc612cc29c8e2b0a2217bc22c81990336065c334801507160ce2292c79f101a2c948f389b9128e04ac4dd8c9f0e0e1f1432287e50af660bc2e585bb264a10fc4d4895524fe026c3c2877f0cce19941c584590a4a1d0c2d78e148a4b479c3e2812b137649fc33389b9128e1e7c5928c9f264a632cb1d83472a8a03dc91e8d6e851f2c94383812b0f3e26ec64f8645087e58ec4dc894712aa49fc234880d0136479c1a38dcf22ce37343e2872124924c943f294e70e8a1d0c1c5827b0b9603dcaa242138f8a4cba04dc213101a026c04a812b23ce2c941a3879f0f0a1dfc9b989bb137226cc64f927f128e2524800963b1352300c8b38dc31b7637342b387c5264a4f643f298cb044616ec2d784590cca19a436987290716098c2f788a70336065c4274213813602540958b250f7a30ec6e9900112be2524717968f03162f7a089c18907a5026e0958b250f7a1e7c1098e2f0e0e188c3de82131c5e044c37c86ef0e2e025409591e7164a1e7c21b809b0cf615341478760813710dc6128e2f0df21bbc1f292d11372251c4d48e0d0136086c90d87c51c520e3429d967708e25d4204dc6f90e2e153404d421382261be438b80950256479c592879f318614942a682130d2610dc04dc4eb013613ba109c7bd0426379a349c7070c4750ec9b94525843618043018c108583025461d862323cd084e3de809506e1044e38b80950256479c592879f0f0e1e143c187810efe578c1608525022637646089373137626e44d9927f128e25244d48dd70d26599c25286d30df61cb410987c529f51a4e0c3819b07c2361a089cb250a4a02541608787022630949b984ab13662524b33818707c22fecb928b5482271494160878702260f843078bc71b3a0fc40c4909a82272c9429287070f3e1ef48f3812b012a0b04349854d0e2e4dcc4dd89b9193e251cb1d86450c1e08dc21b8afd1086045c1be83a70225210e5259629035a4934b4841138256479c3cf81130fcd14963de85248d27086c33d8c3b0c0638ba33dd8c504361c1ca5789bb1372327c49889472c76486c3f782370ee20e9cc1585848c47180c10d42c18f7a0b04292c09518761e0c3c095e31bce0de63078e2e86e3183c61d42c1a3ce0b046b2821907fa3672160c79f101a2c948f3812b012a1c1c1f292d11376327c32287830f02578c1b889b9128e1f942bd982f0fce15fc1bc82c1071240ea160c2c11aad0dc68f380950f92355c6b282c18c1e2fc2109cde11c52183c619409b8dde1c5c04d92ed2c290256592812b06e21c1c8f382c1043652bc4dd8c9f2c761e7cc6289b9128e1fbc49887e50ee216140b787c90c8a10fc1429897200226f442180950f7e0d1c1d988e30426355cb288d5284272a0c5cb926d0a4a084c3114371a3ce0b04c62821b012a04ac59287bf0f7a1e7c717856713a2374c38b85f72fbe6252160c7bd058235cc04a867b31862c9438382c10c621e7cc4683711a9632ec6b28d57172e12ac395925286e32a0454283708cf72c9438382c102561e7c6a98b97315a0fe46344469b1a64002160d1e7043202540958b250f7a19ec4d589a5193e20f480084690d260b045a28b4106e11a4e9b98dae8cf7479c3e4809502561ef43cf87e50b761796314862d04d715342fd40958256479c59287bd0f3e02541358d6f0f9208643f38dab074e0f2e1fe841a812b1a4c5929511164a1a4cc1b8b250d2602549b941138f92359204ac79f164a04ac34987071216191c11b91e7297610e401d896f0bca19ecc6a880d0c621e143bf89bb136625544a4886d0fca539c3f385bb0b96088c1d398cb0b66044c10c833307165c6c1e58da71b022a9c9e18d871b3a1c8c25596a930ba255c04a883287970ff4c4941138cf6179459291e70d266354383880d025618c41a3879f1506354c6b281131aae4f0cb438d6b302a32ea089c7e50b96255439184ab2d5261744ab811307962142436c9bb12aa20343e287c91ad6354c9e18d571aca1c8c255874512ae0af4634467b8bca2c9434987070256479c3dc879f0f0a086cc6294af137626e4a7f8955128e4ef4a7787c91ad653e46ab45e5a3ce19ec34993af1ac61f24095879f273e0ff42f28cca84d7269441e826a8d27479c3de8f5f164a1ef472886ff0cf63864095886d13161a4a436cb250dfe04ac8f387bd0f3e1e1c48589470c8e08dc6b987c929de1f9cc6283a707fa5d041be945707b919ee09591e7164a1ef44d489ab134a255441e826b0dfe19ec6b982191b5e1a4e349939f19b51a4e3928745061632b233dcb2523ce04aca8889a888d34dcc6e942c1a6e62c92135d3731ca104ae8f38b250d1609ac3cf83470cf604ac6e786831c9238141608e2a84d71e7c1a38b2523ce19eca67812b2cea459c1608adf09521dfc396867f0cea5c8473d8707101a18c49b989bb0d26182c6f484690c1e305c43680a90c0237d4c2497412de609ac95896f9010d21b6a67812b0f3e2c948f3867b2cea)) (q (ReplayFast.packedGroup 6 0xd7a592c70f318126be24a813b0b4e00bc239456b852609ba2b4c1351e1d02be3c7965e815704d421e89bd1116074405580af039a26e449889bb193e1eac3868441315a4f3c9aa858b050e123c11d85690ad605d44d74aed888240f2563c6db05a927e60e1808b2e2926a602995b4932303fc081949292ef180c61c4973867662424b0c3ed01664db447248e78f5e5ba21e7c329079d23961f6937e914f0c9cb5a40cb80ce212c48a88610196117a2b9c7290ae5228e249855a913b203c2b387b3300521b614e832290a31c3c1fc881a909f070c7ad484981b24ccc9d0484393662524b4647e589665cf23dfc441204d1ef6381872506162644b4f47b9865204d43c0d26907a51dc63e787b3307511a63e584688dab15748f746918f9a50b233dc56726c50dce31d87d708e21cccc35879d0cfa52941b946458976035428d462387d206549c046058c621c1c92892d08ba3239c1e944d3a50226fc40f44cb89a61b3426545cb8c7618e436145c98e1a5c7a2e3c701103517161f7870f055223bc4de819510361db41e9457b832a4dda2bac70923fd15ce20391ef04c23b841734537812a5174137829306fd14b614d82508a4b0d0415b83e2897f1eb41f993ff026a26e44678360895b4dbc8e044698e4e48e2221c7b3026a0d7a21fc1451f32507221ec70d267d109ec628e3d0b7a385a1bcc205013e082219cc53d160d0b0604a833b2f3e4f3215ed2b70c090abe04a837f06ea0e12156cee307a50a3e31898b2844712cc4b941cb8f921a0cc51962c833335b410c8da8825710fc3488644812b02546af8b250f7a0254704870702561e7c8f381991b722edc0e5828f25a226ec64f86452c7626cc2ae89b9128e203431883470f921f9c3f298cb090e0ab4664939f30c2364c6fa832f0446265c213844312122404451897712c606340ca8574855b025464782a5164a1ef404a8e09033236e45db81cb051e4b444dd8707101a18c46f79727318637520e5c095176e1ef470481cb051f0fe464741cb812a357c04a8def164a04ac3de8e0925a226ec64f87070f3e19144d9855d1372251c4aa8e05176e20345708add23ce18c43e487e731960a3c6c9939f03963322147c9470f921f9c1d88195065e0f4c4cb86d5055e0ab42b9842728dd072e7028c8f2c4e5f520ccc7bd012a38243cf8199039626920ccc199012a04ac8f3879f1abe1f243f383a7051e6234664428f812a357c59287bd1c121c1c3cf83cb1b260cbc20382ab2c6a60e2111c7c71e4506663de80951c123814592870702564dcc4dd891b12aa0664294874d01de5c620cccb250f7a0254704870702561e7c8f38e0526e626ec64f8645087a2b844dc894712aa088c6ea82bd0e4237fc0cc8de90f8e1f9cc658add051e2124472962719922c948f387bd012a38249b989bb193e26e44a3812b0f3e1f1c3f398cb051e20341a3939f0766364c1979431305d0af604a8b2523ce1ef4704870712aa088c6ea812b0f3e327c322843d18b649fc4068ae115ba18c41a387450e8603dc14184bf12ae0af444e889f121a211c1478de92b7a0664b7a8dfe851f1f1c2e287e484471c8cb6341cb907a4bca0ccc09523ce4d643e48d5e832f1cb49a040b9892e11d204dc6313171025604a87bd032e30ec1bc87bd032e479c05c85bf1c32172c2e485bb03321864592809b1ca21bfc59f8b4302561e7c3c2877f1bce53c42d78e4d08b21f14390866512da25bc93f8961131626acb6b86470e8a1d0c992828501ee59e205cc1990c32065c3de8e2f0ace4b5c04a8c3b167e2d0c04d8e510256479c59283470f3e2f7c0c596af1ba60de46f381cb017226ac4d494ef1c321f149e18e4c81731bfc3188c9f0c8a191c21f80b88397159c36987210bde39344a693c3128e26a470c40b992aa062c2b387450e860a0c07b852f12462484450884b18e20af4106813112ae16142588937017222340e54199832e1ef41608e2e832f2c949b9809b23ce06643e48d6f23ce06643e48771032e0a3c592870702561e7c4dd8c9f0c8a10fcb1d80391372251c4d48931013602543df87b90efe088c38f872307160ce410d98c50fde2a0cc6584690a4a12b46b145259c52180c61944ad88e24fa433e82950d8e14dc25191a3233a14b4ad744698e46355a111d1e7137625540958b250e0e088c3a2874301ee327cb1d828303321f243b8879f0c8a10fc01c89b9128e26cc498880d012a18c41a3838b0ba2212445182bd12f212ac6b242bd85060af411082448447479c0cc87c90ee204ac4dc8947126226ec4aa8c9f164a0d1c3cf838b15061c1c3a2874301ee58ec1418645087e00e4234884b124614bc2e382230fdd0e2e2e5972f0fdd088e38387450e8603dcb1d82830c4619120ccc197051e2c94383812b0f3e26ec64f8645087210fcb1d803923ce26e44a389a912aa26cc234880d012a18c41a387e50fce486cc6285cb0af6632cc17822303320e2c91e874301ee19ec256852f0a4a248c576884a8cf71c1c3a198cb00120ccc311d5b911c6635a292c52f0a4a248c9e18b2d109512b63f285cb101a12b42e8caff0c1e27e2256c74301ee00e4c2e88491066228c2568245057a25e2292c52f158e17421c5c199032e26e44a38525071506668f389b9128e04ac0cb89a90136025461a8e151c924d640cc4525a3ce086409589a90e4a) (q (ReplayFast.packedGroup 6 0x943cc863f1daa3a8418f8c6904a20fd41bf8ce69d4318ec6b586391ad250ec6b84e9b8f1618e431d8783285a200274bc63b0c7e0a441394e5d832a38aa72bcba117f6062c6ce4e41ae8a5aec5aa4b3d804a1e2c37087830cfe2c744008ec895b70aa4c1c4a45836e492246ec63b0c7e0a5413946d18da20fdc1f48dae8da32f7c1f58ba08ce739746d786d11a81116e13b8eac84a739545b640b99ebe3822012c0b91df63aac05c86e90c721b8431d8e4104a600943ae8ec91c9235bc1de82610ce616d474b402584a6390456d83a70de61e6431d830707b6116c0128e491ade36ac3e68729080e2372012c29d004a060c1e3879915b61bcc1ed83070f061b848dc80b9074e1ba431c875b064201a424f928b25222d14515969b2e31116e14e8adb004a060c05c86e90f3218e4370863b0f060ef4bcf8ec90eb60c8424f928b167a4a42129ce4115b600940c180b90dd21e64370878304a60a7422d83bd2f3e3b243ad8b1d0642127c522808688b71e6456d86f307b60a7418387830dc246e40128183074e18e4a22845b078e395c7218dab1a7a0faca378ca89caf1e0c3708adb2372009405c86e90eb62c741908069093e29148fa42539c821e0c3708adb23723aac05c86e90c7218fc3ae8ec91d4a335c1e183bd1cae094c69e8dab07d616d474d4e41a9fe0ef4ada86390f061b8456d91b91c821bcc3cc863b07b63a841f58f231b493a8676a8adb81723bec7558adb082a02e4b638ea11d3f3ab474f8eda9d4b39047284ea18c7218ec66a8cd70d02334a012c0b90f161e0c3ff80251d992b6e37486f315b5395e37486f30f324c7c56dc41505f9009631f863901721b84374875d063e09443cc96c70de60f6c3c1882b0eb61e2c3ff8ea11df65ba47528ed50596395c75396150776009456d4ecd9d923bea765ce350d0238ea764d4ff0c7218ec72794c71c913ade38387a92b964dca755c63b0c7e549a753d8891c893a9631c863b2cd637ea73ed5710281390631c863b2cbd2cbe1b78a5095b73bec76e86431d4123660d381a9248d09ee3d79690817318ec13d87fd0c7202e499384a10c5a2b6a2dace4329ce34f228ac8d919ed116e31c8d412c6a36ba05cc27b0ffa1b843c180b91d6e116c1e283212dae390222dc78b0dd21bc43cb863b009e01340298b2f0a2a16d4564845b15dd39ae6ff82611abd02e613d8adb0ffa18ec31f82a104e61b8495d80b91d4a39ac31d804f150a2cbc5228bd504c22bbc7558e7d0b2a3a9a735c27b077a3a9435c8adb0dd21b843b085550c7618fc1508273243a47d45408b2b14862b7c130940d1cd53a96374863b0c7e0a8413986f305f92b6e3748adb0de618ec31f82a104e60bf47528d670c7238d413d867f074e1e643708783077a105469391b907b6326c19387b11c7e39748aa4eb78c7218ec75b4ea59d4a2b6a75bc4a129093a9631d863f054209cc37486f30c720bf4752831b30693a7e16e8eb69c8346e4a564adb84f60ef456d8e4104f60ef456d863b0c7e0a8413986391d923ab475082611d3e334a764c6391ad209ec1de8adb19ce3a841218c689c8318e431d8e411a6e533c6534ea584f61ff456a4e9f996a090c623427b8c7618e435e82a1275e1b0c04196d7078e58dc251849708f61cec764863f04e61bcc3cc852d15aa0f6c13d4e8f9aa636e46e882191b0109ee13d8e5f9caa32b45b683f118ed3956b9f8daf07f22e8213dce9f1d1e3b3c7668e9b1d4a3b2c0ba80f5009209ec0338791125213ec29a8e5f29463952b9fc3ef07da2f7ab9ec8b705a95cbe9f197d329955c66534946f15515c5607f96f5aade02f2b79ca27145647fa2e5c29f0b955ba631c863b2cda3282b6bc6e90dc210543b056c78dd21b8494956159cba58546a04e5d9cba5a6e1fa83ef19ed3b2631c863b05425a6a72ace551d921314766569b893a1b0ab48c707315959d614480f3062559b66558683194d52ce8e094b318ed2cf65978683167959ae6ff86831c0d597eb368e46ac6b585465683e71d35589e1858cdaac2b391cafdc243195956d631c863b1a621a0469b55af8e421c8c6f0558386520fac1ac55458652231273ccea11d8a0d5473c55118c7218ec03f807d0d8102e631d863d017153fe31d94ff0d161a0472554ff8c7218ecb358e44a9f737a46ea94f98c1637baa79c6390c7e50daa73c2431951533e1218ea0a8df0ca43d882a904864b649668358a8771a0cb70542d9006128c93c541d893e157a91bd2371c795036b9f89e8a7cb4f9470253cd854a5fca9d7c4a10b954e065ee8d3f026a381a9bfcbdd17a61a0c5eb53779a822f7c09a8e08a6df3814703868b1bf54db65eb8bdd0d0e2f6a9b1c0ed02da070c10a5359894218b291bc21b1be91c9e3198727246d4cf624f92b10bd54a3624f928ca65f42dc79e82c721854c9610d8e3ca61343cc30f91a4a5cf43cc8d48621234949c609a8243201549a636f95faa4a701d4039803f008201e44f48a652522472c56f49cf87ea0fe44e7442d893a10b2928d8c50fd14926a06881aa4731c343d0868729e64bca8ffc6b90d76021a8f3d0f3038606e482594572159478636f9582a2cf14e4289503d9faa140c8cc50278f4253fa7adc72f00a6013425992709e471a046d34ee18f6a4c226d4c495093e14426b6c6a72e61316e1fb85c696870fdc9ce8b2daea6) (ReplayFast.packedGroup 6 0x2a645218b2b8616289a530c01716822a645218a6500ea01cc01e804300ee01e45308ab90a7212cc2778a270e360fd415291c12c464a42530c4c3153201cc01e80770646289cbd189e8948f15b42f749cfa996090c2ae89a68987273c00b80690e2e010c54b8a65153201d4039801b00ee01e413792c314862d0451392911572130c59549cf94ca273c1f2801716822ce45408a2713d250bc56f870f064e0eb409a9248940358848de49cf939e299400b8a0116820fd451344c3901a0a9439484c29403289c03b8043152e01d403980792522010495f49cf967201d403b8c57078e291c500801714c201d4039807700f2273c03b8a99003609bc8a9912f071e45aa62bca27002e2d041fa8a99148601d4039801b008201dc03c826f15020f1c1d691012246090c130929118ae2caa76ad13d1ea60b2c87f46c7855615ca00ec7b127a5005e00e8ed51672005c9928b2100e601dc03c963729921b1c2b08b3315721a2ca794ed5a90a00769298a26802f2a647bc95d9209218c47a6871514862ae4b4d8afd0e12203c00e8ea3158a1cac00b851d04be0a945134017a7ba005a00ed0491ef2576455c87091e9a2bf44f48adf00ea01cc33f97b501665bca00bca9900e6005c00e804300f2037456284751da911a613084689dab3b547e684f91f953d3656f90491ef2576454c807300ee290c55c8b3313d2289c191830b1e993de67bc904980ee01d40398079264a4a4281fca9914853de67bc8b389e9b00f40218f4c9ef32b7c4f48f792c6e4b24532932715713de64f49325007e00f4021807700f21b1c599868b20925a6c81f8f79281a0724201916ca09300fca6485f1281a412236ec80f0db95a6e55c844115bd53361f68243299a532a964c5f12591591e02080432eca196c37e96469eab0d547aa5691882a406ab2bc04100865c22aeec1351da1130e1fa870d0c62090caee91b7238226ec45984c312ad577648589b92381130e26182d49adb1cb46b64c578e265772517c03f00820f945178c56a3a700fc020809507fa474aaeec04100865772b1dc327255558d62fb84ecab131104ac456158f6e56d2aeac7b30e16607a9b0c09526c1572e2939192ab6b0104021871b0cb9569638a9816ab13470474291b6a4e71c449395485807e0104a425537b0622622a93c1b9036e3c729fac67f27e915f68e083f5075a0c9c2be550b816604d478c54ff8882090c88954f3807a010c7c39197098a469aa73c2432ead536e7b386431ee1194e32991b6a99f0eb4bb154c78e261972a42c403145d4aae31892aaa897090c7a04f9383de3e4a929cadf281a27a49928b2114ca1ecc03b925315fa50ec1ff8aa4a8770fcc0ca8e64953327a45138a9915be50ec532813500ea01cc01f803d00360104021807700f249c478e92910166594c38d8ab895332b7ca1d803f00822a041de939f06fa2a941f2840313d22d0451393ff055226cc2ae8a9912c53d3622080b31e9950eea25943a9fe33c3c7f881b91fcd407e0b9901e9183035c460961ca8cb1c1c3878a1aa8972a0459c8adf273e29941d6832700ee01d41e387a508360f941ff8b41281a289c3879248a8772a0456f8b3904322a9256dc70f15b527463d789d0a85b4f8c1f397f0a75f11048db5327a3f2289a992c7bb2cad491e07d97ac9ebf03f47af518b834e0d0c9fe4f5f892614242ad4f238e82123498b4efda8420254ab64ef183ae059c7784efb9cfe08525d9d32517653b763e694649db71c24a854ed58a0613fc8c54ecd9d9a16e2767d5a512f93b36284863b0c7a5752764c539281d3b16212845c80c7523c434889100c53ab623f926c9d4f120c9364ea583723a02750c1b92b113a7e08595369d2f0a844174d358f625f8a699c48b0a5e4a5c2e64d2983b2553a31fc63b1a5234d431f868b1a6534d631d8d351a5139a60b2944a967b0fbc40d48bf8aca16222e5c6e90c721b8431d86bd0b961d82349c7a90d2509260418140827b0b8445f412b8302127c2f4410f8202138c061410d8b9a63142e74011858e2d62004c89311c2224444f886902de00dc1428355027a04dc1db83b300120044087810d0f921e94425824504922314385895f02552c6e38494da8f07042c3c14ad583fe4cca46ec09725d91e0e0b68136860b0c1474b83008c7f1a0c3408e4e88b719fc4004025804a3b143c18edb071e18ec31f88dd08b5261e3a289870b8d23760128b3d1df61ba437986390c76237417e831b1d361af23c1c6391ad22b54634870b1d5a3a7c18386e10f0646e49eb83e507fe3a946738d4b27c60aa477e4ad59d3e2a0454280250f321e0c75094f3064239a4673838315aa1e2c3c18801100606048ff4ad59d3e39a467394f3004a1e643c183831d420c7c1908d7116361d642e584a315aa18b46b34b1b8dd21b843ad8019163539a67648cbb1d3e35cc63482a51cd20f94183863b1ad618e46b480250f161e0c12192d91162242cb1d971d0cfe3a9a764ce9f06363a8674f80251d363a82756c63b1ad618e46b480250f161e0c33f86831d4f20046b84e9f8c7618fc75382771d3e32ea753c0250f161ba437986e10f060bf446e88010eba3a82752c6391ad2100c634824319cd39a65408a85004a1e2c3cc86390c7e1e0c752880110063a6c14f86b90642021c128818106fe39a46734ea58f061b848dc8d730c72)))) (q (q (ReplayFast.packedGroup 6 0x4afe3d094f48d23101c3484fcb8f663f2a952c7ab270539961f38e64a5231c24a6e413782ca04da540c0fd15013b1623e8ec48f0706dc3c14043892a010a923c2f3248d49962bb9828a3af17c48eb525381ca608a224c7170891484e04a9388a3eb02549bc437f812a0dfa1c2c09507090e0604a83808f8302543e051d38f5e5f725d1c16d174546d640896a2a3230254a21518f8e0a53828c1c80d2b5113c638b84f0a3032034c17516d8f4e60728aac4b32ee9448e38b97dea203203cb4e50ed8f4e5b22873d5c9242541263eb93baa07f1ec48aa4fcd812a53027e5c32930793e5e3d994089ccb1ec47324f79901e5f2a7b7c80f2e4d3d363d394d29e931e9c9f0473d901e1cf277ec7a3297911e62ef84789d831c0cb804eadaaa6187c9538a88826f042409b4eab81ea3ab2750c4c514853a7e0fc81650212166c431951c80e7186c0394e6b99e60fcc5cf4e599cb243940fe8fae9cb307a40f38fc898af0fe41fa8b8496831c7490a4b398f66506a0ecc1d91f2d2cce0eb907c965711048c84b279e7243b426290e69643008c037824f00e92c665868b010c022b22589c5392606144cb01947e961326c4b3b4afd830239c457e87d50bc52bf60c09476870702541c14adfa54a043206fc01723e9036e96e80df01b6157c2ac80a10e625782562c4f72f1a18046124ab9802e561241dc59b1d010996024883b04c92a9624d80590ce2564421595610b4e46bc35b871b24aa518a550c1d7029d2a760b780ed03860024911486390c6244c064800f08b92a660bd8eab040e606a54ac16f06aa0eca544c1e7042d2a0628480da94fb12f4211844e94f703b407a8f7e94f31c440ca82a92d3929b638e87b5100e10548dc4a6581ae1cdc99b4645802e1cdc3eb84710cfa4e2c322826d24b24b8c0ab85b894c31e843d58dec948703b47504a33890a12348c74a2f806e00d47854a2383023bf24d3c27f072a0ed443d81508dab1c14152830b059d16666fd82430f621c2c19482a907ce16649f197e312be25a42ae88b707a60b540de8bb68b3316646fd870b1c120f2457094b307ce0aa419482430f621c2c4dd89b91366327c45988cf0aba46dc16798cf05aa560c1af83d309120a240de816f1d3d166633f83e705520ca46fd82430f620d1c01288130b324dbcb3587150e5a1d74183831f25b2095c45888af119e1574746835f07a62edc0de8f468b33204c33f83e705520ca44088dfb04861c2c3da8d5f0daa269c3e187d50fa637a46ff86811c0a61a466491ef080e39ac39488ed11d60e9493f92ab0b3219aa4d3c32910221ec43188025134e1ffc3ce855d0ac647bc4628cc90f9a1f3c6ff8de90e6a168433a46d59abe0f9c1948dfb04861c2c3c78a23134e1b546644a23802e19fc1f382a9079237ec121870b068e1e3c1928787144661a4702936f0d0237fc4d388010ffe1cd433b86750aba0f1424a826d29960f4c90883452c92061c066811f0401288e6fd87b1064a38245118e07299e357a511c67f0f621e3c192878710020e9cbb14a1b832a0f4a506c327075a0072504d02d03863d92502c02b005e06ca4ebc0fd28d1272e01c94029343025419f83848b171ed433f86810ffe1f4c6d34583a29a5a147c244778b161dac2c1445b91de4a044a889bf0bde1b3440f4079802e021c0d8829f100101de39a967d2a42124203ac7130d5e57f2039c1710b2607e40868ac112f901a600b804f1d81010e2d3813b005e11da020c3911a5900fe8c18f6f098a460201ec7ab2622599a00dd6850839005e540803d002e00fc1f7801a807f006c01e89cb002d006e01e801b002e4b444d9855d23de40fa01eca431549006e521803f012a2a64039803d00360104021807700d228cc54a94892b6a196c389826f14da2a245048323153a0c2c03a8aa10d42275c6d380b304c23d2203aca43153201a45198043007e2a54504804129121c4c54e830b0e4a025432d867f002e1e8491e4069a07e005c01f80410086299403a948914360fbc53c91ef11da4a044aa89bf00f22c640348b130e4a0c2c22d4079aa9a005a03ad03f002e00fc04a8075143656d45028a0d00f2288c4d089cb87e2272a4d0d1ef1dc646d203cc03f140a0cbc0208043012a196c33f8a43002e203454c8a2f0d42268203aca65207e005c1f7807500f21c94185953708b700fc72c878f077a025422d874480f3005c1f7903f00f2134c8f74075802e0fbc81f8a7d131201d403c840723de4a044df881b0f42298458c407994f21c4c53d4075807e025403a807300ee01e4392830b2c8e4a4253ec017237e20f48f7881b0f4229f2532c017007e010402186fd29125192530c041008600fc04a865b0cfe522438980170eda1e84c428e4f11da1a8493f8a7b1dda2c9a521d1d3007d289e45989bb103d005e00b8b4080d3005c03449e98df213ba261c30b2c5d00fe53284c31666289c5628a6113762b7c4aa801716821c0403a8073007e010403b807916122c8459c8a43157258549488afd13d250342b393550c86402a521ca991656290a590ca99148619fc3458b212cae2ae4595cb2b24c92c2600b8b410f5a2a64521872518ae48f2530c4c31666005c5a08a650f5a316c4f44a2789862ccc5328c5714c22c24513801716821c0454c8a430e4a4704b1289bb164225543a487450a4e19fcb2b8ab898af) (q (ReplayFast.packedGroup 6 0xb5241fc919111200d401d803703a6284c50b883f1415284e01b80351112074c01c803b23d6187455749df806a00e401d8037149a27344ff8a5523d60aa449891bd08ee22d4445891d03a620fe31084ca8ed720fc5298a4f139a1dac524483f806a00e401b883f13be288456b89dd141e2a3438282a9032a0b54b6181d093bf00d401c8a13151e2b3c57b870505521ecc16a8917116120fe535863314ba2a2c4ef8a8f159e20fc572881106521ecc3e18b390aca5b9a545ca8b0bfe2b2a545c035007200ec01b85670f66162448b893711622354300835f06522a2c50397bd12e129ae54889e115a21dac5784a5d8faa297441fc039007600dc5098a8f159e0ca43d9835f11a2234c64f8935236e11dc41f8af294bb00d401b8a2113ba283c54682a9032a0ca43c04a21807600e401b85670f66162449b88d506be0ca41938a6a8b0f161ca6c89c5806a00eca67495b8d5e256a4c6d11f222e198c87d49598f5652f49a994b4922f00e401b9488907f16ec96d476d806a00ec254870312b252f23b5c035006e06543b5876d03a1192601a803b15662bdc38893fa8b0f1bfc324435d8f5e52da168cb29107e0b4459f42ffa6522c4431642d1966e2884594803b05a22c7c4e287b706ba1adc17f8aeb0baa1f549e2880314c62be431683c5158629fc9008327156e245cb6d8ec085ff1edc1ae82ff0e022b742c38ac314ba18b4499851d0a72246cb8b8ab68b0f182c57d42ff8cfe00ec01b85bb05fe2b7456187ab0aca2634bf4858686bb18cc53f87cd16ca2bac1ae8add156a0c9c1978a6307962a8a1aec80d007200dc1d383bd14c61eb4193835d119623142b68afa956b15943d5880d007600dc46288cb125a245c97e8586922f00e401b83a7077a298c3d6835c85ff271435b86b50cfe1c8401d80370b76177c2ea8a3928862b7457587ab0aca161c3e5893324fe199c332825908b2245c52087372602034417f95f6922f3bb453f44cd823659ca168cb290c66203401a803900762c7c4e28b310d5e1c4c55a8b1d15b228945618a41156e1c3c15284a72f9e22bc48b82d12c7a1332588c53f01bd2be63db85d50faa1ffc40186b50d6e0f1457c932924152be62ea95f9265201a256cc7b70d5e616c226928b0bbe52ca55ac6af2a912ac62dd8a9f874e201a53cc7130a863a8c95d86b129c64a2a52ec7ab007600dc45f4a21965220fc59f803900763ada41fc035007200ec41f8a79162e2ac455a85f10c6e491452e83e507fe28848db8a9f0e1625a4154973c956320fc57c8a79162e00d401c92c315b129e63dd8d792692297455a8ad925ee2be241fc039007600dc41f8ab114f2277c5098af323ee35e41f283ff14a62b3c8f58a8f0f66233cbf74a79907e2ac43da8633101e5334a6e96371af2593450c8b1113c62b4c549872114f1537601a803714ae273452791f707ca0ffc9fb81951491533697b80350076283c4ee8ad30e220fcc8fb93fb07fe245c54689490aba0aa44cc52f7895200d401d87b3297a24cc496891b1292134437e8711237227241ff96d3140d2ac6aec8039006e2ab455891f71af20f941ff8a4d15562a1c19494cc907f576441f87090e16282a41fc03500724bdc41f8a132586283a41fd2f7007253741f2840307fe538441f8acf007200ec8f5890b2982192c3b58a48a9c300d401c94e0a9bb4bdc01a80392a065374a70c9df25862772a6ec03929ba2b3c41f91f907da294cb268a8ea9bb00d401c803b27f64b0c48c8ad71216192297bd5d913b22ab450594dd2a062acc55586490f5e4bdca5e54dd806e100c1ff8a4d27c22a1aa69c039006e27fc50c8a070f620ca4bf094c093cb00dc4f289d5139a278c34083291a69192601c803b0d021922a67c527099553362b387b32e1e5c0c1af54c1807200ec3d8864a8edb22242b389312e1d1dae3b6876b006a00dc0ca81d1160a221aa5ec5672e1d4b361af92cd05a9522649888cf2e1e1dec1af4e858e0e4b447429488a9670f144035489807200ec3d4864a944f289c16a528d872a505a00bc0172519236600b88d8a67b005c99e51ff802e47fa4d4c01713511d9600b8764a4c3005c9305485802e575a9e4c017279151de00b97bea8df005cc3a4ca3802e328aa34c01730a911be00b846ea387005c8e15201802e4802958c0172561519600b95e88363005c0d85443802e556a784c0171e11477600b91dca78f005c9e3542b802e50aa972c01725c94b8e00b92e2a603005c9804a39802e28e24cdc01713354a2e00b928aa4b3005c92c524d802e4932908c0172421482e00b920a8067005c0194087802e021aa1dc815035d06aeab781aaa85b14b4403541ba8ba44baa06cf65058e442a4d1d6f11e9a268a959c275271e0a544035283802e127c94141f7a56607dc0f29062a81305a40a644ad87ee12b2518c48b146148d63d79234a8071ebcc5d518f8e4a463a755c04b1d5501ce24580728cf7203c33d4ef182223bc29f0c7b128754f4e15494cc964b20345924605901a1812057c79b015d433e3d290ce857b186415e53bb8d9e5ada9c4c80f317d4e0e3d69762a3031ea48c04d358e1634d28aac72f22a94df63c98a22a6f320549be5337855250b2993c3e728dd4c963d69582967b1c3c59e531186325be262dc7ad18b50ce62598338a5bb1ebcc5b52c98e125ed2961c7092ddd) (ReplayFast.packedGroup 6 0x1e1c98f8def199e04d41528d65064e0eb4506903f22da234433f8e2911661cb496782ce8b0f294c34183270b0e39141d687c907fe2f4c1f98bd3068e37ec09a889d1cde294475e4a4984aa3d022c3ca530f6218c4341880f1492159c52d8587318a0eb43e495068b0f294c524880f0d06159c52d8587246d29762b384a908824f3c44489670c36247426445878ace090c3d88631064e203c1a38bdd27020fcc1af8d3511a2232c33f88c50c021f3c3e68de50b0e4fa47254a5b939a59a412186311e9a257c46593cf141a0fcc5d54a4994a6090c34183ff1c0e0eb43e48a5b263e1e1c4158a4894b71a0c70387c914a61c2c3d88631064e203c66482a514ba3d34463895f1ede296c9f18dd51bd219fc9b789c50a8629ae2ff8df494bb294c66482a50d06381c318856d1bd2296c4688a0d07e62eda341c6830ace357a52dc70b193e3dbc9f18dd50cfe4fa4b3546839abe294c1ff8d690d0627346a991f9172d1a0e6b482431ae21ecc4078347004a204c6b398c50d0635ac4448d530e3a2e5c1f986011aae12cc90a9379056e5e6c12a85e12211222622092f9279d1a0e38582430c621ecc3e286832e3a22244af8967118a24d495e4a57868e0ffc4e6980514aa37245e983f3026a02cc9fb4a5584864a448e58baa94a732846558c950c62203c5298c9b139a32046478b6d0ace04d496e892d1e9a31a2529cc69192a203c650863114a632a434589a30ace323a529cca10f920c9c30c8c95101e323c2b398c511ce320430096511905293e3018be492f7203cb38494b8e0a203c152872506161d244c4894b30de25ea526c68b27c625a446a8a0d1ac9292677e8e04947b1c747b2960722ed28de041938c945b0a6c1508382944f061cc634a2186524aaa50fc5ff1c59286624e8453885e114a50bc391043a39fca044a138c721edc3ce4a0f8f6a4762505c28b1e45281e0c0958c940707841c8815093ff0394b89925293df10644f2c29706fd278e3e986a10f6e20024f0c4930a125792472c19511c92776a81871513b9277e1ff840319e927763e986a72546105494249dbaa0617da4ecc92d11961ecc09a8fcb29a216124eac63106ae0d34b44864a93a7475c3388b12939b0ffc92246cf895600f4b5486cf2c2d2726254950125e5271639789c38e2a1d6a4adc0cf0411256638a8760922f151c58348b5a39a5602446c4a10ac122263d194eb0fd520fe059891b116661ec26548058f76345c1948c9105520f9c5df8de9026a38340ca85672d8a0f4c6dd88eb11de4d24498888b1c1e1dae2c2861d0399192638888b3123602cc8f445878b0e384c64f8e110c92385438a96370e5a345c9f191b71bd219fc220875b1b76153493382bd1c1d19a6185967e8c93327c3b593e30c92345c39286688ed7161c70983ff193e19fc3458e170f6a1f4c8dc92850e3a0ef46dd8d1704864f3c6f446498e1618c464f93e31a2e4e7ca648ccb1b760a941b08e0c8b0f0ffc4aa8c9f0b0e3854382872125e2384434093e31a2e4e7cbea8cca8b0f58dc41595031a2e1eec70b971d1c210d86407974883a712d421a41a5805e0502069c0c10186009c9f640618e36205437d82b92d6600ca02fc035007200ec01b90091e1a139c803400196520b442c383e50ed60ff459f8039006e3a14000870f139227fc3d68a03064e2d0a000c3c9007200ec01b80d30c92000452a8a1713c22abc3d691eb30fa29da000c039006e298c3d68001103626e446789d3064e0d7a000c7ad0006000402f8061006a00e401d8037267e26ec4dc89bd1236233c445835f06c2074c0e88327076a083c46f887f034a4fec55b4649907e192445989bb100920fe4e489cd23821eb44dc891713b91926324888d137e201699f881b0f56293a324c035007200dc0e881870c9227fc4e18a5b05aa49841528a2c8c931eb499f89b9122e2b72069c035007200dc39d881f137626f4459888b0c9220140698a1913c6295c36a81d10f5a2d0c51e8187064a4ff2402c81f137a222c4dd88b3006a00e401b8a0b149a276416a87ad11122d0a069c8b5103e26f444589bb116626e438d883f0cfe034c4e689dd0f5a245a069c7b70e36195cb598931006a00dc0e981d1041e061c06988050f56256448b8a52900b00e450786d5146d034ea9087b7007600dc15a852507c6093cb08878f068601bc1e182fb100a00cc2dd80d308ee27ba45ac035007200dc52a8a1713c21eb48e089bb137226f445988cf11160b541af888983a20a8c192818707c520fe39080250072207c4dd89bd1166255444593bd0e8620fc4e489db0daa12cc9bc8b70907f00d401b861f03a51dae3b58b288f0300d401b87808ed7161c1f28b3f144a1dac1548aa28ed71c3c01a8039144d192601a803900761c3440f89bb123622cc26886db05aa285c4e28a1e8b0f0f9401a8039006e100c1ff876b107e2224ad2981726761bf4a6989e50b0e0aa416a88b1116a242c445891d03a206544ad86491559256e01d8a55236e2c0a324c9c50c91161e5438a911536161c549488987ca209c01a803900762b4455589dd141e293c54691eb0e220aa448594c1237a2b4c45a891d138a132c93a8ad70a3a256c55f483f807200ec41f8a8713aa292450387b3122e47aa41fc035007200ec01b89df0f660ca448b835f1162234c49a8477107e27644e487110552))) (q (ReplayFast.packedGroup 6 0x176c95b42cf95260b3c19782ed15220c244ee96372a06569457887150d5e2c7433588e511de254447588cf07ca4c2c21b8075046e23b43248db92e4a110c2fa954919f10b3e1768a9315220c244ee96372a06569457887150d5e2c7433588e511de25441f2930b086e01d411b88ed0c9222cc0ca82a912065c942b385ef0d9a0b3c18398812afe136c3978d4c92070bb45498a9106122774b1b950315e21c543578b1d0cd623941f2930b086e01d411b88ed0c92354caec92671aba18046aa466b80ea08dca8183e50cd6338c19494cb11d6233c2218d5a8cd70aa4357930b086e01d411b95a52a060f9419783cd11da23ac32488cf0cd632c468d8cfd0d8e136c56b466b865e110c6f742ed95262a44a8183e52c6e19ac4818c5318ca0bb44bf4903952619ac15583091522540c1f2819507a20bb4634466b95e20c2438a86af163a2a4c5489637187a30fc62183cf05db2a4c57886af0e2a2c7417682ab188d0bb6476927f117a2bc43578715163a2a4c54887db2a06277400083e52c6e1cec62e8ca71452311c3e6872904c21a443638eed05da19ac1d483ab01d2120c8fd430996da1c5457886af163a540c54990d115220f94b1b8309079a532c1978b7286132bc43578715163a2a4c3ed950313ba00041f296370e7623b493f8b9717ae27ac5b88b850f9a1ca413086910d8e0c24776866b07520eac241890295e32f4c6508a931522389c47288ef111623b448d82a92a060f943da8af11c6a4d246e496e31bf52bc63008ddf039e59446e441cf81661c440e746dd85521c4436e4ad3a69233a4c6c8cee95272b4ca8183ff13ba369c31983e52c6e36745618d4b18ee33dc5d08a93101e159c3e687b3026a3694462824311960d7a575caeb0c863b1a575d03906aa455a572c7630eba1cbc8bc4ad9a1ee42e48999131201a3edc1438643091205b4022890295af0c1cc404ad3aa062b461ff8d92959f350c1938ce8959733bc1938d449587352c1938cf6957f31b467593e31b092ad609a93e095671ae4398831b136a602c2a8804d15352ab633f8d349523540c1ff83e52c6e2a4463b8cf71742352c6c98135064e2a4c6d291f91a6a360433f95d924ce368c6ce86011b0d2a4e3d981352a060f9403a86af261608dc21b835f11a624d4bd985889523540c1f296370e2a1ed45488c6919ce2e5c6af82a9026a0ca43d98a93155a35a432b823706be2abe465855d07a606546b24aad826a4f846b24a938cfe1abc69a8d689523540c1ff83e52c6e1c544ee832f080e2a4433f86af0d722a4c398831b136a602c0268aab81fa2a6e06f841e952733246238b710a2a57546694a91880e0cbca8183ff07ca58dc38a89dd163a33246238b710a2a335415486330f9a333c546c1950cf6629a53bcc7718d2101c6234a5b804a577a427c84f204929362aa855301be201c3ac841e92971eacbe648b7804a1e72157c2af012a020414c956d070122b671a867f00c2368c64d82a906520f9c385824327c634d44af89690aba22dc1e982d5037a2f32416c68127c50b8e1f98c7680c3593403082e319cd100612883b90d310186030964d05c6273468183ff08363174a768a51170a02cc78e8f65032f071479e4061832e01820e5c46d0869065e25e83ff0bea20b2030c2e307fe0184b268d3f14b6340a030d64d0f921f6c1ff84011492546c1718d1f14d2349c6818d13285e159cc6280611a6222b498f83db247632d415c894b039600cc69e8d3710561dfc651819708da0af2456c2e31a3e203c1ff8787064a20aca1f8d3c80c30b8c68f83ff1a26159c524951b14d2493438e880f004a1eec45680611a6e48ec319832529d129261a181a707b9252e34594ef0dfe26ac4aa866918b922b6534924d004a1eec03087332ee510065248a7707fe47dc546939f067658dc200940b0dfa061cbb58a910f92252c4568e1f192a38ac7138ccf178e02cc293868b06163dfc7c3960f1ea5252e6e48dcf198632043458a4d131619a2456c80f067612a44a58e3b1c6a334464d868b0c621c941528a4d1159252e2548603186a2f945f3852712952a4671689771c792a3e3d29250951b0b8c5f682e31a3e2a2e3018d2694ef0b8c1ff963314ee347c6938a878c062fb253bc3ff23ee0ceca0583bd239255cca16837e94930ffc5248a5b8f6a4ba2529c9550cd1292652483ff246e0b8cb198a5317da305c61c939f2c6e2f9c61a98a5186648dc3008c112f36295e2ff8c1c94a729243019236949b1e8c48589470c8e1f9c11b83a706fd2926a5c82e387fe47dc171497ba46e35943018bf08fd33fcc0e38f108b0f0eb43e487e885c70ffc2c387b525d229341718c951b8637bc8fc8bc68d071a0c13742e385c629342c38c8f04860ffc3da92e91b720d1ca8d94ed14922eda171ca4d0c620ffc2c387b523721b9c37e91c525d2540c1a3856714a617d421f8a0f2a360f7c3c7841b04aa061c8e383c314ae09bc6548c8116da311c2548441026a1c944bd902f05c6403a529c587068e0ffca8d825524c6061c2b38a4d0f621ed48e292e90bea295c6408b6d08825a3c09a96ea949b0ffc2c387b523721b9c9749503068e389c6508e431b92203c2548dfb17a610fc1f98135016639bc9fb918f030e498c669468385260a54400458787fe294c2c38e271c5a090c3858bc707e6293471587151056) (q (ReplayFast.packedGroup 6 0x3fca3f4c84f038a1fa24b7d2e90be9194e1f386528d831ed48e288070d821284974862d0be91b0600091f7100e1ed440187d324f21062296ca0f036509261de87b523721b848fb800110261a6455e838112de4ee4403852d05361b040168248957b1e3c19e852d250925be34c9541005a100234cc3bd298a0df451193ac80371ed48dc86e110261a6400d83bd298a0df4511880292cb21144b1466b98f60fcc67e46438882253c4a6891b12624fec0e492dc86a304d478981c71fe9007600e8965236d006e34c87b525d2006c8fb83511eca5f94816864321ae070c5e94643afca40b4885801b1eca190c121866b21ad190ebf2902d00363d9486b81c316d90d460008ad9142a47dc56c83511942018473543518f6a4ba48fb8a93238a2b6434c801b0c860d44bb494210c4a175420d95951f0e465c82690f515e2469a1a8c7b525d2006c34c8a93000246e48fb841d15b2190c37e86e70dca1b7c55e835110060f144b797211e1218b24b7d35924f10d46183878f0faa1f4c3f983db24f2369c25084970e420d4428887451316242c4b78abf315e14846ba4abda23e3e1c3ff82cb0f1e1f4c87a83db157a369a321c7b5238a46e437391f725d219fc5b286430ffe162c3c783da8c875da4a1086250c863dec88a82cb15d5190e32191191e8e42dc8058af183d22e8a575cf7b21d2410488a81c706ae2d6256ccad915cb50f45b64ad987ce0fb45c24ad799420f9cc3b4abd994231cc5ae8681038e45fa1a8cf7f223245dc8ad82cb06a2312a559c07f010a0c8a54fd091214e1d048574a938f6a4ba4548c5f5238929d61e283c30c92037a34cd1f714da095c1e1869894db0ef420d46dd87da1b722cccd13191e16646c94a5780c259246c94a1580c236aa508ca110c0e180c7064a1194ae30924dac7d51369277630f861d234526d6bc187fe92ff187c83d4903807600e401a8f4491cf368c6b3840719a12026203840b17e11b36a908257062a0bf2226c7d30f6a1c643509350873f32042268061073e36041a38733079e1f4c3da832907ce532c2ae86bb1b910e7e3668329073d1b360308d80873f37340008dcf1902371422687050d9a36ec3ea839f1aa51b362ff8dc2873f532c47588db119e24c42ae83e70f6a4c746e4871923ee19545d5839f100616ec6dc813508864fbc23b439f957a1f341d3841501be1a441cf8cc304b25e5235dc70b26390f3e3e983ce889b37146d886011b850f3e350973a875f349c176cd1705bf17fc68f42cf8bfe3242000c90300020b3c3188a9310222a44a8183e52c6e1c544ee87b505be1c2417683af06521ec42268b611422322c6308c870f9a12a41e7819511d658c44cb8c410ada61a418d89b5190a1aec35c987125621f547bb8808889b1ec419487090c6220442268b6716c62d6c3e68567095219ec47388c9123224d4bd392dc889b04d42268a150d9a15744bf8c43149a26d2366c95f119640047e5867f153d1136b6e892d25b90ebe6278c5316b2316462487af0ace5b4c0ca832f0f9a5ab2176c8110552194c17688ed129e0f341978cdf16e65b4c67142ed916611341768d0516f60ebc95d42ed993e40048e9867f1d462de216fc00105da0b3c3188a9310222a44a8183e52c6e277434282a90ca6340467d8cdd19fa0b7c3d7832f0f9a159c759465386525cbca65867f11da23ac4038c9f119e0e9c32946858c6220446268c5f16be31f463c8c7b06521ec43e685671d660f3a0e7c88b039d113638584a72dca34da16fd63705da540c5498a9107ca0f341978cdc80230a14858400180221fc435c89dd2a061c54b1b95a515220b3c17680010d9a1ed420f831b06420b7cb32978b1eee4a2a16fc0110cfe1b341678a93152258dc22685d52ba5004638a95a505da004416786412c6e0c7c12b89dd2a065a1454880012ed250848888a7515d62acc33594da858f0a34ab4401193ba540c38a96372b4a2a4416782ed00024a143ea86cd0ec6189495c40018c825da4a1087db00021cec1e19455082a095c58e8763271e581c3128ae501c603f456c82df14ea2acc34282c70c8644fc7b381c300210b1e7b89141058e29b2559d0e30c86436253ad0390c8640ba342c243048201240b68a6d0c8644fc7b38bd903861a145b34a6d9ee245047e381c316ad0b7e024910f216a401487e910d1f621224145816d05be4c5a366d6370e2a540c39786cd28aa4a4a527c1c31eaa3d0a51dd0c5216a0d547f946cd8e2a1b34751890385da17d4ad246cd859e58dc38a82ed0e5e5e84a108a9121ca40ec32094d7222245647b983550cd7070c5c242ed859e1904b2882ec861300bc018834485db0c2438a89dd15662774b1b8a9115260b3caec83090cfe19ac1768c830c02326a335d72f05da5dcc693444daf1a19acb978a87089919aebc68a4f08991926a86956f2ae206ca226cc952e5e347a184d5d92a060ffc184844d250a1f5495b4501810a02042f1444d87860f1420a87630a96154404395712ade06cca86978d0c0627da184c715163a1ed4aec8a932a060f944ee8e9d0faa4a141d383c3082a1d8c2a883090ffe0f1424f8086861328ec53a869115e90bb64088c95199e347c7148d651bb20aa4385850129950b3e5498a9113ba5694b1b87150f6a2bc4357930b163a0c24176866b059e5764226926709b62c84c40928b14da) (ReplayFast.packedGroup 6 0x162e1078bc7041e2d542b3858b0f66083c29693350652204438e98170faa006c20183e50f6a204c2598b9711ca495c5eb86330f9a1e0446282610d762dc45e9925f2c3a0ace26d82b32ca523964f68b97096609643c08bd70e66191490a8471045e4d023c0c8110e424e943e6956711d611648f7938b16e11a16117979a8b17083c00d84031709083e3da801b0806576429683ff0002162c3428d3d041e1e0467b48bf81ae4c8a3c0c41507861f541f28bed1a3e1e0433f87ff0bb229a406f86011a12033c29e8ea92c851e060ca82a90e0a339c4b188ed12aa19a49de8cb51a12035c39b981126451a162c587b50036100c3ea852d07fe000440992851a7a083c5f68d1f0cfe1f541f28cf7032a1e0434287d51006176c534884f9e12107a342c685208a429c7748125036602647bf81c321dd1e0628e85231a121c14259925f0f0232d452988ec841f07540d7820f0c0633ba107c20f2ef11e060ca82a912c6339a342d421165e200a2c5c01b08060ffc2c58ac30b1604d43d9871d0f6a14b43ea801b08060ffc1f28001102600946ce8aa92e0a203c2b387810cfe34d43428da5197e195403b8da70f7e263c32947bf8c660e9c44e87cd1a951e0609a87b30f6a4a143ff83a70b765ec47cb46858002285418587d500360ffc1f293cd1b4a1a14942841520311a163508da71dba352a2c5c7b50faa006c1f282490b163592309c20f03124bec089456984920aa41948c250ad2044a2c5c7b500360f943ea871d049214b41548329026a204c2c58613184a2c04667856907a6061c34284150d82033406f86550bb2389c55687fe8d830bec54c82008d0b2c043ea87b52662200c2ed8653a602107a2b4c249065204d42b44613841e062497d86128b171f541248329026a47bc2b4c8eb0aba24c446786bb1f96110c1d38237100616ec23b84370cba389a296c7d500360f943da822d16da14b41248c948a5b006c1ff8c76887f4e4422143e1864e3b72124c3290ace065458289d8845b006c2018c5c839f1f4c942401b8f6a47dc8dc800107c214b40e7856900361b0470d8e230a4e2f0c1f980b31479006e2b481cf0a5a0f84116824900361ed48dc86e70dc247dc409843f0faa1754b8287810b16194c3424781978637ac1f9977e887f1ed42b481cf0a5a0f841168249003646e437391f725d200043608bc31c1637ac71183f3016615943d98135087e365c4088329299623ac2ae96b513b21f4c710443fa4c610fc666830b20291b063da8569039e14b41f0822d0492006c8dc86e723ee090c2c58bb1279e257c2ae94cb0d0b01845cd458ba7a647e46c4949d087e09543604569839e32520e8c5652dce22fa0e7c06123ee162c6d2858b0ad20f84254852d045a006c3da91b90dfa47dc000832907ce0aa4a6588ed11de246c459888b17a602cc0ca8961237a5fd40e7969f099e3a1c3c0945b03a205b411e80f709fa1cfc58a87908b1715a4407852d07c2006c3da91b90dfa162c19494cb27a6273c47587c30faa4aac2b68bbe8b172e842b4852d045a09240008a1507e6090c8fb858b22fe535c885458b8f6a46e436f91f70cfe162c34094211b4e1b043e992190ced15a663b822d0492006c5728b6d032a4252296c24918ba092468f806107c2092400d80010a5a344467a82a917062da4b71452d87c2092400d91f7152214b415485691a1e2dfc56b96e28ad309248fb8a550552092400d873d11da23945c2452d895209243da91f719e233cc67685670f5e11045ba8ad324e6162c48c85bb2ec10f86296824900361ed48fb92e907c22ddc5af8ba90ca601845cc43e184921ed49748d0310261ed400091f723721b84124852d109e19ac2b4822d00361b9c97487bf194231e42b383e100c231ac1f496dd13b10f863c787d307c21a14635484fae0a29440a387d331051efe1f986c11b6a04d481246c187e6090c801908b036e42ca335c25729ae0f0c40345698a5a08b4124801b0f6a46e437391f725d233f46df8c7b0ca635dc6d98ba5293a10fcbf3452d84921ed4974852d19fa36cca108ba5026a19ac816452d8a5a01843da92e91b0206545d5452d84921ed48fb92e900c2340c6e48c811b0216645d581351cc90d463d791d12d1d08b611682490f6a4ba40008d3d1a0601841a8822d049247dc0c38d310b3233dcb47894f1ce61cf21a8c22d0492347a116c7b5238a4ba42fa852d045a1ed48dc86c12ae647dc97497690b76592c0c382490dfa17541a88569109e2954b4781350c861efa52ac0610b31213e65083f301663c3c09a8dfa8ad32edc3d9968f0ace2534498858108822f4a1a8c35117622ee45e18b630f661594121888886a315a41a88ca08ad30fcc0598569109d14b611687b50d8255cc97491f70a5a36cc5d28dbf239631ea296c1871b72372452a8c80845b09248fb8255005200b4116852c95d70ca44e7c3e7139d2a463da92e90c322a4255ec1250f3a2a4e9ae81b2909f342c5d88deb289636ca1a8cc5318f6321c1a884411eb91b0636087b52372213c55e82ff15252b6607d841c957f151429f8086957b1b9436f804d00a6146a507c7af0f6634c21a8c66b190e11041a8484f8f6a4ba4549964b237247dc12486c10786095c8e2920f030e006c31686e72a2a54ec3ff878f07b61fa45e38599170a2db452a8bd28fd31fa479990cd0392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c20183ff19ee006c1ff84030786190412b8b2f174249c463b401d80360e9c20183ff07ca1ed4414933b0e3a008c5d58a9117422a4c5ad8b8f16e61104194801c8047006c3da88290786100c99d82570e3a2cbc0118a9119023724681813504864022011d33b0f6a20a438e80232a96006c1e1840304ae0ffc01f859918ee33dca7f8da4807f4cec3da88290e3a008caa5878d0ac6006c2018b2f041e0ffc2cc930d141e1afc4088d311c2235a409a89d90f9e39d4462402380361ed441486df08064cec38e86e1165e0f1410783ff102629d4bb487f50ffa1e741bd80c10046178c24a849f0cea11cc81b803f073d008e00d87b510521c741ff840310261b8453a87f50f3a0dec060830907864cec59787fd0dbe1bf43738415078a0e9c10783e5000217741188ad105fa11cc81b8b7100462b3c5d48b7715d62d7a011c79d06f60304192851f02ba0d140118a390c56005c25082008a3f17743ce837b01820c9401094a5024a55c410080170c550806082820128862f1c2548ba1101e4344c42877511da4e24b7286310c1e30aa239c01b0f6a20a438e83ff0806204c3708a750fea1e741bd80c10ae62b2c5d5437b8052147a118c6df0cee19d4118921108e61a0c068837a8ae7204c3da88290dc229d43fa879d00361b7c38e86e7267610541e183a708060ffc1f2800115a20bf45698573159d2b4e00d83ff319229da568c23104e52b3e6748da71afa2b3c6bd8c6b0d0240fa565c01b26760e9c20183ff07ca00045488ad115962dd2568ca9317262e445ad8b8f16e61a04194903e95270cbc5e98b6d15262e12565cb5d170e2e7c1938a938882007253aca7515252a662038b969527006c99d8b2f2f222a4600d840314a929d63da882900364cec38e8455078a083c017815d07fe2814102933b0f6a20a438e8457093218bc107835c94af05240f581d703be3e7a529d0a70c3e42224bfc97f20c528f67208bfa8d7f0ca435f49df8bfe32524e7c0850ac11ef615285270f79246606b92b8910f0094a524775975a2dbc3488b8a8ebf326c167c2cf19291afe1978ce68cab0654b0b986c8ae7330c2038d52873f006c201839f16ed15a62ff8d9c8aaf590ca42452d81f6021a250c12515250d7650882b39852383c3068e1e841f0d7415984bd041e1f5400d840307fe00043da88130a5a2d942ea88030c5218b441384a1147a29d45029511024a06cc014965d14a914b615984bd041e006c201877514a90d76107801b07fe364c1078c170a5a0aa41ae82b3041e006c20183e50312155c35f88870aba0f4c1948d128aaf0d740c482b30a5a02cc1078df514ae0acc25e87d500360ffc3da88130baa200c1e281af1e4a420c744940f30363e740ef90528a5b083c647435d841e2eda159c20f176e0d74159820f1b7108ce11982bb0a3f009c1a242b38a3e0ca438e9817041e006c20183ff07ca0004409852d0b32323c6f780251c0a0aa40ca83d311da22cc2ab8d5f0566332418586d50ae608dc2488dfe856712cc1594557841e37bcaec8df50c06305a296d5d9041e37d4107875f1bdd147e1078ad100350d76107801b051f100c689420f8036100c10789cf1a06273c00d8403000234f4000801b080614b41078569139e1f543da8655238e294c14784410f5e149c28f80b30996246448596f706ba19fc9f48d368a3f006c20189cf17090a3e22086190aae572c30c8557088200944098b8313be341c05988110552147c1478f7516561c7c06088272aa9294e4e7801b080634c24e7c569041e14b43ea87b50caa471c52989cf152218642fa94ff17a52a464e7820f175529be15488d111665a7c534c307083d294e00d840304ae535c1e19284939f15a430c820f0faa006c20187b5102604d42fa88290dc25c1482546558ad2186410787748ad3083c00d840307fe15a432a8cf1173a1dd62fa933a8cab006c20183ff19ee175400d8655104e18a232ac7d50a5a083c3da85d51006006c2c5813508060ffc1f28001139e1de43ba8327159e2b2c5378d4923f212a405993f71a8e463c0c3818b0caa32dc5f780df019a081a4e7c7d50a5a083c3da8b650cfe175440183a70036162c1ff83e5000240fc7cb88d11236273c6bb8d991b2e490c57c8d82939f1f543da85d510060e9c00d83e516ca19fc296903f041e162c1ff8da50f7e11346d3458b80360ffc5d04569841e14b43ea801b08060ffc1f287b51026162c5b285d50cfe200c1d383c3078a273c194903f0c52209c3168025094215a45298a3d23e2606c0298abf2f0211345e94a53940a04940d980292cba2f4a2b4c329074e0aa47e588cb0aba0f4c0c38569147b081c07e8a74939f006c20183e500022e146818d3d12c3347c472c0b30e0a0aa425496d3032a253c4a9891b11664a04267969f0e7e46d22c5c52d0552083c00d84030b16239467f8b7d0bea346499d96d31a421cf44a748e58a5a083c3ea88e500362e9c3d984030f6a17d45e0933b0ace2f248e382430882222488985bb0cd52396107852d0faa006c1f287b50bea4cec12497991b79162e3ea801b08060f9400087b51a462f2c1248e1c841f006c1ff95d9041e368c10795d91c3e162c10795d90faa006c20183e50f6a092469342b38e6e497c15986fa8b17083caec8bcc841f00041078bdb041e006c1ff8ba1041e162c3c0c603178d) (ReplayFast.packedGroup 6 0xb14a06449784c24afa1eac5ff178d0c2618483d488e705540c244538d7a125c9159518889b12642b04419877a10621b1c363172d0c265cb830914da0d8e5ee8219176d0c265cb844d080e2dc41b18bdb064a0f942018b6d17be1c141548309175e59540c384d307a50c265cb8b6d055211342038b7106c62f6c382840317be0da41f289ed067a0cfc1928787103e26ec4d9891b12aa15741e9818708a62eac5e3860b2dbe0c245df8bd717a6613ca3b44538e461c1429084a71d821d0cc5884370cfe196c5e94363b0e60d8c927444d87aa2d54209c409172d0f5619d8ba0879f03fc43643b5949a154c2aa899b01be0c7c20f439f8baa18b21b2c7b327f10c2625587230c09005e02680168603126c3fa87fb06ca114c3ce42fd884a23ec482947d08bd0b7e115824e84730a3401b816f28e508ce0b8817502ee3fba118c09f014a0c02107c4df2c0d080608084992b1d0746242970d0a5d056e08e815a83232034bd7418d88823282011cd6f075a393a00ec0813065006e11986fa80030644100818d000208c416f81350046007400d83ff07ca31dc6c08d9d23f202cc40784a91b4a4fdc4f18187031628f46d38633231e32fcb2a81cf8c16361a0c8c18d0002006c1ff95d90ad2368a0c6c001041e006c1ff8d9480031ed4000934904620ca4408820105be04d43d98023003a083c0c68c91190215943818191194218c422081d10b121f0c4999285193e46ea0c8c5650f6a4d24640881113c6329c64a96b5129a5b4a0c6c7b500024d24118832905be0804011801d00360f94154818d0322073c38c89e30472370c6e686330f962a3211cc329102204d43d988e514de38a422186330f960c220e7c7b5269237244728e268323159419481350f6647e469a82fd0cfe073c6e6418d8f6a00049a482df040208c43d9820f0036100c4028e1123f236ea000c23104020b7c09a87b3041e006c20180011922201470893e11c19000616f82310402007400d83e5073e00040c88e370f9606320c8c7d313c622b4942418d85520ca43198a8d1c3d00061cf82a90402159401282310652204416f81350f660074107801b08060f942de94190c2624b449b855d127223542ff94cb07a63f2c22182390322063401c823d000223141ea86330c6a20cc46f83b50fa638a21dac7b50fb6204c40193312e0a178c0b1817d076a0e447334001803a083c00087b50fb61f0c3e78803266247942f1808102c60ed420f88df064623d416c8412873f277c64d4309846e197421b81d085bf0b7c00d83ff041e0074011820104622e843d98b6d177e2f4c2b282fd17ae1f4c942867f14d24cda17ec631065220443e5968910590b7e118801b07fe083c00e802304020b7c5d0832910221ecc1f287b50e32278c5b68bbf179a2f5c15485650b7a18cc39087cb2d6a26543be88c511d625b446a892d079a160421b865d261608dc33f83590cce0e3c5cb42df80360ffc5d08b6d04620ca440887b5269208043d98023003a083c38282a90f6a2eac5df9659178e12a416f8bd70fa6278c401928517a616ec33f89d085bf18cc39094de8493090c96c8ef3279d08c61008023041e006c20183ff07ca1ed462e8cf71a2e08c416f8d2684632e149a489611a0508b63208a5484032edc00d83ff1b26008c00e820f0036100c1ff8c8f0b3237a44f18dff0c661c846f786dd0461008e0008d6f0002285400d8403000234f4000820f1c2a000400d83e5003a0ffc20193971c0a2f6c65493e50552008c72487d313c64a145568e4280471f3c3198a8d1c550076107801b08060f9400083a7004600746b782fd1a7a2f6c3d9832f10223f2c46588d50aba38542b287cf0efa1b6450d8e2a803b008c00d801d104e0e9c107840305fa0924116830918d232442b383290f660802184cc6519220ca43d9856504031f3c10088cb1f962db2100c811118a18c43198ca10402329a116c22d04930c2401182a905fa006c1d3840307ca09246738fcb06522aba124c30900460aa417e88110036007441383a7041e100c1f2832f073e1f4c1008a0f0492345c69885650f9e18c44cb88eb07a6065468f4249865e20443da8fcb0492232c70685650f9e23143188e26873f008c197830905520bf4408801b082a0f0c1d3820f08060f943da839f0f663f2c46588d50aba0f4c0ca8e292cb2383431987cb0ef90e7e68b8d370c661a443908cb5073e349c9a48d030dba347a1cfc3cf1a120e7c3038bec879f182c68f439f8e6e22fa184c02305fa006c00e8827082a0f14107840307ca2e5c1e78b85074e0c2419782a910221ed440987b3089a2f4c5df89ed17ae2dc42b287cf0c664e9446288eb119649f41e9835916aa061c11b839e889b0cbc81f868117ad0f3e3da87d304022efc22685650f9e0f3c3188bd2889b1ebc3d98b7e879f0cbc40888c5170a1aec5e9439f8d8223a432e80cd1d2d0c2619788110616101c34891ef1d622e045de877111d50bf66478bb70046083c00d840307ca0aa46f486bf1bde50c432a82319b72576453542018f6a0802011c01b07fe008c6c942018d420f3c9ad91cf0e664d3a011c01b08060ffc67b858b040212f4011801b08060ffc1f28ac31b4a11346d387bf1b39080600d83ff1742006c1ff8403041e33dc1d383e51b2a2b0c6c08f972bb2234c6d18935167100fe73b88c48047)) (q (ReplayFast.packedGroup 6 0xc242504c6d902a4f2a632c81518c931ae45f821502e64082632c3d711b21e72001c0031cc5318666786011989317e4be8c5990e6223c45f4c4f979a2ebc3008bc6962b0e441c790668dc75a94a3f86e3162931361448ae498975144bbd4c4999360c2c6684b8197023f62621ccd91b5a101c6b84c41977e2f1c3058bae987f3844b5c8e348de347b4102463d8c7a18ec37886e930b11936326821c938f013c10189c687ab2f341ea8bbe987b4dc41f14c31abe62bca615c16d2041303601b90b0981703f49994c07a1e63e140dc90ac97ff54941024bfd822e06ca5f7c4a32a321af24cac99523492cae59590a6943b128c50e4be18f6a46e2529cc0718122fcc0ca8a5289a7134c81e4bd981da02da504ca0921ad2ea65d48b5897234b04a938b911fd92f3e78f81c31fc52f2e142827f21f522b600084048e9722b43a54bc9895200f25e1c1c7038a3c725dec16d02ce3f8a5dcc16d02e6408a595c1f31fa91fb63f68fe9165642123f6c7ed165606e478a47ed8fda3fda5d8c29d0b112eb67c390f5038641325d4cb7903862dca5d3c0e701da3c1a5d2c1c31ea52e8e0d4834100652e7eaf9841e973b00742104b5796ae43725cdd0ef16a73dfc0e190449697432c831839521792d265a98b4d169208645a54b99845e09ba004c00922392d7e0db81c521352d1e2fb8b6896672d6454f8b5f036e2cca456c0f311590b161628b46972706f40df8f649723070c7964961a0fe41ac3a0907a81d325840744b8ba1f6404c89a912720d20d5433b4b8787320e548ac4b83a0ee41a41c7906e8237200408d8366970351347c24b7f8ffa2da25bed0f322fa06ec8564b7b81fe01e20f6cb772112418c0f690e496f33d4c7c387411efd2dde5bb909d03c2415a5bbc1db26892dce5b9901a96eb060c20f4b73a09a1d048224a8da0c63ffc86590bd151a42da5b7c28924dd2da68d2914d0e8246b25b3cef714452d96c6e914e8ac3127c2b04b6381f601e2590cb2121e52cce80d874120992c8659990ac94af43bc82281b7214d07ae5ad90c283b32c8452b81d903d5181e30390f296c3412c87981b721592d7e54f8b59036e41125aec6ad010d2d6e80d81b721212d6690490c286d30da49ab48cd8f5623325abcf6b038640ca5a1c4b30be52c5627694930966126c873842b0a2127a637389e8896f13b401584b7270907060e08b151ec206e484c4b1583762c52569cad321812c7e0d7857294b32c7c52c4b3f808e41e2595c1b703863c9a583cb071f192b4e7a881c3202d199ea8d8a490ccd0c163798304932b2654569852118110cf619e8382965301fc03d85e69643295c82a4031806209ca303d09f1fd606e478c458983060f1a2b9c6070ae616247908fe4963f3c6c7b181c320552c5e14f852c962b071c79541c1a1a63ce40e0908696270a5c2964b1182e648b2579cb1115e63fea588d029038e071478c4af3ad323ce252cd0d51ffa072479d49ef8e7629624c3c98713dd29665e78a588fdf06dc57947ed837a3cd23b3c7ed0ece1fba583c1c31e092c16abd8208960708ac12a4b018dfe1e8ca7594ee835755c40d5437b86f61e7257bc16d24dd2bd649c868b0d0e148c6ee4af3917e489ca474af182fa55ea575c7ad0b8d2b960b9926a95af511414b93570f390a6e98584a30535276601b803b006a3c4a077c9d901dd27be4f78fdd02d23fba569c99517fd276607989d881df276407b80ef1e692b4601b8039006a3c32561cac3185a1a1c6154a7594ea0a14146911a959f0e441cc9124959730345f98c0b17d22f8434593368aab0e4477841f98aaa07e2561c68b18612abe0f69080955b03d402381672b7256aa14dc6c50d7a0a6cbb34a3381ea085c449889510963aac5194a7b808e29ea4b0c0f312c103a60748960930f05b44c34a9382ce5f1c10a40e981ee03a2548c24f006208a4a314a8d86aa4a3253dc04b0092419253ad103050e4572028c0510522021a50ad45d142a62aa537c1f71f9243940ef907694d708cc80f4a4d81e203d479e4a1b94f603c479e4905920a4c0249cc9391c79285619e838493df05bc0b6816520b114b6026852c8ad342447a98ea1228915562aa856903ca07847c849df93be469c241919893bf123423f91a093b3276407680f51e9d276679780f1217d266e92c91e28e971d2c7d180e51e5d2656293852317f91a0e0b78682930f05cc0b38fde9307013407c808692c350cc9e88fbc92731a1c718474d852e0a741c1474b81da039c78046c98e9a1b243a549378e021e844c349058e6a5c82436c16d10d903a60748fa891f304440f78fc291a7009c0ae48bf82da0852456c0e901de3bfa43dc17b2af521b60b8816520bd219e0b381751fc120a60258ea6889b03f42264805820215823dfc4950b4e05f42f4477d807623e23bac8130bed1dc61dc89ee871b180c1c646c189f6553c4338ec486d702541b5879c8d7f449c13e913a8d7751b405f469182fa26a2341c28d2e850bce179829104dd19de0b28391008221ec1d94667a74200ca32dc7390df502be1a180ae8cab2d4c0598be28c0f15cc0e389828c0b02cc9fd458b86520f9c99b97ed207d16260df81c11e1515ce7988ff08ad3414c84181df1f3915560ee81f983f207cc7c941f99f3607e4827455388fe13e474f451f9f7e13ec8a344d389fe13e47e942c59daa) (q (ReplayFast.packedGroup 6 0x57cc5b0400981920dbc20a80790d7a5a142fe8009230e3e142fe90f3261207a43c08c031876304c60f81b92465002696b858d03aa33ec06b90f322be46948c3930901ea05cc10e888f10e6280c83e81ff1a72239c29280090796584235ec36f00f21af42fb94a30dc51af635e836f019201e42fb8fd921e6461c0f28ef90a261b8c5aa85a52be6288c5b046bd86de032403c8cfb01aa4bb42fb86e2896f2acc00e85ea86f7261c4d3436f81920decb4284b706de4c1c2fe8c07189d0dbe1b78675830218de69c9457040912de1bd8079096e17f472c8994896f0dec03c8ea90bf2134c9848dda86f701e41bd84b7093618dca239634896f032403c837b0c6e49eca2385f7096d18de06486372be655cc1b746378bee08146278d3916c10dee1bd82090ce90dee1bd8e5915890dee06482072be634e41b7c5f718f1058e38095db298502be3da85ea80f31cec064849f0c9e02bc1b7807900020ffc2f5808106f606ba03cc36f019202bcaf9873b093e521c25e858d00f2058c0c085f72ef641f48258f8521e632c40768d1086f7040c10480d7064501e61b780af0bee1cec064849f0c9e57cc24f85eb2ae633fc3ea8103093e0824b328509316a01e21b7c49f02fa322c064817d009e4a0c14b80af2be610542fb92d71a720026bbd8f85230e43cc07681e9001102be39d80c9093e193ca4384b309ee12f4081836f015e1af4409933b1dc233bc31b871d27d217aca10801d0e6e551cc3f820706f51af6057836f103e060435e481f8192127c057810300a2032420a8b4b07ca207a35ecb61040a1e02057c36f01921cec24f948702fa02bc77085ea815f0dbc69c90f3019205f40279283052e127c2d3836f082a040c35e840516ee30f4a518207015d2dde5b0878116c24b5c0ea8f8501da002235ec17d0b52013c04a80790bd50dbe39d80c9093e193ca4384b309ee12f448384e109b617dc40988250002100c57e85eb010200740be95470e6e081c0fc86fb05de0b7c92b865d0d7a0dba5a5c205169607b45f8481f840a1cec24f864f0a3a0c1c92b8b7718761c0440f89bb12aa1d243908c3283e707cc7d340c9804a0322682c8272fed2fbe94f82dd05c23eea5bad03b1ee606f484e46bd8d7a1c6c5f740c9819234145ba4d218122337a67cc1c31eb12e965d2901a99d3187c10b4ac3a1d21b0487546a59e3a25f478f467594de2b12064c0c9093e341467c437b83da0dbe561820b8d4a43d2074c873111e4d8a064c0c90bea0dba064c0c906de03a42d485a31a0a4e1c2fb840307fe204c412837b017903a606485a91a0a1efc0be978509ea19d469c873b16b22ea45d9861f26da469a064c96119d20324682938729464bac10540c986de139c25e8d050b1a2d640f18ce316b2078c0b380470c3e528c8a491a7232603a4145848900760324936919910f212544be8e7116e53446688936299d32de44b0858d16b203bc0f18ce92ae62dcc5d48c5e8193012c423806711fe2454690400780aa212c003883910c224340648ec51f9d1a967c3904d0d4a3f6a69acf7b03864102690c42528fa118268dd04303863df268cc68f08893446447889110e631c4ab2814e9a0f059c10a4d0586de340600085f699d32d642c68ce9153e06e44b0816702223bec0a74aa182222a8267dcea90a251e561858c7680371e5400d436f86de33ec5bacb752c2533febbd87818f022d5267ed1b32ef533ee5b4836f093e33e65ba85ea99e70474a084cefa6765b2a658ccb121e533b69f386bd052a495a1b7c36f19d71ff420f436f86de00045a34ce996b2077454f47818f022f32671ce3d0436304a562cac518212a260738a8899bf03d475649f982da27e2518c62114612e8e0d38ba294d705b45354cdd901e5d72666c0ed1d49330e05381b2922f1cbc48b4a0382ce280a334c7050cd12a860b38aa0952b0a1454a486782ca527a182c6e9060912d60b68866889712d422542238e5e088a651c78d26f912e625c926481573a140554a458f5a29121c5c7a5071531f63d1943e941703dc5054b7f901e6092393c80f0e4d2c863d6924893f303b44fc4aab8e4248e22dcc7d719450dbe77b85d90b72013c555836e900b330c74a44a1a1e60774856436f8b72169c63e836f190e128420f45b998fa1f541b788050a1216e42bc937d29462c845bf480598fa1f542ec858d196e13dc39d8ef920fa288c82588b512fa04044c9880509ca21e48ca987f1226141c762919e998707740f48e8a964349dc5904cb7a0c232c60f481e320e931f677c87d514461cec2ec948318f12dfebbd8b5489431fec250438d871a5e32250c5db30350dbe20f84a106de47b4aab82048943107c0c18cb1083e128402685d901be000407e87fd168d1286250841f030631f42508b7f083d1286250966f040d1fd61049665023a00ca250c41f0306127c2f587fb0fea081c104804f0b463194bbd91871df23bdc2504cb1ac2617ac24f8b6898d7012c0228fd0801331ac825915f1dea0022645c0010bd52d9e77c8b66967f012c59f4c878dd61bd428d4c85903e1eacbe04c7dac262da235bc7b70d6e200209fc117027e0ff40d948b59f0a412c7ec88b520f9269e8af907d134e44e245ac8b512f92e06bbd8b8098f7450c8358391227531e6bbd8c4e98db03f4a0e4abd98da204c2018abc98e716a410444a18f3a) (ReplayFast.packedGroup 6 0x2002529cecb1c6d292e70f81951b4528fe68085e08ad715ac20d4a2b896a21b47fc4a2184fe0a2489040e5974e03947d7481f903e5eaa127c299049d27d6041807b0abd277651089dd13e928864ee90f08d631acc3588086845708aca1b4a1d8c3a4222177c53b0e5e55f456642c9a2fa0b248a6422f845e0bbc15d4a03950200acad949f9863657c2446c1e713f11fe6081875911191fce3fc87f30f3927d630d90ee83e342247d781f121c9137639a84dd0c9f000491b44dd93ea280c26e98052d2e0f2a26ec35d03520f5495c8af3017a01ecabd895a8397193c26e81ca94072df41ea49f58e6a368c1ea8e3f07e245f24f9c58f0902173a4f7d2a7286927664ec83f907e231ba4eccc9907da36824e7c9d9139e0fd473049d99a4a33c41f78c54939f32641f38da0938f30fc1d78243059d0b8617082dd1f7114ae2958bde934f45f487981c71f09265687981c520951b863708e4e8fcb1f945b8493997be315c5b646d18da233dc1f88d4090132f9c4048bfa922f0c2c664485f8202514240fc7ab0f521eb468747ed946e618c4e783c68fcb2d542068b968f331b445c2452b8a562eda3cbc499092610d205cc0b91ca5109e4088a208783109c6f485c10b7a381a1b4c3c106d11e2e8ff87fe8ef715442a580868e6b43cc30e91a88dd3593c95c46e1aa0a381235bcc3917f62fc410c8c168c9b132c5ee46498dca1bb43b0463b8de61e6446c83e2813b528c0609607013a145a31cc551020917465838fac8b973d2c80881c3217516d6b3a80f30c99148e6e280b319351366145828304fa43e2265cbb7174208645cb437b8dd21b842e5875a81b703f406d436f8e62603218ec70f0552174218cc47f090a4632064c4a3093e1d8a055c71706dd01e600080790bee3bda03cc0790156176c2ec831901924a2c027804d13e6292c0fc40c9863202ac2ed85d901910c6603c80091c75050e02680530a250326b32928a80f3000405580790192050c1bd831d2d0a17dc40a87d51446176c2ec928b009e013418c437b8bee01e440a87d51446050c06480ab0bb61764190928b063e0c6cb7a956f01ba013c18cca4b196e0c6218ec8152bbd050e06480790156176c2ec87db0b1a050a18cc607138d050e0ea841506424a2c1fe8051009e050c2fb837a8193000400480c9062f30d43018e2a819302ac03c80c9102a1f540048a230bee0c5ca51977b17b50c5e2fb84f703aa17641038cfb2be6521c25e8b80819317dc05585d90c9e4c2203cc001019201e405585db0bb20c84945831f13ee2aa45a28ae31456233454241ab862e0c7404340c980f202ac2ed85d906424a2c18f864880f3000400485d90bb602ac265807906320c5498081ab0a5a013c0fc89f480f336ac61a8e2b0192066c03c44cb8012381405585db0bb200241f29665260236ac7288cd719524c3c4d9855d23de35ba25bc7172f1d11de48b86e510410dbe27a876086d30efc04340ab8faa0dbc1388a23000217641f285bb096e0ff423b84d90bfa33ac3b1851d2c0e0da4bb480ab191e2edc6898db91bf61c3c8e080b3048626ec48d88b3158e133a055c52b0996320462e8a29194202ac0c38a3e89971eac9ff89bb1372246c49888cf0a4634c468184410166132a291d50b0a463722295cb6d170a2eacac48bd286d309c43db871306d254f435b44d986de25c467587630aa21362291c135048616143bd844289b3176458c8a9a88ef1f541388a231c122f7c6a09377195a13642fe8dd308ee542cb03988089b338fc4b88de70c0238ba25bc8ad077a107a23bcdd31c125da45768e4686df0dbc000800907ca16ec7288e051b9e2f6c3d5870d103626e44d98931129238acb6985671b5616141fe93e488170c9c7cb436f800200241f285bb1ca238143d5836f07fa4f9469e8ca9238226e449888cf08ee161421b877b06be08dc2da871b27bd0dbe00080091ca238145ed83e51b56397465482a9261e26cc2ae89631add0da603a87b7152e0da49b240c99b5630d42058cd680f339446d58e0512ea32a2004c0c900121cec20a8e9b00f218e431d873b1d265b84774861f127101e639d8e9b093e1e2c3cb85eb02fa12dc766830480232f3c83140098022002403c80c9060e1cec000840307fe12dc1b7933b19da4fa49848e3d043624e46f88d8b1a1a4cdc644436f9026209c2fa84b32a8e1f9214dccf9204506d67bf8ee71dd643bc822915b153a4462008c00900f20324000840328420044984836f176500462fa800900024e1c0da80c9104e204c39d84b72a8e528c17a9247104a100ca10841500f213644ec92370536619498592890e6a29342958523175e187c9608fff217a432c85b90f52c0225fc0248b8715ea004239ad1a71efe43bc82281c313dd0a6e064873b09462874b0693b50fae19742d08ad6836b17d40048827104a100ca1080c907fe000403c83070e7606d442f81af0e6a1fb414d84e72f0a05f440f47ed8fda3964671852315951fb65958ac48e6b002420194210e76032400084b7102601e46cf87350b4e48dc74681f916aa4b0430f87ec90bf08241038c730b462af20dac009104e2094201942100024e1c39d80c9096e0ffc40980792c2628740be87d70e6a61fc10481b5103f07e45aa8ce314a6148c3f646e3ab7e217c92946bd809a2d8a1b7c36f2ef5149630f8b5286df)))) (q (q (ReplayFast.packedGroup 6 0x258c36c82a91632323a19bc3f11b72320441182a92c550cd61f88d5f1aa631a4411841f055202cc4dd83071166596a156c3f1066a24141568cc90f562c1c41142ad8556101c156433587e21c040ea8cbb14fe2a0c6af82ab0f56159441189b9136624c449d89490aba35940ca968f007a0f4c6a984b1095e1dcc19a83370a7220d431688750b7616142c08d2d086e167c22c930322ce528c27a46658c5a201caf6841e8b8b1ccc3e997210836107417f83c50ff621ec2ee86bc8aeb1eac3d08d9084b326ec93f87210d0e5c6c332825908b223021e8c56516190dbe95485ce855b0fc42b6819508b60f420c8c19104ea1de494781cf137e06541f8924f063661ccc30840507760db404a836f0b8a358c6dd8c911c220cbc2ba82a9055917160ca856d0c1636c464185c52d1926fe6b2924f30e610141de8e2d043237ba1b7c7310e265f44ae097bb06de0134358494b877a10123bcc94b251d1dbe3bb876f0ef226042f7494b9296073e6ce81cf1b29252e1f8894b1bae38340ca8d63065e1b3c6f4494b9296182c1f889051ac9252e6ec8cc5032a252c4b58d56929706541f888ef250225444df894b1ba92c3640883290f66510256bcdd129aa36e255ec219197528c61948a3093b3379476f8dd4832306444ec8e151c3236546eb8e132b5e0fc470684ab0c66530c4dd9879192127664ec8ad6956338246a0937708162ac42c249d983222af44ec8b0d0c1638a43e586330c1637bc58c832f1ac92c361f88dd90ada0654a61845b136625242f786db12c6355a0c8c1911b2a38340ca8dd7095638641f88e150e0200f46f44191832209d2583c32f0f9e0fc44d98ae90aba47bc6674ae9936625244dc880d0ada5af256bcde70c1638ba0c8c19113b3361c3058d9c832306444ec8ae915ad2af655e8de295d30864a7c82191ba92b5e6f2860b1c590d264a387a70dfe1a2c1a492aa957b182c7154a919a1237546f18de50e02294e2b281350b7e3212518c1352fb124166f78ae9199d1ea6202841a8dd3182c6844191a86227640c886e913c60ef436b46e98f9e1f4c3748095077a200420f867f060e36bc408832f1bce391c7288e090c621bfc39187450f5e5ea2374cdaf0dd20fa46a046e98f9e20441978e471a82382431887b1118a232cafd84428323276437486d714620642374c7d3012a29b41de93b9268e0f944f1841f1002177c7c78905060e19fc3748d870f522d144dd89552e0e36aa3d4c7ab0f523632374c7cf065e294c37487230e8a26248df883d23de5afc664419193b21b5c0c846e99c0a1ba47214a53865e46046ef4a318c16378c3808d870f9e0cbc0ca91810a4634c20c8ce2f1c561f3c6ce87011a3e389c318819093b335943058d568dd318c458c46d78fa61edc9ad86a10922278c9a38299152118d6b3b89b1044515be31a856f132d160e399967a89e71e3c401427587aa276403089d909e625cc4ec8e0f04ea13cc37481a9034e061c70f8e3f19360fe438784bd161a075471d94c3160e182c4dd89b309662b5c45988bd12aa252452386db0da60b4c3a48745015a1474246852f0cfe497c48f91c319a2217471a8a532b021a2c39982e91c7a0964b3d44f39c7e326c38782751c1e27646938e1f0ada182c6ed858309e61ba471d45838db2359c3e7918289e712cc71f8c9b0e1e4cfc4dd88b307f22b5cb2d92d9015238d438d85f71bea13cc21b93548a471eb41fb881b230626cc36b96c084eb27640308e3f19360fe429185831b8a383c4ec827503aa387c2fc8a311a4e0ff455e897294631c3439d843d0c1626ec95c891b0e5e17249fd809d0a3a10dc7c08a31164d160e4ec806113b217e42918e3b25722b5c2c146e98bee1ba25bbc68b27c52dd68bd859320e52d8e246967893b3193c4ec4b5386521e9c4c0c81113012d2e2b6986c935b1c5c75789ad044527666d18e3f1c1e0fc44ec8d67065e1f3c91b8df50aca267c8c088e71c6a2d1e398831b2afd2d16968881b0e1e3282595c687126d06463d681909553035c43d49d993b2368c71d8d67065e292c5544b19901a1eac2b2939b2d7d2c1e3058dda960b02cc7964af5aa4e4b1213ac2750bc12bb6b37977a832f07240cb4ae38f9e0cbc4cb4ad7860e21046244acba05a435c0db909a958f4904861482387e21c044114abd8a46592c7b045c592a2171254fd281137e530a446c88d1ec92a762fe8c4a932b2e94861463d932a45f2282ca9f16b206e45bc4275acca2a7428287f70fe2128c3fe829f08362b2c18d875904e21abc35387550e9e4a2c0be8205297e09d431e81252d9e0f2c1ec83d729ae08d49e4475f960a081a282ca9d2cca000495c8acb063609c49338ac702fa060c0c082050412106c3af8757157a239c31d83d90a092af655e83d48ebf599454e92b915962b1c9338001030617f420d817d06f208140c080830642030c39782710c7a1bb42888ad707960f541d7875f1bea542c6e24ad7880a06cc50280952ac20492565d2b9153a2b5c95c8a9d1596081c06b8ab30bc52b5e0be97c900392b2e95c8a9d15e25f244ad850106452b1e18f928315352a76675841f03060f0c43d80170ec6000454e4abda81e17f481b487b840e21ec1044aa99c7e530c4d9855d07a60aa464d4a9d968e38ea54dc72f02861bb46d487648ddb1b94376875a950b528c5ba4a818f1e) (q (ReplayFast.packedGroup 6 0x1c0440c89b9128e26ec4aa87c702f61f9c3348c5d075a31a20bdc7250f421c0440c89b9119e26ec4aa88bd116626cc2b687c70d2e1a54345817b07f20a9418582d30daa610c3a480ad0a5e248c48f88a110ba23d4ac082eb05d2103c1c783972a7e148c0de835a82f7233c2b687c70f42203462e8a29144a31a41fb8327075a148c198856f065a0d640c9824681371c04182828f1a3d01de380880d09ee38b42b68cd90e4a34fc59b8b3b02f635c465583f718b61f3c19382a50616058c4dd89b913660cc4291856f247a22cc0c9818f091a6114bad88372a5500fe03b8d2f007d01de05f809b273e026c03b803e88d31e84a5a407780ee182c68b8c91238226cc4a484692cb237a2234c4ab0bde061c1038205294647b457a41cfa38210f46404077901e34246eb81cf19061eb42b691c1137201dc6f287c71a12320c8e089b90e1e15b44078d57064e0eb47a483b58a46291474840779a12355c3e78327274a4aac6f080771bbd028e1fb83f918a1026e05f8469007e02fc13a8025101e205436b83b51a2e375c6658c9109561c3c8e082a5137626cc7b78cdd013625243bb8e131c2217bc39687132fa2061c0518206876b1ba430587ad0ada203c64191c1137224c41da8de52bba37521dacac9076a355c3e78327274a4aac6f094e51bbd1b5e40786d71a2e375c6658e1507ee1eb42558701103626ec4d988b3129220d416989c10eee3a440dc85ee8daf203c2b6860b0dad24164de91c1267e1c0465446d79a12378c1fb8701267e26e45488d090f5a355c3e78327274a4aac6f086d71bbd239611b972a918326f43d6933f0d96232201fc03f1c5d0e963d983f3074900fe05f803f08d34da41fe83cb083a0eec8f9875e807f09d405f8d1f0f5a38344068d650f9e0c9c43d89b308d2333c8c58def2862051409a803e90f74e7468f44699c1a359468f83270f9e37644dd89b924fe233c2348e291bde50c4b9191811c5a1b5c71348358c1632422dfcd4107e632b211ed4c3137622cc18582d30daa058c056823d2cf1101e21b90ce860b0fe41fb8c52851f38bc5298dee839f379c62b8c8282f734fc3d68e52817f0a3c0e780bf04ea4c546ca8d811b3a364c2b68c77000205ec6d68cbf054a0c142038dab19ee61c409a83f3060e3b44bd2969e860b00046d685bf2d5e36946bc8cf7308a04d445889311da105ee39b80d710265954be4875f060a2bc408e817b0c52341420d428f839e02fc14782748dbb0aa4b4f88af129215744cc413189521b741f68130851f1de40009315051e150cc3896370c5a0c1c2dd942f287a20d42b3887b2da6253c4a688b31262161409a96ed18b920d6a1781951a2636e47038de906522d2c2b687c713010a3e0008779051e20d47278e15080e1f1c7bc8d3c906b4c540008779106a086443d82ad18d121ee0008ad6906b32ac1568dd0851f1de498a8001032a1dbc6dc8e071bd2323c0618b4b01661f1c2b683ed16a60a3c7b247798002116c6f7476f96524ca23b4c62905575deca8b8c06839f0aac0e742d38e0a0c2c15282d2855702fc00082aa880f58dc37042ab93b20aaca7d8219080e358a36cc68b16011ab62c2859f8fc23f2a22dd5131c5910fe1f483290f662602203c60b1ac90e963188243087d0ab61f688e4855759847164231a6725c2a098c7690edd02fe09880bf1b5d064686b8f650372426a05fc131032209d411880be832f619c0cb8a08853f025415642779e7e1d7a05fc0bf026202e20a1ce531c9a1a1c72840bf84ea0644098859f0286151429c85fb255e35cc66d8e4d05564ab413080bf256644e205fc5df053e0e940a0802d004e09dc84790bb037202fc7a543a596fa181c1f2940f2c720e9214fd49110be515c13b85ca828709d40c881310b3e35cc66d862b0bf6116c31685dd0286101c36c80df14721ab43bc829f0cfe10841f291ef11da49fc7768e4c8ef31ea404a880129461e3c3bc8bff0e991de62828e508d5b1ab428946d9819e590c356c0430405101e203862d0bba050c0c38a0512d6615c476930322ce590c45e871f018a037c534942888cf1ccc23386ab2e6109a63e986ad04d255622cfc7330fa65c842cf85450a7214fc06f85fb1ae618a466d94430d5a20043cf809508360f948f788eb1262233c70c94311561167e39987d32e4218ac31685fb0bba0ce406f8a390d5a200404a87a884631cdcb4380d72caa5f240c39491140a04743fa823130120c1c20d83e51ae6374c2cf8cac89eb088c75795e31362528c4f4445b8e5e0ce438b854302863cfca569266826306440988275066f150cb5883370bf50da62a1862d02863cfc8ff8a9a866f088cb288eaf29ca528c5844131826236ac6b78e1507e238ac0ca856d08b60cbc1e982a919510cd69bd92ff04f50ab61b48802826309d40c882ad1b2a364c19a9687197e0cdc29c84f7097a1eac380881b137224c44dd895511661c942b28aa7154618b42dd85810b0a04c463b82a5061619a436a8749050e1224bad9678866b0cdc6c08d930f561c0440d89b312920cd4b2a81872d1e367219acd930f561c0440d89bb1166360419a8cbe866f0fe463b4335b08631da156c3f1055a358c6f48823136615748f78ccb2caa289c64842ad855a5a1cb2a97c9030e55ec0bd833509ea0cda2cfc2a912ca5a7a27ac7cf065e0fc49f989b30aba) (ReplayFast.packedGroup 6 0x4a430c83af025218646488e1700c2073c3d38d9506520aa4706819507a623ac49883c11bd259648ed41cb80ea04a430c83c10395091e23f8530836b01d40948619048e0ebc09485ff0252018450f85c10c32367440885e1036a37ba123c12900ea186450f85c1039508f648b8c8e839f50f417141cb8bc21a7a0daceef146101d60128001036a09c403a853b0e2e4f7427a4075837a01d470c8d171c1a32446dd81cf0e1e12a405989bb193e246c45984cf09a2147421b8a97047a384203ac1bd02520bb40e585ff1b3a38bc64a8dc30552073c03a8a008397072c84b423d84864f8cb1f82cc8397073c4dd88b30bfe32546e180a300ea46f416682a5060e21046674075846e090c03a8e26836b00040de8129004a18640da8247047a386468b8e0d15de324470a91c1137626cc45989550aba096466581cb1b2a0ca42bd41cb8e6e12cc931884114ca4c7c9bc83150f362e8c8d8846d08ce5b440e59730847b00042ff8e2f192a08f468f4247896600040de8129004a186420282471c32345c6488e15238226ec459895504b2332c53293792a421c6c70882430bee447212cd6250daa19a44728e10848f04a42ff8001025238bc64a8d1f1c1a08f68e089b912622ce46f741b5800206f409486190bf208f40da85ff1c56370c05185271ec2581c8ba40a3814632520dac129000208f40da8404847b386468b8e0d192238546dd8701039e02cc29389bb12365c7a0dec5bf18ae0fdc62e41b58252186400085f9036a2104b428c071f325dea0dac3e5025217fc6678c951c561ef46e141979c4a47e46e0418fad0a2e42060c16d043901fe06080c32c0e5a14bd0802b005201fc03e87630e5a5974361412f80fe02f2094c0bf04ea04a413a8077025e02fa0bdce051b9e0d4472141439f322bca097c00107fe2734c0294ed0ede065a03bc275017e00fc03b8129acca0ff4524936905720adc0198a6d0df21bcc37786e7067625cc9cf88150a6e04a43ec91f5055e10bc2198fcd0a2257fc2a1853f0d8904a6b32846d0cfa19e428d85110f1a033caf6843528e2105c1dd882e813b1cbca518eaf0139028e0598dc2813718cc394836080ef00fc05f827500ee0cdc0948e531a8235cc1d6812f23162104b4387370136028cbe48dd3013a32b40a1862d301202ccaf58f56825f336c6a081291ca635cc1d683371ca238643e38e2f0b7e32b4185812f1da63b0c20a8eb4825f0eb4193889d1c1104a670c8e2f0ada599431d8815066e32b472887050252035c42096872caa026c55480a304ee0c1c6e981871c9a201c28e968d0e4219fc6958746825335046b983271c321f3c6568e2f0ada4b5c66d830b025e393431981290b7638249bb87b3253904a6b328128825f35046b983271c321f3c3e985c51c124ddc1d28e470f6e278cb82969082530bfc332407784ea00fc19b80768147595457897c880ef06d401f80bf079209d40ea80771c2a063c70b8d171ac61c0462d83ad07ee1f2419389b91642236c4a3812f026a04a4b7885870d2a17347da89450742028c47b841080ef06d401f81bd1a7e34f43d087c700ee52d40bd82591a6d06f611e856d036a20341fb939d136606f47278d6f075a1f1c1938f4d0d960ed20dec7ad047a15b40da803f04ea1c0403b81bd02f65a1cb2a81870a4627246a94077807e01dc05f423d836a02fc01f8e2b1c1a347c716887b1aca1eb41d689b9128e5c2c7148077813601da0dac275007e06d41b4832108ed06d611e80bf04ea00fc12381b51c26385468b8d630c66316c3e68327137219ec6f441b5847a099469e81b50f56344a0dad4b5137626cc4aa89490369099611e856d04ea02fc01f8247101a1eb49ce8905137626e44a88955036a35bc4538e48836b09d401f9665036a14742a285390a7e037c061841f060e1b24a138625055506d63ed8275017e00fc12382d12cca13dc0ea8f3f0c5a18ac3af85dd284217ec06a80cf097a037c043841f04f20a4414b830725da06d45c88af5149a07fc523898717161b4c0248b632479091e12385392c0e17ec3b442478e66599479f862d0c56051c3af85fb01aa033ca51930314722e442368269034e00ca11ece2b017e09d443d89bb116626e468f83f71c1a00fc6b2823d199e035c420809b04ee0c1c714851d0e42058a11ec8cf12621c943d683f70e022bec57f84f71bde50c464a813526aa102c2c29845090e0eac11e41bd8f961f1c7254193908610f20bdc0bf09ee064c0bd8cb51a7e34dc67384971a7905ee9ce89bb24fe05ec70a8ccb1ac6385cbff8e1282f74e744dc87ad101a15b40bd8cd5114e32ea0bdc56d273a26e43d6880d03aa05ecb5a81bc82f70f241938d6f02f635c20dec3c903aa39240bd8e4a832738ac7168e291a3e333c390868707ee24dc1858c94831f1e843d68d14815b1f3cb1d40a38e02028c3d0881b1372233c0568d172e4637a2056c7250e02028c3d0881b137224c44dd8955116613dc5388a7319c2318cb12984506160b4c36a86691ac2353c3a480a9015a0a1c34a85390e365dc4b3c84071ab1026eb32918b01ae2994b2a826d03521fd4236899a80ef1c0432f880d007e13dc05f83c903aa01dc3d087c7013615b440c89b91366233c46d894702f6290465a8cbb0b0e0c9cb91852306625bc41d685c30ade064c0c788f90d2e09941d1417b8f42))) (q (ReplayFast.packedGroup 6 0x121c8d543a1a5ce46a487991a507423a0a1f9ce391be6325c6918e33097d0e6696d87630c921c5c3f98a1909d50d1620a8558862b483c2ac42e3b0c6030a168c3f327ed065e68e8ded032e324a0d5c7310356522a15dc7c908650a6e07e88a284e734d48744259acde4c4cb2542338faa17549ed41d18faa1ed45f08079100506ee1cc9126836b06d4c2f9088836b06ec0e38f2c8333432c84981b91eb104ee07a95b8818f031caf9829b2195031e91790ca80b711442ac401b930a482c4034007883e006c01f858d0332186409d8813000207447cc856f2be60ffcb32977b117617c4412882729222814b08965d15a2031c00385d30bae1894980960d14ee016c0ab960b0b464a5202dcb9b143607544c38379041252fc15d92470a5a13dc287827914f6277c41c967910e602cc3524007803604ec000841f033207447cc803f0ade0ffcaf9977b2922584406385f1140a2094413965d08aa22ecb3288130c32075431684730416055c0ff81b3068a022402d8006818f5b8473c863e800f0154784823315a2163400382d9062a4c046cf847b04e609645d38d1b1a6a06d4212888f1126243442e884b08c2031c171898c84b316fc98c8e4e800f040c1198c4315660c8c98c988f04f22e9c68d8d3509ee001a105ca052cca0de410485b105a21424249843083a31bc45c88b610be25a120dfcb5f037e422209dc1990c32107c00d803f03aa09647cc856f2be65994bbd846f0baa174c2eb8625080a4c045cd83d707b2069c0d485fb097a286c2e181ff2c1604ec2d18c6509a61f04320844b041651242e28d1b03a234d22e2d0eb03a243a2105c0551436277c105852f124624a444c81b521963ffc51786828b87286cb3281d5130e0824a5f92470a5a2c5c27b8279052e2e2c5688235009259e4019846b13bd11beb328f990c5a11cc08187a9102a0f5c1ec88d9034e06a42fd85390a921354270920100a24c0437d8297046a1ce43eb846f2a3d15beaf985598b82282212cc41f0de215620ccc01b007e15bc0cc841b173e5dec2db85f70002170c01f841f0ade066412c841b173e5dec2db804f02aa17dc0009237104a27747848531263217d487a949109b65c44b0897f921d2297c85b45318c3a14c22dfd7f91bfa43d212cc56f0b7e5dec2e08a090b6e00fc00d856f0b7e170450482090af6066491b82590b870024370425984b227722e0cbc31e7a07247ff45bf807e107c2b795f303332e445b08d012946043c91b819906f515be8f68f99040915665c888dd040d14c67c181c3208d14560dd8fec8a1b412c85681bf22f9119628a914888231e5465f437b93ba043c39a41998b1a07541018a5702ae055409d861f2f0a0662111c62d021e18a20dacbb9043906668448ac31f5d06167d788652179029e0cc81b4803715bc00d841b007e2e7c20f831f009e0554945818504460ffc38a91ed02ae52440d99611014e10442e0877b09de126c4ee4223a3da16fa0c2c31f0a61006e20f831b063e11942b7803f08360824b328379297e0ffc7cc81850036088c2a1946880371cbc0008715102616942d0849513ae1434238837b138a006c36187bb0f39088e232803f083e0c6ca5f8715316a088c97a42ff98ce31d462286c7194906162d8818505fd12d63b1875d0e5e1562232c56f007e119425a80530b4a168424a841f063e0c6c190928b057a606420d82090e5e1424286840506f610bc63287130f8112d620f831b064212d4bc596b1044617ea25ac41f0ade0c8418d84652a2e52fc1118a9c88cb15bc01f85b11f320614029841f063652fc232928a8823106c1ff841f0636349c47384b50822293c80e45c18bea5dea2dfc5f72ef5001e23e80068b7317c4c2845878baa43822bdc07921c115be10394a30abf1bc45c8454583724c62298c04f28de51a228ad1471f7e4514360909089eb1b9c77244ed8e5e49a43b044b5800238f469383ad1acd125e85481b91f0511de0a3814500f6568a23acacf162a41b2236cc6119a105be0b78173185505be864816f1ff5119e3ea826c888f20543c482ea886b0ae42dc44338f8a35aa218c7d708e910be40a977682d712d40b544119a4e239c51d440f8a2a32ba001c0030439074621281d0880f13b4b4194a32d250f063bf87850b650ed627f9434875716c402987d7294250aa12cc0fd03fe09621d1c71d2c950e86245847f23350e5e2d292988007011c447889310e6000c425425984b216c21c7c0fd04b10da69cc858882d721b4515816b1fb90cdea518208865b1f8cba742e9840e055cb3282350fea4b8c21a85ad2cca0bec11a87f523ba11bc218865a846729ac11982e8860b4aa434d42ff88ca14b2176c9d91b0d0966284825885d7026416842e9a18e05bc0b98ff885233c0c1488faa85c70a141438fc085a7122c297929704d10b46a48942b02ae06ca15ec5db0bb2021a157c6ab16b90a460e18f8a851f01bc03683c6836b34ec0da8e4e8333393c1478199273a26e44d988cf0aba5edc6c797231a9106660cc8e02851f32f46638219197109de245844684db051c0a2942102a509a624585ce84cb546ca4842598926157a0e7c1830bc5072e121870b05a901d63e28f78807f00fc30c8075257100fe05f806100ea0af401f41638616058a0dad39319ea32cc67291ef1dc65002094c7a70b0d01d603a81b50396) (q (ReplayFast.packedGroup 6 0x54c15a82b70869157e4c792288ab71dc419145318c1e3792294c3b907764ac2225c3b907762afa155c2ab17b509965b691c11709070e40e94c31c0106a60e18f68834f001c4b9809507fa0b0491081a704ca06a422545158e2e4f72229cd931baa06542558723236a323a225c03f25c64644373844b08a6470a287c9b9119e5c8c6b245098c1e3752279d3bf1c4d13ae3d087ab1c0d1366a5a94b10f56342a25ac18b17d9125e2188b5488eb1b9c377875a8263065409841f388b630ea0a2c1f30fd1020e0a28147005e020a237ce2b0c1a3852041c083089d11b61fe921288c30ff4536403faa3600fa22dc3f917c909de3d094b51372251c4dd89550e02409c95f8aab2d2a5c2c024827d0a5209da118c2310f8a10ba13bc17704ed11560c58a3c888f0c9cb9a44338c3201da218cbbf0c1a2f1a217c7212ff5101ea6184072969104e5f68c1717e230ec1d683f7026a0c9c3808b20881f063c599440787e215d21d6cbed18720eb45f844019aae5c8c68441f383d207f40f942aba96a1eac3d08bb483e70aac7d241bf837e10040f99082880307740f38f9c87e7104c5d043d78f0e13ca0efc16703bd0a461488a5086f714e420342ef8b0e15ea119c2ef0ec507460db98a081cb059c1bd40cb84660742054c0a901c9011602280ca878f1ec44ea43c182ea2b7a1d5c80d0af90e6658186cc872317c44e9437b83c2285a1b4c7af14b909562008254868b30c45be433d81e6313219bc51d12fd0c56384864285fb122417e43138f5e2222188c103093e06c2175c3e305d50bee1f78ada85f3127c312948685d70e0c20240798baa01e2174c3bd139d077e0ef821c85c75a5c40142e187da1b7216fc02100da0502155cf8903923bfa148c17f077239f2137d45d067a09ba147d1b31721091e27d824684e7427487281b91ee50966a0a886684af1d3cc4d424f88ea461a111c31f0ef506ee5c183910375082e19086ef0dce4a2c358875b09325f0a0f8c49721e1079626d85fc83b7288435f41bf83e207940ed8fa082af2fc43e48c38827b04f40ab8aaf20b506460ca8bf6830b44d45c3907682d72b2c0df85151ffd055e0f081db20a104f6866907103ae4252077c4e31099033e3b1872d0d85015602a8bf6818306d40c840a78caa3002044c1af172101560ca8c2080a70b7c91f8256807f199c0d48032800f022402982ab007e014c0038055294609641034089800e014c01f80011762022431281830be2029ca109455078e1d8c5d4829911d2507a053c00105c502260038053007e01560008368807f00fc02a846700a6175403c863d00aa00fc02985d50bed01560298055014e0aaa02ac0a700a6001c5d880550c4a0224528861903060754a2a83c704f20a642fd84bd0abe07fc5d480ef132a2eb45cd848d0a6a249c4618313265e2ef44a040a7a94602260298089055602241038187000e014c0c1803f078e0a645d880550ba6618c9089455051e29443128763175210741048c731d520bec1f285a3014e06a41ec8c6507ae17ec3e0823508961fd2044c00730c64bac103405580a60da40034053800e00fc067862d0c5201541e280010786014c027808880a716c40298089a40217ea02ac00705d6483c111834505d601540ff80cf0c5a00fc20e808907fe082a044c05505d6107406781ff007e18b42d885090926027c4eb83c101fa18a4135855b09c2082c1ec83ab08a6015401f82eb03fe16c4067862d013e275c31480fd0a12124c003920f083a09ac2ad84e109aa2f54105842f05f20f641d584db07821864111858d03aa473ca84816b132a09cc26c8bad0912030404485be8183393c4ca8489193a4cbc044cbcf01e6000a02ac007007e015414e97fd041101560678629027a17c431682eb007e10741ff9491000e093c4129863051e08240aa8ab9104e195c5028acd078e09e40ab81b30112526417d83e50c32483c11183a703aa015445d899517de03046218a7719a643b420740c18e9626540c2843102ea030209ec007007e0a3c06786290c5a0bac104815529320f1c14e8299083a0c5440a81a911b20f641eb813d0bf6136c27084d505d104f62f280ce81830a447b682e1027a0c4404588c31e2e3cdc44b80c0862b001c104803f02aa0f1c14e84050839033e00382eb241e00fc1118315009a07fc1e085b1066e1f541e28001078626d42d987ff0bee021c2968577206e033c0668ad30cde11b416e85ca866f0bac003920f04465dec1758007241e088c2ac85b7007e0bac18a81ff246e082c4ee4315800e0bac90782232ef60c542db8337115a0c56175800704460c5219bc00705d6483c111977b000e00fcc3182eb241e088c1048155078e0214150829d066e0dec3f684b50e2a17e21bdc007044600fc175920f041205541e3829d29320bec20e829906f60ffc1cc92368743116c6ce4399917614c49978a7686f7001c01f820902aa0f1c150829904460bac907829d29320cdc26d84e109aa10741478405102a06a446c83d907ae10bc174872f05f626545f7846c866f27745d487631c750bae2af82238446528c01f8007074e0dec10392eb2be6592cb37806b01c6618c3ed87d50002340422382eb11b20cdc20e946707320e842d587f314262da41f943a1807e001c2c681d521e65df40b683a088632b443a5899504e62fbc26c93170912) (ReplayFast.packedGroup 6 0x20344ad80df0836107c1f29247162e206c2c184471371052e03f85d5272a13cc13685df0bba052c28741f393c630ca0a5c14b1bde136460b414b8e0216ec40687ab2cb2052c60e8b550f9e07cc5f68135064e161449a88c083e72d543808815102e0ff49cf85b703e62f945f382371036588436a414b8b761064a1084972cb21eac0a58d17026a5f0499f414b8f9e052c3068d1f026a399c8c14419902a0ff420c85b72b9e0a5ca2b852d03f1143e03f85d517e2133c6b244f3887e01fc2ea881709e610cc5ed44f3887e01fc2ea84099c2a30d43068e2a85f7133cb9c84d908120bea26cc60d1bd10bee3d5832f0c1a0bec64844cf8c1a358a233cb7115322e82184d0e503c641da136c07f0bbe17742ea881708ce133c219826d0ebe03ec29680df0f520c2431b874c84db205c129826c899f01fc2ef85dd08ce4c042ea84d90fca09b426783e514d9136603f85df0bba119c98085d5272a13640d781ed1011136603f85d5272a06bc0f68c2508aa2f9460b897517f5133e40b879904d9119e40b841d1296107a21fc07f0bbe1774312928b19d61d921d1cc251bde359464a88cd1b390aae06b8187040d06d60da8cd88537066c3d5832907d6206c01e89b30db64f520b1c72502c509565f3860f198901fe233807f087e193203fc07f000e000cb1b807f099e000c2f88619017e001c3169607080609542b98d3904063d7c2d84255800e35e42018619017e4f5c316949104aa0e8c20e82ab0536623c69c8493243e0e121d1c3a32d2e2e74a2b44cf80fe000cb268006887f000400143a185521ee2168c00117c501fe00183a108ce01fc5e380030742119c03f85f100022d24b1b8ba103362eac5db8b8516da0ca41f398a880ff17c403f87151b3a37bc7208c9501460fb415487b927ae347a03fc5f105a2305c22a807f18050b4626785f105a2360464082a90ace203cb1b8001285e340c6e881350c460ca47bc93e111d64f643e18dc92c323732168c4cf031617c403fd68f129a24c42b39637000250bc03f81350b0a0b444a688cf18ee32ac2cf843e80ff0004b1b968f129e246c2548c5d01661c44939860500fe34c2267c5f11b2636e438a8c8f2c6e04c41f682a905c21664689871f0c460c1c3dd88ed0ec2147441f446780c2000a03fc71523ee1eec23383e500fe3ca42bf93f688cf492cb14965c85a302cc16843a382d60e8c2ac43a1800617c4316806108ce0e84239c0011d1d0e861d081af186a38147158dab03165a3c4a9928108e6100c69e8ca90552188a239d607018106460c581908743000423983a11bdd11ce38181af0a3a000422a84a908e6581c0608403285e13642b3968f129e253448d8931119e133c0598c7718ba3de409a86ac89b32c1464744738002381c6d682ad1955016e02d816a88cf00045d58bdd16aa2f1c5ed8bb71742066cbb6968112a62f4c94091f71af20f945c293eb16d90abe0c5819517e906d66648abd197d000e0da80031c5d09ae10c8c68836b18b413581b484db2efc5db8b97133e2e820dac003178e18b4001826d0bf6135427084e3036a136c1578e2b1a3e38b46f7850f09b10abe29c851d14c238ac6ec8e2d0e021c8ca5a89bb12aa1d0c33f868b09e506d65e3854f0a9206d400384670a722e4415781ae88974cb420f429b8b620a6c10442ab8a7e112cbe481550ca509b6001862d0c3217ec29c8bc7017301dcae940118172004212bc41507b502e60fd88ba8007000c5ef80030c5a17ec26d85390a9e152427080b91882095c2a681d50a72147430c89e713d62edc5d782ab17b62f744dd87010e4625543a187490cfe4db434b868b0d2a1f5c5e993bf2e22196413697412ff2480443882991771095e9db846701be11cc427880683330ff420e40b996aa01a63078bae800718b400185fb0a7201a430c8199000e01dc9e280b880d318b42fd854d0a72000c30c80690333066461d4025804a095a029c02500a50e5e012839686d700941b5411b804a046a2dfc0250d750c0601283008b6f009434c44cd804a13322d9c02526f1036e01280da8b0f0094651457d804a2bf22bdc025144515d60128e8c8abf0094c0d4509804a4f22236c0252bdd0dd6012837488a70094af14435804a47d2203c0252a8d0496012812486cf00941b34401804a543a14fc025242d0a4601294a8850b0094a0941c3804a26720d3c0250df506663078de680d3001c03b93c5034d000e31685fb09c615342a4854f0a72136c30c80690a9a15242a785390a3a1864001800700ee02549e282ed0dc21c8c3808199080e26ec4d98955129215743a1867f0d16114cb8897251b4906667038dad1ae20fc40ca832f0d9d000e30c81af08aa0a7c00186d10385000eae9858d018242248548f2d172242841bb817501da34e41488487211a07b482b8199050a000a14fc45501be0a7c36895d30faa200c3cf87b71f1e206c4d989490aba100430796a9182d10066ea8d871a12599c36d8622853f4edcae9406989c6138426a8068836b1f5414f406980d2001c03b93b7034d01a6ae982af00d2070c0da8f990b81070e0e189b9119e638420985090c1e10046f240698a3a0ff49cf8069018215649778187052229bc2108c17182230d418392a50e461c044c4874880d334e423683b900d10abe012881501be1f5440390e1130a157c33682af0df6))))) (q (q (q (ReplayFast.packedGroup 6 0x15ca0790911f7e50d443088fb1222212c9f8869d02ce05d48a387db20d61efc8a54201a29e00342468489090645248a291470402264c2158232898f44ec26381c79ea6430c5d28ac7038e555c89e44c7a2760a848a784c7091a12242419149228a451caf3914c898f075413c913b00fa021404092112242012414c90ff0072430c7a980ed24de430c260c16702da41ac1dacd3920350b7e2c9815081d70d1c00340938b52168c1b3405d81ce27bc544400d801a453202bc0ed01ce15247a9400d801a41ac30c80572296189469c90c32292406c22580f502da0b7c02e81eb076a3efc04985a7228e11fc0758a34876b07fc28a405d85be015c8a590c3001a41ac69c901b02da18948a480f50896186410b888f112a2434492805d0ba6169c8a384f92b7a56ecab58a7d22890b7e2c6805d80ae452c3129149001a41ac69c901b01263efcabc81eb0c32430c07a844b02da085c44a892500ba025c07c82df09ee310202ec00d20d6015c8a58625229234e480d80931f7e55e40f58619218603d4225909102da085c4488c7102fa3d4c2b48855093612f402e844e85bf503cacb84bd2aea4512049d0c3001a41ac0be80932af64242049c16d036e348202bc00d20d6013c2dd807e801b0524861914d089600348a486252296164c03f804d09b208244f8400d80ae00348a682df00fd015e0498fbf001a430c75d95730302424427f8e6d0b1a166c8a395410af6125402b802f2ac1024ea518092817726a48a34093809a00348a68f530176024c56340bb809a003486180f50a3a059c2258619042e224463880bb2b1602dc8a284bd2b22451c316883b053f55cc84840bba29a02348488093aae601fa006d0c301ea45340b3844b0c323ae475a901b021200347a98ba5042e04e44478891112a21744398c7110d223fc4928e631a5a04dc2b287cf064e60fc3d988c5118e262449680931f7e013403f85bb0b0212142628aad2b1602ec4058535001e1c1468c9706812756fc92995810116130426389c10169003680d8109218603d422586191d723ad42cf914b001a4ea457381b7111e3a0441d9543027221742cb859d228e0c9c3d98495118a24b42c08aad04f20ea489d818313060ed2006d4a3212216842ce85970212430c07a81670896186475c8eb51f7e13fc14f82170272337c4478891012623f40068869026e0c9c3d988c912a2291c30a429fa29a16842cd9147092a163486181490c323aec0e2913d0b6e08241ec964b09d2492c14f45b7817e06ba2d0d0c301ea059c22586192b3a25f22bcc5530af255aa2cfc51d0b7618b21dac3b51f7d15e67df84bd281d153e09296d48a93503c7df453f911e21cca2c897c8a7303d40739149002e3efa225c44b03c641aa298d4a31ea5112e0ea81dd0896424228ad1b329462e92287c16702da41ac8d9901a887f528c7df438d871a2b12219c27f050245821dfcf3d0c3a3e0a1cfc73324ae069c92a8b9886331d6431742fb800202e42fd85d50c5102e62a6839f05f602e4aec827108660efc62042fb8632153417d87f10c590efe38b872f0aea25c217dc3bf01720c6435c85df0fee17542a6843f16f60bea21fc5d51eb6574a05cc3bf06321abc278854d0a2a57642ea8635087e186405c443f93da10fa1e8ca390c590c6618c83bf8a9a18b218cc54d24ce17542ef85dd0eca01343af95d2859301e4c2641698b4616842bb85790f2617643ea85db0d7a01e42ea858d09ee144437286f9096646e487385f3234a45348cf919520fa2cfc18c80f71d8a00ec487891518e20b2413c806702ca05a4825915f077e59ca164c5db00f217644c182c91f0a479c05d4305860a0432048c0910212223c448885d10e621fc4348e9912fa068409b94610f9e0f4227dd207045248c4b9844f3910e4ad2275c07f0c51096612c897c86eb1f541ba90e089b3013c96a449d9bea17547034447a3ee3282218c7211655106603f862682270ca41548112817b4d242f8854d16461eec27896830ec61cb4acc849d00561b0c03e80bc88271c5440993490be22c8c3dd857509e10fae3d683eb2b8e0ca459644098e4625e21f0c0950faa0ef49d688010bb647fa075c0eb09f6218a1b6c5d30bae4a2a12ac07f0c4a00442eb85d325161d940a5825502ae205c2fd986116461cb41b68c390cfe16ec3d0880d17e2104c60b8be71866159c1f08eed17da49fc1fe89ab2fb610821b6cb55035e107c20e8b2f28aa557c1b68b91012a139ca63425580fe189400885d70ba61d9433f928b0b76052c40688170bf661844b88b230e5a102420c87a104aa104a20cc5311c59095615d860f04aa355c6ea8de11dda159c93f83e1135634243f583fd30a5104e3d08d65178e38a46678eed12da20f44288c94881306bc20f81ed037e4d0c99543a39c82395a19cc4a30dda36a2136c17d00b2179cc6884a30dd900460a5807f04da205c2fd8011102e305c2048c1d16aa30e427594b526ea104c4dc868b012a24c44a38c2f0e365d62008d39503da29bcab994a3002210c2149c293260909b61368815102e17ec52d95d285f71d8caca841e84db052c1d182fb0d6d052e40b843f00fe17540a5843309e61c0413685df0bba18943af85fb176e1064a29957b06860f8ca5186ef13d2310419c9303154a021a20cc81708662e5c2308b850f562f1c2b3875f1882) (ReplayFast.packedGroup 6 0x112c07c906b0176042c24f9149244a15a2085c0732296003406181ce817744ec225901b1ea6015c2878097006a03e483580bb00624514912959b08765544023810b10d621dc42587830752053207cd01b006201cc8a58057001a3aec0be80ef01ca44ec07c85e300f2108207cc097030e01cc8a5849f094612548a4914f228e15a411c885681df01cc8a5817d001a48dc2f5849f28e903960be87fb0abd00c67a9914d00e6452c2258057001a3aec24d803120d605f4bc285e300f2108416285f723ee0c02018c0732296126c21b80970176015c287844b001a00c473885e10bd6406c2c6818301ca155489d403180e6452c24d8437012e02ec02b850f089600340618501039e281c89d901b0aaa0394077825922424894acd84bd2ed2113c4f1803081df0444046887510e6220444781a30bfe085a072c111011a053c4418e6910ea159c3d98c7111021604a9a81a12f3a24b2061c11100ae143c225858d0116053a05dc0bb012f03b40738096817701cc8a580bb001a3aec06180c5aa82009c097857c8187015c0c3844b0185022e439808a81872b1c5a640bb88961fbc80d4097887e3d4a045c88f244501ce02b80730b1a164c8359641011607ac0ad841e8117015c30e844b001a2d3a039c61d001a112c02b8b4f001a112c30e8057183216ec75d808b20d601cc1ba923680e74534006901b03d62e94a5184511f7e01cc8a4408ba29a015c006851523663efc0f58ba508a24524181914280af003475d81d52186022c7df80c520d6011c0b38057229602ec7a9803501da030c8a480972122027c8a6861d0b2603944f0838f13ae138426a84db0e6245140d3848705ee0f0408681c71286076c93640e580ae452c06290c30c3a00342d88274812f022c7df80c32292430c05d8f5301da025c638805722960314835816703aa003408881b9148612f44f091471df60b5a061c0572296122c861862101763d4c07680c520d6075400685930782071c26081508177015c8a590c30176452431080c28177022c7df80bb00ae452c062906b0b2a451c00680ef13c1030e00684d90177022c7df940f017621f4495887900ae452c86180c520d6059c023800d229a030c30e8065021902ee0458fbf01f2031483590c315424bac848409781163efc05d80971122015c8a590c3018a41ac0b381d5229a54bc8a480f52b6d02ee43a80572296430c062906b02ce075405d913b098e0b7a05dd0c31ea603b444880c520d6059c0ea81c70429015e86180bb28ea430c062906b01163efc02b81d5002e06040c1901b2276450c0208873111e4d8c29840bb81163efc02b80bb2292005c0c08183203644ec0458fbf21860394076820e81cb03148358109218603948a140bba1860314835816701163efc02b81d501ea097c80d81092286039489d8183053e25f443c8873124a223c10b8ba501f215e405d429f801a136212fc29f0302430c062906b02ce0754006825f1ea6333442a858d098a281c8a2425f818a41ac0458fbf2186015c07c89831352126c8a391450b3655dc28c8aa0818b03141da420f9ea6025ca97914c818b430c0068127018a03d407691491ea6083c12f914b300e18746fa425fa186015c0be8538818b03140458fbf03fe424486181b708890316861816d024e022c7df81ff212207540068891112621a4954948f018a452cc03861d318a45344f991472b2212f427388551ea503160458fbf03fe42448618869291e015c006817d002e452430f821b1c7a09d403c841c8117107412f858d21861194848808b2ae6406c06280e703aa138c62f906a89c7022c12f80790b1a119484890c32ae6406c06280e703aa00340be85a72f0a451c8a2850308fa218c44a88be84bf022c8a6800d147d022e861914b02ea0314006861d1512224c954808b0916138a045d0c3018a452c0ba861d1512224c954889118e2223c42e84652122453407381d5001a3ae475a914908a23d4c04580b7016a27fcac08711054a1cac12f848709c7043426cc58d04e903162329091218600348a684d920d6450c062914b0c3a09d42c683032292114469c8ba4860718740ba848b021a4aa418140c588ca424426c906b21864534062800d1a722e9422891490c3e13fc13a8cfb1bb513660628149041105460b381d50c42122c13a858d02a22b0408644c7874e13060a48c7a88cb061c0628206888b075445f4259872a059ca1c4233800e2f6a114c49f09361254232421f8452568209dc34704b103be271914c8187138c27391490276451202bd7eb00ad0206025803b08fa56b202bc08100fa021489d921105320a8489090ff229e087c86184c70402015c8a480c3228e03bc25e914d09ce45145b28425088a242448088ab121a526c9f882d909ee54b428f40efa2920a84100829921fe01f404280812422448413c807d28a2424426080f50072012441c885d1a521522061c4c700fa030c89d82990542131c8a6914f01de139cc6e40efa2760a842638201053243fc01c807d010a020490891210092430c02b914901ea09e40778847113e0754a9f8347000e49ba077c16702ea05b4835914b13f6406a02bc4c7010a003402b80ef2299015e89d84c7041e021400681d52186015c483914c80af13dc14c82a116ca451410090ff007201f4042808124224484024914f04f2003439d897128a2)) (q (ReplayFast.packedGroup 6 0x1c25a408f8cfe19046898a0f0e1211042548a6314ce327c48d93cf09924fec14380f1091a091404793bb0442227c450884710ae05c405a892d000e2524c208bec848b344c220870912364fec25484c901e2147464f93cf0c3219045078a6314ce18c41b0873d0e3e13f469e85330f22270c4908d4118e248d40b8892d126225244dc966710360b2ca9941718ace110496e81710b01088611093bb0489030e68982db1a06349c3008d090ace190450780c313a21474163867f280634f44e28d4085b7340c6898d270c82283c22084a90b7663142de8d3f1a2e1f5430d940316364fd46a042d78ace0aa4194961b07a50b1e69385271a050b160038bb6858312cc2d942bd94b60e320fec1fd0ba10a7e3d796ff0b010a5600383d4851f1d8c3178321063e021a0d3cbb70baa16ec1478295034e2f745ed8bdf0f4a2f1ca5a9027137226cc5eb89471292032c5d796a9172e061c09489731709069e14a828f102a175c2e985d500e2069c5d7854303b61cbc4b886490a221f04295833b072d069e14a8bdf0bae174c038829f0a9a2c8c5e381a70e3e1cb42558bd70c6619fcc308b71172e3bb44b68b2516d90a7e14a8bdf101a2edc2ea8bdd0f4a175c2e98071051e16ec5d5870d094e2f1c14f81a70a3a030c5e987132fa22c745eb8b710c66066413297b916d90a7e5db8bc70ace0a542fd8bab0bae16ec33f89d117a61acc0b4862a852b0184147c5d50c99032e23880ca850b1bbc37380fd0385098e19081b081cb05f40e3401f803e039212fc01f07a1024e00f809284b3007c20c4255803e13aa11cc01f04a908a600f83e08357007c0d54225803e14a2111c01f06d9004600f80108007007c001407f803e01fa0a5c01f029500fe00f803e842b007c188420b803e082a107c01f0445080600f82bc83f3007c3c541eb803e1dea0edc01f14f1071e00f9282838b007c32241b9803e4cf20d8c01f23fd06b600f82c0834f007c3b241a3803e51a20bbc01f238505a600f92b082b7007ca324151803e06c20a6c01f1e11052600f93c6825f007c97240df803e4b8a04bc01f2601021e00f8a3880e3007c945406f803e4962036c01f243900ce00f803280d7007c043405b803e037a027c46d035901363d08701103226e44a389bb12aa49fc31987210d0e4afc81387c52d2a5c2c02680970e8605dc252960912ae229416d822504c501363908687085e53dc3a1402180b618f200fc04d003e0084b3281ac809b5434036806b009a013c037807103f227da088c2751851042e897839522a5030e38480c282030a9404d40f9851e07b2077d0e503ba4272065c7d70e66495c9f49721052a128c06585d701de2afc04392c70a2203ec32440cb819661ac0be93e92c261f5c399972127d2128c92b8295019661ac0be80870d4e1fdc06480f90a7a005c8e394ab190e12e425d8291050a0394019834106e503e628896430dea157a065d3e90946495c14a87d70e665c840859613010e03243fe80790b461e6c3c9878509ee163407c853d002e04048f080cb243217cc537837f099a22d2085c5a30f0a4fa425187330b1a197c0c0810b0a224f0421686e50221042e587878527d2197c085936b2f2e1d4c22b858d02234bd42f9904b232a467c658907d08fa1094767410b8f261e149f492570e665b3451b84b30e36146c0d382f7073d03e63c281690a2503be9f484a324ae0a543eb87332e42175498185d727ce2afc2ab80870a22144c21686e501a24124a2e87850cb9039604a9465116d0326238935a818b0aa41f78a9f0799030e2b384a9269902ee3968412812f0a2414687448127204c38a8508812313cc2d4939481175cb440340858e1a2f22039c275169d01a608a809302b9015e5aa8069178d00c637698d0801b430c0189149010a112c02b800d011500c6018909100e6452c02b809128f241aa048c073229600c484895732036127c0488f5301da0214225800d029222fc447853f10e6060c63d8d2c8123453404280312122112c02b800d08a24524045c61f169d0216018909100e6452c02b844b001a4534ab9901b174a071422894a3227a45247df84ff0c3e30242768c2700120d72018c0732296003475d818700622b1c0628b5a8063061c039914b00ae143c225800d006202140c1808b20d6044404885e10bd65e14a94858d093e45148a38229029e4524212944710f213dc489958681230214045906b0222011c039914b030600c404b80570a1e112c00687fd229e080404881cf0b1a053c43c89cb21fe0a644c191731f7d0246018808500e6452c3fe914f0896127c24d80c9092a45248a2914700ae00345a794a316a23efc28f85272a9e0bf4430408b80e6452c02b8ebb01ca03ba042c0732296015c045906b236603bc80d808500f24e52045d13b012e01cc8a580570a1e112c023808b08f6126c2519145229e00ecbe2408b812e44ec2aa803100e6452c225800d1d763ad42be901b010a0f94a518fbf117e02447784085a276025c225913d06a60742018c0732296015c0068f53006206048d9906b010a44ec04580c30bc5022e039914b08f6127c2519149058e453a042c05700e6452c01891b320d604447a9850f08960034085808508f6127c2518495011645248a78e632ad20a1c140858d21fe448427d85e0806300c47a98097030e01cc8a580570a1e) (q (ReplayFast.packedGroup 6 0x9920b8cbe5000e2db2099c5670c62203c34589a318d2539c6b9412d9e9235ba026c04d025a349a026c1331a7a0214005804d2bb205c45f68b850326339a0cdc60f1a11064e1108d410dfe31740de93ff0c1e00f430689bb1a121b4c68b927f0e6e4f0c98197331a6d01360268bed02e3001c5c2404d83aa34fc0998d3d14c6299c04285670c82283c0058631101e183c3068d091a2e0e4439b93c31a824c0c69b881f08b201343e292bf137245441184133811e33dc69e8085001632d45c2812d1a4e01846a08c5d000e2fb49ff860f0c1a26ec6848d1724fe4f0c69b961f19cd04b65c28007150d02d640784ab0811023e1e48085011e02d4003819517da0ca41f4801513664b4461d80010d6d02d65c280850c620ca43208a0f07922f6c05a87990dfe2f7c40d89b90cf626ec4598c9f13d62db412182a929ce4e0c0628b77319e0fac346868f025902d60008362811f0214005819b016a2e145b68bdb06521c2c1f382a90c06023c1e98bcd11da576464f8b7717b902d61e481d5035e066c042800b016a04cc55a86030186326a099c0b5079207540d7819b00162a2c061c5f1215902d6a1e83c903aa06bc0cd8405213502c6000864c811f0a6c5ef401592921574b6c8014810b19042cc80851a26002c0308e09191e539c33f860d0c1e37a46ea93e91bfe1a049338e04810b0b1460b40358ace0d9200ac5672e99004ec3688f10c45002e005808f0f621904318880f002616642b3801515762adc6408d810e16090c19483e705522ad404280b525b2633c16a828b016200d405b813310ae0d7c73288a911a2232c0ce8c9f0aba231432594cb087220dc113839b05ba030a05ac3e70652090c2b387b1116222bc46784270aba0d64a6583931aa502c655a82a907ce0ca4121870b0ace1ec44258857016202d416a88b1115e233c213855d06b2532c3ef812d87263032061c66104cd02d655a8035016d02c615483e70652090c38587b11cca4b340cf80b6810b159c2478489053d00d61f3808d09620b5a00ac641002616642b3800b011e1ec440784a90e12110405a8619002a090c8fc93af25860c4c4b380350162123c48e893509924b740b880c313d6021403383c7125616443ee826881870a2c1469327174102169d78967126a4b7409687b102e21c242548441123a13242b382430626123c96180b12522023401a895f23f218c4a4b806710fe24a406185330d161d04ba782490c1a0aa40d040158c82004c2cc84410e1212a42b3800b011e1ec45128a29032619cc656881b010a4d5400a4193802631dc320859904d603c60008caa816b19fc0788c9b016a180464182cf27d259b43da867f0faa4fa465386811952540c03c87fe81e31c2412180f106d2193a078c2430e1256241b48e3e816b323c6569403193500564dd89b9193e246c49893cf09a24a6c0b88241011a12340788e5a8027190400980610a55004e005808f0f62001c03081bd002636e455d8ab71902300c6e98567026a1c2c121818b0c064cfc25f803d137626e44de860d051a1b6c45989311116633c2c281cd02ea0cb2009c7090026159c22091f926aa32b2009cae115ba323c60b8e090166090c0c5843d095a26ec106891b116617240e582cd054a282a005c08f001609146dc400b802a023c3d88631101e12a40c985670eda1104964900113a2257c4b38949126a5a3c96e8365011a04b4005860d0b1e164421488c506520cac4f592868017203c04780150326159c96489d10f6212a476d80f10a4e122c800895f12925a3c4b3893525ba05c42208365045a04b4046896911aa2574290876d0dfe02d412d953310ae216c42988fb11e623f430b976d03de002c009889b1096118cae8971b04ba0ac20f7c23b0ee60d3c0f7423b8f6218c446287e107f627ac1ac823b106d096e0c9808f0ace40044b3893508820d94320825b07ce14ac13bc0611741096e0c98567011e40044b3893513a2005405a895f101e4b7412d87b10c6240fc3f088c484b7090c3b981ef86963bf205ac80f0ace4b244e887b109523b6c0788527091640044af89492d1e259c49a92dd02e211041b2812d011a14843b686310b9e251449e893f1256243447e8c710c2e02d40fa81ef04b609dc4628327065609ec2318429150620ca13dd00112be1bfc13d4277a002173c4a2895f0dfe1dcc81f82770fa209ee39095d1057e5bf213bc3a913d6570a12dc90d11ae1bfc16183c7069a0d4cae887d108c60e7421480491066096c033422d88821bfcac498d504f654cc1e388570b220dba0c9c015011e19045db8007182e064c52a8e0883272edc0c58817087a064c2fd89bb0ac615b44aa86030c1e37a46ea822d1bfe37d46f48add0dfe09dc950849d2e8d08b606594f0802b023c00a822d1c12539c647422d845a00560478015048b09146e98bab026a01846c093e119010916a738c80802b159c04787b10c62203c25484410e124b2480089d11db6257c4b3848b0c36252449a968f25ba05c41b2808d025a0914585801512862214086860d0b2255140d04245a002259c49a92dd0ace24744e884a90e125e9a061c9492d1e12a440780c2802b03c401a892510b214cc05a84fd09f225e421482a70029023e6818d13011e40044af89490489030e30784fd03420aa44bc408f9a06030c689808f129e0916b478b850443) (ReplayFast.packedGroup 6 0x30a40ee925b2135036e86b81cd01b645ec30e8227985208860f4916a81b7073427b8ed90b4e45c427c850322ee3f1424f80da839b13dc86b81550442187c30e917722fa45ec24f81cd0bd63f144ed8c6c844305540ea90d71a7240b40b6803709ee37d410d8e3d0442169c0e691711f8a13e40ff917702d6083407e801718da085c13c81b1112a20a48bf42218faa13dcbc3917d044219c491591af26cd08868b885af09f215dc75f9176841b3b6407980ed01ce44f47b28fc5281e54b426b84e5080d07be0878b9283cb4d7c23141cd89ee140c0d0c9af22e1067e69c816a833b136cbb491f70bf9066e312807e82e303d4073917d22ee54c47e240e38c3e45f422891768133454c0b98ed9026a45ac0208873111e341c91180e301ea03cc0738f6522ee44f47e2809905ea0bc42df416fa1ae454c0b980371096224c0be90731a0e07848b54147800e2c7a041c07f09b60794bb7808306ee23a2099c7d30fae179a096c0f519d1033e24f945e816b02d48d980cf1852078c87240cfa0ba30a408b81e724ee3e5205acc29037e30a405a8a85179902d68d981ec80e7359c2068cd080bf01cc02f8bba811f069c12a400581ea13e4002408b97a602160018bc680bf18345e0404d949200fa001c08500be01340058003010a001c02f88130579017e320800b0006023c042800708aa033c0d7873b097a1534b28808b0be2104c92280bd09e24294b419603251210543a784770ce23e7c02f816f14ea421c63590a301ce091a045c00b000615340458085011e1b440038455035e02d42028fe6819f001c05c8271057902160478ba1170a0ca400180850ace1904507800b101e2db4b2883e7189e02e45ee80cf0b722f7a067c63123fa539c9c187df1189023e04780cf17ba01845ef8085170a159c318880f04ca26e47a48b96819f000c00580b900c217dc0478003001619048918c4e816b001c042813503362fb2056c54d0172033c591408f8006002c030804d30c215343208085000e20542b38a0f0c6218b42dd9851047232b466d937714b61c2c15285851bce3dbc499408ba84218b2026c0070006002c32085f722460e32001c08f000604b400080ad009a589c728404d825a000c000804d011e02142b38641141e022c05a40ad809a023c121812d010a02b41fa91c1137626e445988cf25b20a9465d832708862dc2056c00300020134047870b025a19040428e5119b61c940568e3f02663934b2f968b105904ce0008e510c02379c099898b0cd219fc43741338002159c40781a11ae502b6001800b2bb2023c096804d010a02b405acb7117b62f7c49c813304c902b638585670c82283c318880f037a022c7288cdb09860a949e68d73116222bc05a965f0342379a045c1350486539c8e084bf0cfe26e41d389310115023e001804d0c820214507800b19521bfc05695d9195a2db4003933f17ca023c63440ad833a05c2047c567101e26e405694071922329c30793c31905000e047804d010a159c3208a0f0016051c7288bdb27ca1c1c99f9355000e26e421b8c351262180c3078585246e378c2dd800306f5051e042804d025a023c0a38e5319b2589465541478ace18c4407868b134632ec345880f0c62159c4d18d730e4a1a2c40786310ace268c37f8641141e4dcc91e97570d2626ec4dc830f061a327c4aa8931119e251c1a4874307162a0cadc88e3028e0fdc49c41478ee6051c2bf87e106b5051e6428a950ecd04ceb1084c2811f023c13b804d011e02140058641000e04d40308dab1b5a04cc5fd81af0d16064c2f88feb21565b340a341938c06368a096c12d00c2023c6d5812d009a02142b38631101e31dc0008dad16ee257c7a68d4a825b01340478085025a36ac0998daf0dfe159c4078c770ce64704a73803d137219fc34084ab1b4e361c9f48d4b015a3652099cba1000e0e8a096c1cd0e0e067c0268085025a061c0998193190504ce0c3870704860fd48e0803d137212ac4678132825b02140e68707033e01343208a0f03de206c4dc88cf041a090c09681339aae0c9c2218bae825b0134042819f039a08343208a0f0e0e07bc40d89b90ace18c4407860f044204cc0968e4e826704cc61c800717b90886a73867f04861c1c40d89b9119e0ad493183e30f0e0c949c18443074e0b24620420d9906183c0b841ef87ca498a0c9d6a912a226f40c941cd833e379c5ef800706e1067e02680850ace1904507800b0c62203c0cf8e51195a35cc19381cd1c9a20b49569688839b32b42b38631101e073433f93e312be53f470c93c3038a38fc3018c3a839b0c9c6568567101e4fa470c87cf074a2f7a0d0c90b015a4f8c86f8e18833f013404285670c82283c005880f033e090c1fa91c129ce26ec4dc867f193e07bc0e69687034208346b593c3099d08364678327015a110c5eb93c3177d07364078641010a283c2b3804d0016067c8e089b91376327c0f794e70cfe073471b8d6727d202b470741cd901e19040428a0f0ace0134005819f238226e44dd8c9f039a07be41694071add073600587370c820e6404291c1137622cca73867f13720fd412182d90ace12f440786030342001c42080d7060e17dc16686e31f6506865f88c33015a4fa460e419f85821bf42b38641141e203c6348193137202b4a038c91194e07149e18be5033b180c64d4193a67e)))) (q (q (ReplayFast.packedGroup 6 0x6dc025917701ea0014839810902ca01442c68c59029d014686b802f205a06dc025917701ea001483981cf1de2001483990d7005e40b48bb80f522a60e5489781d1068e5484965404ba1ae014403480672136001483981d722fa043c7b2808d005e40b40b2804b0b1a47942f09225016e12f42fe95030ac101a684d802f205a07bc286406383f645aa028c0510b1a0014839802f205a04240b2805d029e21cc44790d700c64d8c7b2406388a245f202ec22121ad01462f0802f004201443da950325d247942b04053a2a60014839802f205a0424ac98d072596026444788731a5a0e54a0d4051a2fa11447b2800520e6435c02881e322e2579c8b784511eca435c076849f005e40b400290731db2033c2f08501039e1f6c8a9805d22fe007c23c833d282e2d0c283800d068e4b2c02987f880bb454c017902d000a41cc0238489051a05ba028d0d7000a41cc0f1802f205a04242cd80e92ab9012e550887518e2290c021c4bd0be900ee4b785f6805f435c76c802f0c32187c30e917722f6127c2be402f800a41cc86b81e3005e30a40078ed91bea086c71e82750faa15ea017c00f0302001483990d703c63b64040803b0b1a0504ab9857b005e041c84d85a51cc63a048b8887922fa030448986252ac645dc8b784f92b7900ee00790d701020604002907321ae078c76c81412ae615ec0178027020e426c01d91711076166c0608e6322fa54bc43c956322ee244cabb916e807712540999856803f00148399595241a042a007c255000a2dd48bd907321ae078c0b38c2904ea16c48be800f22ee579c087916f1eca121c0768304801f001483981e322f62dd40b380f509160c12002c00f003e001401d964104aa09d201dc005003e003c01d802102d618b40349789022100ee0028255003e003c02f4005803e001400790d700a2039ca928af1205a018c84d401fa1ae18748bd861f22ee127c00786190459001600790d7000a187c30e917722fa45ec0be80ce800b003c06d90d7000a45ec0be805101ce007c8f285010bc61a4424d849f094645c48b7917722fe012c01d8af102ba068484d802d1466017414582811f8a44f4179912e803f00148bd90d7010203ac02c849501ce05f400790d71db25494578815d135e010c816909b005e009c08f8121052204cc2c18ae71426529c00f8387259503ae86b8081000a45ec073805102fa003c06d9171009603ac8bb847f2a4a2bc40ae81a1205a426c0178217101600dc02e888f112a12f4ad68fc5121a2494b5582790a6645bc21284c508be3d943448983094645fa075c005041a45ea073c00f21ae07540ee850b2135020607a80e722ed01460078af1033d00162dd825521ae05d42dd800f01b6086c91b95252f0e45f402891710902163c4f9893d12862434492846308ba108c75f800522ed01469a789b1235e513ca918582801f435c76c80ff00a245ec30e800f22e216b42d5808101d6086cbc391ed1c7a045404a8367100503ae86b805122f6187407f8df48103435c028917b0c3a03fc2c680db010212f4075917709be136c4d38bcc81d705d407a8d3304360b4a040c00f2b2245c2007d0d700a245ec0ba861d01fe163406d8481021a24f449f890d18e23b1422e916f0846003c04091770932113c86b84bd09be136c7b289a717b102062c680db00a245ec24090d702ea03fc30e810d127a2434231845d08463b148b78943124a001607a80050a6614bc34484bd2d4e45fa034c1ff2366528c2ac40518b4e45c42d185a902fa03fc2c690d702da0684040861f22ee45f424f85eb01fa019c028847d033a45ba028c1d50fb6012c0be90d700a245fc3fe814d22a600341448b6f01d62c42028c1d5093e012c0be90d71db201448a98069042a40b4010800d05162bda028c67f03aa0e9c0288801012a001a033c0ed02e23d92028c28d0096036c86b806716de245489e846302060144331912e81fb03fc0be90d70342020430f9177093e45f476c8091015e17da040c0ff1bea086c71e85d901b6435c0969177039a0754113909b033e01747e280fd010203cc89e815182a2106a040c12d22ee05f406d90d7044e067c07f85a722e216a42d1816d1bea086c0e681d5213601747e2801704f203f471e804b2b5a02048be848322de45fc26d81b10899089e07f81cd025a45dc06d90d703fe3f148be957308a2223481641cda1ae30a40ee9479213504b607f90d7044e03fc6fa821b1c7a036c2c685a722e216a42d1816d21ae03d4096827904021474b218dda82db3b6401b8039205a442c1b591ec825b11fc025812c81ff163406d90d70c3207348bb862d01ea169c8b8804b08fe08c4816803702da03fc096d67900ce12f448a823881ff435c118902d02da073431685a722e2174c0be91770c32163413c806b01fe08ec110812c847707343169479033d03fe86b8231205a05b40e6862d0b4e45c48bb86190b1a0754096855901fe1072096c47f01b6435c096880b111e12f44868239ab7a561c8b784232d5508c60e6862d0b523b642bd420d8c4a45f20d0c17d21ae3b640b9816d22a601a481640e781da039c1068f651d923f1206dc0db034207360cd917c8343036c27b91770c5a13e40d040db81b6073413a80db21ae187c30e917722f6127c116c17d0bc5073606d8d3921ae073430f860922ee00845aa41cda1ae) (q (ReplayFast.packedGroup 6 0x66027804500220c7c190862b00325dea041c04f00225dec0229573002201b60108206809f57cca5182072d0a004404e98510719011601280110c5200a639a92368023011400886190bed00460129237008a0094014807f0336088c03b80110bf630dc61180b5183659443e380b7015d012e0728204808b58dc003806d009658dc003804f07fe0114044406d809e58dc00380450b72021c0c7404fac6e01140278061248a5a140a3404f808a15bcb1b8007008a15cc025c09d07190116014804b000e508403f8c2913ba00a40258007284201fc61480450636043caf6804f24ce0e32027c029004a0efc0f880c1014e287420a8544809758dc014804b0bee01fc11180111875012e02280499a720812022d57300fe1dd4ab9807f06360114af880072c6e17da022d57300fe009491b957300fe0c7c19089dd008a483c03696370a9617e2022c0252ae627743ab875108da0c6caf681172be60c1c20d83e50106013c003820907960ddc0bc80fd045e240c038820f08f6124c33c804b077e02a402480ff263218741088fd7233a26dc89b850305ca011207fc3e50636009418380fe805300a40ea80a18636024eaf88e58805306fc08381d506360c8406c89fd0052009c05080930bf22014229410783aa01fc11180110c4a009418d81072be657c4ab981450212021c70c86111bcd0426a1d8a5b035e01842fd410783aa06fc0f6826d13f9012e0258f7301ff0bfc0598dcb1aa233043638d7e81fb27746618400801730940058c2e81eb0bec1e283c301ea05a4aca825881eb0f140b4828e81d7000405c85fa81d32f9464a860d1921039e5068b96819711c406585b081c7069c31440db8baa0952067cbcd13ba1cd40f585f8816f182c61140b58c5a088c60d94e51846182c607862b135a17ea057cc0f2c6e01846028be916aa3de45f940998d46001c0308def035e0abc856408d897a1a8c0468c070d4612f404c8007010d026635180990286070204cd64b16f90236b25847716c1019e1548067108a072a043c3ff035d0206004873480e707b45aa4047880a011a037c3bd004a107a024cbcb0866449a01fc787150100960128321063e00fc0248d0080d320445714015832a0052033c3e70225019637b828480bf204c5a0401b8402006a02ac1730b6900b63e483aa804b009401f841a804b017c01f8025063e000402a806501ca2bc40be807104c6057424d8475005a047c54b825105d501960328055007e019c034977b049e2e5a034c05506420c7c01f8049004a0c6c137829480cf0c8418f803f009200941ae406586420c7c01f8049004a09c49b8968508a64ae202ac05f06420c7c01f8049004a0c6ca928181140e098c02a89a9152e1bb46b695f52a72480c127957300020f946038bbf171a2e545c783351711017e01f88070eb24b9c3aa874f06420c7c024802504e20c6c2ba805f04ea044403980b5206d0126043807f0632201a01fc31f0642012412f832100b61ae402484750dda0f1420a802504e20c6c000806507b60f7c3c3878f0f36048cabd81f90236481401f88490bee0d1465b8b5480cb0ef420a806480930f1420a8025063e00040b481c7007307ac2fe84dc804b0c7c19087d50402009402d86b92b8a00e424985ae80731f54190831f040200941e281f90f0e0c6c02d86a924061ae420a92db045219ac17d858d000211d41ed80390ce64b8201cc7db11ce0ba48b190cd22ca441c894916902ea03d401c828700925d3a012c321063e080440381b12b9a0c6cc0086b90eaa1d643a783d70faa4b6c114866b05f609c4870898502a605540e180250df2145c1c64025804a08d403792de80cb00040234063800630ba02ec33b0ab501560a681c7100d014e0dd818480a32fdc0008bf8809745648c287e32311011e3398004807701540c881891b3500de72a8c7707e232b2017c1bd12710086a518c06803f1f5403c8802801f01e49db4005800a45ec007861d21ad003e0078005800a41cc017902d0212059476b8ed30076186486b808100ba007c0108139042e223c448887310d225f469681370b1a15943d98327075253f48a988cb2b2a0d64143917e8043008401b9170804300ec017802122ee282400f806500ba435c0408619000a41cc816810902ca13e42cd8553029e3f1443c940f124a56c201bc02f02d62824af9801f001a09f41458283225e45fc10f910a803f00ec86b80810c320014839802f205a059401b804700963f14028802122ee007c425889303bd014602e803b21ae020430c800520e600bc8168165006e011c02895ac809700ec0258051803e08348bb401f80ba00ec86b80810c320014839802f205a059423f848d090a45c48bf916f0856014410b888f10e625f4696858d003d01460178a092ac618f2025c05d0076435c0408619000a41cc017902d02ca00dc02380512b5900ee01d804b22ee00bc816800520e6014c86b81d5021203d430f81390222001c2c6813a80a7012c8bb800520e6435c0f1861f1851014601794a3141100ee002907300c6012c0029073005e40b401d849b092a45c4028859b12f901468b79177000a41cc43c89132aed00ee028909b009645dc86b80f5000a41cc017902d0212059401d8a0901c604442c6959e8077014484d804b22ee435c07a917d007617dc057818300a5014686b802f205a) (ReplayFast.packedGroup 6 0x2f1c04e8bbf17422db40628111266902763268b6d174202745db4111838a0fcc5aa410f9956034e5ee80d318723364185810e81a7034c1858cd881a7034c00383fd18861cec006801d082a0444b50827282232e7ca2b88ba81a700141fc80d2821f003404980b081230254048410d812e107a085d32d2fae4caa04ec0f10f5602745cb832f176e159407887ab119e042c034974b0c622f5c5e986a109221edc11b8801074e4c949b08b84821703c43e98bd7172e0cbcba5410980f21cd2083c6031c75038615a80e080d7128c0c1806a808f20349d840018002011a014c001005104060008e5e819f000406740ff8002094a01bc001006d00be000802e80ef000403b40fd80024aba07cc0011c7d03c60008bde81df00046b940d38002394a061c00119b502f60008e508177000471740b3800217e2058c0ef03d207d484440a3800217ea04ec9b91679006600c86288133000461d403387fa00ca046c02103b10216a9094d71cf501d6388810080cf522c03f40619a3643aa02fd0db035240c2028d5a71035010e0fd81e920c500eea3c8254806b128c9ac4015800e2f32009c0010bed000e0718c408003000403080b08003000c25e80610026000400a803b011a066c03f80350e7601442018d7927ae1b7c02180bf29c6174c02f96852c1a025c0338a1514b24e9c34598891bed019eab981411a720cfc10187710a59017e39d842128d6017c06995730a09017e207964b0139010e25e804280a300d400184bd00c2001c021c04317f630945f282ad182d010e0d783a301f242240f3940f1f4100d601a803b00c236ac6ce9637002261c40038d870c1e2fea01ac03b0006023403f85bb097a010c7028e2b195206540bd80b305520fb46bc8034808700ec001808d033612f403080132c6e1c540088761000e50f438f872d0746010c64a8def1a3e028c1d04043826231746538075191d00ee32780158006186400a4035800e34f461a81890f710056021808c800701840008e8f0006005401a80610076092c2f8933b17a6065400381af018500ee0018015006a00ec6bc8001246e018432680070c061ada01dc013275637ea01ac0610002193401a87bb1c4d00d66f78001269248dca64943d192a0aa468f8007065204d43098c24802b000c0308da51b0236743dd93491af201845d0800703262fea001c061002a36046ce8003006a36acb1b803a8007092c001403580c2367440780131b4600ec2018d93318a159cbaf80348077368c6ce8ba1000e180c5fd4015802a58dc01d805100be004400389710719017eb1b808480a358dc3208001017a02ec008937f170a162c5b6403b802a58dc0018dc2802b00540308472802b018400086e100021de40018095080620c491b881100c2004c32680150432159c30098c50bfe25ec1768d63006a0aec0e292570d0a017a01ac68b0f46486c63e86d9134a0c9411b892f2df60e1200ac19500061bfc34588110f4618c45708c8f1abe0aa41f6832f0f92258c47688eb11de327c4a38997111652ec32387e729de15c42438237047e0e9c1d8837d0efa049cc6640138002004ca648035248a38f400a8e2d000e25da01ac00117ba0f9400980610002532469f8817000e00ec03385f11c7a00d40288329055202646f78c21026a184a04cc3e51a7e0ca41e988ef111623ac4988007317a1ecc09a85670ed500d6000801300ce17c471e94c9000e00d2033c01300c2532400381af000200ec69f933b013204d47f5802123da07641688bf71cca30b2028cd9b0c06014201acc930c060b4200ac00117b9004e0308013000236b2009c013002a00046494015802600045e280150026000405980351af237bc69f800707da0aa41e4803b0f7100d60098001032e0fb407f4015802600046e040138002004c0788dd1000235e469f91f707ca2f7415487bb0e320004311813105c223b438f8307107e147439f89591c9d004e00080670026041c0ca801508061a8c8ea844718fe0d442dd807e802b019c07e8013020e000469f8329002a24b401a818d18fd041e0008b6a802700045ee82a900ce159c00081071a7e2ad40098dc6820f03f407f406781fa00045da8df91b6e323403380ff88060012033c0071a7e019c60a40fd800203fc07e8bb507da323207fcbd107da328207ec00101fa0fb45ee40fd80022dac63f83152da5037e003800f246d0306375984a806700cc00b84f5244100e62c382e28067106c019817f28ae4e8a019c33b012a0e041c282570776082c1154017812a20ac01980170676106c3b883bb044a00e205bc3bb077201aa019d22101820cec04a86f905720adc06f841d020602dc105806b04a21e5c1c28033022e4e8a060c3bb083500a62fb8028802f0cec00b91c90676005c1c08183070a0a640dc4017802e127c0c080c100d605a42a3838c81830cec3b84017809a005c0c081a4802f4884377951b093e0cec04a8381070a060c10a829902d2005c128957f0bd231cc09740b7853a279205ad1b316c102be467972316a902a678e83551e8d029e71580031c8502765b98b790392001203ec07d052502265378b54810f483c990811907b9020e10381bf1851013e38b84ee808b4c2491b4019838e18aa008c08300220c6c00c95f10041006600c8083008a0c7c190804f030226a40e385130719013e02780112ef5))) (q (ReplayFast.packedGroup 6 0xf245f8809916aa0fc45f282a9284a26cc2ae83a312c503ce04c87ad0f562faa058c003016203ca035c73b00d5008eb2780228017002c01140eb81d6008a037c06f004500ce0198022810b0214011406780ce008a00bc0170045013e0278022815b02b4011411f968e008a08dc1ab0045000e0018022823313d401141178c72008a055c0ab0045045625b8022820f1cec1e7401d8e760072081c73b156503fe0ed802281f7614401140f78e76491a07ac73b26d903ce591802281db455401140e5afa2008a06fc1690045037639d947a81af4aec01140cfa5b6008a065c8210045031e4b88022817b1cec36240b98d5e008a058c72f0045029e38b8022814b1c4c011407d8aa2008a03dc53b004501ce3b1802280e301cc634406ba9da028cb318af32ae6608200cc97326d202941fe819900324bb44d380b300262642013c15f02c201ec013405d853a01f200cc3fd0031005e1fe8016809f000cc2d4045854201aa01ec26501e1008e0118e04804b0ff400881988047009411980bd0f5632a46b780231b560fbc1548b3d136615744b1989f1c55008e65480bd004618641fe8013206a2f6a012c317004700942378e2b004a183c71d8de30046011437040238ace00946b780bd009e4ecc5ed818b007a34f41fb83270046148c365889c807b009471d8bdb03162cc459a8567017a35bc3d5880d273e0ff419d8cd72a36103429b979b1c9218cc394826119521c3c9ff83f9054a44044dd89b9136600f489688bd24fe4e9419884af0962066c1738eed066620cc89580f7123e5cda027ce3b008b2be49e280a6804b00945ed4041811e0272018c0110839009661a8e3b017a001c03b802507fa25cc19d964507b601340d6818705461bbc7158e491952335c31987290e1e2dfc3938dcf1bc611ac9814025800e4f1437040198006591402e401188360a7400c808f000a0094009803100224c7cb22904b26ae2e141ab911c806303fc00240258032023c0098b71083600640478bcd230e119c8c3951b009a15ac015913905ca3f6407d80dd0972604c39a401987aa027420d829d004a00c41e280188063027420d9605004b004c03f95950306066c0518a492a360a740ae875f040a03ecc09825f0b124efc8c840119492000cc0281412c8a0072001c031004a000c00880b3008900c6012800300360044059923701621cd2008c011004a000c00d80310082013c05c815500e21124026864c817300c4027964f06360c84bc5404f8006004a020c041000700c4008808f013a2054063800301965ac408c80a3040a0f642294003818e000c008808f063e05f4469807125da126c25186ed009e028c05c40cb8022023c62040c7800600c418d831f0a860394a5f4003802201fcc2380028063004401840b982fa0062058c215083502a62ea807e814359bc98440898836020e00d841e80e710346234055abe21072013c02701b1012e0ff8116802b00546d1403196aa0284058401b8062012c00d8a108063006c018804180220f52018c05501060814af9820901f60de400d81d50096105492380530082004c984849f0ac231b4018814d019e17a414b87db007e5ca409f829704f21d34546807315ca03b405483ae80831054104924700a60814af980fb06f20754003834707fa2ff406388bb00820a5c08a80d718da2e6c29283371ffe42f413f867680835dec0638987068e0e0c5e5879b02b60ecc46f887300820be41c784db03a501065cd8525066e01047ff405580aa012a041c01b0096020c57880548107006c0258207010605f44ee80312572012c4ee87590e6a499c0594031806227d2041c2070036020c0ae9525023e0224296874d0529022600d820712322aca041c0fb0096006c18d807126961cbc2a0833913b901ce4e391048097006c13a82b28063035c00e401b8062037c00d807302aa081200dc04b0062037c04180fb082a006c91b4073816230a200dd481003500561fe8014809700c403c92368063012c01880b900a900c6018805580261cd2018c089063e0c8418d80250022012c018817d00e500c60e389a92c2600c44fe81bf00a9012e00980cb000e012a067c10306460394be4404b8e6a002402540cb8e6a002403c841507fa032c025cbdb26120c7c044804a819700447278e2b230e457c05e87a11ade32a46d58389032a0482044d5f3082a00440678013019627e404440cb863652fc065920303aa00442c6824f20fa43cc7c280ed1525033e18f80250022037c07981550026033c0dc930881e70c8418d8ad5002239645aa40df81e6037c61481171cb103ce20a82ef246d037e5e680df04e902e60048e2b020e30d202ac4d31821002e05c87db0c321cec5aa8011001a052c87980f301ea457c144805502e6509410e89bb1126246c47083b7068e002c601811b310104861f7831c823714742a191df1821010e0218308822f027c92e409d813a2efa06ac11704b2007455985e7034e001c67d80d50a5a528c33a874d1722048c0d9411986421cbc12c833902a1045e0088bcd013a150c0d18bbe822b0044191411180de2f6c062cba1172e0cbc0888467018a03c2088cba1172e03c40888bd70c661c8408a8b6d01fe0aa4c3c9423136615745e385ed12c5045607889bb0227603c5db40c5818a2db2088cba1172e0cbc04e8bbf09962f749e28bcd01e2) (q (ReplayFast.packedGroup 6 0x334988820718e603042a740158026002403f8619002a00bc0038077006a0f2c19d87710776174c20e97151175004e005862b0011002e01780090c3201dc00482550336004c0058b6716c1004e0048255033616a400980210405004e00482550336002eab98aec8013004c00e92370012028401140098016001c00e89a700120ff400d40098e6a00744d3800b001209d4bbd812b0031002e012800b19fa010a012c00b29463962011c06d00ca002a00ec02f000e0ef4041802f14da001a00dcda31c7a03e43d08d67065e292c0908c9a8033004c9844015807a026400d801912e60f741a180150062002a00ac1d5002a01c406583f5027a0564995801c8033006c011801900a9008e012800b0033004400380230031009601181d503ee4cb4044402384aa00ac0138025007e006c02080dd004501060058e590016302ca3c95f116b207844b04025805600fc00d8003004e02641fe80cf083e09540208073009e59bc60580248083060c013800b05420114a4680df00c629bc6798104805700d40158098806b0ff4018402b807e1864a8d804d149200ac008800700ee02544b9936914da1b9c8c88fcd00d6093401a8176807f186401e803f0022001c0d68076807f00f400d807915b2212201ec3fd002200e6003802f8016009c72c800b0096010a012c00b0022028c03440238016024c20f401d803a105a00dc0390082008c9cf801b0112498c00895f3010e1562011c0390046002c15a80890216010a011c02f0072009c011814b007d008e01c80270046012c01e40238072009c0118011001600948d98068805f00bc01c80418076009a01fc039273e0ad412a841f00ba162201dc00b0076010a01ec0390086002a017c02f00734e7c018c007002100be02d800a804b4e7c00381f70015008e9cf8011000e002ca518cf314dd0056061840d01dd00460788015004a008c5eb864d00222f345e3801300662db4008800301ca2f4c5c282430bfe44745df87d701090096008802317ae00545ee800301ca2f4c5b6804100662e14017803d1372233c0734023802a2f740118bd3004a2f341098bb6804b2db40118bd3002a197c9bf94e7170a18cc5ee8bc7002200945b8872900722ebc0588bab095200c201cc72916da008c5e980150c662f745e384ab00632c944b6962d172d00969cf804080472f1c0088003014a008c06b8baf0c16023c5df4023804600f44dd80010022000c0128b710f0221046274025802a004c5e6927f16da2f743e28bc70022000c39480750c022eac5d7811525a603b2011c01100662db4387801517ba1e845e380111742027408082a9167a26ec4d98cdd0aba2ebc07f8bcd0026180c005802317562e5c04d896305562dc200ac01100de2e140128bd7002a19fc05c8bd329ce2db2012c01100de000c072808a802b0044037801516e2047c04540158022000c039806f178e00445b6803d0e1e0a944dd8cdd01362ebc03d8baa802300541ea8039004a007408180310836004414e800b0a5a3962018c015013a00c401c80d116e20f941fe8b8501e22db457589b902c6251c28e80bc804b00e40124031802a125c00a809d08c200e40188255172e177c2ee80250ebe2c5c589841501ee00fc0298af107c61b9cafe808a807300e400a8497016a5f2201cc015188100965b8800d06162db200ac015004a036c5e68013021200c2012c0150176005401c800f004900e60238015007203c2023c11301e100e65c28b97178e002c4dc8bb70116159c3078047175e03245eb40258faa025419d8435029200e4ae74015802a03c45ee8b6d004a2e148e089b9128e2e5cb78867f01ea4fa402b4025818a2db45ee801507fa4e7c5cb8b710fca22e40d68bd6802b03141e48025005e0014047801500260202012c025018b031400040d181a62daa05ec2590b7604a45cb40b5813a462c0ae817d04a90246001841e811b1d345168072806b00d405e406583aa02d4046402d835e009e0058805001606fc01391b30059009ea5180d100ca066c303802701a2066c0714065804e528c06882591722069a013c0af004e03449ca8258804f009c0008a0300ca50140574027815e0244a518607013a4e7c0134091801607b4068809100fd034600984a10015019637786f901c20ad40328510819f483c20f40cb99ce103465a40bb82220002057c1ed040a002a04cc003083901e672c800a80d307f481b4063813e4c6c06580d880b703e430180ba805b07b4005401f836a043c208823d061609aa005c00b1872007c0018127184a018c0728c330c662fb460b809917e200b45f2401f824e02640058c39182e2fb45f88469015e26e2005c01f0132002c380805b019e01e49e283bd13c6305c5fd8c1d18661eaca5785650c6626e40348bf0819f118403cc079003e016c04c800b101a03cc5f680cf0b8e26e45aa88cf182e59645f8840b280e0e9c0f940cf81320fd4074407981b6007a02dc05b08c2033a02dc01f0132002c03c8b55182e30745fd8c2500b62fc2067c063184901e600f93c50001016e3d587cf065e2ba4411401f8132049c5f68be5238226e44a3801f18720eb40ab8a8f182d007e096801b001a30a40938c250bfe30743ea807900c61edc06787ff003e0c2c30086a10d6a016c5f38c1101a21cdcc054127824e2fec1fe812d8132001422d8b54824f) (ReplayFast.packedGroup 4 0x11000200240018039002e04649b440018002002c003801880030004009849f0012001c00280b300fa02dc0444005800a0034b37800f001a555cbbd40138002001c00783bd0051003e0038088801700bc00380050002006c0078274800b00dc0024007801a00ec009800b0146002400a807f0ba6001c0068c73041204742d184352daa000c0488117016d005600980090016028c053819b29c601fc2e9811b000e025400695730b7603ac04f80150366048c04689830a5a019c03980ad01561bac33f8651024a26841c187c307ca0e9c00e8a77188603f43d0870f00a10076006801300fe55cc04f800901d6066c003800b29c6028c2e980150366048c04689830a5a01cc0538067140a52540638b5700be13e41764015801200ca009c013001a55cc12a4013801a002431580fb10be5dea006c00d17225a84013400d8092009a005c61900ed00260048619005e01dc00980090016538c0069457015d004e69c800d80120054016800b0c3202fca71801300fe02a42e9801d001a007c0108b9f2d4100860048015005a186405f800b29c6004c03f85d301520074006801f08360f9406a94bf00b20c1c05184bd0b1a2e6c45d8061149a310c07e956b08fe13e421881e4803f10540838558801b007c006401d8002025404b810d016e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38673 : (runProg 6 (evenMask 217) (s38673,get4 s38673 0) p38673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h91 h95 h96 h106 h109 h127 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38673 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3100 u128 128),Z7082,(R u1 Z4 1)⟩,⟨(R (R Z752 u80 80) u95 95),(R Z4126 u86 86),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨Z1533,Z4999,Z1533,Z1533⟩,⟨(R u47 Z2403 47),(R Z5783 u106 106),(R u47 Z2403 47),(R u47 Z2403 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3443,(R Z7297 u80 80),(R u68 Z171 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4366 u63 63) u91 91) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5137 u63 63) u86 86) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,Z6188,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z373 68),Z3632,Z7512,(R u68 Z373 68)⟩,⟨(R Z1179 u95 95),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1990,Z5358,Z1990,Z1990⟩,⟨(R u53 Z2755 53),Z6719,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3808,(R (R Z7772 u46 46) u95 95),(R u68 Z587 68)⟩,⟨Z1337,(R Z4794 u78 78),Z1337,Z1337⟩,⟨(R Z2157 u46 46),(R (R Z5531 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6874 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3183 u46 46),(R Z7124 u46 46),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4177 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5033 u109 109),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2472,(R Z5823 u109 109),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z213 65),Z3491,(R (R Z7376 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),Z4410,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5182 u63 63) u86 86) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2694,(R (R Z6398 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z428 65),Z3690,(R (R Z7577 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u96 Z1228 96),(R (R Z4690 u63 63) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2033,Z5397,Z2033,Z2033⟩,⟨(R u53 Z2807 53),(R Z6764 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z620,Z3856,(R (R Z7832 u64 64) u128 128),Z620⟩,⟨Z1364,(R (R (R Z4825 u63 63) u78 78) u127 127),Z1364,Z1364⟩,⟨Z2217,Z5570,Z2217,Z2217⟩,⟨(R u57 Z2947 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3335,(R (R Z7151 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨Z879,(R (R Z4249 u63 63) u127 127),Z879,Z879⟩,⟨Z1729,(R (R Z5063 u86 86) u106 106),Z1729,Z1729⟩,⟨Z2560,(R (R Z5856 u63 63) u127 127),Z2560,Z2560⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3548,(R (R Z7430 u46 46) u80 80),(R (R Z279 u78 78) u86 86)⟩,⟨Z1082,Z4520,Z1082,Z1082⟩,⟨Z1928,Z5255,Z1928,Z1928⟩,⟨Z2715,Z6508,Z2715,Z2715⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3727,(R Z7658 u95 95),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),(R (R Z4730 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2062,(R (R Z5417 u63 63) u127 127),Z2062,Z2062⟩,⟨Z2878,Z6796,Z2878,Z2878⟩⟩,⟨⟨Z660,Z3881,Z660,Z660⟩,⟨Z1436,(R (R Z4876 u78 78) u109 109),Z1436,Z1436⟩,⟨Z2248,(R Z5684 u109 109),Z2248,Z2248⟩,⟨(R Z2998 u106 106),Z6990,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3385,(R (R Z7198 u46 46) u80 80),(R u4 Z150 4)⟩,⟨Z935,Z4306,Z935,Z935⟩,⟨Z1789,(R (R (R Z5092 u86 86) u91 91) u106 106),Z1789,Z1789⟩,⟨Z2622,Z6076,Z2622,Z2622⟩⟩,⟨⟨Z333,Z3583,(R (R (R Z7457 u46 46) u80 80) u95 95),Z333⟩,⟨Z1137,(R (R (R Z4587 u63 63) u106 106) u127 127),Z1137,Z1137⟩,⟨Z1964,(R Z5318 u91 91),Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3776,(R (R Z7732 u64 64) u128 128),(R Z545 u91 91)⟩,⟨Z1314,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1314,Z1314⟩,⟨Z2082,(R Z5475 u91 91),Z2082,Z2082⟩,⟨(R Z2909 u128 128),(R Z6844 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z711,(R Z4021 u78 78),Z711,Z711⟩,⟨Z1498,(R Z4910 u86 86),Z1498,Z1498⟩,⟨(R Z2289 u106 106),(R (R Z5746 u63 63) u127 127),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3062,Z7048,Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u128 128),(R Z7091 u46 46),(R u1 Z9 1)⟩,⟨(R (R (R Z756 u80 80) u95 95) u111 111),(R Z4134 u86 86),(R (R (R Z756 u80 80) u95 95) u111 111),(R (R (R Z756 u80 80) u95 95) u111 111)⟩,⟨Z1565,Z5005,Z1565,Z1565⟩,⟨(R u47 Z2410 47),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨Z175,Z3454,(R (R (R Z7306 u64 64) u80 80) u128 128),Z175⟩,⟨(R u4 Z987 4),Z4374,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),(R (R Z5150 u86 86) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2673,(R Z6258 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z389 1),Z3639,Z7526,(R u1 Z389 1)⟩,⟨Z1185,(R (R Z4670 u63 63) u127 127),Z1185,Z1185⟩,⟨Z2010,(R (R Z5372 u63 63) u127 127),Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z6732,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z602,Z3827,(R (R (R Z7796 u64 64) u95 95) u128 128),Z602⟩,⟨Z1342,(R (R Z4801 u78 78) u91 91),Z1342,Z1342⟩,⟨(R Z2161 u46 46),(R (R Z5543 u106 106) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6886 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3205 u128 128),(R Z7133 u46 46),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4187 u63 63) u86 86) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1680,(R (R Z5041 u63 63) u127 127),Z1680,Z1680⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z5831 u63 63) u109 109) u127 127),(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z228,Z3501,(R (R Z7391 u64 64) u128 128),Z228⟩,⟨(R u53 Z1032 53),(R (R Z4420 u63 63) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R (R Z5189 u63 63) u86 86) u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2698,Z6424,Z2698,Z2698⟩⟩,⟨⟨Z446,Z3696,(R Z7588 u95 95),Z446⟩,⟨(R u57 Z1242 57),(R (R Z4705 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2046,Z5403,Z2046,Z2046⟩,⟨(R u53 Z2819 53),Z6774,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z639,Z3861,(R (R (R Z7845 u46 46) u64 64) u128 128),Z639⟩,⟨Z1396,(R Z4843 u78 78),Z1396,Z1396⟩,⟨Z2225,Z5582,Z2225,Z2225⟩,⟨(R u57 Z2951 57),(R Z6940 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,(R Z7168 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z888,Z4257,Z888,Z888⟩,⟨Z1739,(R (R Z5073 u86 86) u91 91),Z1739,Z1739⟩,⟨Z2583,(R (R Z5865 u63 63) u127 127),Z2583,Z2583⟩⟩,⟨⟨Z303,Z3559,(R (R Z7440 u46 46) u80 80),Z303⟩,⟨Z1090,(R (R Z4552 u63 63) u127 127),Z1090,Z1090⟩,⟨(R Z1945 u46 46),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2721 53),Z6538,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,Z3733,(R (R Z7677 u64 64) u128 128),Z493⟩,⟨Z1290,(R (R Z4736 u78 78) u91 91),Z1290,Z1290⟩,⟨Z2067,(R Z5427 u91 91),Z2067,Z2067⟩,⟨(R Z2883 u64 64),Z6806,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z669,(R (R Z3977 u78 78) u86 86),Z669,Z669⟩,⟨Z1447,(R Z4883 u78 78),Z1447,Z1447⟩,⟨Z2256,(R (R Z5697 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u57 Z3003 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3413,(R (R Z7226 u64 64) u128 128),(R u68 Z159 68)⟩,⟨Z947,(R (R Z4312 u63 63) u127 127),Z947,Z947⟩,⟨Z1799,(R (R (R (R Z5101 u63 63) u86 86) u91 91) u127 127),Z1799,Z1799⟩,⟨Z2637,Z6114,Z2637,Z2637⟩⟩,⟨⟨(R u4 Z340 4),Z3591,(R (R (R Z7467 u64 64) u80 80) u128 128),(R u4 Z340 4)⟩,⟨Z1152,Z4611,Z1152,Z1152⟩,⟨Z1970,Z5328,Z1970,Z1970⟩,⟨(R u117 Z2742 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3783,(R Z7739 u95 95),(R u4 Z554 4)⟩,⟨Z1319,(R (R Z4764 u78 78) u86 86),Z1319,Z1319⟩,⟨(R u57 Z2091 57),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2916 57),(R Z6849 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4046 u63 63) u78 78) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1506,Z4941,Z1506,Z1506⟩,⟨Z2293,(R (R (R Z5760 u63 63) u106 106) u127 127),Z2293,Z2293⟩,⟨(R Z3075 u64 64),Z7062,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3123 53) 57),(R Z7103 u46 46),(R u1 Z15 1)⟩,⟨Z771,(R (R Z4152 u86 86) u106 106),Z771,Z771⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R Z5011 u63 63) u127 127),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u47 Z2419 47),(R (R Z5806 u63 63) u127 127),(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3470,(R (R Z7342 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u68 Z1002 68),Z4393,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5164 u63 63) u86 86) u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z3645,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u1 Z398 1)⟩,⟨(R Z1207 u32 32),Z4677,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2024 u111 111),(R Z5378 u106 106),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u53 Z2763 53),(R Z6739 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z607,Z3832,(R Z7804 u46 46),Z607⟩,⟨Z1347,(R (R Z4808 u78 78) u91 91),Z1347,Z1347⟩,⟨(R u47 Z2195 47),(R Z5548 u106 106),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 Z2939 121),Z6901,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3209,(R Z7138 u95 95),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4196 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),Z5048,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5838,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z244,Z3530,(R Z7398 u80 80),Z244⟩,⟨Z1044,Z4489,Z1044,Z1044⟩,⟨(R u53 Z1891 53),(R Z5200 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2704,(R Z6457 u95 95),Z2704,Z2704⟩⟩,⟨⟨Z453,Z3710,(R Z7597 u95 95),Z453⟩,⟨(R u57 Z1250 57),(R (R Z4717 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2053,(R (R Z5407 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u117 Z2836 117),(R Z6783 u80 80),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z3868,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1404,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1404,Z1404⟩,⟨(R Z2237 u111 111),(R (R Z5662 u63 63) u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6950 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,Z7178,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z913 u86 86),(R Z4275 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1761,(R Z5079 u86 86),Z1761,Z1761⟩,⟨Z2602,(R (R Z5871 u63 63) u127 127),Z2602,Z2602⟩⟩,⟨⟨Z317,Z3568,(R Z7448 u80 80),Z317⟩,⟨Z1099,(R Z4561 u106 106),Z1099,Z1099⟩,⟨(R Z1949 u46 46),(R (R Z5297 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2726 53),(R Z6553 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z518,Z3739,(R Z7693 u46 46),Z518⟩,⟨Z1299,(R Z4747 u78 78),Z1299,Z1299⟩,⟨Z2072,(R Z5451 u91 91),Z2072,Z2072⟩,⟨Z2895,(R Z6825 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R Z677 u46 46),(R Z3988 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1471,(R Z4891 u78 78),Z1471,Z1471⟩,⟨Z2268,(R (R Z5706 u63 63) u127 127),Z2268,Z2268⟩,⟨(R Z3024 u63 63),(R Z7018 u46 46),(R Z3024 u63 63),(R Z3024 u63 63)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3420,(R Z7248 u95 95),(R u68 Z163 68)⟩,⟨Z966,(R Z4333 u91 91),Z966,Z966⟩,⟨Z1808,(R Z5109 u86 86),Z1808,Z1808⟩,⟨Z2658,Z6130,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z347 4),Z3596,(R (R (R Z7482 u64 64) u80 80) u128 128),(R u4 Z347 4)⟩,⟨Z1158,(R Z4621 u109 109),Z1158,Z1158⟩,⟨Z1974,Z5333,Z1974,Z1974⟩,⟨(R u117 Z2747 117),(R (R Z6686 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3789,(R (R Z7753 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1327,(R (R (R Z4783 u63 63) u78 78) u127 127),Z1327,Z1327⟩,⟨(R u57 Z2100 57),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R Z6854 u95 95),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z719,Z4088,Z719,Z719⟩,⟨Z1510,(R (R (R Z4965 u63 63) u91 91) u127 127),Z1510,Z1510⟩,⟨Z2388,(R Z5768 u106 106),Z2388,Z2388⟩,⟨Z3086,(R Z7072 u80 80),Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3179 u46 46) u64 64),Z7116,(R u65 Z21 65)⟩,⟨(R Z781 u32 32),(R Z4165 u86 86),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5022,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2454,(R (R Z5816 u63 63) u127 127),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z206 65),Z3475,(R Z7358 u46 46),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4402,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),(R Z5176 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2689,Z6358,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z421 65),Z3674,(R (R Z7556 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R u96 Z1216 96),Z4682,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2028 u111 111),(R Z5390 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2784 117),(R Z6744 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z614,Z3839,(R (R Z7822 u64 64) u128 128),Z614⟩,⟨Z1358,(R Z4814 u78 78),Z1358,Z1358⟩,⟨Z2204,(R Z5562 u109 109),Z2204,Z2204⟩,⟨(R u121 Z2943 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3323,(R Z7143 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z869,Z4220,Z869,Z869⟩,⟨Z1720,(R (R Z5055 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5848,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z251,Z3536,(R (R Z7414 u80 80) u95 95),Z251⟩,⟨(R u117 Z1069 117),(R (R Z4510 u63 63) u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R Z5218 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2709,(R (R Z6491 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z462,Z3716,(R (R (R Z7629 u46 46) u64 64) u128 128),Z462⟩,⟨Z1256,(R (R Z4726 u63 63) u127 127),Z1256,Z1256⟩,⟨Z2058,Z5412,Z2058,Z2058⟩,⟨(R Z2857 u127 127),(R (R Z6789 u46 46) u80 80),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z654,Z3876,Z654,Z654⟩,⟨(R u96 Z1431 96),(R (R Z4868 u78 78) u109 109),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2241 u111 111),(R (R (R Z5671 u63 63) u106 106) u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2976 121),Z6966,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,(R Z7191 u80 80),(R u4 Z145 4)⟩,⟨Z917,Z4291,Z917,Z917⟩,⟨Z1765,(R Z5083 u86 86),Z1765,Z1765⟩,⟨Z2609,(R (R Z6028 u64 64) u128 128),Z2609,Z2609⟩⟩,⟨⟨Z328,Z3574,(R (R Z7453 u80 80) u95 95),Z328⟩,⟨Z1129,(R Z4577 u106 106),Z1129,Z1129⟩,⟨Z1955,(R (R Z5311 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u53 Z2732 53),(R (R Z6568 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3760,(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z540 u91 91)⟩,⟨Z1310,(R (R Z4752 u78 78) u86 86),Z1310,Z1310⟩,⟨Z2078,(R (R Z5464 u91 91) u106 106),Z2078,Z2078⟩,⟨Z2904,(R (R Z6838 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z707,(R Z4001 u78 78),Z707,Z707⟩,⟨Z1481,(R Z4898 u78 78),Z1481,Z1481⟩,⟨Z2276,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2276,Z2276⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3427,(R Z7274 u46 46),(R u68 Z167 68)⟩,⟨Z970,(R Z4346 u91 91),Z970,Z970⟩,⟨Z1816,(R (R Z5128 u86 86) u106 106),Z1816,Z1816⟩,⟨Z2662,(R (R Z6166 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u68 Z361 68),Z3613,Z7499,(R u68 Z361 68)⟩,⟨Z1174,(R Z4637 u109 109),Z1174,Z1174⟩,⟨(R u47 Z1982 47),Z5352,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2751 117),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3801,(R Z7759 u46 46),(R u68 Z574 68)⟩,⟨Z1333,(R Z4788 u78 78),Z1333,Z1333⟩,⟨(R u121 Z2125 121),Z5525,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6861,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u47 Z723 47),(R (R Z4119 u63 63) u127 127),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1520,Z4977,Z1520,Z1520⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5776 u106 106),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3093,(R Z7077 u80 80),Z3093,Z3093⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3101 u128 128),Z7085,(R u1 Z5 1)⟩,⟨(R (R Z753 u80 80) u111 111),(R (R Z4129 u86 86) u91 91),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u96 Z1539 96),(R (R Z5001 u63 63) u127 127),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 Z2405 47),(R Z5784 u106 106),(R u47 Z2405 47),(R u47 Z2405 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3445,(R (R Z7298 u80 80) u95 95),(R u68 Z172 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R (R (R Z5147 u63 63) u86 86) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2668,Z6208,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z379 68),Z3633,(R Z7518 u46 46),(R u68 Z379 68)⟩,⟨(R Z1180 u95 95),Z4649,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u47 Z1995 47),(R (R Z5362 u63 63) u127 127),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2756 53),Z6726,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3809,(R (R Z7783 u46 46) u95 95),(R u68 Z592 68)⟩,⟨Z1338,(R Z4795 u78 78),Z1338,Z1338⟩,⟨(R Z2158 u46 46),(R Z5534 u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2932 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3184 u46 46) u64 64),(R (R Z7127 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u1 Z819 1),(R Z4178 u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1659,(R Z5034 u109 109),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5824 u109 109),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z3495,(R Z7379 u46 46),(R u65 Z214 65)⟩,⟨Z1023,(R (R Z4417 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u68 Z1864 68),(R Z5183 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2695,(R (R Z6400 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z430 65),Z3691,Z7578,(R u65 Z430 65)⟩,⟨(R Z1231 u86 86),(R (R Z4691 u63 63) u127 127),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2038,Z5399,Z2038,Z2038⟩,⟨(R u53 Z2809 53),Z6769,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z621,Z3858,(R (R Z7836 u64 64) u128 128),Z621⟩,⟨Z1365,(R Z4840 u78 78),Z1365,Z1365⟩,⟨Z2219,(R (R Z5571 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u57 Z2948 57),(R Z6934 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,(R (R Z7157 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R Z4250 u63 63) u127 127),Z882,Z882⟩,⟨Z1734,(R (R Z5065 u86 86) u109 109),Z1734,Z1734⟩,⟨Z2576,(R (R Z5859 u63 63) u127 127),Z2576,Z2576⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3550,(R (R (R Z7433 u64 64) u80 80) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨Z1084,(R (R Z4549 u63 63) u127 127),Z1084,Z1084⟩,⟨Z1931,(R (R Z5257 u63 63) u127 127),Z1931,Z1931⟩,⟨Z2716,(R (R Z6529 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R Z490 u106 106),Z3729,(R (R (R Z7659 u64 64) u95 95) u128 128),(R Z490 u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z4731 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2064,(R Z5419 u91 91),Z2064,Z2064⟩,⟨(R Z2880 u64 64),(R Z6797 u95 95),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z663,Z3910,Z663,Z663⟩,⟨(R u96 Z1438 96),(R (R Z4877 u78 78) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2250,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨Z2999,(R (R Z6991 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3386,(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z152 4)⟩,⟨Z938,(R (R Z4309 u63 63) u127 127),Z938,Z938⟩,⟨Z1790,(R (R Z5093 u86 86) u91 91),Z1790,Z1790⟩,⟨Z2623,(R (R Z6098 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z334,Z3585,(R (R Z7459 u80 80) u95 95),Z334⟩,⟨Z1140,(R (R (R Z4588 u63 63) u106 106) u127 127),Z1140,Z1140⟩,⟨Z1965,(R (R Z5319 u91 91) u109 109),Z1965,Z1965⟩,⟨(R u117 Z2739 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z546,Z3778,(R Z7735 u95 95),Z546⟩,⟨Z1315,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1315,Z1315⟩,⟨Z2083,(R (R (R Z5480 u63 63) u91 91) u127 127),Z2083,Z2083⟩,⟨(R Z2910 u128 128),Z6846,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u47 Z712 47),(R Z4025 u78 78),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R Z1499 u95 95),(R Z4918 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2290 u106 106),(R (R Z5749 u63 63) u127 127),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3072,(R (R Z7052 u64 64) u128 128),Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3105,(R (R Z7094 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4141 u86 86),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1567,Z5006,Z1567,Z1567⟩,⟨(R u47 Z2412 47),(R Z5790 u109 109),(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3456,Z7310,(R u1 Z176 1)⟩,⟨(R u4 Z989 4),Z4377,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),(R (R Z5152 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,(R Z6260 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z392 1),Z3641,(R (R Z7530 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1186,(R (R Z4671 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2013,(R (R Z5374 u106 106) u109 109),Z2013,Z2013⟩,⟨(R u53 Z2760 53),(R Z6733 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z603,Z3828,Z7797,Z603⟩,⟨Z1343,(R (R Z4802 u78 78) u91 91),Z1343,Z1343⟩,⟨(R Z2162 u46 46),(R Z5544 u106 106),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),Z6896,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3206 u128 128),Z7135,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4188 u63 63) u86 86) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),Z5042,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z5834 u63 63) u109 109) u127 127),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z237,Z3505,(R Z7393 u46 46),Z237⟩,⟨(R u53 Z1038 53),(R Z4473 u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R (R (R Z5191 u63 63) u86 86) u127 127),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2700,Z6430,Z2700,Z2700⟩⟩,⟨⟨Z447,Z3697,Z7591,Z447⟩,⟨(R u57 Z1244 57),(R (R Z4706 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2047,Z5404,Z2047,Z2047⟩,⟨(R u53 Z2822 53),(R Z6775 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z646 u78 78),Z3862,(R (R Z7848 u64 64) u128 128),(R Z646 u78 78)⟩,⟨Z1397,(R (R (R Z4848 u63 63) u78 78) u127 127),Z1397,Z1397⟩,⟨Z2230,(R (R Z5583 u63 63) u127 127),Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z6941 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨Z899,Z4258,Z899,Z899⟩,⟨Z1744,(R Z5074 u86 86),Z1744,Z1744⟩,⟨Z2585,(R (R Z5867 u63 63) u127 127),Z2585,Z2585⟩⟩,⟨⟨Z304,Z3563,(R (R (R Z7443 u64 64) u80 80) u128 128),Z304⟩,⟨Z1093,(R Z4553 u106 106),Z1093,Z1093⟩,⟨(R Z1946 u46 46),(R (R Z5284 u63 63) u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2722 53),Z6542,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z512,Z3735,(R (R Z7681 u64 64) u128 128),Z512⟩,⟨Z1291,(R Z4737 u78 78),Z1291,Z1291⟩,⟨Z2068,(R (R (R Z5430 u63 63) u91 91) u127 127),Z2068,Z2068⟩,⟨(R Z2884 u64 64),(R Z6814 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z3978 u78 78) u86 86),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1464,(R Z4885 u78 78),Z1464,Z1464⟩,⟨Z2258,Z5699,Z2258,Z2258⟩,⟨(R u57 Z3013 57),Z7009,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3415,(R (R Z7237 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z950,(R Z4313 u91 91),Z950,Z950⟩,⟨Z1802,(R Z5103 u86 86),Z1802,Z1802⟩,⟨Z2639,Z6118,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z341 4),Z3593,(R (R (R Z7473 u64 64) u80 80) u128 128),(R u4 Z341 4)⟩,⟨Z1153,(R (R Z4617 u63 63) u127 127),Z1153,Z1153⟩,⟨Z1971,Z5329,Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R (R Z6671 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3784,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u4 Z555 4)⟩,⟨Z1322,(R (R Z4765 u78 78) u86 86),Z1322,Z1322⟩,⟨(R u57 Z2093 57),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2917 57),(R Z6850 u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z716,(R (R (R Z4047 u63 63) u78 78) u127 127),Z716,Z716⟩,⟨Z1507,(R Z4942 u106 106),Z1507,Z1507⟩,⟨(R Z2294 u106 106),(R (R Z5762 u106 106) u109 109),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3076,(R Z7064 u46 46),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 (R u117 Z3136 117) 121),(R (R Z7106 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z773,(R (R Z4157 u86 86) u109 109),Z773,Z773⟩,⟨(R (R Z1578 u32 32) u63 63),(R Z5014 u106 106),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R (R u47 Z2424 47) u63 63),(R (R Z5810 u63 63) u127 127),(R (R u47 Z2424 47) u63 63),(R (R u47 Z2424 47) u63 63)⟩⟩,⟨⟨(R u1 Z188 1),Z3471,(R (R Z7352 u64 64) u128 128),(R u1 Z188 1)⟩,⟨(R u68 Z1004 68),Z4397,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),(R (R Z5169 u86 86) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z404 1),Z3647,(R Z7542 u46 46),(R u1 Z404 1)⟩,⟨(R Z1208 u32 32),Z4678,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2025 u111 111),(R (R (R Z5381 u63 63) u106 106) u127 127),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2780 117),Z6740,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z608,Z3833,(R (R Z7807 u64 64) u128 128),Z608⟩,⟨Z1348,(R (R Z4809 u78 78) u91 91),Z1348,Z1348⟩,⟨(R u47 Z2196 47),(R (R (R Z5550 u63 63) u106 106) u127 127),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2940 121),(R Z6902 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7139 u95 95),(R u65 Z34 65)⟩,⟨(R u65 Z854 65),Z4198,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R (R Z5050 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5839,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z248,Z3531,(R Z7401 u80 80),Z248⟩,⟨(R u117 Z1062 117),Z4497,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z5204,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2705,Z6468,Z2705,Z2705⟩⟩,⟨⟨Z456,Z3712,(R Z7603 u95 95),Z456⟩,⟨(R u57 Z1251 57),(R (R Z4718 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2055,Z5408,Z2055,Z2055⟩,⟨(R u117 Z2844 117),(R (R Z6784 u80 80) u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3873,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1415 u32 32),(R (R Z4861 u78 78) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2238 u111 111),(R (R Z5664 u106 106) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z2956 57),(R Z6955 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3372,(R Z7179 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z914,(R Z4281 u109 109),Z914,Z914⟩,⟨(R Z1762 u106 106),(R (R Z5080 u86 86) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,(R (R Z5872 u63 63) u127 127),Z2606,Z2606⟩⟩,⟨⟨Z321,Z3569,(R (R Z7449 u46 46) u80 80),Z321⟩,⟨Z1100,(R Z4565 u106 106),Z1100,Z1100⟩,⟨(R Z1950 u46 46),(R (R Z5302 u63 63) u127 127),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z6565 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z523,Z3741,(R (R Z7696 u64 64) u128 128),Z523⟩,⟨Z1300,(R Z4748 u78 78),Z1300,Z1300⟩,⟨Z2073,(R (R (R Z5453 u63 63) u91 91) u127 127),Z2073,Z2073⟩,⟨Z2897,(R (R Z6828 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z3989 u78 78) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1472,(R (R (R Z4893 u63 63) u78 78) u127 127),Z1472,Z1472⟩,⟨Z2273,(R (R Z5707 u63 63) u127 127),Z2273,Z2273⟩,⟨(R u121 Z3027 121),(R (R Z7021 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3422,(R (R Z7256 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z967 u91 91),(R Z4335 u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1813,(R Z5111 u86 86),Z1813,Z1813⟩,⟨Z2659,Z6131,Z2659,Z2659⟩⟩,⟨⟨(R u4 Z351 4),Z3603,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R u4 Z351 4)⟩,⟨Z1161,(R Z4625 u109 109),Z1161,Z1161⟩,⟨Z1975,Z5334,Z1975,Z1975⟩,⟨(R u117 Z2748 117),(R (R Z6688 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3793,Z7754,(R u4 Z563 4)⟩,⟨Z1329,(R (R Z4784 u78 78) u91 91),Z1329,Z1329⟩,⟨(R u57 Z2102 57),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2922 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u47 Z720 47),Z4096,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1517,Z4968,Z1517,Z1517⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z5770 u106 106),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3087,(R (R Z7073 u80 80) u95 95),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3180 u64 64),(R (R Z7117 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R Z782 u32 32),(R Z4166 u86 86),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z5027,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨(R u47 Z2459 47),(R Z5817 u109 109),(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3477,(R (R Z7361 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),Z4405,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5177 u63 63) u86 86) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6362,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z422 65),Z3675,(R Z7562 u46 46),(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),Z4683,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2029 u111 111),(R Z5392 u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2785 117),Z6746,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z615,Z3840,(R Z7823 u46 46),Z615⟩,⟨Z1359,(R (R Z4818 u78 78) u109 109),Z1359,Z1359⟩,⟨(R u47 Z2207 47),(R Z5563 u109 109),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2944 121),(R Z6917 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3325,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R Z4224 u109 109),Z873,Z873⟩,⟨Z1723,(R (R Z5056 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5849 u63 63) u127 127),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z254,Z3538,(R (R Z7419 u46 46) u80 80),Z254⟩,⟨(R Z1070 u86 86),(R (R Z4511 u63 63) u127 127),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u117 Z1913 117),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2710,(R (R Z6492 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨Z464,Z3719,(R (R Z7642 u64 64) u128 128),Z464⟩,⟨(R u121 Z1268 121),(R (R Z4727 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z5413,Z2059,Z2059⟩,⟨Z2859,(R Z6791 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z655,Z3877,Z655,Z655⟩,⟨(R u96 Z1432 96),(R Z4869 u78 78),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2242,(R (R Z5679 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3378,(R Z7192 u80 80),(R u4 Z146 4)⟩,⟨Z919,Z4297,Z919,Z919⟩,⟨Z1782,(R Z5084 u86 86),Z1782,Z1782⟩,⟨Z2610,Z6036,Z2610,Z2610⟩⟩,⟨⟨Z329,Z3575,(R (R Z7454 u80 80) u95 95),Z329⟩,⟨Z1130,(R Z4579 u106 106),Z1130,Z1130⟩,⟨Z1961,(R (R Z5312 u63 63) u127 127),Z1961,Z1961⟩,⟨(R u53 Z2735 53),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z541,Z3762,(R (R Z7722 u64 64) u128 128),Z541⟩,⟨Z1311,(R (R (R Z4753 u78 78) u86 86) u91 91),Z1311,Z1311⟩,⟨Z2079,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2079,Z2079⟩,⟨(R Z2906 u128 128),(R Z6839 u95 95),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z708,(R Z4005 u78 78),Z708,Z708⟩,⟨(R Z1495 u95 95),(R (R (R Z4900 u63 63) u78 78) u127 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2278,(R (R Z5737 u63 63) u127 127),Z2278,Z2278⟩,⟨Z3052,(R (R Z7036 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3428,(R (R Z7282 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u4 Z973 4),(R Z4354 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,(R (R Z5130 u86 86) u109 109),Z1818,Z1818⟩,⟨Z2663,(R (R Z6168 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u68 Z366 68),Z3620,(R (R Z7500 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z4645 u63 63) u109 109) u127 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1984,(R Z5353 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2752 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3803,(R (R Z7762 u64 64) u128 128),(R u68 Z580 68)⟩,⟨Z1334,(R (R Z4789 u78 78) u106 106),Z1334,Z1334⟩,⟨Z2138,Z5526,Z2138,Z2138⟩,⟨(R u57 Z2928 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4120 u63 63) u127 127),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R Z1524 u32 32),(R (R Z4978 u63 63) u127 127),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z5778 u63 63) u106 106) u127 127),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3094,(R (R Z7078 u46 46) u80 80),Z3094,Z3094⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3102,(R Z7086 u95 95),(R u1 Z7 1)⟩,⟨(R (R (R Z754 u80 80) u95 95) u111 111),(R (R Z4130 u86 86) u91 91),(R (R (R Z754 u80 80) u95 95) u111 111),(R (R (R Z754 u80 80) u95 95) u111 111)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5002 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 Z2406 47),(R (R (R Z5785 u63 63) u106 106) u127 127),(R u47 Z2406 47),(R u47 Z2406 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3446,(R Z7301 u80 80),(R u68 Z173 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),(R (R Z5148 u86 86) u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2669,(R (R Z6232 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z384 u80 80),Z3635,(R (R Z7521 u64 64) u128 128),(R Z384 u80 80)⟩,⟨(R Z1181 u95 95),Z4651,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2007,(R Z5363 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2757 53),(R Z6727 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z595 u80 80),Z3823,(R (R (R Z7790 u64 64) u95 95) u128 128),(R Z595 u80 80)⟩,⟨Z1339,(R (R (R Z4798 u63 63) u78 78) u127 127),Z1339,Z1339⟩,⟨(R Z2159 u46 46),Z5536,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2933 121),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3203,(R Z7128 u95 95),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4185 u63 63) u86 86) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,(R Z5825 u109 109),Z2491,Z2491⟩⟩,⟨⟨(R u65 Z218 65),Z3498,(R Z7384 u46 46),(R u65 Z218 65)⟩,⟨(R u53 Z1027 53),(R (R Z4418 u63 63) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,(R Z5184 u86 86),Z1871,Z1871⟩,⟨Z2696,Z6410,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z431 65),Z3692,(R Z7584 u46 46),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z4692 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2039,Z5401,Z2039,Z2039⟩,⟨(R u53 Z2810 53),(R Z6770 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z625,Z3859,(R (R (R Z7839 u46 46) u64 64) u128 128),Z625⟩,⟨Z1367,(R (R Z4841 u78 78) u109 109),Z1367,Z1367⟩,⟨Z2223,(R (R Z5576 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R Z6936 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z885,(R (R Z4252 u63 63) u127 127),Z885,Z885⟩,⟨Z1735,(R Z5070 u86 86),Z1735,Z1735⟩,⟨Z2581,(R (R Z5861 u63 63) u127 127),Z2581,Z2581⟩⟩,⟨⟨Z281,Z3553,(R (R Z7435 u80 80) u95 95),Z281⟩,⟨Z1087,(R (R Z4550 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1937,(R (R Z5267 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2717,(R (R Z6530 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3730,(R (R Z7666 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1282 u91 91),(R (R Z4732 u63 63) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2065,(R (R Z5423 u91 91) u109 109),Z2065,Z2065⟩,⟨(R Z2881 u64 64),Z6798,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z664,(R (R Z3970 u63 63) u127 127),Z664,Z664⟩,⟨(R u96 Z1439 96),(R (R Z4880 u78 78) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2252,(R (R Z5692 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u57 Z3001 57),(R (R Z7000 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3388,Z7220,(R u4 Z157 4)⟩,⟨Z940,(R (R Z4310 u63 63) u127 127),Z940,Z940⟩,⟨Z1796,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1796,Z1796⟩,⟨Z2634,(R (R Z6100 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z335 4),Z3586,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),(R u4 Z335 4)⟩,⟨Z1146,(R Z4589 u109 109),Z1146,Z1146⟩,⟨Z1966,(R Z5323 u91 91),Z1966,Z1966⟩,⟨(R u117 Z2740 117),(R (R Z6652 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3780,(R Z7736 u95 95),(R u4 Z548 4)⟩,⟨Z1316,(R (R Z4762 u78 78) u86 86),Z1316,Z1316⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2911 u128 128),(R (R Z6847 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z713,(R Z4033 u78 78),Z713,Z713⟩,⟨Z1500,(R (R (R Z4920 u63 63) u86 86) u127 127),Z1500,Z1500⟩,⟨(R Z2291 u106 106),(R (R Z5751 u63 63) u127 127),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3073 u64 64),(R Z7053 u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 (R u53 Z3110 53) 57),(R Z7098 u95 95),(R u1 Z12 1)⟩,⟨Z759,(R Z4142 u86 86),Z759,Z759⟩,⟨Z1570,Z5009,Z1570,Z1570⟩,⟨(R u47 Z2414 47),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3458,(R (R Z7319 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u4 Z990 4),(R Z4381 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),(R (R Z5154 u86 86) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,(R (R Z6289 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z395 1),Z3642,(R Z7531 u95 95),(R u1 Z395 1)⟩,⟨Z1189,(R (R Z4672 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2016,(R Z5375 u106 106),Z2016,Z2016⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z605,Z3829,(R Z7799 u46 46),Z605⟩,⟨Z1344,(R (R (R Z4803 u78 78) u91 91) u106 106),Z1344,Z1344⟩,⟨Z2189,(R Z5545 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2937 121),(R Z6897 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u128 128),(R (R Z7136 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4189,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),Z5044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z5836 u63 63) u109 109) u127 127),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z242,Z3517,(R (R (R Z7394 u46 46) u64 64) u128 128),Z242⟩,⟨(R u53 Z1041 53),(R Z4481 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1887 53),(R (R (R Z5192 u63 63) u86 86) u127 127),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2701,(R (R Z6446 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z450,Z3707,(R Z7593 u46 46),Z450⟩,⟨(R u57 Z1245 57),(R (R Z4707 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2050,Z5405,Z2050,Z2050⟩,⟨(R u117 Z2833 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z3864,(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z647 u78 78) u109 109)⟩,⟨Z1398,(R Z4854 u78 78),Z1398,Z1398⟩,⟨Z2235,(R (R Z5585 u63 63) u127 127),Z2235,Z2235⟩,⟨(R u57 Z2953 57),(R (R Z6942 u46 46) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,(R (R Z7172 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z905,Z4265,Z905,Z905⟩,⟨Z1750,(R Z5076 u86 86),Z1750,Z1750⟩,⟨Z2598,(R (R Z5868 u63 63) u127 127),Z2598,Z2598⟩⟩,⟨⟨Z315,Z3564,(R (R Z7444 u80 80) u95 95),Z315⟩,⟨Z1097,(R Z4555 u106 106),Z1097,Z1097⟩,⟨Z1947,(R Z5286 u109 109),Z1947,Z1947⟩,⟨(R u53 Z2724 53),Z6546,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z514,Z3737,(R (R (R Z7684 u46 46) u64 64) u128 128),Z514⟩,⟨Z1294,(R (R Z4741 u78 78) u106 106),Z1294,Z1294⟩,⟨Z2070,(R Z5443 u91 91),Z2070,Z2070⟩,⟨(R Z2885 u64 64),Z6821,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z3985 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1469,(R (R (R Z4888 u63 63) u78 78) u127 127),Z1469,Z1469⟩,⟨Z2264,(R (R Z5701 u63 63) u127 127),Z2264,Z2264⟩,⟨(R u57 Z3014 57),Z7010,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3417,(R Z7244 u46 46),(R u68 Z161 68)⟩,⟨Z956,(R Z4314 u91 91),Z956,Z956⟩,⟨Z1803,(R Z5104 u86 86),Z1803,Z1803⟩,⟨Z2645,Z6126,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z345 4),Z3594,(R (R Z7475 u46 46) u80 80),(R u4 Z345 4)⟩,⟨Z1155,(R (R Z4619 u63 63) u127 127),Z1155,Z1155⟩,⟨Z1972,(R Z5330 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2744 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3786,Z7746,(R u4 Z557 4)⟩,⟨Z1325,(R (R (R (R Z4767 u63 63) u78 78) u86 86) u127 127),Z1325,Z1325⟩,⟨(R u57 Z2095 57),(R Z5504 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2918 57),(R Z6851 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z717,(R (R (R Z4048 u63 63) u78 78) u127 127),Z717,Z717⟩,⟨Z1508,(R (R Z4951 u63 63) u127 127),Z1508,Z1508⟩,⟨(R u47 Z2310 47),(R (R Z5765 u106 106) u109 109),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨(R Z3077 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u121 (R u117 Z3149 117) 121),Z7108,(R u1 Z18 1)⟩,⟨(R Z779 u32 32),(R (R Z4160 u86 86) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u96 Z1643 96),(R Z5018 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u47 Z2425 47) u63 63),(R (R Z5813 u63 63) u127 127),(R (R u47 Z2425 47) u63 63),(R (R u47 Z2425 47) u63 63)⟩⟩,⟨⟨(R u1 Z192 1),Z3472,(R Z7353 u95 95),(R u1 Z192 1)⟩,⟨(R u68 Z1006 68),Z4398,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),(R (R (R (R Z5171 u63 63) u86 86) u109 109) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z415 65),Z3651,(R (R Z7545 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u96 Z1213 96),Z4679,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,Z5387,Z2026,Z2026⟩,⟨(R u117 Z2781 117),Z6742,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z609,Z3835,(R (R (R Z7814 u46 46) u64 64) u128 128),Z609⟩,⟨Z1349,(R (R Z4811 u78 78) u91 91),Z1349,Z1349⟩,⟨Z2198,(R (R Z5558 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u121 Z2941 121),(R Z6908 u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3319,(R Z7140 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,Z4212,Z859,Z859⟩,⟨Z1706,(R (R Z5053 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5842 u63 63) u127 127),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z249,Z3533,(R (R Z7402 u80 80) u95 95),Z249⟩,⟨(R u117 Z1064 117),Z4501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R (R Z5207 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2706,(R (R Z6489 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z459,Z3713,(R (R (R Z7604 u64 64) u95 95) u128 128),Z459⟩,⟨(R u57 Z1253 57),(R (R Z4719 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2056,Z5409,Z2056,Z2056⟩,⟨(R u117 Z2845 117),(R Z6787 u80 80),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z651 u109 109),Z3874,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1419 u32 32),(R (R Z4865 u78 78) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,(R Z5666 u106 106),Z2239,Z2239⟩,⟨(R u121 Z2973 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3373,(R Z7184 u46 46),(R u4 Z143 4)⟩,⟨(R Z915 u86 86),Z4285,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1763 u106 106),(R Z5081 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z5990,Z2607,Z2607⟩⟩,⟨⟨Z322,Z3570,(R Z7451 u80 80),Z322⟩,⟨Z1101,(R Z4567 u106 106),Z1101,Z1101⟩,⟨Z1952,(R (R Z5306 u63 63) u127 127),Z1952,Z1952⟩,⟨(R u53 Z2729 53),(R (R Z6566 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z526,Z3750,(R Z7697 u95 95),Z526⟩,⟨Z1302,(R (R (R Z4750 u63 63) u78 78) u127 127),Z1302,Z1302⟩,⟨Z2076,(R (R Z5454 u91 91) u106 106),Z2076,Z2076⟩,⟨Z2898,(R Z6830 u95 95),Z2898,Z2898⟩⟩,⟨⟨Z705,(R Z3993 u78 78),Z705,Z705⟩,⟨Z1473,(R Z4895 u78 78),Z1473,Z1473⟩,⟨Z2274,(R (R (R Z5716 u63 63) u106 106) u127 127),Z2274,Z2274⟩,⟨(R u121 Z3028 121),(R (R Z7026 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3424,(R (R Z7261 u46 46) u95 95),(R u68 Z165 68)⟩,⟨(R Z968 u91 91),(R (R Z4340 u91 91) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1814,(R Z5112 u86 86),Z1814,Z1814⟩,⟨Z2660,(R Z6153 u46 46),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z352 4),Z3606,(R (R (R Z7488 u64 64) u80 80) u128 128),(R u4 Z352 4)⟩,⟨Z1165,(R Z4632 u109 109),Z1165,Z1165⟩,⟨Z1976,Z5336,Z1976,Z1976⟩,⟨(R u117 Z2749 117),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3795,(R Z7755 u46 46),(R u4 Z564 4)⟩,⟨Z1330,(R Z4785 u78 78),Z1330,Z1330⟩,⟨Z2105,Z5523,Z2105,Z2105⟩,⟨(R u57 Z2925 57),Z6857,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u47 Z721 47),Z4108,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1518,(R Z4969 u106 106),Z1518,Z1518⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z5773 u63 63) u106 106) u127 127),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3088,(R Z7074 u80 80),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3181 u46 46) u64 64),(R Z7119 u95 95),(R u65 Z23 65)⟩,⟨(R Z783 u32 32),(R Z4170 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z5028 u63 63) u127 127),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨(R u47 Z2461 47),(R Z5819 u109 109),(R u47 Z2461 47),(R u47 Z2461 47)⟩⟩,⟨⟨(R u65 Z208 65),Z3488,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),Z4406,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),(R Z5179 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2692,(R Z6368 u95 95),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z424 65),Z3677,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1218,Z4688,Z1218,Z1218⟩,⟨Z2030,(R Z5394 u109 109),Z2030,Z2030⟩,⟨(R u117 Z2787 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z618,Z3841,(R (R Z7826 u64 64) u128 128),Z618⟩,⟨Z1362,(R Z4819 u78 78),Z1362,Z1362⟩,⟨(R u47 Z2208 47),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u47 Z2208 47),(R u47 Z2208 47)⟩,⟨(R u121 Z2945 121),(R Z6923 u95 95),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3331,(R Z7148 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z875,Z4229,Z875,Z875⟩,⟨Z1724,(R Z5057 u86 86),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5851 u63 63) u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3540,(R (R (R Z7422 u64 64) u80 80) u128 128),(R (R Z275 u78 78) u86 86)⟩,⟨Z1077,(R (R Z4512 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1924,Z5231,Z1924,Z1924⟩,⟨Z2713,Z6493,Z2713,Z2713⟩⟩,⟨⟨Z466,Z3725,(R (R Z7651 u64 64) u128 128),Z466⟩,⟨(R u121 Z1270 121),(R (R Z4728 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,(R (R Z5414 u63 63) u127 127),Z2060,Z2060⟩,⟨Z2865,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2865,Z2865⟩⟩,⟨⟨Z657,Z3878,Z657,Z657⟩,⟨(R u96 Z1433 96),(R Z4871 u78 78),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2243,(R Z5680 u109 109),Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z6976,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3382,(R (R Z7193 u80 80) u95 95),(R u4 Z147 4)⟩,⟨Z924,Z4301,Z924,Z924⟩,⟨Z1787,(R (R (R Z5087 u63 63) u86 86) u127 127),Z1787,Z1787⟩,⟨Z2611,Z6052,Z2611,Z2611⟩⟩,⟨⟨Z330,Z3577,(R (R Z7455 u80 80) u95 95),Z330⟩,⟨Z1134,(R (R (R Z4585 u63 63) u106 106) u127 127),Z1134,Z1134⟩,⟨Z1962,(R Z5315 u91 91),Z1962,Z1962⟩,⟨(R u53 Z2736 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3763,(R Z7728 u46 46),(R Z543 u91 91)⟩,⟨Z1312,(R (R Z4754 u78 78) u86 86),Z1312,Z1312⟩,⟨Z2080,(R (R Z5466 u91 91) u106 106),Z2080,Z2080⟩,⟨(R Z2907 u128 128),Z6840,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u47 Z709 47),(R (R Z4009 u78 78) u106 106),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R Z1496 u95 95),(R (R (R Z4902 u63 63) u78 78) u127 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2285,Z5738,Z2285,Z2285⟩,⟨Z3060,(R Z7038 u80 80),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3430,(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u4 Z976 4),(R Z4358 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),(R Z5133 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z6182,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z367 68),Z3621,(R Z7503 u95 95),(R u68 Z367 68)⟩,⟨(R Z1177 u95 95),(R (R (R Z4646 u63 63) u109 109) u127 127),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u47 Z1985 47),(R Z5355 u109 109),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨Z2753,(R (R Z6712 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z581 68),Z3805,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1335,(R Z4792 u78 78),Z1335,Z1335⟩,⟨Z2140,Z5528,Z2140,Z2140⟩,⟨(R u57 Z2929 57),(R (R Z6868 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4122 u86 86),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u96 Z1527 96),Z4991,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5780 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3098,(R Z7080 u80 80),Z3098,Z3098⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3103 u128 128),Z7087,(R u1 Z8 1)⟩,⟨(R (R (R Z755 u80 80) u95 95) u111 111),(R Z4133 u86 86),(R (R (R Z755 u80 80) u95 95) u111 111),(R (R (R Z755 u80 80) u95 95) u111 111)⟩,⟨Z1564,(R Z5004 u109 109),Z1564,Z1564⟩,⟨(R u47 Z2408 47),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u47 Z2408 47),(R u47 Z2408 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3451,(R (R Z7303 u46 46) u80 80),(R u68 Z174 68)⟩,⟨(R u4 Z986 4),Z4373,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z5149 u86 86) u106 106) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2671,Z6253,Z2671,Z2671⟩⟩,⟨⟨Z387,Z3637,(R Z7522 u95 95),Z387⟩,⟨Z1182,Z4663,Z1182,Z1182⟩,⟨Z2009,Z5369,Z2009,Z2009⟩,⟨(R u53 Z2758 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z599,Z3826,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z599⟩,⟨Z1340,(R (R Z4799 u78 78) u91 91),Z1340,Z1340⟩,⟨Z2160,(R (R Z5541 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u121 Z2934 121),(R (R Z6883 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3204,Z7129,(R u65 Z28 65)⟩,⟨Z833,(R (R (R Z4186 u63 63) u86 86) u127 127),Z833,Z833⟩,⟨(R u1 Z1668 1),Z5038,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2502 u80 80) u111 111),(R (R (R Z5827 u63 63) u109 109) u127 127),(R (R Z2502 u80 80) u111 111),(R (R Z2502 u80 80) u111 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3500,(R (R Z7387 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u53 Z1030 53),(R (R Z4419 u63 63) u127 127),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u53 Z1874 53),(R (R (R Z5186 u63 63) u86 86) u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2697,Z6422,Z2697,Z2697⟩⟩,⟨⟨Z440,Z3694,(R (R Z7587 u64 64) u128 128),Z440⟩,⟨(R u57 Z1239 57),Z4694,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2044,(R (R Z5402 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u53 Z2818 53),Z6773,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z637,Z3860,(R (R Z7842 u64 64) u128 128),Z637⟩,⟨Z1394,(R Z4842 u78 78),Z1394,Z1394⟩,⟨Z2224,(R (R Z5580 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R (R Z6937 u80 80) u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,(R (R Z7166 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨Z887,(R Z4254 u91 91),Z887,Z887⟩,⟨Z1736,(R (R (R Z5072 u63 63) u86 86) u127 127),Z1736,Z1736⟩,⟨Z2582,(R (R Z5862 u63 63) u127 127),Z2582,Z2582⟩⟩,⟨⟨Z302,Z3555,(R Z7439 u80 80),Z302⟩,⟨Z1088,(R (R Z4551 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1940,(R Z5273 u106 106),Z1940,Z1940⟩,⟨Z2718,(R (R Z6532 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3732,(R (R Z7672 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1288,(R (R Z4733 u78 78) u86 86),Z1288,Z1288⟩,⟨Z2066,(R Z5425 u91 91),Z2066,Z2066⟩,⟨Z2882,(R (R Z6805 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z666,(R Z3976 u78 78),Z666,Z666⟩,⟨(R Z1444 u91 91),(R (R (R (R Z4882 u63 63) u78 78) u109 109) u127 127),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2254,Z5695,Z2254,Z2254⟩,⟨(R u57 Z3002 57),(R Z7007 u95 95),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3390,(R Z7223 u46 46),(R u4 Z158 4)⟩,⟨Z942,(R (R Z4311 u63 63) u127 127),Z942,Z942⟩,⟨Z1797,(R (R Z5099 u86 86) u91 91),Z1797,Z1797⟩,⟨Z2635,Z6101,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z339 4),Z3589,(R (R Z7464 u46 46) u80 80),(R u4 Z339 4)⟩,⟨Z1151,Z4599,Z1151,Z1151⟩,⟨Z1968,(R (R (R Z5326 u63 63) u91 91) u127 127),Z1968,Z1968⟩,⟨(R u117 Z2741 117),(R (R Z6669 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3782,(R (R Z7737 u46 46) u95 95),(R u4 Z551 4)⟩,⟨Z1317,(R (R Z4763 u78 78) u86 86),Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),(R Z6848 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u47 Z714 47),(R (R (R Z4045 u63 63) u78 78) u127 127),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1505,(R (R Z4936 u63 63) u127 127),Z1505,Z1505⟩,⟨(R Z2292 u106 106),(R (R Z5752 u63 63) u127 127),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3074 u64 64),Z7058,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 (R u53 Z3122 53) 57),Z7099,(R u1 Z14 1)⟩,⟨Z762,(R (R Z4149 u86 86) u106 106),Z762,Z762⟩,⟨(R (R Z1576 u32 32) u63 63),Z5010,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R u47 Z2416 47),(R (R Z5801 u63 63) u127 127),(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u1 Z181 1),Z3469,(R Z7328 u46 46),(R u1 Z181 1)⟩,⟨(R u68 Z999 68),(R Z4389 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),(R (R (R (R Z5156 u63 63) u86 86) u106 106) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2679,(R Z6310 u80 80),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z396 1),Z3644,(R Z7537 u95 95),(R u1 Z396 1)⟩,⟨Z1192,Z4674,Z1192,Z1192⟩,⟨Z2022,(R Z5376 u106 106),Z2022,Z2022⟩,⟨(R u53 Z2762 53),Z6738,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z606,Z3830,Z7801,Z606⟩,⟨Z1346,(R (R Z4807 u78 78) u91 91),Z1346,Z1346⟩,⟨(R u47 Z2194 47),(R Z5547 u106 106),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2938 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u128 128),(R Z7137 u95 95),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4194 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),(R (R Z5046 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R (R Z5837 u63 63) u109 109) u127 127),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z243,Z3527,(R (R Z7397 u64 64) u128 128),Z243⟩,⟨(R u53 Z1043 53),Z4485,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1888 53),(R Z5193 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2703,(R (R Z6448 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z452,Z3708,(R (R Z7596 u64 64) u128 128),Z452⟩,⟨(R u57 Z1248 57),(R (R Z4708 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5406,Z2052,Z2052⟩,⟨(R u117 Z2835 117),(R Z6781 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z3866,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1403,(R (R (R Z4858 u63 63) u78 78) u127 127),Z1403,Z1403⟩,⟨(R Z2236 u111 111),(R (R Z5586 u63 63) u127 127),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z2954 57),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,(R Z7173 u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z911 u86 86),(R Z4273 u106 106),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1760 u106 106),(R (R Z5078 u86 86) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,(R (R Z5870 u63 63) u127 127),Z2600,Z2600⟩⟩,⟨⟨Z316,Z3566,(R Z7445 u80 80),Z316⟩,⟨Z1098,(R (R Z4557 u106 106) u109 109),Z1098,Z1098⟩,⟨(R Z1948 u46 46),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2725 53),Z6550,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z515,Z3738,(R (R Z7687 u64 64) u128 128),Z515⟩,⟨Z1296,(R Z4744 u78 78),Z1296,Z1296⟩,⟨Z2071,(R Z5445 u91 91),Z2071,Z2071⟩,⟨Z2892,Z6823,Z2892,Z2892⟩⟩,⟨⟨(R Z676 u46 46),(R Z3986 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1470,(R Z4889 u78 78),Z1470,Z1470⟩,⟨Z2267,(R (R Z5704 u63 63) u127 127),Z2267,Z2267⟩,⟨(R u57 Z3015 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3418,(R (R Z7247 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z964 u91 91),(R Z4316 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1805,(R Z5108 u86 86),Z1805,Z1805⟩,⟨Z2649,Z6129,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z346 4),Z3595,(R (R (R Z7478 u64 64) u80 80) u128 128),(R u4 Z346 4)⟩,⟨Z1156,(R (R Z4620 u63 63) u127 127),Z1156,Z1156⟩,⟨Z1973,(R Z5332 u109 109),Z1973,Z1973⟩,⟨(R u117 Z2745 117),(R (R Z6685 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3787,(R (R Z7747 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1326,(R Z4773 u78 78),Z1326,Z1326⟩,⟨(R u57 Z2097 57),(R (R (R Z5505 u63 63) u91 91) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2920 57),(R (R Z6852 u46 46) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u47 Z718 47),(R Z4081 u106 106),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1509,(R Z4952 u91 91),Z1509,Z1509⟩,⟨(R Z2320 u46 46),(R (R (R (R Z5767 u63 63) u106 106) u109 109) u127 127),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3078 u64 64),(R Z7071 u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,(R Z7114 u46 46),(R u65 Z20 65)⟩,⟨Z780,(R Z4161 u86 86),Z780,Z780⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨(R (R u47 Z2426 47) u63 63),(R (R Z5815 u63 63) u127 127),(R (R u47 Z2426 47) u63 63),(R (R u47 Z2426 47) u63 63)⟩⟩,⟨⟨(R u65 Z202 65),Z3473,Z7357,(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),Z4400,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),(R Z5174 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2684,Z6350,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z418 65),Z3671,(R (R Z7551 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1215,Z4681,Z1215,Z1215⟩,⟨(R Z2027 u111 111),(R (R Z5389 u63 63) u127 127),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2782 117),Z6743,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z612,Z3837,(R (R Z7817 u64 64) u128 128),Z612⟩,⟨Z1352,(R (R (R (R Z4812 u63 63) u78 78) u91 91) u127 127),Z1352,Z1352⟩,⟨(R u47 Z2202 47),(R Z5560 u109 109),(R u47 Z2202 47),(R u47 Z2202 47)⟩,⟨(R u121 Z2942 121),(R Z6913 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3321,(R (R Z7141 u46 46) u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R Z4213 u106 106),Z864,Z864⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5846 u63 63) u127 127),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z250,Z3534,(R (R (R Z7410 u64 64) u80 80) u128 128),Z250⟩,⟨(R u117 Z1067 117),(R (R Z4509 u63 63) u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z5208 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2707,(R (R Z6490 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨Z461,Z3715,(R (R Z7626 u64 64) u128 128),Z461⟩,⟨(R u57 Z1254 57),(R (R Z4725 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2057,(R (R Z5411 u63 63) u127 127),Z2057,Z2057⟩,⟨(R u117 Z2848 117),(R Z6788 u80 80),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z653,Z3875,Z653,Z653⟩,⟨(R Z1420 u32 32),(R (R (R (R Z4867 u63 63) u78 78) u106 106) u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2240 u111 111),(R Z5669 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2974 121),(R Z6962 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,(R (R Z7187 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R Z916 u86 86),Z4289,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1764 u106 106),(R Z5082 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,(R (R Z6026 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨Z327,Z3572,(R (R (R Z7452 u64 64) u80 80) u128 128),Z327⟩,⟨Z1102,(R Z4573 u106 106),Z1102,Z1102⟩,⟨Z1954,(R (R Z5309 u63 63) u127 127),Z1954,Z1954⟩,⟨(R u53 Z2731 53),(R (R Z6567 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z532,Z3756,(R Z7703 u95 95),Z532⟩,⟨Z1305,(R (R Z4751 u78 78) u86 86),Z1305,Z1305⟩,⟨Z2077,(R (R (R Z5463 u63 63) u91 91) u127 127),Z2077,Z2077⟩,⟨Z2901,Z6837,Z2901,Z2901⟩⟩,⟨⟨Z706,(R Z3994 u78 78),Z706,Z706⟩,⟨Z1479,(R (R (R Z4897 u63 63) u78 78) u127 127),Z1479,Z1479⟩,⟨Z2275,(R (R Z5724 u63 63) u127 127),Z2275,Z2275⟩,⟨(R u121 Z3039 121),(R (R Z7030 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3425,(R (R (R Z7264 u64 64) u95 95) u128 128),(R u68 Z166 68)⟩,⟨(R Z969 u91 91),(R Z4341 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1815,(R (R (R Z5114 u63 63) u86 86) u127 127),Z1815,Z1815⟩,⟨Z2661,(R (R Z6165 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z353 4),Z3611,(R Z7492 u95 95),(R u4 Z353 4)⟩,⟨Z1167,(R Z4633 u109 109),Z1167,Z1167⟩,⟨Z1977,(R (R Z5339 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u117 Z2750 117),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3799,(R (R Z7758 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1331,(R Z4787 u78 78),Z1331,Z1331⟩,⟨(R u121 Z2123 121),(R Z5524 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z6859 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z722,(R (R Z4118 u63 63) u127 127),Z722,Z722⟩,⟨Z1519,Z4976,Z1519,Z1519⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5774 u106 106),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3092,(R Z7076 u80 80),Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3182 u46 46) u64 64),Z7123,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4173 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z5029 u109 109),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R u47 Z2463 47),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u47 Z2463 47),(R u47 Z2463 47)⟩⟩,⟨⟨(R u65 Z212 65),Z3489,(R Z7373 u46 46),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),Z4409,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),(R Z5181 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2693,Z6370,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z427 65),Z3689,(R (R Z7566 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1226 96),(R (R Z4689 u63 63) u127 127),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2032,(R (R (R Z5396 u63 63) u109 109) u127 127),Z2032,Z2032⟩,⟨Z2806,(R (R Z6763 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z619,Z3854,(R (R (R Z7829 u46 46) u64 64) u128 128),Z619⟩,⟨Z1363,(R Z4820 u78 78),Z1363,Z1363⟩,⟨Z2213,Z5566,Z2213,Z2213⟩,⟨Z2946,(R Z6928 u46 46),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3333,Z7150,(R u68 (R u65 Z63 65) 68)⟩,⟨Z877,Z4230,Z877,Z877⟩,⟨Z1726,(R (R Z5058 u86 86) u91 91),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5852 u63 63) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z277 u86 86),Z3545,(R Z7428 u80 80),(R Z277 u86 86)⟩,⟨Z1079,(R Z4513 u106 106),Z1079,Z1079⟩,⟨Z1925,(R (R Z5234 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2714,Z6494,Z2714,Z2714⟩⟩,⟨⟨(R Z487 u78 78),Z3726,(R Z7652 u95 95),(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z4729 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,(R (R Z5416 u63 63) u127 127),Z2061,Z2061⟩,⟨Z2869,Z6793,Z2869,Z2869⟩⟩,⟨⟨Z658,Z3879,Z658,Z658⟩,⟨Z1435,(R (R (R Z4875 u63 63) u78 78) u127 127),Z1435,Z1435⟩,⟨Z2245,(R Z5681 u109 109),Z2245,Z2245⟩,⟨(R u121 Z2981 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3384,(R Z7197 u80 80),(R u4 Z149 4)⟩,⟨Z928,Z4303,Z928,Z928⟩,⟨Z1788,(R (R Z5090 u86 86) u91 91),Z1788,Z1788⟩,⟨Z2613,Z6062,Z2613,Z2613⟩⟩,⟨⟨Z332,Z3581,(R (R Z7456 u80 80) u95 95),Z332⟩,⟨Z1135,(R (R (R Z4586 u63 63) u106 106) u127 127),Z1135,Z1135⟩,⟨Z1963,(R (R Z5317 u91 91) u106 106),Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R (R Z6627 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z544 u91 91),Z3775,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z544 u91 91)⟩,⟨Z1313,(R (R Z4756 u78 78) u86 86),Z1313,Z1313⟩,⟨Z2081,(R (R (R (R Z5472 u63 63) u91 91) u106 106) u127 127),Z2081,Z2081⟩,⟨Z2908,Z6843,Z2908,Z2908⟩⟩,⟨⟨Z710,(R (R Z4017 u78 78) u109 109),Z710,Z710⟩,⟨(R Z1497 u95 95),(R (R (R Z4903 u63 63) u78 78) u127 127),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2287,(R (R Z5742 u63 63) u127 127),Z2287,Z2287⟩,⟨Z3061,Z7042,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3441,(R (R Z7292 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u4 Z978 4),(R (R (R Z4365 u63 63) u91 91) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),(R Z5135 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,Z6184,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3629,(R (R Z7511 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1178,(R (R (R Z4647 u63 63) u109 109) u127 127),Z1178,Z1178⟩,⟨(R u47 Z1986 47),Z5356,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2754 53),(R Z6716 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3806,(R (R Z7768 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1336,(R Z4793 u78 78),Z1336,Z1336⟩,⟨Z2151,Z5529,Z2151,Z2151⟩,⟨(R u121 Z2930 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z742,(R Z4125 u86 86),Z742,Z742⟩,⟨(R u96 Z1530 96),Z4995,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 Z2402 47),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3099 u128 128),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38673 ok38673)
