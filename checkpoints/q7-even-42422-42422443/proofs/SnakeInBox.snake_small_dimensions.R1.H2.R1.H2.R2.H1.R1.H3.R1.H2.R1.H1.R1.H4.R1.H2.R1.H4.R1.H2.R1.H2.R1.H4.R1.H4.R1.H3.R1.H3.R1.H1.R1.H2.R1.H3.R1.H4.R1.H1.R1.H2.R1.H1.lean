import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s36715 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440943) (lf 6789140490831622602772) (lf 90117)) (node (lf 6641602578041397330052) (lf 1026940570734198874) (lf 990896384243122236) (lf 6641602578041397330052)) (node (lf 8338874188302428700867) (lf 981886979388424246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043))) (node (node (lf 1253521) (lf 3277145) (lf 6125057705276382412822) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 119852807667740) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 9371954898024021098554) (lf 1679437) (lf 1679437)) (node (lf 811083) (lf 124809335242812) (lf 811083) (lf 811083))) (node (node (lf 5570207763) (lf 94566925828124) (lf 6936804522011184791584) (lf 5570207763)) (node (lf 12550824099) (lf 837764094328520748) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1026938370838528086) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 6493929530858903093260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477269) (lf 98964972961844) (lf 8191327236412815376420) (lf 33537319477269)) (node (lf 12819325107) (lf 123156980039726) (lf 12819325107) (lf 12819325107)) (node (lf 9224371956933029675210) (lf 1022435872064864268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9408965512754617893054) (lf 7969660050658608447502) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204357) (lf 3227961) (lf 6936768486617095995412) (lf 1204357)) (node (lf 8486285992611741450374) (lf 15301640199) (lf 7969885260326791331908) (lf 8486285992611741450374)) (node (lf 1630279) (lf 139646433132598) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1663115) (lf 3514795) (lf 7010609507207108591638) (lf 1663115)) (node (lf 130304812884109) (lf 688156) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301325) (lf 8486466156383682871372) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 124809335308356) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 138547391594524) (lf 8560136014899087638560) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 8486484153190006341676) (lf 99517816152213) (lf 99517816152213)) (node (lf 47834326425623) (lf 1035947769116541018) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 8191075021639542636556) (lf 2023543) (lf 2023543))) (node (node (lf 1564823) (lf 1105974) (lf 990896382766727206) (lf 1564823)) (node (lf 16980091067) (lf 1026919677798301748) (lf 16980091067) (lf 16980091067)) (node (lf 123710025195735) (lf 1022435872199081998) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 6936714440123032567822) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8560136008302017871892) (lf 1220741)) (node (lf 11879653543) (lf 17046683655) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1144039658134208566) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 1022418282294476848) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1215980696489771014) (lf 3359083) (lf 990906277297782806) (lf 1215980696489771014)) (node (lf 97318524510351) (lf 1144037459110920220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14966988943) (lf 117655797940308) (lf 14966988943) (lf 14966988943)) (node (lf 7449927727) (lf 999917871176597592) (lf 7449927727) (lf 7449927727))) (node (node (lf 963853893275631750) (lf 94566926450732) (lf 8191246169420499304480) (lf 963853893275631750)) (node (lf 31339772796967) (lf 98967723868206) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 9298194966416557129828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66527500640313) (lf 6936804511016068513804) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1319057) (lf 1144016568860000314) (lf 7969840213335401267248) (lf 1319057)) (node (lf 1564859) (lf 1026919677798547508) (lf 1564859) (lf 1564859)) (node (lf 2089183) (lf 1022431474555158548) (lf 2089183) (lf 2089183)) (node (lf 3227925) (lf 990895281644470286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3457357) (lf 8191327227616722354196) (lf 204805)) (node (lf 11611234467) (lf 95665565057052) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 1008908577555513402) (lf 14564270277) (lf 14564270277)) (node (lf 108807751456828358694338600) (lf 1022435875017654328) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436088337) (lf 3187075) (lf 6936723457217891975200) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 8043564137036567134252) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632368042000) (lf 1135033558256894036) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 7969633027961332547596) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 95666438078510) (lf 8191147092427720228900) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 9297996778346138517550) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509769) (lf 138001326563388) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050675347516) (lf 8560145011103226118156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 55528894308389) (lf 139646903238740) (lf 7969840217733447778360) (lf 55528894308389)) (node (lf 1548473) (lf 9298167918430513791028) (lf 1548473) (lf 1548473)) (node (lf 15101321425) (lf 1022435872735952918) (lf 15101321425) (lf 15101321425)) (node (lf 3293473) (lf 8191029990041315360788) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 7674584206371291693076) (lf 90119)) (node (lf 8412526040113757855876) (lf 14630821978) (lf 8191291220809935880252) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 102262634922038) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 1022435873407041568) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3391835) (lf 7231871356900223533078) (lf 1646745)) (node (lf 97318390292621) (lf 139646432886812) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 126456320278586) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958125) (lf 1044959920737026108) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 117656804573212) (lf 7674674284960909033504) (lf 14161191059)) (node (lf 33538930286643) (lf 9297996777246626889772) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369429) (lf 14362280022) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131093) (lf 990874390789013516) (lf 8121131093) (lf 8121131093))) (node (node (lf 1279055281669775372) (lf 1144013269854748679) (lf 8560081975002093977638) (lf 1279055281669775372)) (node (lf 33539064504349) (lf 9371972905825460846638) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1022398488803180558) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072801) (lf 7674521152677973508110) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7231952420594004721684) (lf 1204363)) (node (lf 1384489) (lf 15435874309) (lf 8191291225207982391364) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 117655797940278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8707908163813707907236) (lf 1022439172210409508) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 42334217805837) (lf 3457381) (lf 7969840199041750106134) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1026938369496236060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 119860458373196) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389501005) (lf 1022435875957178438) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 783720902088310828) (lf 7969849211738563002400) (lf 810731505810817156)) (node (lf 101716973625493) (lf 9298167914032467279916) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 139652607492186) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 7674584201973245181964) (lf 8121147447) (lf 8121147447))) (node (node (lf 1827007) (lf 139647037456438) (lf 8191291208715307974694) (lf 1827007)) (node (lf 12685058221) (lf 1144013269854765108) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 1022399588717477908) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 7231871352502177021966) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3227973) (lf 8560145015501272629268) (lf 188423)) (node (lf 12416524453) (lf 139647037456504) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 983094) (lf 7047028807) (lf 7047028807)) (node (lf 9076870068535266394278) (lf 1022424879364341808) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187983) (lf 3482023) (lf 6125057710773940551712) (lf 1187983)) (node (lf 131403519221903) (lf 15435874332) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040648847) (lf 14630469716) (lf 16040648847) (lf 16040648847)) (node (lf 16040911023) (lf 124809469722718) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410071) (lf 95661135872007) (lf 8191291205416773091360) (lf 3825410071)) (node (lf 65425170178103) (lf 95663149203502) (lf 65425170178103) (lf 65425170178103)) (node (lf 1777753) (lf 139653278580836) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 990893082486964236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2617548835) (lf 112159112495180) (lf 7674728336952530599984) (lf 2617548835)) (node (lf 2089151) (lf 1144013269855010868) (lf 2089151) (lf 2089151)) (node (lf 53332689952801) (lf 1044959918052671508) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162391) (lf 990900779202691086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3260753) (lf 6051252714582900473878) (lf 335897)) (node (lf 12550791339) (lf 837768490630152220) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 8043744288718243676218) (lf 15638143177) (lf 15638143177)) (node (lf 128108541542568) (lf 1044959920468590648) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 11879456911) (lf 3416479) (lf 8191102054232423186464) (lf 11879456911)) (node (lf 11879702697) (lf 6862999537914772619308) (lf 11879702697) (lf 11879702697)) (node (lf 15101206673) (lf 138546787582036) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267))) (node (node (lf 14563942553) (lf 1144009971319816199) (lf 7674674287159932289060) (lf 14563942553)) (node (lf 12416622761) (lf 9298077843139431333934) (lf 12416622761) (lf 12416622761)) (node (lf 123159866687640) (lf 1022399588180606988) (lf 123159866687640) (lf 123159866687640)) (node (lf 16980549853) (lf 990900779068473356) (lf 16980549853) (lf 16980549853))) (node (node (lf 88255274414891845003001860) (lf 1008923973335646294) (lf 7674701319752812838968) (lf 88255274414891845003001860)) (node (lf 1515697) (lf 1026919679140855860) (lf 1515697) (lf 1515697)) (node (lf 15101305041) (lf 1130525562327777302) (lf 15101305041) (lf 15101305041)) (node (lf 3227941) (lf 6493974571253223391252) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 6494001592850987663380) (lf 155659)) (node (lf 56628540203047) (lf 1144034161180262490) (lf 1044956072446328892) (lf 56628540203047)) (node (lf 97926681115943860034904068) (lf 1144026463994478646) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 1022439171941974048) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3539291) (lf 8191102048734865047574) (lf 1006739467)) (node (lf 103915728511141) (lf 1135009369000722460) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 1135009369001230394) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 1022435875420307518) (lf 1958115) (lf 1958115))) (node (node (lf 1466515) (lf 126452897726492) (lf 8560118000500578123808) (lf 1466515)) (node (lf 31339638464533) (lf 11543412780) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544182333624451366932) (lf 123159932829786) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566517) (lf 6493974566855176880140) (lf 8389566517) (lf 8389566517))) (node (node (lf 1564833) (lf 9060384822) (lf 7010609516003201613862) (lf 1564833)) (node (lf 68723570860061) (lf 11677925422) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944780) (lf 1022408384407977998) (lf 138553297944780) (lf 138553297944780)) (node (lf 3227907) (lf 6493974567954688507918) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3522875) (lf 8191183112428646236180) (lf 1597587)) (node (lf 7046766631) (lf 1144040758250029158) (lf 8560289157077627813956) (lf 7046766631)) (node (lf 127007083520195) (lf 14630469686) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 846767996055027750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000834017453136398098436) (lf 3424615) (lf 7674701301061115166742) (lf 81000834017453136398098436)) (node (lf 26941189349415) (lf 1144031961552699420) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 13691191372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 972891875365814352) (lf 15906676941) (lf 15906676941))) (node (node (lf 10256632912558071889926) (lf 918828890909671468) (lf 7674728328156437577760) (lf 10256632912558071889926)) (node (lf 134702322458773) (lf 11543707692) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 125359358771296) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 7010510422517748121612) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 981886982408585274) (lf 7231952435987167510576) (lf 1318945)) (node (lf 1135011022429913260) (lf 102266661453876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202699612375) (lf 1022408384810631188) (lf 140202699612375) (lf 140202699612375)) (node (lf 3162383) (lf 7674638246268285353998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1237127) (lf 3162439) (lf 8191237155624174780436) (lf 1237127)) (node (lf 15637881001) (lf 1008900880973791260) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 139646433427510) (lf 5973352521) (lf 5973352521)) (node (lf 1908841) (lf 124809335144496) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3506547) (lf 7010501426313609642016) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 16912449564) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1071978771065159822) (lf 1026943867054456916) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974965) (lf 5903597691702104670220) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 981880385204600878) (lf 8560262115688654241824) (lf 5972893717)) (node (lf 34638307581975) (lf 95665565122606) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 139653412798566) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007707) (lf 7969840193544191967244) (lf 1007707) (lf 1007707))) (node (node (lf 12013838499) (lf 123151745449991) (lf 990906279042613296) (lf 12013838499)) (node (lf 1564861) (lf 963869284357554228) (lf 1564861) (lf 1564861)) (node (lf 1585320401457250336) (lf 1022413882503069718) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 5903633724897170210836) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1187975) (lf 3424597) (lf 6936696430122569564182) (lf 1187975)) (node (lf 1417261) (lf 1026919677798285340) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 9371909862027747311674) (lf 1679563) (lf 1679563)) (node (lf 128108407095464) (lf 1022424880169648188) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14026940557) (lf 3539325) (lf 7010555469509138186272) (lf 14026940557)) (node (lf 797232803100295312) (lf 8264952087519248678956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1728595) (lf 119861129461846) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 6936642381429482881036) (lf 2023651) (lf 2023651))) (node (node (lf 1794195) (lf 98964972666932) (lf 8560118002699601379364) (lf 1794195)) (node (lf 94905178124558541550665770) (lf 1135002771931168814) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 1022413881831981068) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 8560262104693537964044) (lf 2089087) (lf 2089087))) (node (node (lf 125905424130211) (lf 14362386518) (lf 8191237175415384080440) (lf 125905424130211)) (node (lf 1597507) (lf 9298194940028278063156) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 1022408385615937568) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7231844334202947633172) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 7674593213570546450452) (lf 548883)) (node (lf 88859811120685952419553286) (lf 123154228772960) (lf 8560226103384309628990) (lf 88859811120685952419553286)) (node (lf 8412634141899923931268) (lf 126450682986550) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132933) (lf 1022418281489170468) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 13624254603) (lf 3318163) (lf 8191147084731138834454) (lf 13624254603)) (node (lf 130304007577741) (lf 13690830876) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1035940071327039564) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 1044959920871243838) (lf 1859787) (lf 1859787))) (node (node (lf 46731190542357) (lf 1105948) (lf 7674692299359418548256) (lf 46731190542357)) (node (lf 93091568007182266614972436) (lf 117659287601196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1026940569861783642) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 7305631306099873546252) (lf 16980549861) (lf 16980549861))) (node (node (lf 14966595735) (lf 126452763508790) (lf 8191201136722760400934) (lf 14966595735)) (node (lf 68723570745373) (lf 1144009971320422446) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825498701915) (lf 1022420479036063758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7969714093854136991758) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3309885) (lf 7674692292762348781588) (lf 172037)) (node (lf 3825606697) (lf 16912523388) (lf 999920077514719312) (lf 3825606697)) (node (lf 15503777987) (lf 1144037459110920246) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 8191237156723686408214) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 1144034160575987740) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027415695) (lf 981902372551442516) (lf 14027415695) (lf 14027415695)) (node (lf 15906480301) (lf 1022439175163199568) (lf 15906480301) (lf 15906480301))) (node (node (lf 10256777044238822162438) (lf 11543085061) (lf 8560172043696106668064) (lf 10256777044238822162438)) (node (lf 9002839869819446395028) (lf 9372080991117006307372) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 139653010145376) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 7674638245168773726220) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625756950164750401552) (lf 12482723847) (lf 7010609521500759752752) (lf 10625756950164750401552)) (node (lf 69823216705583) (lf 8265060178308352278580) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 1022420479438716948) (lf 17114587355) (lf 17114587355)) (node (lf 3293455) (lf 7010609502809062080526) (lf 3293455) (lf 3293455)))) (node (node (node (lf 139271) (lf 3293511) (lf 7969930269934786052116) (lf 139271)) (node (lf 3959791659) (lf 1135001672419213340) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 9298077849736501100602) (lf 14027399367) (lf 14027399367)) (node (lf 66527500754985) (lf 882806688678707256) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 3408249) (lf 990882088712699936) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1144052852273938460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 125352379449428) (lf 53331750395921) (lf 53331750395921)) (node (lf 974931) (lf 6789041407241773760524) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1035923580733145134) (lf 6789194542823244169252) (lf 10268893333)) (node (lf 31339772813353) (lf 8264979110216524578862) (lf 31339772813353) (lf 31339772813353)) (node (lf 103971162662587912732344344) (lf 17046683768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056411) (lf 7674701295563557027852) (lf 2056411) (lf 2056411))) (node (node (lf 8338730055520019054755) (lf 8926462036) (lf 8191327243009885143088) (lf 8338730055520019054755)) (node (lf 1564849) (lf 8412697181293080428596) (lf 1564849) (lf 1564849)) (node (lf 123710025212065) (lf 1130506870629826582) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178785) (lf 7231799298206673846292) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3424599) (lf 7674566193072293806102) (lf 1187973)) (node (lf 33538124849165) (lf 1135006070465789980) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663171) (lf 9298140900131284402234) (lf 1663171) (lf 1663171)) (node (lf 892971) (lf 972880880249536572) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 7969786161343779700768) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 9371756731943835041836) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 8412724221582542372950) (lf 5704933395) (lf 5704933395)) (node (lf 2056403) (lf 990873291277369356) (lf 2056403) (lf 2056403))) (node (node (lf 14698373267) (lf 12080021509) (lf 7969840206738331500580) (lf 14698373267)) (node (lf 11585104751532957909034) (lf 9298122879135705120814) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1558312547387064394) (lf 1022420478901846028) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 14093884496544902529086) (lf 6124985643284297842702) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 117656804851798) (lf 990910677626060856) (lf 99517413531813)) (node (lf 13624713411) (lf 139650057355316) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 846764697520144416) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 990879888884105236) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 6936714443421567451156) (lf 155653)) (node (lf 8412490009117514285188) (lf 1026940570868416602) (lf 8560145037491505184828) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1008908577555300406) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195))) (node (node (lf 1384593) (lf 3293529) (lf 8191093041535610290198) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 123151745204252) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921869) (lf 125356808634426) (lf 44535388921869) (lf 44535388921869)) (node (lf 811051) (lf 999902478013808700) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 98959536390151) (lf 7010591498306157215776) (lf 10134659219)) (node (lf 12550824083) (lf 8043618180232095678508) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 126458199326806) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 6789077436038792790028) (lf 2007157) (lf 2007157))) (node (node (lf 33537319477261) (lf 1135006071070359604) (lf 6789194543922755797030) (lf 33537319477261)) (node (lf 9224227824150620029098) (lf 9371954891426951331886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890977997) (lf 124809334849548) (lf 123709890977997) (lf 123709890977997)) (node (lf 17114833121) (lf 990873291411587086) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1335429) (lf 3277113) (lf 7674638249566820237332) (lf 1335429)) (node (lf 1035920284480454790) (lf 125353252028516) (lf 990900782826569796) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 981902372551442486) (lf 56630687899719) (lf 56630687899719)) (node (lf 134705543946405) (lf 1022431475628900388) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1155085) (lf 3375461) (lf 7231970436092025864214) (lf 1155085)) (node (lf 6936768500368374268044) (lf 139646433132572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 117661435084876) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501029) (lf 1022439174357893188) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840616371656237060) (lf 138547525812252) (lf 7231979448788838760480) (lf 83418980840616371656237060)) (node (lf 103916265447589) (lf 119858310889516) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 9298194960918998990938) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523817079) (lf 8560009903114404757516) (lf 8523817079) (lf 8523817079))) (node (node (lf 1826967) (lf 8926462006) (lf 8560145025396877279270) (lf 1826967)) (node (lf 103916399665325) (lf 1035926877187260468) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101321435) (lf 124809334865934) (lf 15101321435) (lf 15101321435)) (node (lf 3260681) (lf 7305649321597894688782) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1351813) (lf 3547567) (lf 7674701299961603538964) (lf 1351813)) (node (lf 12416524455) (lf 17046757502) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 15435874358) (lf 4899528773) (lf 4899528773)) (node (lf 131407143297191) (lf 846773493613166640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961448974183116652550) (lf 3457387) (lf 8191291199919214952470) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 15301640220) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 1135024762163740756) (lf 16040730767) (lf 16040730767)) (node (lf 8523735087) (lf 1022439175700070488) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 8560181050895361425440) (lf 1253401)) (node (lf 31339772796951) (lf 9371756733043346669614) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 9371981942711529554020) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 7010591487311040937996) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843361) (lf 1026932874152804428) (lf 990895283926171696) (lf 1843361)) (node (lf 17114325179) (lf 12080283700) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 1022435872601735188) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 8191201123528620867598) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3490125) (lf 999920073488187412) (lf 204817)) (node (lf 12550774955) (lf 1135002771930857500) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 12482936890) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757233557544) (lf 120958627897400) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5436219409) (lf 3219847) (lf 7674593220167616217120) (lf 5436219409)) (node (lf 1369121227842846736) (lf 95669054717996) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15101206733) (lf 983124) (lf 15101206733) (lf 15101206733)) (node (lf 111830139851395718072385586) (lf 990869992742436876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393365) (lf 95666572296238) (lf 8560081973902582349860) (lf 12416393365)) (node (lf 94300641405253634983526424) (lf 9371783754641110941742) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 123709622509721) (lf 124807724097604) (lf 123709622509721) (lf 123709622509721)) (node (lf 1711436586065756220) (lf 990899679556829196) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 55528894341157) (lf 139647037456468) (lf 990895284463042616) (lf 55528894341157)) (node (lf 1548465) (lf 9371954894725486215220) (lf 1548465) (lf 1548465)) (node (lf 123709890961617) (lf 124809334931478) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326241) (lf 8559964871516177481748) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 7969732111551181389844) (lf 155655)) (node (lf 1368103) (lf 14630469639) (lf 990910677894496316) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 963882476215304246) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 120957017284640) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3440987) (lf 7305658333195195957270) (lf 1646761)) (node (lf 103915460059301) (lf 963872580610506780) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 12483231802) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941731) (lf 1022424880303865918) (lf 1941731) (lf 1941731))) (node (node (lf 1237139) (lf 123151744991239) (lf 7969822190140798730272) (lf 1237139)) (node (lf 31339638579221) (lf 9371783753541599313964) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 138552827412566) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 8191029985643268849676) (lf 8121131061) (lf 8121131061))) (node (node (lf 1279055281468375052) (lf 102263507337270) (lf 6936804525309719674918) (lf 1279055281468375052)) (node (lf 68723570860085) (lf 126455514972206) (lf 68723570860085) (lf 68723570860085)) (node (lf 123160135155916) (lf 1022399588314824718) (lf 123160135155916) (lf 123160135155916)) (node (lf 17047716064) (lf 8191029986742780477454) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1335435) (lf 3440955) (lf 7674674278363839266836) (lf 1335435)) (node (lf 2751782949) (lf 15436128358) (lf 8560226106682844512324) (lf 2751782949)) (node (lf 12027736550504451858438) (lf 1135024762163740726) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9003056068993060733092) (lf 1044959919126413348) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 80999653353768227677749252) (lf 3506533) (lf 990895282181341206) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 14362001436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389500973) (lf 124809335324742) (lf 8389500973) (lf 8389500973))) (node (node (lf 98966046916740) (lf 810742499852582956) (lf 990896382364074016) (lf 98966046916740)) (node (lf 134702591025317) (lf 125355869110316) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1135026961187274842) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800679) (lf 7969732107153134878732) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819030159) (lf 102263507550266) (lf 990910676418101286) (lf 12819030159)) (node (lf 16980091061) (lf 837768492375031860) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 1022405086275698708) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 7305658328797149446158) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3260741) (lf 7305793440084505690132) (lf 319495)) (node (lf 15637749925) (lf 1144052852743716988) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 16912449590) (lf 5436416069) (lf 5436416069)) (node (lf 8781695141208057757862) (lf 1022425978875985968) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1171595) (lf 3359091) (lf 6493992592248802672672) (lf 1171595)) (node (lf 96218744414351) (lf 126451891093532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159878) (lf 119854821228628) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2089199) (lf 127558584336488) (lf 2089199) (lf 2089199))) (node (node (lf 5972893719) (lf 837765197128482862) (lf 8560226086891635212320) (lf 5972893719)) (node (lf 31339772698647) (lf 981880382318624814) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1144039658134372452) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 7010609501709550452748) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2885984291) (lf 117656804573268) (lf 8560172052492199690288) (lf 2885984291)) (node (lf 12819325103) (lf 8043744285419708792884) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 1022405086409916438) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211543) (lf 8560181040999756775438) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3342673) (lf 6125039690877872898070) (lf 598041)) (node (lf 12550758563) (lf 98961684070428) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443769540) (lf 117660227125306) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 855787289937690684) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940559) (lf 3441021) (lf 8560036935707285307424) (lf 14026940559)) (node (lf 11879702673) (lf 7527082324569524437036) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 139646433427540) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251))) (node (node (lf 14564139161) (lf 1144009971924451374) (lf 7969822192339821985828) (lf 14564139161)) (node (lf 12416622745) (lf 963865983540953134) (lf 12416622745) (lf 12416622745)) (node (lf 119311374549144) (lf 1022405085738827788) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980484317) (lf 7969930265536739541004) (lf 16980484317) (lf 16980484317))) (node (node (lf 88255274414894044227608580) (lf 1026938371845161046) (lf 990896383974686776) (lf 88255274414894044227608580)) (node (lf 1515681) (lf 9371972909123995729972) (lf 1515681) (lf 1515681)) (node (lf 123709890896033) (lf 1044959918186889238) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260709) (lf 6789122476433113088020) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286731) (lf 3424565) (lf 6789149498030877360148) (lf 286731)) (node (lf 88858040197222780681601030) (lf 15033171973) (lf 7674728344649111994430) (lf 88858040197222780681601030)) (node (lf 125907840311491) (lf 117653516222518) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 1044959918857977888) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3162463) (lf 8560036930209727168534) (lf 9597722763)) (node (lf 97318390243469) (lf 1144016568389681180) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 1144016568390189114) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056431) (lf 120959030550590) (lf 2056431) (lf 2056431))) (node (node (lf 1728659) (lf 229381) (lf 7010609512704666730528) (lf 1728659)) (node (lf 33538661720085) (lf 94566053740588) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308436063486623764) (lf 9298167939321234718810) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564565) (lf 6789122472035066576908) (lf 7852564565) (lf 7852564565))) (node (node (lf 1826977) (lf 117656670355510) (lf 7674692302657953431590) (lf 1826977)) (node (lf 33538661785629) (lf 138550143057966) (lf 33538661785629) (lf 33538661785629)) (node (lf 138553499295948) (lf 1022413881966198798) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293443) (lf 6789122473134578204686) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3195197) (lf 8560117993903508357140) (lf 1597603)) (node (lf 3288670245) (lf 1089656) (lf 990910679236673616) (lf 3288670245)) (node (lf 14430052551) (lf 1135026961187029046) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798918) (lf 1022420480646676518) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835723) (lf 3457383) (lf 8191210135125922136086) (lf 112711552835723)) (node (lf 34637904994343) (lf 1008926169741606940) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 1022435876628267088) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777027746147745798) (lf 94566926155820) (lf 7969876233336327274528) (lf 10256777027746147745798)) (node (lf 6936804533563976614036) (lf 138550008840236) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 126458870415456) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 990883186882166796) (lf 7986798647) (lf 7986798647))) (node (node (lf 53328528777241) (lf 1026922978548154426) (lf 7674674293757002055728) (lf 53328528777241)) (node (lf 1564735) (lf 837768494790950964) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 1022413882368851988) (lf 14967070935) (lf 14967070935)) (node (lf 3211535) (lf 7969786151448175050766) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1368199) (lf 3211591) (lf 8560172037099036901396) (lf 1368199)) (node (lf 1400875) (lf 1035922479140667420) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1144052852273938486) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 1044959919931719728) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 2214731791) (lf 3539315) (lf 7305649331493499338784) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 17046683676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978771065127054) (lf 15033172052) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 958547) (lf 6051171644292049518604) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 981880382318559239) (lf 999920074293493792) (lf 3825475609)) (node (lf 93696104730989123407855654) (lf 1135002771930923054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426865737) (lf 1135033558257041510) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 990895281510252556) (lf 1007675) (lf 1007675))) (node (node (lf 11476983971) (lf 125353251864660) (lf 8191291214212866113584) (lf 11476983971)) (node (lf 12819308721) (lf 9298122882434240004148) (lf 12819308721) (lf 12819308721)) (node (lf 1585320401054597152) (lf 1022418280549646358) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1253511) (lf 3490133) (lf 7010483406417541988374) (lf 1253511)) (node (lf 33538393350181) (lf 1035926877187244060) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 8265123232001670463546) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 891816086956720188) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3359103) (lf 7231916398394055458848) (lf 11879587985)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 981902374564741206) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635))) (node (node (lf 1532043) (lf 981883683739484212) (lf 7010609514903689986084) (lf 1532043)) (node (lf 11585104751533025091634) (lf 8043744282121173909550) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12765696389844703002698) (lf 828739303894351884) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 69826975096895) (lf 999920072951316492) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 99517413499043) (lf 14362001415) (lf 7969930289725995352120) (lf 99517413499043)) (node (lf 4765294659) (lf 9371981916323250487348) (lf 4765294659) (lf 4765294659)) (node (lf 15101272225) (lf 1022413883174158368) (lf 15101272225) (lf 15101272225)) (node (lf 3227943) (lf 7305631310497920057364) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3424567) (lf 990883187419037716) (lf 548899)) (node (lf 96218610196643) (lf 1035953267547095140) (lf 990910678028714046) (lf 96218610196643)) (node (lf 1026930679425286276) (lf 688182) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132901) (lf 846766896543399972) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171595) (lf 3375457) (lf 6936804516513626652694) (lf 1171595)) (node (lf 103915460010125) (lf 112158239719452) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 13690896460) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859755) (lf 1022425980218163268) (lf 1859755) (lf 1859755))) (node (node (lf 46732801187861) (lf 8926461980) (lf 7969840204539308245024) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 9298122878036193493036) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 9298185953719744233562) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980549813) (lf 7674566187574735667212) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819112079) (lf 442373) (lf 8560136018197622521894) (lf 12819112079)) (node (lf 11658900734476825231388) (lf 9372080992216517935150) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 69825498701911) (lf 1022424877082640398) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 990879888481452046) (lf 3383707) (lf 3383707)))) (node (node (node (lf 303109) (lf 3162431) (lf 7969840197942238478356) (lf 303109)) (node (lf 7046832169) (lf 16912449543) (lf 999920078051590232) (lf 7046832169)) (node (lf 127008023044291) (lf 1035953265466703926) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 1022435873809694758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918828891447050372) (lf 3260777) (lf 990900779739562006) (lf 918828891447050372)) (node (lf 34637770711055) (lf 1035951066443415580) (lf 34637770711055) (lf 34637770711055)) (node (lf 14966988999) (lf 1026938369496236116) (lf 14966988999) (lf 14966988999)) (node (lf 1135037413527748780) (lf 1044959922079203408) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118207768879251) (lf 11543814188) (lf 7674737335355692335136) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 810743594062610478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 1144037459111116896) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 7969786150348663422988) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297089471455625232) (lf 12483354682) (lf 7231970450385677025328) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 112162266251316) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 1022421578950361108) (lf 17114587351) (lf 17114587351)) (node (lf 3326223) (lf 7305757407988951777294) (lf 3326223) (lf 3326223)))) (node (node (node (lf 204807) (lf 3342663) (lf 990906277163565076) (lf 204807)) (node (lf 3959808043) (lf 963865983540641820) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 9371864826031473524794) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 1022424879901212728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3424633) (lf 8191093047033168429088) (lf 3288473613)) (node (lf 1450033) (lf 6641611587432091074604) (lf 1450033) (lf 1450033)) (node (lf 12396644407632368042000) (lf 1144039658134208596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974899) (lf 6936615359831718608908) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 11678031918) (lf 6936768495413189017636) (lf 10805780631)) (node (lf 66524279136309) (lf 8412553062806469427246) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048106303450790821912) (lf 139654889193596) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056379) (lf 7969849200743446724620) (lf 2056379) (lf 2056379))) (node (node (lf 1351717) (lf 9060679764) (lf 7010609525898806263864) (lf 1351717)) (node (lf 1564833) (lf 119858847760436) (lf 1564833) (lf 1564833)) (node (lf 123710025179345) (lf 1022424877619511318) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3178841) (lf 7969714098252183502870) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 1144013269854748700) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1794251) (lf 9371927876426256826426) (lf 1794251) (lf 1794251)) (node (lf 909411) (lf 1022435875286089788) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3473791) (lf 990888685782564896) (lf 1204243)) (node (lf 12550840499) (lf 837764092583657516) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 123159664394326) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 8191020978444014092300) (lf 1859795) (lf 1859795))) (node (node (lf 14698373259) (lf 12080685108) (lf 8191201135623248773156) (lf 14698373259)) (node (lf 12819341499) (lf 8486484154289517969454) (lf 12819341499) (lf 12819341499)) (node (lf 14967087323) (lf 1022424876948422668) (lf 14967087323) (lf 14967087323)) (node (lf 14093884496544902398014) (lf 6493920524759159963662) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125905692598437) (lf 1135024762768031830) (lf 7231979464182001549372) (lf 125905692598437)) (node (lf 14161584323) (lf 1144013269855305780) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022420480244023328) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 8191075026037589147668) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 7231862348601457147924) (lf 286725)) (node (lf 8412526037914533249156) (lf 1035947767908483079) (lf 7969930291925018607676) (lf 8412526037914533249156)) (node (lf 46734412161093) (lf 1026922976333217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579))) (node (node (lf 1646737) (lf 3342681) (lf 6789149499130388987926) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 442396) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 1026922977675739194) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 1022439173821022268) (lf 614443) (lf 614443))) (node (node (lf 1220755) (lf 8925921308) (lf 7231952427191074488352) (lf 1220755)) (node (lf 837768498751226002) (lf 102266124582956) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 1035945570093285462) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 6936651388628737638412) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537050976269) (lf 1144013269854748677) (lf 6936768496512700645414) (lf 33537050976269)) (node (lf 1548349) (lf 125356003328046) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 1022439170599796748) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089213) (lf 6124994650483552600078) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1138823) (lf 3309881) (lf 990888684977258516) (lf 1138823)) (node (lf 1035923583082487942) (lf 125352379449351) (lf 8560181070686570725444) (lf 1035923583082487942)) (node (lf 12027664485213765386246) (lf 1035945568885194806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041039229124) (lf 972867686110003236) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 24740957921293) (lf 3391845) (lf 7305757412386998288406) (lf 24740957921293)) (node (lf 8707709976289488486564) (lf 981902372551442460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629957) (lf 9298122895628379537484) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693645) (lf 1044959921273897028) (lf 7315693645) (lf 7315693645))) (node (node (lf 810731505810817156) (lf 139646903238684) (lf 7305766425083811184672) (lf 810731505810817156)) (node (lf 103916265447573) (lf 9371927868729675431980) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 14630715482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 6789140486433576091660) (lf 8121147495) (lf 8121147495))) (node (node (lf 1564815) (lf 138547391594550) (lf 8191237165519779430438) (lf 1564815)) (node (lf 139100906021045) (lf 12080037940) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321435) (lf 1022439170734014478) (lf 15101321435) (lf 15101321435)) (node (lf 3293449) (lf 6789149494732342476814) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3178821) (lf 7969849205141493235732) (lf 1613957)) (node (lf 15637749927) (lf 138547391594616) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 126451891093558) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 1022420481317765168) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1215997189231337478) (lf 3539307) (lf 8191327228716233981974) (lf 1215997189231337478)) (node (lf 97318524477583) (lf 125352379449372) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 1144031961552699476) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 1044953867785887832) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910037) (lf 95661135872005) (lf 7969930276531855818784) (lf 1677910037)) (node (lf 34638441930791) (lf 837765192095285294) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 15301804132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872496543863466164280) (lf 7231952416195958210572) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813457) (lf 13690830853) (lf 8191201142220318539824) (lf 15100813457)) (node (lf 1564847) (lf 98964100251700) (lf 1564847) (lf 1564847)) (node (lf 53332690018385) (lf 120956211978260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293461) (lf 7305793436785970806798) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3211601) (lf 1044956069761974292) (lf 335889)) (node (lf 11611234443) (lf 1144009971319816220) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 102262635135034) (lf 14564335817) (lf 14564335817)) (node (lf 128108608659657) (lf 124809335210040) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 9731956877) (lf 3375485) (lf 7969741125347505913888) (lf 9731956877)) (node (lf 1369121227708629008) (lf 9371729710346070769708) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432081) (lf 16912449620) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 5534689831825006821388) (lf 2023669) (lf 2023669))) (node (node (lf 14563877013) (lf 1144009971319816197) (lf 6936804524210208047140) (lf 14563877013)) (node (lf 11511308765289750265880) (lf 112161863598126) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123159866687688) (lf 1022395190134030348) (lf 123159866687688) (lf 123159866687688)) (node (lf 1711436586065690684) (lf 7674737324360576057356) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88253503491431971867082756) (lf 981902372551442439) (lf 8191201146618365050936) (lf 88253503491431971867082756)) (node (lf 1548449) (lf 8486529193584326639668) (lf 1548449) (lf 1548449)) (node (lf 15101305049) (lf 138003474464790) (lf 15101305049) (lf 15101305049)) (node (lf 3178789) (lf 6051252713483388846100) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 990882087907393556) (lf 286727)) (node (lf 30239724216359) (lf 14630838362) (lf 8191327249606954909756) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 13690830902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 124809335013408) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7674593214670058078230) (lf 7379454317793767374980)) (node (lf 95119232770189) (lf 12482723868) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 138550948364346) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941707) (lf 1022431477373730878) (lf 1941707) (lf 1941707))) (node (node (lf 12013723795) (lf 125353251864604) (lf 990893083829141536) (lf 12013723795)) (node (lf 33538930286629) (lf 112161729380396) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 139652339056726) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 8559964867118130970636) (lf 8389566565) (lf 8389566565))) (node (node (lf 1319063) (lf 112159112134710) (lf 7674674288259443916838) (lf 1319063)) (node (lf 33539064438813) (lf 9298194936729743179822) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553499295962) (lf 1022405085873045518) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162371) (lf 6051252710184853962766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3473723) (lf 7969822183543728963604) (lf 1597579)) (node (lf 3288670247) (lf 15436144742) (lf 8191327254005001420868) (lf 3288670247)) (node (lf 12027736550504384708614) (lf 1008926169741606966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074083391570215076) (lf 1022413883576811558) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3359079) (lf 8191201127926667378710) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 117655797940252) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 125358016593996) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1022439174492110918) (lf 7315497005) (lf 7315497005))) (node (node (lf 98966248267908) (lf 94566925910060) (lf 8560145022098342395936) (lf 98966248267908)) (node (lf 134702591025301) (lf 1026915281094344748) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1144034160576233562) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 8191093036038052151308) (lf 8523800663) (lf 8523800663))) (node (node (lf 14966513807) (lf 963872583764852794) (lf 8191327237512327004198) (lf 14966513807)) (node (lf 16980091053) (lf 7896044232040197341236) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 1130491477332590612) (lf 17114603743) (lf 17114603743)) (node (lf 3260685) (lf 7969741115451901263886) (lf 3260685) (lf 3260685)))) (node (node (node (lf 581639) (lf 3293509) (lf 7674728321559367811092) (lf 581639)) (node (lf 12416589993) (lf 810742494416699420) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 17046683702) (lf 5973286981) (lf 5973286981)) (node (lf 9076843046387410583718) (lf 1022431476434206768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433743) (lf 3391859) (lf 6789140497428692369440) (lf 1433743)) (node (lf 105015105872015) (lf 1135033558256893980) (lf 105015105872015) (lf 105015105872015)) (node (lf 999913480043151502) (lf 1135026961187029076) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1044959923018727518) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214797333) (lf 837765192095219719) (lf 990910676015448096) (lf 2214797333)) (node (lf 34638307680295) (lf 1008901980485500974) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 15436021862) (lf 66526426882133) (lf 66526426882133)) (node (lf 1024123) (lf 7231970430594467725324) (lf 1024123) (lf 1024123))) (node (node (lf 11208532131) (lf 123151745449989) (lf 7674737344151785357360) (lf 11208532131)) (node (lf 140200551866543) (lf 8265105214304626065460) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401457315920) (lf 1130491477466808342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227927) (lf 8191291195521168441358) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3375445) (lf 6493974572352735019030) (lf 598057)) (node (lf 12550758539) (lf 963869282075574300) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 963872582892437562) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1022421581634715708) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805715085) (lf 3473789) (lf 6789194540624220913696) (lf 10805715085)) (node (lf 11879686313) (lf 810742496564248620) (lf 11879686313) (lf 11879686313)) (node (lf 123709085556881) (lf 1144052852273938516) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 6493920523659648335884) (lf 2007219) (lf 2007219))) (node (node (lf 7969822190145161576596) (lf 837768495663366196) (lf 990893084097576996) (lf 7969822190145161576596)) (node (lf 101716906541208) (lf 981880382318870574) (lf 101716906541208) (lf 101716906541208)) (node (lf 1008925627905540248) (lf 1022407284762116108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980353213) (lf 990906276626694156) (lf 16980353213) (lf 16980353213))) (node (node (lf 95119098552483) (lf 1035945570965700694) (lf 7969876246530466807864) (lf 95119098552483)) (node (lf 1450145) (lf 126455917625396) (lf 1450145) (lf 1450145)) (node (lf 15101304993) (lf 1022407286104293408) (lf 15101304993) (lf 15101304993)) (node (lf 3309861) (lf 6936696429023057936404) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3473717) (lf 6936723450620822208532) (lf 548875)) (node (lf 88859811084653856798556166) (lf 15033171975) (lf 7969876249829001691198) (lf 88859811084653856798556166)) (node (lf 125907840344261) (lf 119852807913526) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 1022408385884373028) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1155211) (lf 3244383) (lf 6936768487716607623190) (lf 1155211)) (node (lf 130304007577765) (lf 1026932871938015260) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 9372080998813587701818) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958091) (lf 138003474792510) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 1089564) (lf 7231970441589584003104) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 8043744281021662281772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308434414017740820) (lf 9371954915616207143002) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564533) (lf 6936696424625011425292) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805764239) (lf 119855827861558) (lf 7969840207837843128358) (lf 10805764239)) (node (lf 68723570810925) (lf 139649654702126) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 1022418280012775438) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 7305631307199385174030) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3244349) (lf 7010609506107596963860) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1106040) (lf 8191327260602071187536) (lf 3825541157)) (node (lf 127008023060679) (lf 15033172022) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 774698310208405636) (lf 3178857) (lf 7674728322658879438870) (lf 774698310208405636)) (node (lf 26941189316623) (lf 14630469660) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898083468) (lf 139651667968076) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 120960238510160) (lf 16980484301) (lf 16980484301))) (node (node (lf 84023517546404981246148614) (lf 981879285692973100) (lf 990899680899006496) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 139649520484396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 15033368672) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 6789194529629104635916) (lf 7986667575) (lf 7986667575))) (node (node (lf 53328528777233) (lf 12482723845) (lf 990893084902883376) (lf 53328528777233)) (node (lf 34638576148527) (lf 9297996781644673400884) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 1022418280415428628) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 7305739393590442262542) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1630343) (lf 3227975) (lf 990900779605344276) (lf 1630343)) (node (lf 3154485291) (lf 11543085084) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 112162668904506) (lf 7047159881) (lf 7047159881)) (node (lf 57731273498697) (lf 846777891659677752) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473615) (lf 3252619) (lf 7674584212968361459744) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 138546787581980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978770662473870) (lf 1144037459110920276) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 958515) (lf 6124958620587021942796) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 981880385338818606) (lf 1044956070567280672) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 1144009971319881774) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769417) (lf 1144040757646000230) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 8191201122429109239820) (lf 2072827) (lf 2072827))) (node (node (lf 12013854883) (lf 1089620) (lf 8560226095687728234544) (lf 12013854883)) (node (lf 12819308705) (lf 9371909858729212428340) (lf 12819308705) (lf 12819308705)) (node (lf 123710025212121) (lf 846759199962005526) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375389) (lf 6789077440436839301140) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1384583) (lf 3539285) (lf 7231844335302459260950) (lf 1384583)) (node (lf 26941055082509) (lf 12080021532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 119859250413626) (lf 14698520779) (lf 14698520779)) (node (lf 893027) (lf 936852083230507068) (lf 893027) (lf 893027))) (node (node (lf 14027071633) (lf 3383707) (lf 7305703374689027883040) (lf 14027071633)) (node (lf 3691421747) (lf 810742498980167724) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 9298140915524447191126) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 7231790286609372577804) (lf 2023603) (lf 2023603))) (node (node (lf 1794187) (lf 1026919680013271092) (lf 7231970443788607258660) (lf 1794187)) (node (lf 11585104751533025091626) (lf 117659421818926) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 1558312547588464722) (lf 1022418279878557708) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 69826438225983) (lf 1044956069225103372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 125905692565667) (lf 14362402902) (lf 990906279579484216) (lf 125905692565667)) (node (lf 5033730115) (lf 12080578612) (lf 5033730115) (lf 5033730115)) (node (lf 15101206689) (lf 1022418281220735008) (lf 15101206689) (lf 15101206689)) (node (lf 3260711) (lf 7674566191972782178324) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 8191102047635353419796) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 999920076306759742) (lf 127005338427555)) (node (lf 1026932878448541828) (lf 8053751862) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134705812644037) (lf 1022420480512458788) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11476787339) (lf 3408225) (lf 7674674279463350894614) (lf 11476787339)) (node (lf 130304812884133) (lf 117653516222492) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 112158239785036) (lf 114912724033677) (lf 114912724033677)) (node (lf 1663147) (lf 1022431477776384068) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 8053293063) (lf 990895282852429856) (lf 83417800140907063963435012)) (node (lf 101716973740197) (lf 9371909854331165917228) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775720983) (lf 9371972930014716657754) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443547829) (lf 7969714092754625363980) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966595727) (lf 1089590) (lf 7674701309857208188966) (lf 14966595727)) (node (lf 12685107381) (lf 837768490630168628) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 1022425976594284558) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 8191075022739054264334) (lf 3178761) (lf 3178761)))) (node (node (node (lf 565253) (lf 3244351) (lf 990895282047123476) (lf 565253)) (node (lf 7046897705) (lf 16912539772) (lf 7046897705) (lf 7046897705)) (node (lf 15503909063) (lf 15301640246) (lf 15503909063) (lf 15503909063)) (node (lf 135805324288199) (lf 124809335062566) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 918828891648401540) (lf 3309929) (lf 8191246163922941165590) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 15033171996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730823) (lf 1035945568885194836) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 120960775381080) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 11543085063) (lf 7969885240535582031904) (lf 14429659287)) (node (lf 9002857885867424645268) (lf 6862999539014284247086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 9372081019704308629600) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139654554501334) (lf 990888684440387596) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10625756950164750401552) (lf 102263507845178) (lf 7305757426680649449520) (lf 10625756950164750401552)) (node (lf 1432179320012849198) (lf 918833288083767348) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1827031) (lf 1022424877485293588) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 7674692289463813898254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3375437) (lf 8191291198819703324692) (lf 335879)) (node (lf 3959775243) (lf 1008901980485435420) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 963872580610719802) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738601) (lf 1022425979412856888) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3449251) (lf 8560027928508030550048) (lf 5435957261)) (node (lf 26941189365777) (lf 783720896786710572) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513254010118275088) (lf 15435874388) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 811091) (lf 7010402336126691033100) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 11677319175) (lf 7969786163542802956324) (lf 12416393367)) (node (lf 66524279136297) (lf 102266258800686) (lf 66524279136297) (lf 66524279136297)) (node (lf 103972048137830297584074776) (lf 1144052852273938552) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 990896381021896716) (lf 2072701) (lf 2072701))) (node (node (lf 29140078338083) (lf 138547391594580) (lf 7231970454783723536440) (lf 29140078338083)) (node (lf 12685090993) (lf 9371927873127721943092) (lf 12685090993) (lf 12685090993)) (node (lf 15101321433) (lf 1022425977131155478) (lf 15101321433) (lf 15101321433)) (node (lf 3244321) (lf 7969669061156398088212) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3211609) (lf 990879889018322966) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 112155286749212) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 123157785346106) (lf 1663115) (lf 1663115)) (node (lf 909387) (lf 972880881860149308) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 3506559) (lf 8191147090228696973344) (lf 1543675923)) (node (lf 12148170915) (lf 11543167020) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 8486529212276024311894) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 8559955859918876213260) (lf 1859763) (lf 1859763))) (node (node (lf 119859250872458) (lf 12080021511) (lf 7674701308757696561188) (lf 119859250872458)) (node (lf 12685107379) (lf 119858445107246) (lf 12685107379) (lf 12685107379)) (node (lf 14832853203) (lf 1022425976460066828) (lf 14832853203) (lf 14832853203)) (node (lf 14093884496544365527102) (lf 6789068429939049660430) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125906229469349) (lf 1144031962022789206) (lf 7674701321951836094524) (lf 125906229469349)) (node (lf 13624729795) (lf 9372080995515052818484) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1022421579755667488) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 8560009907512451268628) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 7305649324896429572116) (lf 548869)) (node (lf 8412526040113556504708) (lf 14630469637) (lf 990906279847919676) (lf 8412526040113556504708)) (node (lf 55531042054213) (lf 12482723894) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859779) (lf 972865487086747680) (lf 1859779) (lf 1859779))) (node (node (lf 1384601) (lf 3359067) (lf 6936723451720333836310) (lf 1384601)) (node (lf 97318390292645) (lf 138546787041308) (lf 97318390292645) (lf 97318390292645)) (node (lf 12248998395249496195084) (lf 9371972912422530613306) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 109412288176133264657432618) (lf 1044938474623098940) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 8926167068) (lf 7305739403486046912544) (lf 12013707411)) (node (lf 1482805) (lf 837764096744439852) (lf 1482805) (lf 1482805)) (node (lf 48933972369477) (lf 9298194958719975735382) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131109) (lf 7969669056758351577100) (lf 8121131109) (lf 8121131109))) (node (node (lf 1279055281669775380) (lf 1144013270325116980) (lf 7674638259462424887334) (lf 1279055281669775380)) (node (lf 33539064504365) (lf 1026916380605972526) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053766861) (lf 1044959917515800588) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089185) (lf 6936651389728249266190) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1204359) (lf 3359035) (lf 6936804515414115024916) (lf 1204359)) (node (lf 1035923583015338118) (lf 1144039658134208519) (lf 7969930296323065118788) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 14362001462) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041039229092) (lf 1022435873675477028) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 42333143965709) (lf 3424613) (lf 7674692293861860409366) (lf 42333143965709)) (node (lf 8707655931444491223180) (lf 1008923970718318620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 9371909871923351961676) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 1022431477910601798) (lf 7315693613) (lf 7315693613))) (node (node (lf 83572884127876) (lf 139646432673799) (lf 7674701306558673305632) (lf 83572884127876)) (node (lf 134702859493557) (lf 123156845821996) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151126) (lf 138553095848026) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 6936714439023520940044) (lf 8121147479) (lf 8121147479))) (node (node (lf 1826959) (lf 139646903238710) (lf 7969930279830390702118) (lf 1826959)) (node (lf 139100906021037) (lf 98964100005940) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101321431) (lf 1044959917650018318) (lf 15101321431) (lf 15101321431)) (node (lf 3326217) (lf 6936723447322287325198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 122887) (lf 3195205) (lf 990896381558767636) (lf 122887)) (node (lf 11879653541) (lf 139646903238776) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 1144040757645852726) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394310) (lf 1130506872374657072) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11745239183) (lf 3285391) (lf 8560289131788860375062) (lf 11745239183)) (node (lf 131403519221927) (lf 1144039658134208540) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 1035947767908483156) (lf 14966907023) (lf 14966907023)) (node (lf 1958119) (lf 1044959922616074328) (lf 1958119) (lf 1958119))) (node (node (lf 2214797335) (lf 95666437537838) (lf 990906277968871456) (lf 2214797335)) (node (lf 34638441930775) (lf 918829986595913774) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 138553766936676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466033208) (lf 7969822179145682452492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1335331) (lf 13690830855) (lf 8560136023695180660784) (lf 1335331)) (node (lf 17114325167) (lf 1135006070466052148) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018337) (lf 124809334915092) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326229) (lf 7969885230639977381902) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3244369) (lf 8560289130689348747284) (lf 598033)) (node (lf 11745452195) (lf 98959670804508) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1135009369000935482) (lf 15638077641) (lf 15638077641)) (node (lf 128108541542600) (lf 138003474743352) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10805715087) (lf 3391869) (lf 990883188224344096) (lf 10805715087)) (node (lf 11879702701) (lf 810742494550982700) (lf 11879702701) (lf 11879702701)) (node (lf 15101206729) (lf 17046683732) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 5903624713299868942348) (lf 2056437) (lf 2056437))) (node (node (lf 12416458905) (lf 1144009971790233646) (lf 7231952429390097743908) (lf 12416458905)) (node (lf 11511308765289616048152) (lf 918829989548884014) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 1022398488668962828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 7969885229540465754124) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88255274378863047984037892) (lf 1008923970718318597) (lf 8560136028093227171896) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 125356405981236) (lf 12416589985) (lf 12416589985)) (node (lf 123709890961569) (lf 1022439171270885398) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 6125039689778361270292) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 8560027921910960783380) (lf 548871)) (node (lf 56628540153895) (lf 119855828107354) (lf 8560262131081817030716) (lf 56628540153895)) (node (lf 97926681115941660810297348) (lf 1135019264605519926) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 64328208785445) (lf 138003474546720) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1138699) (lf 3490139) (lf 7969741119849947774998) (lf 1138699)) (node (lf 103915460059277) (lf 102262634922012) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301387) (lf 139650460008506) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941675) (lf 972881979761164350) (lf 1941675) (lf 1941675))) (node (node (lf 14161207443) (lf 125353386082332) (lf 8191183119025716002848) (lf 14161207443)) (node (lf 33538930286613) (lf 918828890037256236) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 1144031961552978006) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 6125039685380314759180) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319055) (lf 8926167094) (lf 8560118003799113007142) (lf 1319055)) (node (lf 68723570860077) (lf 9371981913024715604014) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520908) (lf 1022407284896333838) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3195139) (lf 6125039686479826386958) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3506491) (lf 990893083023835156) (lf 1335443)) (node (lf 3825541159) (lf 1144040758115811430) (lf 8560262135479863541828) (lf 3825541159)) (node (lf 118210990497987) (lf 1035947767908483126) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892455) (lf 1022418281623388198) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3408231) (lf 8560136009401529499670) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1135024762163740700) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 126457528238156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484325) (lf 1044959921408114758) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 837764097616855084) (lf 7305793446681575456800) (lf 1237015)) (node (lf 103915996881045) (lf 126455380754476) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 9372081016405773746266) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 6789149493632830849036) (lf 8523800631) (lf 8523800631))) (node (node (lf 999903581619536014) (lf 963872580610506759) (lf 6936804530807277813808) (lf 999903581619536014)) (node (lf 139100905971885) (lf 8043618184630142189620) (lf 139100905971885) (lf 139100905971885)) (node (lf 14967070935) (lf 1022407285298987028) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 6936768483318561112078) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1171591) (lf 3342661) (lf 7969876226739257507860) (lf 1171591)) (node (lf 15637815465) (lf 837764092583575580) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 138546787582006) (lf 7047028805) (lf 7047028805)) (node (lf 9076870067985174806694) (lf 1022435874480783408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3424627) (lf 6936714450018637217824) (lf 1187857)) (node (lf 7010555477762724118670) (lf 983068) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074081079438) (lf 1144034160575987796) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1958063) (lf 5460875833932270125068) (lf 1958063) (lf 1958063))) (node (node (lf 3825410069) (lf 918829990421299246) (lf 8191327234213792120864) (lf 3825410069)) (node (lf 34638307680279) (lf 11677384750) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 138553901154406) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 7674692288364302270476) (lf 1040507) (lf 1040507))) (node (node (lf 11476967587) (lf 123154228576340) (lf 7969930285327948841008) (lf 11476967587)) (node (lf 17114325179) (lf 117659824472116) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401457315872) (lf 1022408384944848918) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277079) (lf 8560226076996030562318) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3391829) (lf 6789122477532624715798) (lf 79791760605869320014184452)) (node (lf 6862972516324592599178) (lf 981883680853491740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 9298122885732774887482) (lf 6107537483) (lf 6107537483)) (node (lf 128108541313192) (lf 882808887701962812) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 11879456909) (lf 3506557) (lf 6936768493214165762080) (lf 11879456909)) (node (lf 11879686289) (lf 7896017206044386557996) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 8265123247394833252438) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))) (node (node (lf 1532051) (lf 918833288956182580) (lf 8191183121224739258404) (lf 1532051)) (node (lf 1531963) (lf 11677630510) (lf 1531963) (lf 1531963)) (node (lf 123159866572952) (lf 1022408384273760268) (lf 123159866572952) (lf 123159866572952)) (node (lf 9335178535360133824700) (lf 990910674673270796) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063587) (lf 1035945571099918422) (lf 990899682509619256) (lf 99517145063587)) (node (lf 855787295642878112) (lf 1035926878395613236) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 15101272273) (lf 1130493677161185312) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 7010510426915794632724) (lf 286739)) (node (lf 88859811120682653817520134) (lf 15033491552) (lf 7969930293024530235454) (lf 88859811120682653817520134)) (node (lf 918844288368394372) (lf 123151745450038) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134706081112293) (lf 1022413883442593828) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 11476770955) (lf 3277151) (lf 7674638250666331865110) (lf 11476770955)) (node (lf 103915728511117) (lf 1035940071326973980) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793849485) (lf 1026932871938080844) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 999903577525436478) (lf 1958059) (lf 1958059))) (node (node (lf 46731190509587) (lf 229383) (lf 7305757417884556427296) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 8265105209906579554348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308436063486509076) (lf 125358956118106) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852433461) (lf 7010483400919983849484) (lf 7852433461) (lf 7852433461))) (node (node (lf 12819112087) (lf 125353251864630) (lf 990895283255083046) (lf 12819112087)) (node (lf 68723570810909) (lf 1135002771931463726) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690034775) (lf 846754801915494414) (lf 53332690034775) (lf 53332690034775)) (node (lf 3449251) (lf 7674566188674247294990) (lf 3449251) (lf 3449251)))) (node (node (node (lf 106501) (lf 3277117) (lf 7231970434992514236436) (lf 106501)) (node (lf 7046766629) (lf 16912449541) (lf 8560262142076933308496) (lf 7046766629)) (node (lf 14430036163) (lf 1135030259721961526) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 918813498284261508) (lf 3211625) (lf 7969876227838769135638) (lf 918813498284261508)) (node (lf 61026184060967) (lf 119854821228572) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415751) (lf 1144026463994839116) (lf 14027415751) (lf 14027415751)) (node (lf 16980484269) (lf 124809335406672) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256777044238889312262) (lf 1026915281966759980) (lf 8191237162221244547104) (lf 10256777044238889312262)) (node (lf 9002857885867424759956) (lf 1144008871808794668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 138553498501216) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783975) (lf 6936768482219049484300) (lf 17114783975) (lf 17114783975))) (node (node (lf 1297054836503805968) (lf 12483338298) (lf 8560118009296671146032) (lf 1297054836503805968)) (node (lf 69823216705591) (lf 9371783757939645825076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827035) (lf 846758100450377748) (lf 1827035) (lf 1827035)) (node (lf 3260687) (lf 7674674275065304383502) (lf 3260687) (lf 3260687)))) (node (node (node (lf 57349) (lf 3260743) (lf 8191246162823429537812) (lf 57349)) (node (lf 3020251171) (lf 94566053412892) (lf 3020251171) (lf 3020251171)) (node (lf 13490512069) (lf 918836586618650682) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 1022420481854636088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3375481) (lf 7969732118148251156512) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 139646433427484) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1712209) (lf 15301640276) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 6493893502061884063756) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1026916381478387758) (lf 8560036937906308562980) (lf 5973155865)) (node (lf 1515577) (lf 837765193840148526) (lf 1515577) (lf 1515577)) (node (lf 66526963769369) (lf 16912449656) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089211) (lf 8560136003903971360780) (lf 2089211) (lf 2089211))) (node (node (lf 12013887651) (lf 1106004) (lf 990910677089189936) (lf 12013887651)) (node (lf 1564857) (lf 8265123228703135580212) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 1022420479572934678) (lf 15101321437) (lf 15101321437)) (node (lf 3490077) (lf 6936651393026784149524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646727) (lf 3408215) (lf 7305631311597431685142) (lf 1646727)) (node (lf 33538393350157) (lf 98964099989532) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 981886981401952314) (lf 13758980235) (lf 13758980235)) (node (lf 893003) (lf 1022431477239513148) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3408255) (lf 7674638256163890004000) (lf 14027202705)) (node (lf 3959857203) (lf 9297969755648862617644) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 9371927891819419615318) (lf 5704933443) (lf 5704933443)) (node (lf 2056419) (lf 7674512144379207122956) (lf 2056419) (lf 2056419))) (node (node (lf 1794235) (lf 1026919677798285319) (lf 7674692301558441803812) (lf 1794235)) (node (lf 11585104750433446281258) (lf 963865985822670894) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1558312547588464714) (lf 846753702403866636) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 14093884496544902529118) (lf 5903624714399380570126) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229436579) (lf 117655797940229) (lf 8191291218610912624696) (lf 125906229436579)) (node (lf 13356277955) (lf 138550545711156) (lf 13356277955) (lf 13356277955)) (node (lf 8302034753247350751392) (lf 1130504672277626912) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3309863) (lf 7969714097152671875092) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3211577) (lf 6789194534027151147028) (lf 1138821)) (node (lf 783718705347707014) (lf 15301910628) (lf 7674737355146901635140) (lf 783718705347707014)) (node (lf 1026932878649892996) (lf 138546787287094) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644005) (lf 1022421580024102948) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1400971) (lf 3490145) (lf 8191183113528157863958) (lf 1400971)) (node (lf 130303739076749) (lf 123151745450012) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960662733) (lf 1144026463994544204) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023323630321834) (lf 1022435875822960708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980732527781374738436) (lf 9060679708) (lf 8191201133424225517600) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 8265123224305089069100) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 126458467762266) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908639412) (lf 990879888347234316) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1237135) (lf 442375) (lf 7969849215037097885734) (lf 1237135)) (node (lf 12685107373) (lf 963869282075590708) (lf 12685107373) (lf 12685107373)) (node (lf 1576312652513886294) (lf 1022431474152505358) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3211529) (lf 6125057700878335901710) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1155205) (lf 3277119) (lf 8191201126827155750932) (lf 1155205)) (node (lf 11342766245) (lf 17046741118) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 125352379449398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805324288167) (lf 1044959919260631078) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1171471) (lf 3342697) (lf 7969930271034297679894) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 1135030259721961500) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14027382927) (lf 14362001492) (lf 14027382927) (lf 14027382927)) (node (lf 8523735143) (lf 124809335472216) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642899) (lf 11543830572) (lf 990900780410650656) (lf 14429642899)) (node (lf 34638441930803) (lf 7896017207143898185774) (lf 34638441930803) (lf 34638441930803)) (node (lf 8191327264458147414166) (lf 126459138850916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 8191147079233580695564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319065) (lf 1135009369605242938) (lf 7674692308155511570480) (lf 1319065)) (node (lf 12819325103) (lf 9371864822732938641460) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 1022425976996937748) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 7969840194643703595022) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3440973) (lf 990910675210141716) (lf 598023)) (node (lf 11745468587) (lf 11677319196) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 981886979388637242) (lf 14027399365) (lf 14027399365)) (node (lf 13282128667113555558440) (lf 1022431476971077688) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288604689) (lf 3473785) (lf 6789149504627947126816) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 6862972516317008347180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513262256791027728) (lf 126451891093588) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 811059) (lf 7674485122781442850828) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 11678048302) (lf 990888686051000356) (lf 14563877015)) (node (lf 66524279136281) (lf 837765196256067630) (lf 66524279136281) (lf 66524279136281)) (node (lf 103972048137830297449857048) (lf 124805308178464) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1711436586065756268) (lf 8191210129628363997196) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 55528357437477) (lf 138547525812308) (lf 7674692312553558081592) (lf 55528357437477)) (node (lf 12685090977) (lf 123157382692916) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179297) (lf 1022431474689376278) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277089) (lf 990874391325884436) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3227993) (lf 8191075027137100775446) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 117653515976732) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698504387) (lf 9298167921729048674362) (lf 14698504387) (lf 14698504387)) (node (lf 909355) (lf 120958896332860) (lf 909355) (lf 909355))) (node (node (lf 3422724115) (lf 3539327) (lf 8560081971703559094304) (lf 3422724115)) (node (lf 12148170899) (lf 1144008871808253996) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 125358687682646) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 6124994649384040972300) (lf 1728691) (lf 1728691))) (node (node (lf 18143888187405) (lf 12080701492) (lf 990906278237306916) (lf 18143888187405)) (node (lf 12685107371) (lf 9298140893534214635566) (lf 12685107371) (lf 12685107371)) (node (lf 14832853195) (lf 1022431474018287628) (lf 14832853195) (lf 14832853195)) (node (lf 115457101795695841518534718) (lf 7010429358823966933006) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229502117) (lf 1144031962157006934) (lf 7969849227131725791292) (lf 125906229502117)) (node (lf 14161600707) (lf 102260219002934) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 1130507970812559392) (lf 811075) (lf 811075)) (node (lf 3522861) (lf 6493992585651732906004) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p36715 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bcc29f52f58d861d3c39783bb0ef1468610891a088fb11f423c8034a5e71d3c3af92cd25e31d3c39586bf0ef14bbe127866c8c6f17f431b52ed8c0a1b1c21e873b0c9d4bae23892daa5d3091411f8626a5cf1814304822091831a1c47288f51181223e3cc888e88ef23a4444447388ee11cc01a52e58eee49069208888a5c70e9c35b82a4a5c322c447c52df8db21dda96ec6070c1200d2430c8c910c14b6e35c9298a5b31d3c3bc52d78c061c643578626a5ab075411352d3819a09a41e582d4a5a309a416a52cf8c061acc94c52cda57623ca400c8011163237445852cb91f21dda964c6970d260e841c152c78d0e223446488c2a58b0be41b852c384b60be41bc52c18e9a1d7a95fc6910d124afa3bbc74f0eed4afe38c8626a57b221c95dc8f511c9200e4648802a573200c46488faa56f087c3648222a56b014c10f86c924f54ace41187a3918e1e8a163c0530c760b1c110433d808608fc0e6820486670ccc376833ca563014c12082c3043d02d601f829701694abe47187daa55b03640db41078212041c38052ab85f60e0a953c6f50dfe14f289ed2a7227a11148a252a9a55243b411e90fea55308e411d9110a2a34aa48a8845322894aa622a845122954a9e223845122754a96020816301194a8e320845d25154a8638e8336a53f0734101529d866e0ccc38e824b0cd9450e120823f054944be8978445088644c2897d13b089644ba89cd29d2286110c89c529d8892113c897529b847608dc876829321994a663ad82630d3d4a460b5846925214a5e36390dd88e21a7a864d0c921d608ac86e50c9846208dc8645295845a08ec8755293807e0a7c25180b8a517014c945529180a6090c046528f84720d82092c10502c60492946c25f0d7211d434f528b844600cc21f528980aa11740465287853649fa942c10506520492941d27f016e1ae4152528188ce19ba93fc03f01691f9e47187e6a4ef014c93b527b847e49ea93ec3d507ce0f7c8dc527b80a60734111527981de03c487b52778446008c046527580a609041125271802a0024000806f084a1e74428c8e110a113ae275808c8ecf1e6c4728766a4c31d34413882f0f361e64472888f0aea15dc36986770ecd495e1bb86e10af11e5e0f183930f2d4956233808ca4a71c3c3a7872d09e64926924876711ca1e6c41388cb06e21a0c37152498cea19e43718371119e2374415485f820604aa3fdc7590b4649223cbc4090e2602a42fd8615114e1e5c3fd885f0da21a1424548298102159a0c4cd5110520622516c6cf09a920a662183b307820f146448b8b0d86096c91e477d82e205d401a466991ea209a0c4c1891a3e1d642e18d51145a28ac0b8817502ee322423d85b70cd21df42cd8d0310522e2c1dc86c304b6310c91ec74f05f21cbc1bc92670ef120a606686cf09a2135422c8437006a1824133869f05aa127c17584ee8efb2b240bb8c8908f619a42db874f19ba1df45c580cd0d9e134462184d70e5e0edc3bd88f30f36226c2e685511a991df63a783b90d86096c91e877d072223cc47b8d4f0f361e542c3876b0ed221b446b8829195e495493846698b6e1d6433492752439491693685cca4831e5447b523f886e00d21c0d1fb1e9612148fe41899aa22b242cc874f070232240c4838d165e3534391923f11ee1e544449244a47f1d3c3bb877b24821af41d98b8b05ce097c3eac0cd05a90626564923f0f361f5447288d70b321d3c91e8b8b078a062459782591a9a1c8c69f924f188534fe3a78829105e1e543cc88f7111e495a368c6ad24c106262cc923d17161d3c173825f24ee028c0c481b10da2353c35b83ad054a0fbc1ab8d4d0e46494c385870717da07fc69f46d1a4ea1b4293bd2431a9e1d8c3b287110e1a1a845f68d3f03fe0a9a921c6b7075a0aa291ec74f07721b0c12d877d24ce0dd21c0cd51247e1e6c472923d0702353a91ecd510b3235341d083c1247a490a93ac3b7188548fe2cc88f3110e1d3c91f9256a4e70bec19d52719a9a1c8c38485510a1e1d0c20184090ca234fc312c6030c4949be1c981e30236400a936d247113549ae2098034a4d31d6427e85af249311ec2c043818e9e0e043b1870f19b90e063a79249165e49a43868d3f0d660e02934c74f24921d7c59786a10d460e0469f52638e221aac1ca87608da31d3c931879b11ca1d8c36886d50ef60dcc933c8f724cb23a441452638e9e209c47983730db61dea930c0a90505497e17b8370a4bb0e44564525b88c619ba1c0c26324b60e141c08ac9072e2fb438e81ff054a0f4c19a525b8eb60e141c182fb15920e5c5f652598e9e221c444879b0f2a239447b875f0ce61dda92bc7770cfa15da92ac6e106f1490e3ad9243070548f66a887230e9e0bec91e8c4317da23cc1ad870b0f36235c929ccdd0aa21d1a928c7050d521d82927c2f906ed49361808222a4971d4427a8572a48f23d447952438eb6098c59786970ea2490c6a786ab249223943cd88870aee491c2ba52498d561d941cc8ac8a48f19f43a884fb0da61b64681875f11ca1e6c47987771aa21ce42dd8780a4871d4492192458aea13d466e524384d22e2c444879511ee49043c28d50a4831b0c3bb923f8e46353291ecc430e5e0c04516877b0eee0ecc1dd86bd171609a406682d905aa090411146698b2a166c2c084fd1a05199e333808b0cd1) (ReplayFast.packedGroup 6 0x1d44987454584ce1512461c3b5258522263a788889177058c94243758ea60dd2308c5fb0c21047601c811c8c6717f431941e78076079a0f4c03b03d1079601d81e4881b00f4206440b807a102a207c03d081d02be01b80ae815700dc05540ad806e02b2058c037016104d60248134826701240994139809204e209bc049026d04c60248130824300e409040c3808e030a062c047018908560258214842f012c10b42138096084a091c0390245104601e841083d700ec0f542198096086208fc039023d22e63a9924e884f01342134429809a10a2212c04d084910b6026842c88570134215477b8e9e1dea31ac5fd0c6921be474886e914b23a445247a591ea1e92456c8f51159212e463884a8feb231c3fa47eb918e1faa3d6c8c70f59228646388ba9017231c40547b7918e1eda434c8c710d1215e46388568f2323543c8485591aa22e2424c8d510911fce46a87f28f9b23543e647c191aa1f02421c8d510a9205e42188168fff210c3ff4873914221ca431c8a110c51f5e45087d6917f232446148a791ba236a409c8dd102521c646e8870909f237445348419082213a45ec841117d2216420888490d72104435485b9082216a44cc899117920e644c8838901b226440647f791321fda3f6c8990fd91e3e471878e908f238c423483391c620ca3c6c8e10f19224e47088929077238441d47ef91c21fba371c8d30dc51e9e46886e28f4b232c3714687918a1a1a037c7a700dd1e7e3d2806e8f3b1e7c03747938f3a01ba00ec79300391e463c8801c8f1f1e3c00e48319062210c47f877e86e31d4c1b843798ea60de21b9c75306e50dde3a983768ecb1d343b252518e9a49423bfc74f0efd15de3a885768ae71d442b945758ea215d22bcc7510af1184e2fd86128c2b17ec30a47978d5a1e5a98dc5b526354b5602992d4858f090416352b5847e4ad295bc053256d02d607780b4a5d3180c97452e384c64b8a969c6cf25a54aae3ad92aaa53f08fc94f412580820492951c24525454a4e0789292a4f303b493c528184a24a0210fc053043d088602982208447014c111422780a6089a21fc055087d1e063ab8780844b014c11242038086080a926c053249916063ac8580817700fc05d40b7807e02da0ecc60903b1100630384008257010409541278082049a327c6050c9d217e020885e828301440a040b9807e02e205ec03f017904a60208128825b010409646278c06189a315c6030c551936302864c8c97181432546498c0a1922323c6050c8d080602182008413010c104420580860812103c043040d10660228418882f011420b441d808a107220dc0450835107e022841e87071d6c1c152638e9a498a314c6030c5118b6301862c8edf1d543b7536d8e9a4db2697c74d1a5d4b9e02992e68f1b1e3400e537b81c611149a75379887e181c1ff8700a6ef1a6c136826b0e024dd627f850100694dce8c291af069642529b8c6bf0c694dbe027805305a54db63a8875318f134be3a8874f1a5d4dae02a853e9a8317ec2fe8d40a6d33d74823817f22554d9e23884d0a0c7418c0bf8f728ecf1d343b35365a4ee0b42986c5fd0d821ccc9b248e78ba64c344735365842218d29b1c70d0d461d863a687608ffb23243fe47638e9a1d8a92fc25b24bd4aee27d859d0ae91de695d8778a407480c30691faa6c316743bb4827a0923d840bf912c8ecf1d9c413535f8a5a1c02454c75304b60ed41b848159152232440a535d900620b29adc22b1c7d4cfe037933f0161248608d89208f63232445440c1808e23843d880c0a6b3011c06053578d7e18ca9aac4df26a706ec43488c70fbd1e8646a87a100dd4d4643581b910821f8a9a7c4df26474c8c037532580de4c940f2534d8e1a1a8c2fd8339066e076c1c286130ec24d2e45388dd11d54d260ae808c85870b0c11053478a6214d40d7533183764cc42ae534590f61f2647087c8919b23a446686e2a65f4cbc3e6534390fa1efe47187bea6832be41c58b0aa67f4cb43cf533d8fba06f299dc80d11321ee2957c0fd02651ea695787a8a67323e440dc8dd1035233e46e88cf0dc52046474881090ff235443f53378fb24cd647087b0a66706e4998c87f265f23543ee532d91c61ea2995c16901e60232994c0f50119280e201850e9403280c500808ca64f21b428953258fce1e7a40cd26510311e8e03787a311014c8e3d088d510cd4c8602782d88fd323543f4531f81d6023298ec16b01191d7e925870f0cee1d7a98dc7590d9611ec3c086f30b014c66181830108e54c5e418884311214c563a983b7111121e646e8878a62703dc04652578ea6495a962c843106122ce46488b291e71d4c1db92c48ef323cc413874f0ef21b6c1b853118cd22392987c4fb0b2e15ca986c8e911394c2e39586bf0eed227e23d869e8f371e6c44f53098d9e1a7a983c0a907323d4a982c47109554c0e231808ca6031f7c97fc7a300dd208646a8820904b226441252fd8c8219b2461c8c30d0d4bee3878bc48f2b1e5447352f98f3623bc447889ea5ef033426852df8eb609a41e686cd07061bd43c0488791ea221a44fc7510aee15d433e92de91131cbc3bd479b8e9a23cc47b879b0f2a239444492f68f331e6444f52b380de4acc1b352f78aee15d433b86d30ebd15a63b8878a8acb1594044856887871d6c1e187808a8b086c16c453f8a8a)) (q (ReplayFast.packedGroup 6 0x54b635c946eaa5705a42b655298f92232aa93c4490f415496346869d0549548e1b483eeaa431adc251c71b0edd124624884a30d3d52161289484aa3f054407e851f0269547603180650e820d8aa8dc5ef09dd5466088809506fa05f2a8bc7ef042954563e087b4aa27188420d551181fa047aa57c11f295e232aa87c24b005e041c198950d8c3e0812a85c23f043d542631086708f5f01ac033806d03ca1fb43e287af2a0f047400880aaa92f01ac0338013002e525aa82c5350281540e2f7856eaa03041409354ff8c8219baa4bc0ab292e047aa7ec4bf035d53ee3db8896a9f3025405b54f78696072410b54f581224d64056932d0f6553cea4b80aca9e30474a578132a9df024406146df8c3a106a36bc6d70dbe53b696c926706e153ae04b94e981e202da91fd375298a14f409f923ea9cf091c10254ad88fa52b2a72c2490405538e0e481e9042e182c317866ca60701149814019a5fe01bc3e7885b026a006421254e188a2172c070934ea9bf188420f54dd89fa15029f6c59d27d9536e393854f0b2e1492902d20d240a172488d54d98ce64b62a6bc7510e9e34b2a6ac0d501a643daa69c0e101ae3e42a68c039007a00ec80254cf88a23aeaa66c7ed0f3d532e3cf86639132198aa64d4c917f61c5c67554c98e121c2c5e454c7a74e1d8aa62d3750a814f1638893c4a9871cac97892e11191493e22b924ea983229c47c54bf83920792a5ec293040552ee6e483131c554eb631293ad249d52e6210852aa96f1aac3b254b582ca04b2a59c54b023613cc28954b181da02f2a57c7bf0f9552b6363869ea957100401a54a983b61b42a53c0e501795296361877ea947204c18b54a182360c5aa4fc7050ec552761cc949b8e1e4e42a4cc6a50c29525e3d687c2a92b11bc24554938e461deaa48d48f197e1544684548f8a9e152c671548d8d521d92a45c1db080618b2a44c0a90236062aa43c6c70e7610f4323548588d219c2a41c11b15a552060f187150c2551fe17a88ce91a30e2c468547d873e4fd2a3dc70f0ec551e639288cea8ef0e441c58a74a8eb19e43b0547384be0b52a38c71d0e0151be12f869ea86f1aa4a1b546d8d461aac595546b89ea15d230ac4090c2951a60ff833aa6ef0bec9bb92aaa8cf10f46a753958e3a4e52966d2c1259a1deaa32c2ab094e18b2a31c86f11ed49861c89260a8c31cec380545f89c6517623893e58d8e4f92a2dc71d0c4951663408572a8af194498654558d961e02a29c093006951463669402a89f1aac960544d8a9e1d1aa25c7330e523532a24c6c3171550c61df9430a88f1c1496053b78e224edaa22c72f0e523562a21c54d0a4d507e17c941ea8831534287543f8e6a1ca4684543d8d524e4aa1dc71124b21e6aa1cc1ff0c4d50de3558b0ca86b4b8498654338bfa1ccc467543184d24f82a17c3970e221d8aa16c8a70e8d20d641a87c1023950ae382870f19c550a63d288e4a6034c040db54278f421ed2a12c08b2847021c2b754218e0a4dfaa0fc2f51761507634e82a8a83713ec27a8cbea8330be41b95261a4c20dcaa0bd41717ee0e246465417872e0e445d8541584860892a09c6510c4d5046a08839707262ccaa08cbf707322bcaa07c2112321503695e8576a81710e401a5409810213baa03c2fb066d50161ec8780a8070f1c3c0540183fe4ffe359862ca7fb02042b753fb8cee4b029fcc25906e94fde279850ea7eb098c1c153f385f61c029f8c25906ed0c2e43888a7119e144c1858746a7df114c11e9323a64613729f6c7230e0a4f329f5c6a30e1a4b029f4c26327c14f9e04b927e8ebf13d43af534d88ea4d329f2c43d09954f8e9ec85cea7c30e7495553df87f6105a9eec3bf27394f3692c85730cee19f49e653d58e2e233a3afc70f0ebe49642b988f727a94f6e4218866a7b3227444d8795248e4b043398776a7af491c2b993d58cfa1dda9e9c02b06094f4632884210c8d4f3e4478574a79b1ddc9e5c8f70f2a4b029e0c6470c9a1a2436492e92782087a9e4c6510a921d0a9e3d2cd0ec14f1608d83970a2a1d849e1c87311dd4f060e68626a77f1c1c27d854d25854ef61199398a777091410f53b988ee15ca9dbc3970ec14ed6387937ea767102c420806ea7631d0c9d7c8ad11ad4eb635884150c494eae13482d8a7530d5c19a538b8d5e4e2a961c40925854e9e3ca88d8a74b1c1c3298744a747094433753a185aa0b5c1338222a73f058c094539d84d20e0a9cdc0df27331e7c40682e2a72f194c942c6a525094b0e9619248a72b07fc19a5393a57a1d829c8c6ab0ec11d7e23b87950ebd4e3e3c787b2a71b04d43e48792a7171c64312538989c611c4265538785d60ba4046538588de23129c1c6112703143c43988aaa6ff1aa4960537b84b64dea9bed2bd25814dee1c8876126220dd29b8c5510b994d5e27d846f0ae54d362c18580a67f0c2c289530f85de0bb404652c38a1e21c444552bb8e1215443a152af8f3e2034172529b8b4213f42c0528588121842941c54f0e85497e12d8378a4af093c33744cd8d2a1332927c3f7087d492e2a68742a49311bc925523d809a4dea47ac037267d23a63a6934c91c71d3492448e188de495a3afc74d0ebd237601f928291b708f494d48d5876e48f2469c5fd26e123463a9925e9197012495748c98bfa4d5a161c0530585231e3a792ba918b) (q (ReplayFast.packedGroup 6 0x5761f4815c942b20e46bc817f1b7120e60c08a1482bb587c1948307049205741d686050c1209c43c482230c0a1d7441c8e131c0637c431887852ac120e6b1986051d8636ec02588391b7e37246d98631088a581c5148d33036632f241cc04b01c200e40a688392c0e114c0c092af1c8920e60a6803901c23abc94a844510721e7ab1dc02500e202da419c6910d32132a0aec6b70dd20eb43b7869b02ba20cc1f482a52c730ca4b0f55e39d76172c763415d80aa1a6c30286070bd2116421f953105560aa4021824901ee578c0ae808c9b7738cc71f8dbb1b6120ce35b83ad0d36181430488332c6f450c111483387d220ca50ac1831acd20ce35b86e9075a1dbc34d827105520a94124961f060e20cc2eb84c70a6258ccb188a152c6a38246d58e051be637c46c681510072038c02595f2ac6b538476185cb1cf636ec7635631a2a23b0c22984511d8d285650a96332c6238246d58e051be637c46c681510072038caf95631ac623b0ab19d6331ca608b471f5633847608c4716563181c2284c01c814d269d4a5694a8e88942703846e1963102aa28544048a130f4114c622d8530ac6303841728db29d8739dc75d8dc11b770604b034833807e015434886990eba1344072809325ba02dc2408589094e58bcb18844107ae3ae46dd806500d23b0c0dd87db0fbe20cc43484db1cee370494ac18107353b0e94a8df29d733ae47048e110b8a381275ccec31d66171c75c4ec38b96172476154e19b86172c6e04dbba9c2370c6d58dc11b6636c46de8dbb02aa2854071803d05660b82a70d4e12bf2334aa70c039029a58ccb038a15030239dca708e7aac67053475d8e8903024d42b18c0550de21814303843f02760232b17c16b2c5b116c2b74da99b7e147c6d44c9d8c0a340a64cc1610259325e64e8c990ca6325ab15c133268a15629edc51b27b558a6082812aac0f581c56756278ca62fb2b12c0d125fd588e3068be8ac434cd4061561f8c061824aee561d9cca1d0475f561b9a6658663298d30ac2f19a44075615805202dab09ca730ca629c2b08c60d1c01583e0a38132ac1b212c3e7560b809a01246ee4cbd81be4aba0aec15d2c1132ee3018605197a194c65d56098de21bec2a184bb0a81581e30186051592194c561560581921342b01c6050c12088ab00ce0d2bff3adc2e58ebeabfb1a142bc55fb8c0618241258204a7071a942049382abf338042868e08abef165c27d8574abeb180c303841a8a6318143038531087d57ce15a82e0abe3126422f8418abdf0d2c6e555d980825762af6ce2b1b920c4473455eb88be03c424e84eeabd3360c0bf8dc6abcf38346c1817f296a371aa98c0f12a6157963d095beabc705ac046824d04920a9aaf0c17502e24b72aefc6910d32013c02a84d4abbb092410255db9bea37b41888daa9d5b3ab4761851f1bcd5766082809525b9575e44892c506e5575638c876ea8731c74a1c52fd88ba4bf23d1c7a30ab14f6e22885c5084a4f6c26d528f8f3e209494755d38d121a3c16a55d183aa0c12ae7c33d2b7257363598624aa0b057ca8255cb82be14d4ae4c45b0ad54bf612292fc944b1d043068a24ab8f0fdc20d55c588f61342ae1c5390a761c02ae0c7db0f7e0472adfc7dd037556f61218222ab77040c0ac8140ab73073410055b781de49faadad5b505720aec8c255b5ab6a0acc7d781a7238956d68cc81a71f4d536e27d94daab67081419e824b0c9156c6180826b070556be0b08128a777193c9dd8646ab5b18b41258624ab571ac4209862cab531ae415555a79eaa45ec13a91c4ab4b1544391926da4da173aa16d42d11f1559eab388d6ab471944a4355a18e764ddaacfc8d70e8d50f639684fb27994d5ea1e9356ab3b1b2c2e083c2ab371c9c2a79599a582565e9d38742ab2b16c43c05593915a2392ac8c4fd0a79563e21e873b0a794d863969360a67b1e8499e558d8d660aa294bc605252d562e96288ff25b156264528612ab0f16849a655858f5602aaac1c0db05be02ac9968806ab03204446c557fa5b219fc1b8557d9026229c46783170a121d1aabdc73b0c8d55e69ef841707ee14f2431c863115555de1258208aaeb0bd43d25573854a0aac17780b6a60b138c98253a991f623e43d888a70c261d140ed93a8aae31bd419a556f8b4214f2ab6c2fb24e60cd40b18126aad707fc35982a4914b229446c5569a48e4b62ab3d2470eed5596388838b0ec149b69368776a8731acca1c53778eb64ddaab1c70f258155860c48d32aabf13bc07584d4827700bc014813b2989557615d8212aab70c440f2410fa52e10fa086c10f021a1c02a96c4710d9e54b23ddc85b0f755566aa28792aaaf1434aaac0fd0241554e3448695095d12d625a868d0959554625484970d3d4d46070935109b5553e0b08126aa9b1fb4426554b90ce136aaa4c15d04860db2aa3c3510c62085a86ec41b082e1ac486e55458f9204c230cc03701ba1e4a24dc6190936106231ec63d0a6610faaa1c0d9006e012407e879d0f7e54f2aa0c16701ce4c0aa9fc46709dd54f60bf811e83c30784207553b8e3a18b2a9cc85b0fa5134e28683f30815133626684d2a17b013402490bc929b1b143c042e18f3e2034170494992d225341db8948aa2f545c3f255378cde54d6043856caa6703dc2775531894213baa97c131002e084a9b3c6cb26cd) (ReplayFast.packedGroup 6 0x37caf2525581ee4952b24c03d089a4bfab1ec45f2c6b126420b5631865a0492b11c71b0e320812b09c69b0c06182495980b7010603bc10282a4aa9b147c6f554cd9d8e171c766543381364b72959c69b2565508eb2e8e191cae0c4c6da535b81a6367a959c2ab29ce0aa28a1c50d15413b0e6d581511c1136ee42884269abf0acc16f4a13828a25de07e813092930d141b048398c062f9a41bd6491d4a112c75d4835ac9a4d6c7154589862652fa1cdc155029a370a0aed2ff0f86047a08bc3ad0d361adc0ae81170556091c15441178d6e1a6c1d6815d228608a4043808300ea181c30186e90ede20e420d9653022e06c413894f92bb212042c484a12c7a15bc1cd82471d8636ecb18963501c2012c509814d0e7f1e84aa5439b810e01d434d8a97261e0a920aec6b70dd20eb43b7815d0d361bf41cd8025004e01c439f94f90b0e05f41c181a92bbd1cfe03980270d6e1ba41d6869b0dfa180c30482ab2cd208121cdc6030d6e1ba41d6815d0d361bf430483f507360204077883687371adc1d6815d07ea181c30186e90ede20e420d9653022e06c434d8a9704e21d74046814307360a4c04a94f92bb24b742c484a101f6042c0b685650a321cfc4bb89492c9239a441a8dc88e7f53e425082932c96576439f8d5f1cad1cfea7c84a12bb2060439f8dc908a637026afce891b7239c46eb8e77047a113c02480e117cb54a43c9439b82861adc1d6815d0c0e180c37488390836594c08b869b152e1bf4302860904e20aac1028307066e04140ac816525ba023c04d839b17b2236c7448e711af239ec6cc8dd708aa08f401e80d90e82011c3c992ff266a208c0618363055e0d2c1108e3291b7060c6c38d7b1b02359422a823d11b52f6672b81831ae90e6e1cd96071d112a5e021803f055520e6b29811702ba1adc37483ad0ede1a6c37e86030c121d7403b807f010a0224045844107ea20e44bb883785560814a80833687371d741cd88370f5a581c6c380d9015525de37e86e904e20a4c04a95d9066a4b7407d89490e7e20d47348e190626584a41ac14d2cba20d41cd49498dfa1ba419a8e891cae5974b09483987ea09c441c8e891cae08f40a9894905260254a7c95d91c3a4b7425384a12c7a59740858e711cee375c30680e1009253324a4d501142920e61fa81810e7e540441c48db807a1d0402380d325651cfe37e86030dd209c414994f92bb20cd46d784a7094258f46e48db51b8236f411a830d0c1a054c070897729990fd634d86fd0c06182437482a9054a5764b3041eba5fe1d044118366822f180c3028a9728464bbc0ae86b70dd20eb44a4876f0bca508c34d86fd152e596c19b94e7055603bc1f68df51b56053caed8ded0c0e180c7488e011abe18141388e1311b6588cb33844f0e7e183424085872c2607ac5f28bc117b255342b2856f0fca045c28583f50a32057c3e485791b9604d444583432865539e301860929cd508e30186b70dd20eb43b789490bca2a5cb2d86fd02ba0cdc34d8609054a508c102565b82ca15ba54bc6070c061adc37483ad12923a440ae869b0dfa182404280890116596c54b82a9054a02dc10280292cd3049c19b4a9788ca11a40458089010a180c30483ed2cce52f4a808a96accf1a6ca7c82aaacb72524232845b08d2110404586070c061adc37483ad1d22057434c869b0dfa182424084af2cb60cdc10282a507da380470195db1bda0fcc709954d84e2236c30681eb2a9a1032b2dc0892a01596607180d51b3d3a46230841a9293181c30186b70dd20eb43b789490836022c0ae8e910c0a1824111965907da37d2b2cc6b7075a1ba43b7815d12923a4434d86fd0c061824b2c82ab2cb6091cb30c3370409596e30186072cc6106c23183ed2cc238243a08e12acb30eb435b86e90ede2524afcc6030c0e4a52748c69b0c06181c94a82a892931e14afc83ed07b61bf434d83ad07061adc15282a90c0a180c333815d0dd21dbc30482712cca0cdc102833d011608a4b2b89491d22596472b8e5b1b6a39a428696070712318ab2cd63d0c0a180c33381572cb6012cb2c8dc11b9236cc22980e3255d596630286030cce0c3c7448e710e8214346714e919cc239ec1878dc2929358f430286030cce25247308eb31d8e370c71d8e4f1d22114c071814f00960d149474949ac7a252472d8db50a1a2f0a4a4c69b0d220b4430286030cce055cb2f8ea51ca63a6471f8ebb089a0acc4a483452cb159960b09500acb3038c94755f98c0a180c1d6866702ba18246fa8e091c02384c3a0962319c657e46d596592cc6088cb30566382b2040c09356619be237d46e5834b1891597e3a08bf4acbb59746dc830d1b5d597618783111c39596e719830f1b61588e6fd8df50dfa180c3748ded066a0c34b115659810e07e409656578bd254c2b2ace770b9639ea0aec15d2ca718143018666aca30fcc9ed564f894202dab09c6030c0a584c53b564d846e08c470a54cda99a07aab25c03d00763882b24c453089e3a72992c1c9264905761f5815cac8f03640708d7eac8b1e843ce87ab2a0f1efca834a978c0618146fd8e131ad636ac7028e01030a121454d8a95952e194c54a415d8d6e0eb434d815d2c870fa41525295894e107265dccbb1981057635b86e9075a1dbc0ae92952c831284b1fc0f129f158f601c803d1b794a5634d83e90551)))) (q (q (ReplayFast.packedGroup 6 0x8bc8c28229005e39147238dba882b041c8d7823d238e08d48ad822f230a08a40178e451c8e10546ddcdbb2a1d105608391af045e4614114802f082a088ab06c50d07e6547cb06840e882b041c8d7823522b608f48e3822f230a00bc11484150c7e54347228e472d3f04440898700a90b05a426144158062041c8d7823522b608f48e395132376408411791850216425418382ff066e4a7437286eb0e3619048de8495238210542a391c30bca5b9a20ac5650bca470a106c28d2aa202da084c63b0cdd041e085909500d2019411480fb006208348de8107060e0bfc20a81092042521419d9513237612548e0816b2daa11a428c856f2d32170c0e296e4a90b04248108415020e0c1c10691bd02164254018871d2dba46ec24a94852381042620a810705fe08a40178e451c8e0424196969f0e025a868c28dbb8c7e088a24ac51f00d2555c3de88512dc11056083820d237a042c84a8229005e00c48e396ed046e08c48ad91850652088c810862f0e7610541018dbb23825b6c35c84952d415b6e10691bd020e0c1c01796ed238e08dc8ad82290462461410f92b706524084111862f0e7610541018dbb2382097c154810b212a01a407d80311c8a391cb3887cb23861efcaa895572d4310748dd569387aa063ca394dbb80da01a4032816b0ad6159423085c323760fcc6dd81bb038643ba6ddcdbb0fb157060bf94f3837a541c3ed4415805e0834b768229238e08c48c282230e76041c085823722b60ca481086e5237a425403680650052182c0ff8415237618941f986b1092a47040b5856b0aca119404285c3237e02e4b6d8f37108e12144329692892b147c2868cbe882b471c11b915b020e07fc1949021060e03ec0148495010a117c2308415237e470405c8f372d9a01a403285cb02fe570224ac02f041a5bb411491c704624614111823722b6041c0ff84950e7618bc1949021060e46f4085909500da01a403280fb006215ac20b91c109020fac87794f31e6e59d625391c2a9e7147cb6f817f0852047400a94f2892b00bc1068229238e08c48c282230c5e041c085823722b60ca48108307237a4254036806900ca03ec0188089010205ac0b38417238243bc240851f041e3cdc0bf811d0f7a1f0c42887ad2d4210a2107c02924fd041e114802f006239147239675020e471c11b823122b6461410082052b9a087c95b86b304be0db4154869f0112125420b4107acea08348de810b212a01b4114802f00625bbc8e0851f020e182cb788223230a08ac8ad951323760fccb7990210a1a103c42288510f9210a4107951eade7058c1b656f1821642548de82292dde470428f806d00d203ec317842b2dbf216c3e9967083c30f5c8dc410782164254114802f00623914723820522b608ac8c282230c5e18fc083902103c25b7ab77c16b06d907861f9806d0a3e10a442987bf108e0782b3ac20d237a042c84a806d045200bc37296ed06da02240b581632382408428f950d22b608ac8c282230c5e19c4305861d23760fcc28684292cea103ab76c229238e08c48c28223256e191ab17c64104455706ae081b8841b5b34b1791c100d20194b7581bb0fb21f2410656eb8b96171c8df84bb23890836085909501f608348e2851d2c1d0836085909500d2019411480fb005e131c25d8faf237e172c09881bb0fb24cd406282af041a5ba610f9184adcf15ec2c6562f821642540348065045203ec013802102d6116cb17808d0ad6170c0e285192dcb43bcb0796e3a65e06eab70c06d07e610920f0c06d00d2555c28681e0adbf46ecb6ec46308355b6e2068481090a53e479b55cd8402573410256d981da5b5e25380b6adab05ac234856aada7009c010845f26515b4607680b6ad635ac47d756cf81da49fab66c3eb21dd5b2e2408485016e3cdab64c22323095b1e28696c5882e46eab61c3f708ae105ab60c7412d7d16ee39c85bb28a95afe1f591aead7b111421256bb84a20232b5cc8250fa15ade8df96b5897e3ebab59c09101a24d62b58c2cd23715abe2ee91c4ad5b042c0a0497781fa012401c90ef01065ab4090830703761f643ee87c90f4225dc1ac836d235d5ab63df87db03755aae04980e5016d5aa625f91bd07e65a9e2918424ad4b092c94456a388ca17c42b656a1802a02b2b4fc22f045646bc194915aad3b025446e569b820a599aa93c04d2a4d5a66010802701195a5e0e88304ad2b007c012808c8657041c093431d86560c743805693888a136aa83d32d2a0d5a4604080850add5a3e1fc8418ad1b129c20b568b809a0fcc9d9568988ce17a42775687863a0812b42c2510cd904a6094831f065a1c02192c3250249025e04b80990d3d5a0e3108418aa27118ca8956818576030aadcc23f2b7159fe041808b017200b420b415d80720572b3ec03902a211440ae567b87e618c421340af81221214057567981ca49fa261c03f01da023225cc4b909861a7aa8dc4652a3559de22183f3084a102cb3ac84710a554861d79520898b16dc2c042c9898a132434f42c185820b2434f56738882021442284d3090202dab38c51f026553fe13a80ae9293021c04494fe850b08bc4a4427b84f619e4142550988c65422b37c79f104a0d82b36c7f7042d59ae11a834706c1599e0b28126905302144145661845607240f4565d84a20924313564d90ae4bfc0038424abcb) (ReplayFast.packedGroup 6 0x574220811f0f861fac3d68027004200c47228e47015a004c00a80911f5e042c0898111212a1c045dc91c10c7a46f422291bf01d602340b591af062207a43058670977303ec083811f2cfa2ee48df8bbd897e46f21acc1c5055a043c8ad90210072041c07d802700620d648e081510a1a46ec8e18463082e120424c91bf01ba114497f879d0f421f0c9968867023a02b41888091235e3ebcaa090ef0b96136a1acc2ad021e456c81091c308d200c47228e4706b242540af856b0ade5a84ae585370b86178c87791bd021a46fc0a686df088a46ec242935086b30514234803901f65a8487780d9177a047418891af02d615bc1ac85c32dc52ef60248469020e03ec01887bd0f861f2497f83590c3e46f42218445237658d48df4359ad4243bcb06856a855b043c8ad9021055a046408d8bbd29d23cdc8e1810b0226044484a83592d164704b50c5e702d215bab45c359009200e4083802f00623914723850d2d8e46ec24c841b237e182c30e80dd08a21c043ce87e72cc25a82a74c029004e03b405b947123821434b3a91baa8e311a4a424bbd823200e408380fb005200c4877817f1e6e470c08592a1212a01241ac897723825a348dd8bbd237e112c97f87df0f9e583c28c85650b8606ea5dec0f1094253ac46e49778a1a5b1c25391ba855b043c8ad90210072041c07d802928e2042c84a8145055a43bc0bf8f37238625dc8e08bbd237a4a84b458451089a46fc8dd849929d15a2e0a280490072041c97f87df2dd606ea950c0cf01c253e425091be977b0124223851f2ce21f3c3e992ff110a06d42ac4977a1de051401c8107005200c4b4691bb177a46f495080b7010225dab06c5192c1d4a86221848109425a2c07091be977b051407d89770c3e05ac3e591af0f7e0c44090497780625a348dd81452d3215bc06780f10b8646fc2258976855b4084a38810b212a043c8ad91c3055a5a645de92a123812ef607a91bf019e05140248039020e03ec22892ff0f86048418896be855b4084087947102164254b068f3723860514024915b0072041c07d802f02d2059c8e091af06660c4409087c30fd60ab40f294bf003646145dc962f23792ee622396b0855b041c05280a925fe592422891bb237e12642f58bb90aaa2ef2151c2a30d1e0ab2b06c14522b6041c07d8029004e00bc26180ed24fe059c46e8271235e097c18881210f861faca5f96e8a8e34a8c1acc4692382118c8dd845d237a0fcc23391bf0882147c1ac88512d79043e08792a382164252950c5e70add36ee29b96d4838b00bc026804b237a58bc8c2410fa04207148de8dbb2376043c22591bf2d6a051422691c1004203ec018844b237e11742af90ef25424a2430f87cb0c7a00a40178e451c8e4a7479b9293096e12f434f828d02260444100947104054a76048929ca543112c8df8067028a03ac0788faf1e6e024494e87b326b14a760bf8067265a1efc05684052a79157e0b480f52d31043e0e291bd1b7646ec22e9021028a012401c8107004e00bc018810f0c7a157c04080cf0f261e843e487ab253a186c87784c301ea039c79b91bf1f5e02bc138820104060bfc950529d8052009c010802f1c8a391cb6a9375063a0db22afc145009200e408380212512187c3e7855f25fd187e0b490ef02d6186e07d812f2c1e04c428c92a326e5157e0b48494821f07148de8dbb23761174810802f2382143494e860b0c3e0804b0691af0abe186c305850d08ba05140248039020e03ec01480311c8a391cb708411108a211c42087c910fa1e743e395572d6e0a3405b810f0a3204d41ad855aad6f3cdc06e80d12d6d5b860148481016e3cdc24291c32d1246fa2afc50d028a012401c810701f6009c067879300de4bfc0ae87c9110a21043e184112aae5b94877817f1e6e03c48df81310b960d6c2af560d8c1605140248039020e5834037884108221204b7096ed81020db2b72c081098603d479b8485237d5b860a281070052008494480b702ce3cdcaa190ee8c3f4a7430f860b204207148de8dbb237614340a280490072041c0148021060e0bfc0ff9557066e1f0c42592ff0822033c24092890172059c79b80d921dd4a760e291bd1b7646ec22e9021028a01240978039020e03ec0178205060e0bfcaab87bd0f861f2497f960d253a19049b98130ac1b0084067928902ce125687780e101a65ada0e2d021006258340e291c1082a1252b6dc0dd237d105628f8145005e0fcc28696b12aae0c1c102860b081e105442256b18a3e1ef420ac85108490716b068415204211a46dd91bb038a5abe0978027004200bc067808d02d605a48d7937321de0d1c10f80d32d6107161f98469028a012401c8107005e1e4c3d088510fba5abcb4c856f0b8607140dd90eead5f04bc0b59373044618bc213560d888636ec8dd4415a042051420a91c11b7646ecb6d960d2d5d5b7e25091c2ad5f0fcc07d96aeadb70fcc07d85192d5f04d4b39c7cf10ae1092b06c5232d5e1592a9cc1352a1f54e42144dbb8062544a20ac02f0062105424ad51323751056a8f87cb0f7e0514b0695570c160c1c1024359828a0124083802908ce118c8df91bb0c3259cc79b4107805e08a4036810b212a041c8d78235047a456c8e3841508ba11a423191bd238246ec6dd9021092a0c1c1ac82050c1658326ddc107235e08f48e3823522b6)) (q (ReplayFast.packedGroup 6 0x18768de845708aa00e408380fb00621d0430e96c70836182c33191bf0f8b12648e1466380920374a65461d823e4d0c2ad44b983c24254024810d238e03048e08455021e408408380fb005200c425c861d2a3e1f2c3e487bf023e470cb6b8f370c3246fc22f84992d8d1876810810d238e043c06091c1212a01240f084b908aa00e4083802f0c3a1f1479b86631f5e21f48df80d710952ef642d806e90fb00a43d64663a12a198c810810d238e043c06091c1212a01240f084b9005200bc95b821f059a46e41a391af2d2649fa3e2c02f021a471c30e90950182470408790210f8a087c43e80dd01a246fc7d796d3059a059c8dc8bb9868e46ba43ec04908aa00e4083884b8f26214421547c5a12a198e8c2937306a249f230ec62f0c625b2225cc4550072041c07d8031010a033c07680e72a4e057479b8faf0f561056b638091090202b20f0d095009204348e380c12382115408790210072041c01781e1237a147c25c90ef082a46ec30e80cf01da039ca9387931e6e3ebc3da885129de10ac15786312dd1105606091c10a3e04348e38455021e408428683f3082a456c306840f108e21f4b60855a8c3b04348e380c1238211540879021020e00c430e91bf2da6117c0b391af0e82470c24c96c70832156c305866311051eb624e80b68c3b04348e380c12382043c30e90208c3f5b5c8e1461d80921154083802923865b5c79b95290c3112e68e391c108aa00a40bf861b0c3a3cdc8e1846b010a5b5a0f0d095021a471c06091c108aa043c810810700520784042845908ae46fc8dd850d2d9612e428e91c50f5a038430f90ee8f5b03048e090210a1a012408691c708aa043c01c8107005e4bfc3ce87c3108e555c20883070c161834102915a8973012401c84b921de1eb48e285c50ab254a443d44b981c212e23d6c04900722f9430fc0d7033a3eba30ec039020e00a4018817f0c363cdc8e191bf254225dc25cc5cb0f45078684a81e1009204348e380c12382115408790210072041c014802700421f3c3e992ff110a033c0468359238a147425c91bf097e3ebc0688f372dbe02da25cc45501c21714877855d02ce1d048d743598976131c8df80d71f5d078684a8049021a471c06091c108aa043c8108039020e03ec0178133026214748e284bb098e46fc7d780d70f264cd406282af043e0782060c10f021a471c8108039020e03ec01780c121de0d648de845b097246fc0708453021642540248793266a1f2409981310a32187410f82af018a03347d7461da6e605ac2b544b986b246f425f80c106b246f4087810d0972471a261c41709021274a7a8f36897343bc7d780d3008e00c401490210c36116c08391c30972113cb1a91ba897300e49804359a54600a481080c121de130c8df861b08ca043c07d8027004200bc7228e4706b2033c06c96af01a6023479b81311f5e05ac3e591af0f7e0474183831122b64a4c100828d09710d6606090ef098646fc014902106b2186e0bf8f372386157e078964e89874a8c026810d238e11248108039021e041c06090ef01c21e4c3e495270f6a00bc4658523238a069c0d48faf23720314157821f2b690d660268107021a471c224810f204200e4060930121dd07868c29373038b0d440f040c18182064c8e240c186b246f40859095021a471c0e291bf08a605a408790210a46030423091bb07e6109442d87d3119503062918049020e009c01084c3011a3cdc06780e70c3249c40608fae86b3042c84a8049021a471c0e291bf08a605a40878107004e008422d84c3011a3cdc06780e70c323ebc99a82ad81224d620e2c4650abd043e810814f235e0534b66410da042009c086810f029a054487794712381043e08682ad021e456c8108027004207148e0846928e243bc1ac808d0ad6033c28c849511964a8a269d42726b112563e487d90372170c2b7435988d2041c07d802f02be05ac84a91af062204743de87c30f8a4cd43f787eb104a59ac8dc8359092a5abc10f82af059a03147d7449581f60474aa287bc86b346149b994e2838b04340e282ad2042041c07d802100620d6408f87bd0f861fbc425861b0c3a1204b3a91bb089a59242698411081646f4305801b08ba4a2497e866d230a18bc10b849502b6059c9b9461da0420ab40e2810d00620d64b0a861b820e03ec06780f12cfa46fa1acc50d2376470c231968c821b408415681c51e6e0d64086861b238205445dc80fb023e1f0c083861f0c3a5a648e0815101b2037406890ef237e1eb47d74bb9820e03ec22084672db6057230fc0fb02a2047c3e181c5020e033c30ed64923761874338461b838a041c07d8027004200c423486df2376042c84a8145023e1ef43e4861b011a15ac067851902ba112c8df855f2c1e43ba30dc145020e05a430f90ef237a110caa1410da0423914723861b028a05440a79095238246bc6dd810c8c373cdc1ac82ad204203ec0138021023e186c06780d901ba034487791bf1f5e119c2af808d23821eb60ad8bbd212a1ef43e480fb2ce1186e79b8359055a03ec81081c5021e456c083803102ba11043d684810c361134b62461ba042043c8ad82ad1e6e0d643d68481038a03ec083815d0882047c3de87c900624704b62844101f600c47228e470886112c8de91bf0c7a157c08690ef212a186cb0785192da91eb60e280fb020e) (q (ReplayFast.packedGroup 6 0x571e23392568cc70e94331550d84965432adfc1692d4556d61249686aa13092ca8455a988c65a0aac5c2452c5d131623d84c4a97f08aca5f52b38d164acaaa3c0d129dd52f612394bca9ab035ca6a54d381c6534a469c72b11a5232e0a288ca91931cac46442c384820b0a461c753118522ee02088baaa8703541719621100955060499678aa53115cae3551d88c257d24a6c7371299500638e9400a56b073495a529f80864a7aa88c6cf019a0b62a85c3b72b1623ca7d7c259076e0dc217fc2ff1f5d53d60bf9026a9d307fca0084a72b51538e98b8376a9bf15dca65d2410efd52be339867929d9525e234856ea8e3312c64683b517254c76126931ca8b7091c10053fd849e19c29f9c53702814d0e0b19342a6e703c405e5343ac620caa994c51b08494ade39d864c80330064b2680030f9e04d2951c20128b6080a950c5bd0a7d4a4e00a80c2a4fb1a34268525588c6537a8e3c6210409429611e90a382ae1e826ddc03d10921e84007840a977303bc25a42ad8d2e1a7426a409d813a428c22690a90896429c2f78dbb1e0a2ee404e90a3089a42a403584410ade05a483892ad0fb24cd404e90a30886429422590a700ce12fc1568f868f5f525c3d751bd8622048a6ddc09d2146112c8de90a697730274851844d2152112c8538dbb02d241c45dc8f05237b59048554dbb813a428c22690a9088215ba04ec09d214a11148538447215217bc6dd50af8d121a5c15247e18fda1f82723c80b0fbd36ee04e90a5089242bc22290a7088e42a42208dbb21564ff4b444dbb813a42942228dbb214d376612792548f5b028404f869e8dbf03dc12782f08c7b03d4277409d9c8e0272296c0f10f590276b6183f708820274b4690aa813b12041fb8441214e11448548453215e1b7c0228f052156124c252809d0bca159204ec4512152110422990af0c7a019c6ec8dd70a5a1c04b509071177253d47c3969f00aa132434f81d7013a00d28c2c16506553ebe17e80349c8f5b0c6ddc49921552f960e6950a977305fc7eb90ab2d3642a4226844708a2428c85290a712ef0fdcb1e417982f200d240cc15b26510d5617c835510320dc243ec75b27e5215e9db82f528510b5e06995be859f0b5c34b82ce90971abcaea47c58dda1dba331d2ab0e361a3c3b7461d84be0b9cae982a88c370f9419b435986b212aa256c4ad09621ac4ae3455b8dca1bd419b44c381da12d604a927e892b046c81d43598d7249fc25a420d828a54420e2d2ff033722042ae4113899a493cb6184710d8e1342086c4172d860fe4265410787ee4372060d2a30182021c045810d0a32041c0a58112820f0434060808b0a32021c08381138ad64702083c10d0092030408380fb0a3e14748de91c506b212ec8df8451020a408401c92ff0f9e04c40898243038a461209cc0910271044e8d7810d0a3a471428f91bd097646fc228810700920d64082902100724bfc3e780fb02620d1c0d491b8821b044c877819b021a46ba0cdc4952382052c07d8133092a47040a5819b041a1f4c44287cb0f7e030407d84c302420c448ad824b238e11543a0855a8987030404580310a1a5b1c3e291ba892b044c877819b0be25094060413981a202b2086d27d0182090c8c2824922b6072412891c70336041c1a881390fa21fdcaa3955d021904e607d81388337044c87780c101f646fc0cd8145029240848d78243230a125493e8351027112560608251238e09248ad8243230a022c01887d10fda12548dd860d2cc20c1c64c44959932105c20d832d0d62189a0cdc19b041b041481041e1851a1a7a0cdc03900920304083803109861fac0cd861f25fe46ec22991c7048a092c128918522b646bc0e4831103d2182cb6e419b81ae3ebc06e8f3700ce130c3f58857022643bc060808301f600a409987d1104a066c8dc91c32dae46ec0f0918504862ee424a41e18182020c014927f04e2391472381e122b6092c10691c7099259ec8de41e18182020c08380290392186c0f391af0c1a078230dc311297e09c493f44958182022c121823f048a46bc8ad91c7062254748e096a12385078612891c6822701240838031028e044c0888105204200e424a91bf01c207845f244c38f9e232a24ac105204203ecb0781470052186c3e788570072012406080870116041c018861d1f5e034c26192ff2376113424a91c08c3b12fc8de861d2376110c26096a92389187e01e844b25fd1876018963d2385105622d808c83c311042298445238e46f47228e47089611448dd91c10dbe18f4380415dac325582060c10502160302087c04d26790436b5a91bc818304348e380c1238211540879021020e03ec84a804903c210548dd850d02ba52bc28e851f238a0d648de441583c2425408691c70182470422a810f204203ec30e841521de52bc22a861f1096198a30fc0490072041c22f91bf01c2187a425d1c308aa00e408380312d8e25dc24084991e6e46fc06c85cb2a4e552a331d1c308aa012401c8107006246f422b96c312ee126479b91bf01b2187e2e5933c8c3b012401c810701f600c428e851f238a46f422b835909761e840ae91bf10ce152cb6384b98902136a20ac029082a3cdc076861e882b12e48de845703c24254024810d238e03048e08455021e408401c810701f600c430e91af02ce5a6406780e70f3a05747d7932d0829) (ReplayFast.packedGroup 6 0x2bc41cb8a50af87194c46953c9a90e4f24ac757c18ca65202bdfc6bf0c6d5c9e1c89726a7f711dc3ca93fb2d5d5ef69e888eaa6fb1aac9be57bb85ee5ee612d8376a51f08e494757b798fa5ed63b1839115795ece1c88762a7a31c9c2a684f310f2229c29293d12495526e1c7949aa57b4af4a35568784025a0cb4357b184820bc2bd7d46d25815eb63748603253e0cd2bd5c0b705455ea63b68f6eaf4f011402091ee94075b2450157a58b6613f40d085408a1347fc736870105e61b8c283850923f640d4b6197a3acc6150abd0c04300820cea427c6cd109d56562da9454909f1ce4aca461586ae1024384884f10e2185494281db0e820ccc08a8516af3f10f439d86c727755e7621e93baa5cb108426a5249a5ca4922bcdc6b32e414efe2ce93beaf33033416757278ec65c9c4725797911e4922bcac4f50dc55e4e35e86bf0d3e1814ab057918b0e1dbabc7c8cf2f1b11dca2c46e38e9e1b8abc5c59d0ebd5e2636192d8aad355a44725787819a06babc2d2e10c6d5e0e41597828dc71b5c37188cf258a5e0e47c957eae134bc4b8488f68daf1a0c36b5781817e0afabbfc4610add5df63758546a51b1d5c366928caef755f447543c38e7216fc1e1577988e212baa09c1db0e32504abbbc5c128a95c763d6971caeeb5adc9dd53f5874e4fd2bb9c3cd27395dc63949574aedf1b14323546f8d6e045ca37576da3f647fcbb5c461083d500e39c86cd28055da6357862cadf317044a654038b7e500ab64c045008618b2501d6c92df11d2e3848871114e1d2c3a386510db2280c31252c389ea4b0ab82c4f32e09445678a9119090a4452822c4f328853d6e7ad912902fe4112a3cc5fd28f15d9e2a69765a4965d8eba9850eae4307fca9d972128d1025e04b80baaec3239444396deae9f0be4387974eaebf11540e2575d89c617dabadc5832e315d662d596caaeaf1c3c3a684f32e155d3e279974eaeab046c4c357538ca2100c312575188a6136ab65c4e32d955d3e39a88e2ae9b1fd43ef57278cd2221c27a9726ae9713f493485e52b1d5d2602980550c9d5d1e34e82a68fc31f840f457458ca250e464157418e525d02ba1ca992b0e2aaaba0c2f52af95cfeb9f85ed0bd24522b9fd2390bea454ab96c2f52e595cf699b81b8ae771ac43125739807200f428a570b8bfa5c2ab9bc47b25ed5cd608a8512ae67031c07c57318d4e1842431c86329295cbe28787a790e61e9ab96ce632af95cae27e8700ae5300cc2099668a4971c2492557278af21a141ba56bf8e125afaa20c4f328815c263849708913f1b3c44f5725818205fc79b9723812a05f281bd11502fe40dab90c403022a1452925c72724955c7e46c840310de143ab8ed69f02f95c6e04480870ce15c662d297178a061df205ed021017a3bc2b8ad4e32dbd5c4e4438578ae2320acb87c5790d02233ab86d629205d55ce0ff96fb005a55cab54c25f2d625aa495a82a4ae171cc446757098bfa1c94b3e401d8fda0072b83c6c50e6e1922b82c54d0a255c0e3a9888b1122233c962868306f155f6384957cae03118420b52c788de4b1ab74c4712dd15bfe10e81d8adfb010c01f82a2adf354ecb7c8626a8871c9ca2156fba80250e4b7cc463082d5bde27196f588e212c2a34c71d28d151fe394947eade702a43568280817303bc05c56f186660cdc123871d04054b1e96396de9ea740f47a9817f22395bbe0c2911cadd7058ca8056e989c61342935c71d24d55b966ab96e39a8e194c6a756e18bfa1e92b6fc4f52db53bf60c081831df95b6e2378578ada7025c05b56cdaae6025415556cb88e24bda05ec0ef017949ae358862524d6189ab64c1f700690fe61fc8416ad8f0f2cb3d56c588a21cfab60c6270c56115c1fb86b1082d5afe393854d0e8d5ade02a843b00695ad607884b4aceb1b3c16851f9acea16028f7d1f9205e14348f756b185525aac16756af89ea15e2b54c2a92d5651cab51c051009e06bab49d6c30c4a5a3622e95aca907520c5fc568b8c06227a95fc7190d5e5a0c92b945b257d5a2604d82cead0f19bc31355adab5a19bc31255cbab72572c95f5683acd2022c23182010c4d59f63a884f5119949ae0fb926aacd318b4ad68200a5ef1b3c97b468788de1a1c45f92c5111a23829dcd36109f616749dc88f6a9cb0becb34810524e6539419b566985f655b41018087049259a2ab8c6e52ae159ee13492aaacf3032426646138d461c3430945038a0611fc2c0540d88de50349f556758df61a7a275c4ed09d559c617c825b11ee49941bc566b84c60a92b27c6532619561e27e9586ac9b1a9464d563580560984ab9563181520e4c7935565812a02ea3ffc7ff11e14f1e9e392d891a3559498888d0ac5f0d6c3948744a95b1814a5640198092006291fc5bd247d51963589464ac431bb4a3e529d829a4a72083c457020d04a60b1812887eb1a2c1fa5619809a59329bcc05526f1542e397950aa9d31c74a74561381025402852c45521494fde38793f6ac1b1a2cb09413b80f604eaa9bc4692a6d4eb635893ac8daf19ec36b52c38e264b0a7d7c2f91f5d4ca62239328a37b053c8de481980a22062a7fc0db29fd575606b9358aba7113cb3d55cb848a0422057c0d7015d16261158588aa7b0534a9e55578296555aaadc2352ab54e9639293a4a7e7057c9f951c78496471a24dc4670935))))) (q (q (q (ReplayFast.packedGroup 6 0x1c242848abf073a0e7c2498785257e2bc4475858d0e9a142455f839d070a0f845ef872906b65cb255fc4930a122afca3e86f528aa17042494b1f8566465a55fc5092b62124c3c28709170258a4a40858d157e1d3457888eb11ca34c469e8b2917c22c7a677c5950f012f862b28887114e1d3424987290e1251acb5785950d022534a3f87a5044e52ac5e683410a9a46aa58fc74d17ae5f6c58f4b299a7a23ac453887909261ca428487092ee64b7c1798595119e3454749852719dd2afe5948be1157e046c1c9903c9a6316ec2494b818a124aaca1895b109261e1438494811a62285ca7281fd1702501c1ab92e32956236469b879527f6513c58f54abad7e33ea971c69707854afe2da8492a57b09349524d318a124aac34b84930f0a1b9438e87810b2a1c2469b8d11257a5eba249c4931a712e0608296651176049c1f78abd81020bc250bc2fb06760414ab64493942e14243c583a12b621d6c24986b704c651f4b1082f30dfe0c0c3b78abd17021adc3b78a97022e213c1739465248607ec0599551094e125cae686c92b5a01dc22e94aa957b1adc28483a12c421dbca3e82f3157a2e06bf787290e125e445c08d11278249bc47b4abda8fa0e84ad882e725c60cf4ada82cf031e0fba249c5090f16285c1d096291a62124c55e526f88ee13d42bc86812cf92c9eaaf810c957b2f7c5938abd17020e4c08d83bb2069124e38c83a12b621abcb41884b0eb609a49ee83030926162cb4586c9257e572cb3a44938d5e1c64b3496830c06124c34f86c9257e572cb4497d09a6314241d096290a1256c41038bdf164e2af49378d30942f1e2c28483a12862198c9f482fb0e364aac13695b129ca5fc4bf6869d2f422e043619241142e33ec0b793752fd200d2bf8c5092fdf05dc2c556f187d25bc2bf6c5871a215f6e1ca92631cfe5f6a963c6ad258d5fae2fd942927d552861ad82f5072e5282bf4c4132fcf10dc20057d18d625b24b43972900ea00d2a51d4a311d55c262b78542a90305dc28453c187765e2286ec54d0e125202559c2e7156534ce31296c32781213e35b94588a131424be8884e8a1330d43848c7d0e46142468884f5076e0be43a9884f0eaa5f9c30187190d5e5c24bf08d330b3a33ec3638a5d0e76521c21e86652776193c0198be503a6437431657e78e1231f439185091a2234c427a82f90ea617ec467888b10560edc61645098a1230d2bf2c6c928c255feabf97dd85fa10ee21d877ca8c313f4a30576d88ea161cbc886eb0b0114262848c7d0dae0e2455e46d786b60edc17c87230ea65e0c36b97408a1314245ef884f0e320eacbc897dd2eda5eaea0096fb287207fc92d802d0106093cbd557dd909e0eac38c97910d5e5f74a0096fb03fe5164ab996c3006200cc34b97dfa7761bd4ab8946906d6049abeec84f07561c64bc8976d964e31f41db8cab157a02a41c695651e95142663e83b7109e2f7c38d83ab0a125e44bb688fb0f6234c465593971a655ed61c68faeaedb4bc4699450998fa213c38d83ab2f22142459386b728b25aa65c095fd84b61b0c46a545985ce5aa2284c84f0e360eacbc88c7d076e0be4391884f0eaa1c2455e838d0dc613c42798cfb0e760edc1c685090a9234c465584092ed9500e12c950a90370844415881b06a534f627a84f319dd2b0608d87a52fb929762de80cd2bf9031e04180c72741213e61a8d3714ba31f4560884f2fbe500c2b282f90e521d4c38497b511d633ec279854d119e163475e4d1591d62394467888728b1149e394854d2d7e0d1c2934ac1986a213c3848729076e34f468a8ac109ea0be43a997e391d6239446788870d025aba427cc35109e34dc384875305f21ca4bda88eb11ca19a455e839119f613cc46797b78d0622e2bdac7092f692b06bd98ac0909f5edc4278c352fbf0ed45c057b7986a0edc69c574f887a55fab93c33f0e8957f63679487087a28b415684cd08e20b542339532aaff1cec2d984fd0a8e14f4323956b827a525aa3ac83106f12a0e932879528ea0dc252ecc7d15061c243c58a5d186a2af469b83912e9e33ea52ec84f186a34dc17c97b711ca19a41b988c307222972a4dc3912afe5eca8f5c5b91299344e1c8974e98ff2394334837298e75dc4acf4ab384be55aa541d36d0e1216347499727156613d45418729119e20ac44588eb185a5edc63f4c2dabfa0de2559d7270b1a344c6398ab3185a526c1c88b1f24020ea41f08bd706b647aab93c7092fc65f7c5414c37aec24dfa541cc3715065c9c60157e398e60be461657e1a62a5e3c47c867b119d526e12c838f29364c441b857df85f231f2a21c8cf28860d0cb5f57dd901e0c5a9cbc709272d200640082bea9b31d3446688cf11ee23aca6c5757914e5d5c19f96beafb75dc44725241918e49049b057d98f5a05f2bc7c7510eee23e4bc788f6afaf10f429f57678b0e49a2bb2c4f32ecd5b4604a96d0aea7229c43887090a2e5d4c3a154818f4a21b446b9764902b078ca40881506355e4635a9790ac2f0bdc12c81e306ee585c18d57d583c60e4c80157d38eda3af2993c727264d53b61dc86c304b653b2993c70909e615343d29326afa31e1469c57cf90d2208abe6c8cf111615cabe5c0cd0d9e4bdc34e82d4af931a5c15457c790e2144aa6cd4d925815f162098400aaff239492386692afd2bc696087630d56) (ReplayFast.packedGroup 6 0x1afcab0401d8f120074364871b2f2219e435796c90c0623543aa847b0b6e1b5ca1c97ab2df6500423186c708722c9a36bcc35076e0be449c88f724ca0de446182530dad24e649f83b70ee21ca496c931525e21af42cd81891a7a2c6236bc89f15c519e6364801d0e365e4446a8789186a154438487290dae23e447b88a724ca1d1c36483b705f20de4461867912721854586947716c924e6595947717091b5e23d86c90e365e4461a8755076e1dc439482f925b24c5497893c10d7a166c0c4893928de257c5ba895b1a79007646a801d0d921c64bc886d72c4251dc53195fd14bd298e1c495fd1681007646a86c9003a16dcbb6401d8dae5884a3b801c8daf1b2439482f929da1b5c5a094ab15e523563c487550d92298c38d9791295e1abc61a96c904b21dc4699838d123211ec2db88d50d861afcbc98a5f0312099c0669463145934ce2a887090d920edc3b8872905f25e0ca8588a72ea61d2c35f8743022a0d5c0c48651066e1bd469954af84b230d42a887090ee21ca417c8753295e0e3448c891515862a64b3a84f31556235435e86bf1a7a0622a57cc350aa21c2436483b70ee21ca417c9783295e542c37188a70d7e13cc3a3874303121944a438ca30c2a33fa531c789186a154438483b70e520be4a8b8faf2f061b5c37192c5114e13cc47f87430ca2298aa40c75529015366a768b6e97c31c2ca6c8be1157e5e0a00ec3b70e52007436b838914be59c49e0401d876e1ca417c875316822eec5f3897912fa00749e04939860e1dc43a98b19161a24f4595893f127624e469e9561003a4bc2a50c7530e125282a6fc3790cfe1a14a6f5621aa2e2bcc1c48a54aa2f0e1c1c68a74a9b30e1c1c68a6aa9570f144275477819a0f1417386cf28e530de21088c88d9330dc364838519ca5066394870509f14b5e0e4951703d1437606682d2986f1b241d58c370e162f0a52ec3c514b930de1d586c917860eb41c283b705f21ca4bc188a710261b241ad962f062a19440ed92d716222f860f18cd6970310f42a346c98ee22e04364878a97031b2424987290e1215441c283b705f25e0c45387430ca21b8c27986d70756298c47b92652831298e3b892f1179e521c0c446c9870a1c2453183b70e520be436487892f2a349a531c72909f123ce38482f917c11b263848385076e1ca417c87890dc613cc27c8d0b0e520e1438484f90f12168436483a916660964a8586bf2e96353a364c729070a1c24a5584f985f20edca57876111e6536214ac73b0d921922143c0832dd909761c68a6283970a1c14a869e803b17ec38488fb11f223dc3d888cf24ca4a14a4c84f909ee0de432e81cb03ca097400e4abb8ee230dc55d83b705f21ca43848d2729362ad255dc771186e30d4b108b81076e0be43a787290e122aec5fb8d0b06b613ccb5f88d911ae2334923867b25b12aee1db82f90e521c2455d8bcf09e651dc3714b81986a1dc461b9621170258841db82f90e9e1ca43848d0b147a28e456884f30a9a1b8c1c68b332c8632ccb3a8d470e3a07fc35996cd21ba094c33d88d4aceb17ec204972eac8716949a6975b0d721bac37f9642970330d417c83b70e521c242d2967515e213cc6518aab0d520e445c056758e521c249a684f115e1590e0f982612c860cd2b10d6210b425d2c9348d4f0bd21afcb9b88d504b62e4ab10c5a1076e0be438496210cfe19cc36192690bd21d9c1c8973714bd588617c83b70a321ca438494d925b20e4447b879526fe5d0aa55cbf70dae0e24568545f85fe4e52823c5a728bd30de8238c37191e1ca463a8c8d2f1631aa61bd047186a52ac6478c8d07761c2463a8b5d2eb230daa55d047186a323c394870918ea323427a94ab0ebe0bcca0f8595186e11c4bac84e327ca2d7464493c125e623e435086a30d5621c46419721160930de61b8c54a08f05dc823558d84c656328c2d6630a81411e61a9047230a323a983c5a52e9546161dd83b30e521c246468b5d0b4a461462a937f11d621e4453930718d613cc2a697572d7e32241a386c90a5211ec06692e4a60f2d748c285a5260e17a4b9b545989fa1d6439d92e32fba14f2983c4fd18aa2a342c0868d28b22c14ab29306a30b1694b655047991e411c8c2546388721df28c2c7290e12323462a86a926fe4b3497988e50b2a322492393c116ba11ecba58c6b078a4bdc2a685e90bde486a823cc8f2b0e160c3ac87290e1226ec6468a8d136e31ac2d281c32e3213cc2a6934d0c122bc437586ff0de6507c82383d7078a0cdc5ae81152782518c2845047a40244ac90d8181230a411aae5c6c30d564f1a61ac493186955fe3849764aaf7164c2c055698e3a280aaafc1a92ed95366a5793c6a95713d457848f391ca19fc33488f2a94313d4b819711185934f63ac957f25c534e638494a0892734f424983c91a715206367946e9a7b124c1e08d3ca8c309dc0c18a50a5c71814a3052bf83fe500425382a29d271b24abd4d3d892631f41e296a89a6323dc68ac79527d52f861ad811b07120c5a5efc2f90e521c2427988cf1056230a5c0d3c70cfe1d9a594c73b2f391d9e3b3837095e3536433a867b2ad24b0255fc81306292aee1c586d68927124c61a45098e125c12249c4930f0a34dc2498b29129a14243a68abf073e0e741c2870915e223ac5ef88130e120d6c17a9741062e17f408d8aba9653)) (q (ReplayFast.packedGroup 6 0x743948ad3295e0e345fc8b3503fe5c7ca004ab98bf600746a44527852a15e42b284930aa21e2c75e876d1cf21da43b586811562007439485870a4e3d74b64888b118a284455c94af071a2f741328b248a4f15e42498551052a15943c58ebd0b0e1a042fd8ab1003a149c68e8477118933de00e8cf71ab534ce38e892699ef15e424985510e521d4c17c801d19ee34cc6a487190d5e249a67bc2f90e121d4c39488cd156215e424985278aa21c2439488d90e8e0d6c00e8bf90e360eacbc888d910ee007439482f91a52165c29394a095630a5400e8d0c924f154438488cd257d15e614a801d0af213cc68645798e12007439482f90ea615e4a6f93c111d6239443888a7119e19a4b9c8ab10a9a5afc925850f06be0d742278cf70d06170c2f485e50bda3ac44938e0699ef1a0cb9c85c31d7a17bc2f98eb51c16249e0708a27124e4cf2558c75305f21c24394801d0af2537c9e088eb119e1a0c4728669052a2ac4513c391117115e62bc8709003a1ca417c8753090211d42c194df2fd633dc2a68d3d11d621c445388cf2e72143cb5f924b0bfe3af4201844f081a0d7c1ae85ef0be6211c75a84ab1c1603843588a270f3934f6bd98ad299ef0a54384801d0e520be43a98ab12f660e4447588e5119e19a4bdb4579852a1c2400e872905f21d4c45294df19ee4f0447588e5119e221c33486830af22ae41c883768af31a042bc4cf78e121ca400e8295114a1d4c17c97eb283233dc55c8d1d0a9a5ecca5786b111d62f7438e88f390e2229cabf48a589ea13cc67b443b88764faa14ad4590529227e35796c886f3194c9cb88a525750a561bc82950f151d2e363974e8877194ca3142959a7a561c1bc926f0e12007439482f91ab632d41c897b311da23ac47287b11026229c33488f311522fe45ca82951a92531c9f88b34852b28fc5218709250a4e5c3288d51052a3a4c10e843a8c2b033451644a38756128a1bcd26f1a7a007439482f90f12124c2a894af17f20eac38d9791196a0de41da8b9529562cd412c838d0d5a18546a486af0e960dda30ac7090c2a20ac1bb4379803a34f4937878909261544a578bf907561c6cbc8872906f23524357889f0e9732d4416882b0ffa229c3a59753298e0d5c08a8b35066609641c694a886f3007469e926f0f12124c2a894af17f20eac38d9791196a1c2439482f90d4a1854415889f0d6e0de412c8b34913f28fc521875905f257844618379172a094c44f54c78d661c241d481fe9a7b516400e8d3d1a5152be384872906b623ccac087469a7b34f4a0cc2f90e521c24a57926f803a2b4a731c3b5168534f600e872905f21d4ca6f849324de162c69e878b003a1ca417c875310961c64357838507c20eb41d594191cc60d6ca63526fa9be1e2c2498729003a0be435a926f003a1ca417c8b95076a5282937c7090ea649bc46c92bb29e253a46a454f189ea3d7444585790e321a04a0c54e98ca629746a854df803a1e246ad54c7977e2be412c9714a95f13d43a997e32f65200610888012c9d518e9d392baa8bf4facac9964ea75f4ebc95d4f5d8d5e1c642a8870910e2229c7ae5459879216eaa0cc55109ea1c24b3e92bea8271ca41ad838b298e1d1a454c2f911514f069bf8cb4a753169cbae52bf8f4a23644368f5daec64aea69ec4f50aa23524699c7092cea32d25f0c0fd29e12e0639d8b8097bf34dc2cc8d2683ff07fca1c94012ae65eacb1a86512d861a5c12f874527760d5cab84b2787ee1062586c0c901f12aee17c837894c716cca2c4a098b861e2a364c759113d007636485c3003a15a230ac8a70c2924e60a5962a91ab06047ef46e3acba0db2364c8d50dc60074364836f1576235600e8ce515420e44a0c46e3876e1ca417c94a08c2b154430a87468daf16f4ac746798e1658ba00ec6790f121ca400e83b705f2334c2cc8d3f29bd007633c801d199119e639487090f1230d433c8551003a1b245068a09156a23545ed871b0dc62c8ca90858b0dae345c132d4e903fe4afc13295ab07d2517a36bc7290e1230d433c801d0dc62c8c08b87552a5a17ec39487090cf215443b8875316fa4f045ef88fb11f233c445988a72c9e1b5c3a146e38e521c2433c8551076e1dc417c82592f6a0e3441586e32a16229c27986bf0e8633c436bd5a3031119e617c87530b3213d4bf0448ba256060c7ae401d803a1e2436483b70ee2334c4ea89d715421b5c24587190cf215242a78cbf0b6624e45e194592ac25eac9788b1111ee4994bda49398d5e0edc39482f906b61c2c1c497831026229c18a94132c5d19e61db86c90f12007455086d709161abc46a8bc30cf20e3458897ab2ae65bec0ff940129561a5c130803107ee5f7a33cc01d154223545e183b70d921e2436b848b0e32180c4eb89d50eaa1dc439482f929da2dbc1e294ab23fe2c442b282592fca19e4a8548d5876e1ca417c835b0e160e243a388a72f051b5e66997912ece557c38d8565197e2f0c2a7838923fd122e00e8cd70e0e275c4ea878919a61b241db87710e52593436b871b091615242a78cbf0b665164ab092f10ca64ea4a618421254d122e00e8aa119365934364848b162252acafe8b6e89171c1c39482592f6a0e34054950b105a20ac33e88610ffa229c24586d10c1a1d0a36bcaa10d920edc39482f917860d6c1c48be129da2c44a558b6e8cf3) (q (ReplayFast.packedGroup 6 0x1c0c69a8acf0b363424a6581771a9a322c9798779185a2e425b3c34f0b2a1c6c3758b6708f655ea5b3cb67165a33643518c3f0e064c1c6a68acf25e630b45c8877902ee322a616cc49076e50c46454b67965a336461f874f0e06342439684f32fd605dc64582f9189115a60cf84cc8a570ee45bb434f8ad22d9c47687b1165a23949238c2d1962289c3288c3f26163534475887912c6349438d8d570e9e1c0c37293070d8e3424323872d09e610843bd97eb0a560d3c6244c2d92c653c46924b678e3632146ab45698ad230fa4b1cc3f12c615a638d856892c7338c6248cd909ea1c0c38d8c3f185a1cbc67783b3077616ac5b3847109c65d644b18b5f12c20e749f093cd2b621a5c136816f0b3a132c01a843716ed2d9e5b394a118ad2d9ea1894a116cd33be61f8cd90e061c6c6168c8b19de32c41e08acf27d25d84a4e8b3099df30fca188b910d860e7451a8a330e5e11c427185ab07824f84ad8869704da05bc265943d006a10dc6844cd98e36355a616cd5719c6312427a872f076e0be44718391159d1b6e1dc92d90db630b2642d3eb165930fe372950b1ab12e1e21c93ba965b1c74a318c3f28c61c745968c8505f2351c38195171a961cbc1db949b15892cb6a31871d165a05dc68c4b2da8c61c74a188b8719b2351c38186e507824fa49f08b2d0d2e513c9fd88e511ee221c97a946b19de352a27cc72f09f1518ea31871d19ad545e372950b87925dda9e4c7030dd64f22a78c6eb264953a62f484c4a9bf11741258670a997521c36b946faad62e023bcc6c304b60ee41c887791a81518ea379462a95700e401e8516a8df52ac38e8d491a8e51bc38e870307824fa4bd788e5248e4bd461e54c7886e151aa57c5cf0b9a054c070966ea95752ac1b79462a9571c74372959d190552a69d393b4a8c71c74a3154a1aec24ed2a4cc7252762234aa3cc1ff190551be38e8b852862518e64181ff18795146210820b1599351e38d871d1a8d50f62ce94cb118d2c8659094870d8e5724323541999ae338c3298cdca7c71c3c2a8872327c5504e36584caa7e3116c21f53c188ce5aea9a5c47b0c294c962d2934ca6131cb49e640c78d9e0f1497b861508b254cc06384ee8d93099c36452e385ea1c5c466526d8e461664936527782d2023422d8465099915162d480cd08f64afc36788db145a06bc133854508b213a409e92772a214b5e1e49454805f00ac017817ca57f03342de847b0efa10dc516528d819a133a942c22b264947ae3e687f32a5d0a5e14b8bb88afb1c04b4f857d02f946ae2308045009e03a498e506388de1ab4054848908965252762c5330999218e513840910c53ad62cb88d908ee51aa758c5c523bd2afe931839503c62afc47540bb84d24c2204cc09901750d0645387050e9a1ca432993a50e865cc431a8507068251e2749c61326964faa747c46f117d389611592d69c171a9cbe04e078dfa5eb26a0c70f2f6534f60bf96ee9a671ac4b944d1b8b3250f209dc07302752ace1d48ab299ef1d649714bf18e265262566c72b2f7d29b63aa946e944f1c4c94248db8b6e5cda43bc1d12b69215e944808d009e133240dc04b2ab11d760a988da86171c2c18546c58e22215a1e3c369078d1a0e3298d488ceb0e241c68af88cbf418c8a945b985f2206c45445259116224446792c50d060dda1e3c24b06650a561c38b3883ff14943ae83c709e207fc3c385b909260a542c942658752099214ac525078e13cc0ff82950e122aacbd9839111ca19a446188b904b22c644fa89f116ea578494645b9852a0f1c27984f519e115e60e982268a4b0f1c27982951a8207fa249c47b0b7216021e3c1ff052a1c2439482f90ea60f1c3ae97eb0af234f424985650aa2504c32f86830bfa19d42ff86011d7a4b042c988eb11ca12044388879114e19a428792bb0e8e113c328835d081a21343f681e91c4a289c536852514e5197e3848753119e23acbd98a748af31c24394875305f20f1cbf5875d052a34f424985650aa215e42fe86750bfe3af4960859311d6120443888a70a1e4aec3a3844f06ba103442688990cbd15e638487532fd6233c47597b325821a846998ac2878f07fc14a85790bfa0f1c69e84930aca154475e87850b1a0f248f58bf1295e2b321e3c5790bfa07fc14a87090e5234f424985650aa23af43c2858d0b2611d43628cf70e3a1ac41e38ec525762364437850f08060f2474783b523d656b45c685b908ba18521e3c6b10e3a1e142fe8651078e353a362ce0b1a0d0f1e39b86c50c92189c5f283c72b2915e60ff87090e520be43a988cd11b234f424985510e8e0d6c2bc878517ed15e639481ff0ea60be438488cd10ee0a5469e85650926154446c8747257619443d2886d1a821e142878403119e222c70385791a361c74493862b0d62149493d859323560f241a2921a9a375b8c68d8e0b8d8a1cdc1e485b90f01381e30596e30d8a1cdc2bc83c90f0216e46934d418f0a342a69ec78703fd33de34085fb03fe3504362873719ee16549e8888b118a16e468d4cf79a822c961e4894c8a4b1b1439b976f0c9210845f285250b2a514255cc65317cd2ac62c984c48af3165ca3541ff83fe13cc55845278b0e128e35a84a283ff1c2400e872905f21d4c0ff88cf19ee23ac69e41ff9572149c14a85790aca124c2a8878b1d7a1db473c876b0e12) (ReplayFast.packedGroup 6 0x4bd226ec9fb2815102e4c9940a864f1b0c3918cf518462a9458a86a3063b0eec1cc93c684ff018400d834f165a1c6c61a84c50b1a166413f8b65184615941dd921a84ff0abc113827f1866348c1dd91a084ff1c8c351956311ca10ec92392f5185d018600d834f165a1c6c375827f0b8616642cd8061199a32e46778cc7182a007462f943128be2db213fc34f04fe018400d8595063a305460b8991131e2ffc2ce83c1073a304c9f095b102de05cc01a8437185a067c156431d863a0c9c1988b2c863b0c745b74061864e0c741a78b49069e1c8c59686c31a624bd496c83b900c10cc669892f4864f0c741a7871b183e0074633832702ee3332193c71b069e307c00e8c67073a2dc41dd86c313be277400d8595165a1b942ce8cc307824f84ad8816f02e6094c34b9775006a338421b8801017e0ab218ec34f04fe50c4631428198c2007460b427f803a306a00dc6eb063a006c992827f069e143c391870324b21e6c664401b869e1c8c2878b2d27d6239492387770cfa09fc00d87030d464b341dd801d19a64c2c92c86eb05020c9ca18879b16d90c9e6448c5f19de231462e428182ee318a00dc50f165a4fac1a787230a1e239492387770d8619fc3bd88ef0f3223ac45388ed0ffa1ec413f831d09022cb418387030502334c00d944c85034c2c13f86eb183233bc609406182ee2ffa00dc281003601ac02d80610aae52ba140c65d046a184a00dc6a306c2207440f8823104a20ec3f3884710d20ef419387430c2618442aa803b0816003c00d879f03ca0e3c19885d101be0364140433181c6037414043278cb61d042e685cf01c2137213fc34f0a1e2cb4351831d09021c8c183870304fe0c9c61a84c52ac64f8c47593d90b9a229c07087470e86054c32d865d06c25f3c26e4327869e1c8c28783270eee1b0c13f875f063a1bac992975916950c9e5968d310a1d09fe375831d064e4c9413f850f069e1c8c3af8703165a17ec198877711f233c445388790e461d3c279944286631bac18e8327264a09fc1a7801d0a1e1c8c3af8b2d287a1af4361834f165a1b9463a943127d62dccbde8b7a864f09fc1a7801d0a1e1c8c3af8b2d0d460c742408703186a1314ab193e311d64b349ec85cd10e221e445380e129564aec3a3865b0cba0d7c1a39045264627940bb89ae84ff0d3c00e850f0e461d7c3818b2d287a1a8c18e848104fe30d4262956327c623ac96693d90b9a21c445383bb01c252ac95d87470cb619741af9323064e05dc3a58c88864f281452e895284ff09fc19386eb063a4c941a7801d0a1e1c8c3af8703165a50f435193eb259a23941d983bb248e1ddc63a86bd286256c45948b7a84ff143c596827f1a2a236213fc5a90dd60c74992834f0a1e1c8c3af8703165a50f438e8a3b0e861d1c328827f2a521b949f588e5248e1ddc35e86471a3d09fe1a7835f165a197432d86510b52143c351831d09021c8c3a787031a8e183413f9181066241842858cb284ff00f418e834f0a1e1c8c3af86eb264a282c1af85a90902158c89b8b2120ba038c06e827e964300f418e834f0a1e1c8c3af86eb264a282c1af85c32bca036413fc6eb063a4c941a7801d0a1e1c8c3af8703165a50f435186e527d64b3447688e507661ff492387770cfe09fc59093e918e944de2e187a10fba219c0dd84e120bb17bc2f991489a8f170c91685f30bde44dc91480e126a6138251dc34f0a1e2cb435187230e3a1c0c37586e50a9214f4a948a3b0e82351c308923111464bf492391a5068a1dea6a3c6a30e9e141c659d7eb067e4b3251dc34f165a1c0c3a291f10a1a1834818833122dd143e38d8ce50a1e0d3c38d8d2702ee0cb2287c7030e362cb41a7831d0902143c27a87230e3a1b9464d88d71476492c3a18549063a1c6c37586e51a165d642d590470a7a2e4c6258d4f08420eeca614a3badc61b1c82397591a162e4c9e886c311f24d82287c4f50e4630d42628c9b147628dc436889b11ae144c28793710b9e4aec20380e1029a351a64dc88727ad2d5e970964e969305dc5ab801d16912d963758cee863b1dc438d831d0f1513162a88c34863b0c742624a2788de4ee2262cb2d098a289c64d940d1991289e1a78b2d0d461c8c38186e5287a1d7c68f8ca927d6102447688eb11ca1ec492386110eee194435e93d1290e33c2262c34f0e462cb438d86eb0dca349c6728cb325864efc92485491a161afc2d494670a790c761a7871b02ee0c74196cc8d003a312a18ec6eb29d21bac596834f098a16940e185c30e461c0c9f588ed11d623943d888a7248e1ddc361914f063a236c7b18a2716c90c762e1834f165a196c32e8741063a5cfc8fb8155064e0cb41f4920920ba474c01c8181122e579218ec34f0e822cb432e865b0e3a1bac37486e70dca48d4887832d063a0fa47fd90db21fa00e40a8860d247a44dca949140a46b05540709354a29f453c91a87470e8603840a9865b26a913162f284c4a8c72de48238b8ca87b34c498553cd96ea50c46354c01980250c45a552038dd61b94ab751bb8b4e4f22543c01d150d3d8e3618b6e9a8f19749914cef8b7a532a5afc27523752d465a883b716bd336607794f8990b02a47b14c578e5a50f261fd20322e530b637586e50b52151a5b3c5ab0999258e93288c2869f338c4b18d25069e16543758b67269a2cb466c86a3187e)))) (q (q (ReplayFast.packedGroup 6 0x353435e96ff23f229b4357881e86e70be41db83732f6a0e441c48b311aae54845fa4b45a6222cb6a15876296530f8c96f4b2182fe3d2a58ac88918912b863c28d58955f046cbe348c188b210fa2dcc7330b711d9627a93d48cef17ec35188c126c5123612c87651171121e2468677090d19b630286030cd90c9e19388e48ecb4b144788764954b1854a289510905f0e3c3558259105e23bc3b086d506ed29763fe88ed0ec90af61da88a904224d7415e4a3b80362f9410f824306692816125820293f70f8c969447f88fe10024f2c4fb0b3a4c224efc6a9276d0e8e1d182fb28d25bac9ca49af87824fa24c8c095006925563ac972a92a71b8436c83b91062497a339c6e10da619fc339876692a320043b048df898a34ec2a58d0e918b026c0d748b18036010c0208338915b1394b02486380360becbd095a0904b006c19a93430675207e94f864f29be1922400d31106ed1f068e0876d23ad1e6e21094da8f231f043c8805b02391dee2c6923a8ebf1ca432993af2c9d1d2e62581ff19191c7611982df10121fa43d0800d03c91c6e02592848e07101c32d86108db74c449b1401b80361b6c37292d68db7170400d46a58dc2497a309c1db1d250d0639392828037006c1a08ce6887709d416f434f8e4a10ea1a0c34100360d3c596871b0e061bb43528d0d0c26313439481ff25761d146478c3506ae0e741e081c30db64fa4ad883ef2a025bc2352c34100360d3c596871b2496184e46c879527d6356a1a0c6a500360d3c3288ce70e3a2e543098341290e343238ed4310cb91b6e2d486eb0dca158c09e85408d4b2cb41a786530036354232ecc4d03fe323a326cc9503fe314a309c71b0036356a1a1c3e906650d063a682af09e60d3c393854d00362cb438186e506824facbf588eb10e221e4453850924965afc08a865106ae184c1ce833317ca19342108c4d068614a2309c01b191d0d061a781ff0036313213fc6c7087a2e040cf84d480c340dc7a6401b869e1c6c309801d18961bac00d859504fe19742aa8613069e00740308723165a1c0c35193eb11da23ac5428c430f62229c3bc8653087618443a18b4f186a141c1a0465d8c260d3c00e827f00c2006c2ca834f165a1c6c3758c270b3630d49a68c4b0a9a155c60646338ca62322309c61304fe05dc030801b0b2a0d3c59686eb0c6631ac2a6859b0aae30d49a68c548c672cb4375827f0c264fac3518177003616541a787030aaa3224979831d180d184e13f81770e3632322aad4872b1e4c1ca37431d91da23ac45988a72f860d149d2427f869e09fc00e8c31165a09fc18e834f00c213d49f588e5110e491c334861311d6229c391801b0b3230d42aa801d23762d3c1a0d759181a0d0462146138d861b6a2abc409276a4f0c9fb4555869e09fc00e8c27003616741a7827f06630074618431d869e09fc00e871b189509fe38d827f063a0cc463c943116fd0cc618e827f00c2006c1a7871b0b32167461a85550aae0cc4a18946316d10cc630980610aae09fc18e855509ea006c2ca8b2d0e360cc4a188b8c8c2709fc18e85550036167438d943116f1155e13f831d0aaa0d3c030801b0b3230d42ce8b2d0e36194c2ab8b792d8e5d641d18ca516362abc35280a910c5155e03084f506822cb41a786530e06155c30982690796544410594988c27155c596834f0ca6018439185fb0e361c0c3a1949911b2235cb3e924725e20d345a945578d7e2cb41a7865300c2006c2cc8c350b2a1c8c2fd871b0e061bac37285490a7a108431988af116222ccb3e88f911be155cbac8b530e465c9c9784557a8622da21a0cb2d069e194c030801b0b2a1c0c37586e5068115561a780610036166461a859d09ea1654596871b0e061bac3728b6118de5d6462c83311912194c1a0d3972706228c2a488ad186e14f2198c7030dd6521cac786510a924e0a18ec27f00c2006c1a787230e9e2cb438183310682166427a859d186a5fac9f588eb114e0c742aa8c88863b0d3c59693eb11d6229c47688b30f621a8c030801b0b2a1c8c38186eb0dca194c979939711925f0c3a18421069a152429e831d1689155600d8595069e1c8c9e493cc868331d4198d43104fe0d04030834f165a1b944a88955073a0f049f095b127d2297c600816f02e61a5c01a8ae1293a23b447587b111660cc45c38b7a8683006c2ca8061069e2cb49f594310e4623b43d888eb114e2d3c459859d16ea0f049e493e917162b8c198c6bf06810c76bac8c0a84ff09fc596871b191a0cc4603427f80360d3c3918b2d0e361c0c1e093e904fe167418e4327a48e4bd218ec6c31a4e1a8c6188ab5063a2c8a13fc27f186209fc596871b25ea23dc3ca93eb1a4d09fe372834f00360e741e086ed2b624fa49f0816f02e61a5c13f81c30b2a5a8c1938557055e1c8c59687030dd65bc4a9183ef043e0d5c3098541033e155446c88f7274a1d1497a86510c92310a2aac01b00c216541a787230e3a1c6c381847727f65b7c32e83bb25ea23e42aa88a723751976b748c0e8c270d5c030834f0e461c6c38185490e8e236446b93fb248e4bd462545578dd61b94b3181270ac615022aacd4f18965b8c333840b8422468a193c061069e2cb438d8703064e102c2aa8c2b1a0e2d5c97a4555a7f623dc26ed2f5184d102e15780610e361c0c37293bb081613749fd850f91ee) (ReplayFast.packedGroup 6 0x119498f4545986a34d2284c68924f9141661a89ce821b118c08644f78e46166438484c51936567a278c4c50e8d1226a518760880b0704b99437989f64fb21a7c6cb08e2135217fc07700e615b2141d2f71182185213fc0432d4909ee13d859b0b3a344213dccfb0b3233c2133c72506f107ce35981f52c69046602880550a8d042617a835b2af9031e0bb80c6820f4e3c9ac40c7869e165464780c7191a041c63e859b18d613f423d827f151a322408481f30232301a0f9d47b18c5046627e847b04fe32244dd89b711da2394459924725e24bd41d98b5d154a099c95f4109991a0e64a0b8b0528ee301c5ae92f511f623dc4598795261a4facba24107818e32340838c630b06315454685c3069e323c084801b03e631ac645872d0e1e1aa44dc89b50a9a4ed42ab88ed11d6320c43087fd10e2229c28494412afe1d1c3a18119080610143598651047a2c1431583990152076c141827b0d0a1224071934e83e7042400d80c7191a041c631870f0b063154354834f191e26ec4db859506e607cc9da854911ca298c603924719124bd49798b5d0766070c2a241f3991a318c387858318aa1c8c9da88ed11d623943d888a7248e1d1c3a183570ca207cc01989bb136e301c97a92bf16b907ce0ba801b18c626ec4db877d05fe33dc6449397190607dc19c96c12cc65a6c29f4109818e32340838c630b0631545468bb113be23ac4098bb1180e34e464541078b2a140c0638c8d137626dc3fd8c6309e21df454681071762505cb14811b207a0ec40848c830d464f14201840918aa1ae4982410984c21fec37f86eb08f61d640fa86b303b2189c31691f925d2118c0844107991a318c54689bb136e140c3be81750e1e1fec37d86f30dfe1bac3ac810703ee20941c281f30d421ac4359876118aa2c1447780a90fae062c08a83e1067107ce0fb92690ff6141437d86f30dfe1bac28189bb03e6280c27b953a820f318c54689bb136e140c3be81750ff61bec37986ff08f61d64641810703e62c142e9930518aa559434341f38eb207ca083c6fb0de61bfc08386bb03e707cc1d48824820f1a3c34484e3115a132c08383588d0f102464245d3883a54a427196f72a82133227bc4e32dee550408940c78f120d3c647859518fa166c63584fd2ece11ec63180c718d613f423d827f19121cac631976718aa2a344dc89b506e61c242a8837919061c6435796930c2a2d74603821125ea526447d88f911fa195c32c88b32ea63d743cc8acd023213dc2e996bd09b22ef2063cc7d0b3631ac2ca827f19121cac62a8a8d0b8e17241b98687180e031c97a8b5c8d0f23ec43088f906f2320c38c86af2ea63d740bf850b090d0d3e1e48595129a05dc644878706e605c40ba87850b76515498d8c6b0dca301c63e854f191a1c143a68a8d0e4a17f44dd89b718c6164c279834f19061ac4493941f24d609943288b050e864e9ca4e4673897a12dc34f46478696085a20ac055082916d614383ee8b0b0e84bc886ed07050dce1b98c8b0b0a05dc692448d8d6e1dba1b9cacf0b6a12346ac85851a4a11ec1b988f724ca191c24686871ab1191e32386dc86e7161469283730b6613f42468d5908f609fc6a6868725e116d6246867286e70dcc2c285b71a490dce2468d5906e634242cd85c30aca523c91d8373091a35642cd948f0ce616d43b68acf241a0e3436ecb3129022e44afe8c488ce728241b945b58b0a11ec692448d8b0a34942da848d17221b2c36e85bb076631242c28d2508f6096c461882d100622cc2aa8d4d289619ca2aac4fd0aa91b7636585851a4a11ec2468b9104b631241da943f118620b440188b30ce62c946a646738d82084415f8637017e4b92246cacf18921dc457094771aae2cc41c886ab091916162c287850ce6355c3ba8c8b0dba223c4778acf165a50bc1cc8bf527d22cc23bac6dd111e23bc567839116591b762c283730ce616ecafb8d088ce70f242c2c58506e635642cc86728b0b161464583731ab2166444788fd262a3122323c38d27f116162c283731ab2166436e8b148b0b35642c28b91077631222c2c3b31ab228d45198585273a56c437a830302e600d46ac8c49288a50c45fa83730b3250ec6ab86470dbb23dc23b8673a8d6338a323c2690eb60dcc6ac85990b8628d4519930b0eee353435e92d308fa10e4a5682eb251a191c35a953e8b0b0dcc2cc83a10b0a4be46ab45a385ea13ecb854585870a0e841ce839f1aae2fd459886ab0e221d822c0c06f0f42216c3da9293084d0af636082bc86e734d456785a30b020dcc598858519160e443398687876e3122339c585191651dc5c8825b168a0dd21b9c3731a4a161464587891aae1aac3398cb12eb22e441dc942b26f519ce417888f071a11bc34396db0aee1dd4339468784b20e343a896db0d5a1b7434345858b0a0f2c1348a35146627ec9ce95b102de05cc01a847925a616ac36780cd2a2213541748439249927ee4fd858491ff1d4427a8717158116162d18581159e50ac5c885851891207e35583990ec1161697a88f70f2a4faca17944f1a8a2fd41d18b3086e705dc1b985851aae50ac5678c8b0722168c27c8c488b471e1c6ac45818f12355a1b9c5a30a0628d451981770efa322c6248acf0f0e35643ac95fd288a0edc5c8826708f6160467186ff0de60dcc96288f111fe350497892d91aae)) (q (ReplayFast.packedGroup 6 0x23a416846558c120cbc3018679040e31343098605044e195470a868306de0ed456c8b688cab182419786030cf2081c626861316aa0d1470c86550c0a26a46268613180208445178b6c8d0718143048227065e180c33c8207189a184c5aa8e2f1c2a0d1c6e780510d06217c5b68db10622261a341cb690d06078c5854679865e313430983b316aa1bf4302860928fa51dc1138b690cf22d8c5bc8e2f068e373c5678a051c2a0c34474c3e31c6519e63098c4d28ee0ed4474832f07661bf4a3e8b690faa2e6c1c586030d064d8c47588a70cf22e62474d4770c0a2e3c3018613189a0ecc37e947d181e1a0e64383b517110fd630983b3065e0fd46268b550c0618145db8c89190e302c5f9465595b22d0a1fac6910d36181493d94e705a10cbe30286091866089c5aa87d5189a184c1d9869b0c064f84341896b068e0d146e78a051c5a2b3c5c78965171225a45cd832f1866181430482270d36184c1d993e1189a25ac1a283471b9e1a0c0288a05159e0fd4719432f84721bf4374832f07ca36c44748df1029e19549cd4acf9c5a184c15c819f1b212816626861313be30ac1da8c8e92d730cc30186050d36184c1d993e1189a18241138b551c5e30045c48b8f12d6303c552496b8c0a30cc304822716aa38bc34d861307664f846268c010d061f543018a05075230b472b46838c0a30cc304822716aa30dc71789a90dfa22c437483390c2631341a88dd302064b7404783350d360ecc9f083a918022b94341865112d608ac1f18e41159e550caa08d94986f2d543098c4d0dd21bf419c86050c1230cc1138347068a598c6e7468396aa184c30286091866089c6268683154930ce30983b316aa1a4434d86fd0c0a1ba4619936f05a20b5493d8c13067130ce30983b316aa0b9c1f18c3297e739a4af6834717e530ce348869b0dfa1ba4703833513be0b423eac117189a184c5aa86030c0a1f541d586670d06381c552ce69068a38fa4b5ce191c560d145328e148fab182408b8603040e31343098b550c0a199c3418e69068a38fc6248aa50eda3b2a309c6030faa181462886670c0a1f5462386031882194c4b58c531d320f443098c3292d71f545aa86fd0c061a2c30286090dd2045c3c48aff0d06199c61c8e9907a20f641ed8c330ede30dc7448e531c26080c19b82770116596c6c396572bc51f564b583e30fa9312630286090482088a4e7cb6d00a6273a60fcc1f1be9273e348869b07964c845b647d5939e1a4434d83c50fa9304e02086090c0e026c0828034939f304c4b58c4907522d0c17a839f16c6273c5cd860317121a8c386838518fe1d82624cc5912d6304c3018c4916862b641e88e1e9893304c57289cf1736180c5c486a30e1a25ac1c28c4898b3304c57289cf1736180c5c486a30e1a25ac1c28609040e31261ce8b6305f21d9e12c8766939f25ac1d589ce95b32e240f18ae4939f182408b8603040e2b644e78e1e95b30f444b54a658c0a1824122822292d725ac73686050c12299471983c5044d29965aa8e57069606846eb496b92d6304c37e8c3714ca4f7456c8bfd176e0e4453d4ad995b20e5c1c48c9495b32b641c58a9294cb2e6c5a1839714c92d2637e829527ba2b9452f839316850a565a48c95052a2ff2619cb55186530de5aa86030c0a182408b82070cce1a0c619ce9907b22a924b5cc1316aa1bf4374833512d60fd630286e916aa1bf419a927b07ea277c6198c37071a30bc5724c3796aa1bf44588c3716da2d8a61bc6e916aa1bf419a89df0c0a49ec6174c3387ea1ba45aa86fd066a277c302927b14ca30be348869b21b90fd63748b550dfa0cd40fc8c2b07e930b65cd8b6307222992615c2e7172925ae302927b0d221a6c301860900ea013c4b5820305ce0b4a60fd5ef1be12f6672b8df503022f64aec8db49833576403884b4982f1a6c37e83d907c60e0a609c6050c120abc11386030d06199c71f82111aa1303e3298b989817194c6494b558d062d52600c3b516f332241088b6296ab0f8434d83d70d220fa45bd82d107d6594c3028e3f1d12394c7098e9913520acc5aa896706a237ac08592dd012a2de4532464d8c9a33b25ffcd5518a208445cc4bf390be37aa5c6cb8d1d4d2e1e5c38e028d07180c30283730d0635425f5cbeb08aa114c7594beba99e3b1a5c8c6030c0e57c25c6cebb0c6238e25c3cdf10c62384a5bfc44f08aa3a7a5bdc6050c1256f2518ce270a1a36ba4d4c9a9146208444b54b798306361a5b8ca351c252db60b7817325b9280e5018e4e939f35244e78bf896d3398c5db4b65849e19b24efc6030c12277a5abcdf304e637ea5a4d341072a0e3c5db4b459af239c42428e76966335ac6f982751bd92cb6101832305512c961228220962b11a43364ae184824b9a552c68b0d360a945528e52959f390470c82751ae92b0611a82391c2d2a9637486fd066a39a47158e89061a09cc57c4419893a1062536c6050c0e14d421f4a35ac2237b2398d6551bf518d6398863494670c4471340cb81961342501cdb30a1a39224fdc085010619aa148c6030c120a444efc2470405273e0f18b34924f042ca1948c38e4a1c1c329882fa76218d22e9c5d31a691ff6baa89248ff7520c673477588ce19b236ecad717f6046c67546bb97f62fac3298bf28d0f006cbd093768c4f03640a6817f036d174e61a8cd48aaf) (q (ReplayFast.packedGroup 6 0x53c01c86030c1257ec103833d1d4a09c471a952705be3a6c15a84bf1b3503fe1718e5b022a17e46b183251c4210ec72482390fba20843ed87bf029e00e408e812306ce0d8400580fd020203fc39487090f42376c46685530f3e23643a143258fba20843ed87e70f7e053c01c8235062246f408e836706c2002c00b810101fe1ca438487a103ca07a43d286a711461c0a171c605064a0b8c72483eb1c02053421184d30fba0f549408ea489a7037c0db43d585c6392411d83eb1c02037c0a683d500721f343d0879f0ee90b8e17185db08470c940bf8d7b07bb590475042e385c61efc301860907ba35ec01f8095297a0a5c7108e7106260f9c700814d023a03ec07e92dd00a2376a1eec2e3265a108c1ee8d9b012202ac13889df1c4209e43ea43dd87ba0b8c3df83e71c02053408e80fd033e376a211c0d90bb50f76183961f1c420c4c3ea43d580962dec71a432587aa39245bd8e350072012c17187e7043208b41f58e01029a0c941ee8e8b08460ad40d28d9a88470c949cc43dd845a012c159939887ab176c1ea8d9b07ba35ec04882e30fce2dec71a821900960c949968039029a108c710822b09a50f761ee86090c0652f47108b7b1c6a0b8c3f38e71085716241388bb887ab0b8c3f38b7b1c6a08643df804f085638841f38e01029a0f5401f809325ba03ec05a8e710626060408e43d596f638d417187e7043210ac7108d7b07aa1f561ee8e708857013c12682e30c061824021961f040652f4191830704e235ec73881852a0e05144938dda87ab09e42c442199d3a180c30480e301ae03747248d9b1af602d4a5e82191ce238841388588864b11043ea42e396f61f2c01c8e3500960b8c6ed8145064a1dd43ce83d511763a721eace3505c6376c3e5877507aa214c232845908ce3a7c74d8ea50a3e18c421548bb81c6038472485db87ce38021eace3505c6376c0a283250072012c3e587750f3a1bc437e86f70c0a1ba42ed8e9f2c124de474d83d52a3d176e71a82e31bb60514192803900961f2c3ba879d02d622ec28c82d91d46176c2b648bb81fa051409a83d586a23a2c1e983d51c911dd66ed86050c0e11043ea87751d4a112474d843f0a32232a3bac2510ee9203622086f10dfa1bdc30286e91d3e111cb04880c8fab180c30287d485c70b8c74588bb07a6392245dc2e31d1622ec1eac0df07a922ee71a822d05c63a2c71a804b0072180c30288bb0f3a11043cf96851d4922ee0a683d587aa38023ead685106d0b8e71a82e305660fa472442e39c6a201c1f48e49045a1f5474e80e305c51f5671a83e91c9208b402580390c0a4a04752879f11761e7406f87d4917705343eac3eb1c010c9611896531d490b6628c86050c0e14742918e9f27e23a6a109c04b04621e72035cd9b064a53bca8a811c800b36f46248e350dfa18143748357000a10ec1088e2106720c445394005800a054c40e400580d6376c002881c80d70144109804102064b743dc806b03420b643ea8d9b01a620761f68e008fab024c0ca8d7b01b2380216cc0510082040c96e808f045e304c745820b00961a4434d8d9b05b21f544a294268f730d2c1a28ddb03423a2a035c22f0c06181422087b91bb60d2c97787b91bb601ac0338ea5106e112474d84bf1b36201606291eb0f69084e1ab843b04260d141ec8e8a8fd3194c75247b98c061814220879f25de3a923cfc44116fe112432dca6d1d3510ee37e86e905220cdca7342139b7a053c1178e2103920c4410987ef103a0d8210cc0932b6d001610c834b045e012c1b08365000a3884b2581c9061a084c73887ef0fee201421d80d301b2037c6cd8d7b1c9202d604980b48877180c302879f088210ec75286570cb630ea21dcb6505c6392210cc34b103a1f243f787b9002e04c2002c34b045e012c301860906c20d9418394e7040e57ec72482711d4a037c16f88090fe61ee410c80050cae1e82211c29113be39c4138818301550c966cd80d1008e1814304801711d206840c88ddb1c0203f40a38dbd2d661ed43f983251c6a089c157843a864b00dc3f48423064a396a211c7cd0de21bf437b86050dd208bc1a582170f4204dc2208519084620369bc8e9a864b0c9473888bb024a38841838279297d1ee6117834b042510ee6cd80d129de1ee440686050c12088c93d8c490452388421d8e4891d31a4434d88e905b2312416a48e99b363a2c341809101a21f543da87f3002e181430482271c6a23a46ed80fd06a236f4109822f0456396c45d8e2091d3366c7458683012203443ea93350fb21ed43f980511d161bc434881a3031a3a8c3c08e01052a23a402086271b7923a63028609044e38d400b95e111d20d1452f8e5b03060f8473848e984262d2c034859903751a0e3028609055e0aec34147d58c0a18240619681055e1a0e1138e348cf339a4715830d1d11195606980df1b25184e35f8b2e87eb194c1b9432f86b62c1a14ac6050c12195414a8613065e1a0c1118a6500fa273c1fa432f8caa0abc33c832f0faa0e145a446138caa313430983b316aa1a4434d820b06a20d1416c819f1ba50a5632a8679065e1f54626861307662d54348869b06de0a54474820b068a0b441f18e5691d30cbc3ea867906de2d543098c4d052a1a0c62486910caa1a6c1d982d507620ecc1f78e57032a0d1c6eb46838caa184c1d986910d36) (ReplayFast.packedGroup 6 0xec02780450d361a2c6f98b31054e24f44938dcb028a4aba3dec48108390a5e6fe8ded07ba37c407d8dab0d361bf43748dcb06a20a5caa28dfb06760e0c3de87e50626162408e838d17391ede3db96aa8427384c1098df52a3a0f56704874106e5084e70985531c0a180c30482492c3e58e41018307064636aca8e8e0902a2383410984a72d55084e01c8dfb04e2114c34d868b1ad60aa406e81852a0e084c1ea8df08f73094495242d985b234d23dbc4a71c191e7e3018607083a3adc24084a7027235fa3bac44721451c0e75f851f1bc5196e3018607083917e630195288833117cafa43678c06181c22f8418817f02fc00286910d32108c1b385f90cb6025429684d08d070f6c3c046779d923aac2918de28cb702fc00286910d32181432d818d09aa493c28c8dc71b06378c465809101a21f3c3db93588cb702fc00286910d322e44268461b9d5a186c28d851d1bb9186e75485231bc117e61b380bf000a1a4434c855309a1134e028810b09a5154e5c88e0c86cf00142a98b9106cd176e3488699099d154e05f80050d221a6430284cf0b7a493a241c6030c0e5b72211c005064b04141924367832638321b1c69109a10c96afa8089024d04d61118e3c80d7116c53640059d42001409a800500d617a474e406b800a170c03542e38de21bec02880550a8502960279452800b02942db800485c30ae4aa141e582ca11942b64005800a1e140f242d98c061814b0d42b78c06181454a40058c0618143338ea52c0e00143c541e58b1a3a82002cea1000a38040c980a4800b045c0028dbd03ca30646bd42b189424dca0f2c1830eda39c2065c6e907ca1dba052cea11d4600146de80cb014a0414b4d964105a63a7c6bd8d9b0b8e00dc02380d11c020facad783db07da396c0c683071d1639240ab8ddb101a0d1c94740a59d46032c0f28e9f056e00146de80a50ae259046bd82d30562366a169c04f18250ade28c851b03be3a6a158cea32d6653ec2cf41df8c0a181c46040a583ca3a7c0658ea3000a36f437886fb0c061824b31858d0202376c4068541022e35ec02482d9029603fc4f38aa719f22c5c44080a525fe08a40ef82031c41079606580051b7a048e232965a820312842c540cb81963a7475180051b7a1714b4d8e9e819700146de80cb2cca3802065c0051b7a032c0a396631bb5032e7518e9d01c200146de81bb0fb21f743e4887f01963a7cb3380051b7a03ec0818ddb05b2583a065ce9d1d4600146de845101fe0b6406581031bb503fe2ac84c50ab9032e75180051b7a0104348869905b2376c02880cb25b901ae07080051b7a0414b4d8e9f02aa06ec3ee882101fe0c1c03596eb1cb503fe002812b1b7901ae0aa86050c1201ac114822f044638d2035c36106ce1d047528a650f7238d2002c2e31cb6053c03581231c9204046bd803f03ca0ac470080df012a3a84b208e9d000a3a8c2e482b71d1606ecaef87dd25ba20840858361068e376a002c0ff00d600141588e011d42060473882858af61db42c640ff8b860adc745806b0562380475081231c92037c1718e5b020235ec0f2814f03761f7441085e5050a0d9c74f8e350e8203fa15bc1231c920ac470080df05c6396c0a781a1035206ec6ed8ea30fb203f416c87c92c1d0ac60918219024639241718e5b07b63a2c0808d7b03ca045437e86e91c6a30bc15983450c362cea080c06b000a05fc700818502010866348869b0c0a18240c8818f05aa089a09ac5ed1c01048e0358005024635ec0bf881c82470fb403580051c02060414b8e7080d70b8c72d8115047208d4724843b1c4100160358e9d05c6396c0a780051bb603f409a8d7b03ca04743e181230fd608620f2c2e31cb6180c304830706220c3c7108e710536081a09ac0051bb603f4024806b1d3a0b8c72d814f022a00e46b186030c120374091811d060e0c441878e2108760cf4afd82071c9238d441b8271022e0d2c47a8c3d05c2312c24182b7056219da091c0fd00923a741718e5b029e00e430286070f7a1f0c3e492ff088220dc2228e9b087e146409a834b14ca38d2002c06b1d3a0b8c72d814f022a00e437e86050dd20144091832510461f0c211819f1b36011c3ce87e705a6388419c8311023a03ec00b81e503d2134c6bd82751c9229cc00283632ca61fa2269c6090c0e00fc4c842d380d63a74211803902460b8c72d814f033e366c023879d265a0c943e18051022a1a4434d86030c12181c021843b1c92134c183811d01f6004401a80951af602ac138929f1c6a0b4c15a8a5e89a70b8c08a843b1c92011c72d814f0072180c304833d040e38d413895f28847038c070881d1c910c960358e9d0fd60c9410cc0e301ae08647248d9b1c6a0f7612083d5858a4b9a192c03900d63a7409182e31cb6053c97f804b1c6a0b8c72d8603064a0cf4710831112050c9608a86fd0c0a1ba493d83388247110422884450cb63a7a07fca651d4901ae1718e5b01fe3804035830f02030f94738406b81fe38041ee8d7b02020b8c72d814f0246366c0c88e8b0d0601aa091c0ff031e3802080c0db07da392207fc2e31cb6053c08a80ff01be03640698e491af6366c21d803f052e013c260892728463a8c6ed82d917c103fe1718e5b029e06dc1718e5b1ac617e43ee87df10160c947108101060e03fa080c2e31cb6045421d8e490472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108434886990b2a135205ac06701b2034c10980b52c8e359419283dd1b0e35bc25f8d7d0c620a446b48005097e35f41f982d30982359c6c2852306cf543c465429181b202d41099647064a361c0698d6507ba35bc25f8d7d0c620a4402789268523001430186050086286c3068d6c816b084c07082910f8602d402783dd1cee38e41b386090c0652f471195d9085637021b3c0e10522084c3e183dd1c72013c01f809325ba03ec03187e509a6377caa2836706963a341e98e5e86cf018c1a895448393072403380650fee1fb444c82172cc20d6c3304291807e0a4430482130c0652f40698d8f06ce134c0698d9d000a084c1928da70c1a1bc437d86031b16106423284e71b42150c28f8cf9036a2aa220cc0d31b16001410983251b4e1834301860508323684b04851f19fa18c46248d908833034c6c580050c1a084c03280cf0c0618146248d912ba618c442c8a1d0fee4c74a7b8d948647018c033832286cf034c14886f10df6077c22c84bb1b460d9c2a085e32a610d9e0698213052200141928da70c12180ca5e8d8f0c1a116425d8da31b4a29b46d085c71b4200141b3850d2cc636221b3c6030bd23342148d641009e134c01f809325ba03ec1488de2864b119c5b24323ace604ca148c12f00c6019c00284c1097e19dc755813307e659ca109c0df01c219544108e4d0126157c7284139845208ec11e823706ce3902087c5bd0ad902c622292fe8137112497f4005800a547400286030c0e5b7408780b101363b1c1188b7b1c75026e058810f064a02c409c82310522043c00282131722026c20c8e390b960c8a20ccb7b021d0d9e34d86030d16182470b8b2d2c3d0c8e03480650452180c3048b7b1b6235bc41a961f04060c1c13895c082730a44058806900ca08a4087800504262e4404d86030c12578c6e481392c3e080c183832304e23a240c0836729e6361a1b3c10f01620c9609c86030c1252f45bd9632852302c4087963902732dec41a40b1821e5bac09c84191d5202c404d800504262e4475980e11d8e180c303839b1b8600e4a9387dd083a129c2fc8d80816300143019529000a57d4002821317222fac09c82911b02043c1ab836708460c94240809b1d66038430186090112022ca80839b29c21e740bf932d016209c41018e2704f20f84b2a43258cb6001209cc00504262e4404d8325013604e4087800504262e445f584190846055430186070f3e00e43ce806f265a1efc42d841d000a084c5c884190136172c7538481094e35fc0bf80ad00220054a9e854b08491e7e04d81390b96043c0028213172253840b187a88273001430186070f7a084c0028b9117d6043c20c81388bf3026c0bf81bc8273108c04d815506ae00145c880450c06181cafa841d00ee0224253964706ce1e74037932d10d6136c7538d7f0f5205fc056813924e2367c28f89271bbd0d9e01c803b006e0d9c6b3442396f6206a192c0cf0f86591c04996d685230014afc8212821f001410986030c0e0a440878325252a361a192c00504260a44087809b0fd62e445f586030c0e1074a948481094e35f46c08d7f1aea01343a085cb01c20c94b318d6700721cfa192cd7d009a360437886fb0a8635a428f89f703890a4634d86030d1618143048229064a08ec11e82370462390470c8e2f04060a44b1b4325845218143048e69045e088c71f410f8846026c3f5800504262e445f585f9064a026c06c8037000a180ca94810f1d5d0c9604d800502fe0c946e445f9813600143cf85f902fe0c946da45f9800a084c5c8879f0846026c06c80370fd62fac2fc810f1cb91e7e211809b0fd600141098b9117d61e7c04d80d9006e001430195291722180c30395f5083a022424087a90e7e0134b0596631b7d1ea6a808dc08f3f108c04d80d9006e1fac002821317222fac0bf85f90f3e1d0448e933c8f3f1ea4754442381361fac002821317222fac30195e3084653843cf8e610f5254a475447a9847a026c0bf80d9006e001402695270f5600dc3ce87bf0c06182430395f5083a022c24080ad11ea0044138811d040628ca3cfc09b000a084c5c895e3084653840bf80d9006e1bc43f58beb008a1bec30285cb1cbe1d0411e84191d4e0134a93879d0f561efc3d4854b0f3e57d46cf80770116249cb018543171a34123d4c6910d3208346ef8051124e133a20cc5f90009084e00284190425154e3d480b0896308ec11982391c5658e47344213800a180c303868b04261a64258841c86cf35b4b1c8d748427001441c83671d6e154c32d848101360e6c1098beb2bfe4d422a9c8390426026c7658dc703023a041f08552907300141b386910d320b4caec8055099d205638a88149047391c16f482181be03646b8481d82aa051c6f0481b809a012c71b480d8e063aaa3f5c1550fd3054c73047c381c24d6a3dbcec72a9a3aba2a9d61d06e502fe6848c9d0ca633fa04dc09b031e02fa241c6051072589c5fa40bf8426026c05f80052cca54746d08d891b4e1bf437483e507d6366419b8d95061e597a109c4830009026e00280bf1b1a181c30196dd0aa60b4c7098e0508a636ac3db8d6b01ba1f0c04d814f02a237d48d58e088137084c6f68e13046e00ec02283dd1be2013c30486070136249c01a8dcb01f6206c3eac351034a37f23e1ce050f6e35ac06e8dab1c26114c1098ded046e) (ReplayFast.packedGroup 6 0x1094a18898306da0f7c3b387391e8a3bbc6b9850b0a1a31ca3b3c07b00fe15bc2c997a68e732774522842528620f7c03e807b06da260c02080450ece1ce4020804523de12142f791f48ecf2774522842528620f7c03e807b06da260c3b38485008224842f4902a8ecf01040228739924240a22d7c59d26ad155e024938c8aab16bc2aa420b86464c2c97888c911a616541d984210416155a38ec2f506b62afa381c1e32c611b3613b91608cef1a8435196c9143d016e1cf805a8cb7433418991008cab43548a5860d22611916aeb857480af0eb402b45f98726585a2f5c1532059155e06682ad2a21122639c94dc86470dcc19189d5085726dc0ff899c884b26940ff89be8847108c0ff89b300b226fa211c99700b226921e6c999290e264a191c3cd064510661d3805687cf1a8c3558936879b170436683cd04d201ec03c807d00fe2534594936487bf26944c1835b14890c8e52389e100f6010403e807f134e50c41b6898706b60c8c4fe856b0a9a1ff48164323934e291c4f09431130e0d6c17a807d00f60db43848041064624943fe903107be010401f8eef204e064c20c4323934e291c4f09431130e0d6c17a807d00f60db4384859507ce0c8c4c38041007e24943fe8eef08460f7e1c283a1073e0f7c5254423a04e063420cc1831fd50f9ea1889e100821ff48174323934e291c4f09431130e0d6c17a807b0e1201fc191838507420e7c52587fd07bf250c355848886474f7437a86ff0a8217942b742cd8d561d9a14bd4a92495016e17396fc80b31c6444f405784be1adc54b400d8096011c8488f8b052e003402c8f0b00ae016c358929f2106017484c82751279017607497b080b7015c02c8f0b127a271c054891680af01647858297217a1ae402d8057138d016e14b86b30d72011c7c590bd164e42e419182970d7201647858485138d016614b804b212242f402c86b9053e1acc84192fd218e0b345104059808e55047c5405788b2115c8618485217100360238f8b0096424416282970d1e003493d83e700ae0a8c072809311b9015e20c83e704e2012c848800d24f6420c0238f8b058a4264157805700b2016c02f805d07be41fa02ec5c307ce0a5c1508f0b0d7209c40259091001a49ec84180471f160b1484c82af00ae002402c805b00be017438e9583060e05fc7f0812d2d36022404090c509de172c861441987ce09c40238f8b009642441629099055e016402d805d083241fc20ec823037510661f3827100964244006927b2106011c7c582c521320abc02b805900b6017c1efc3a907be1c7484f831119323f821f3c04b2122003493d9083008e3e2c1629099127a09d4aa08f0a859b183485c8457164d00360259091008e3e2c166894d21660b140064323897e430a006c99f14820edc96989b88017015c007800d0016002402c8313030a1e44ac24297a17a012c84883231bd2011c7c58297087a19146f382c904a625744f9899f0e6a0f9c96b8a4087cf011c02583bb0d860afc95c877e864742f40259091052e37a40238f8b1bce15e41644297808e3e2c0259091217a37a46f382cb05910a4601b80472c49084e2299398833b52d400d832a81972a1c56a40a586224102031c68b0195005e03180a50bea018c00b8169014a119414b86f10df6159c1f68213097e06742a34017852e0a440528063002e1bf430186090dd258240ef83231d7e3aac38183e7297a0c9419a8ecb1932106465d43e780c60a5c0c7821286470f940314297814a590400b429187d6018a109ce5101aa368a052c0a507da018a052c063031e0292053d37909950296b2c8d9301ae3932031c017016a018c3018609014e381406b80e31b1a37cc05282d3297a069414b40a7802e02d4b208e0c814b00fc30486070149005e10980db05220c8cb0481df002e392c6e880db1c9e147c0688d9305a6036c002840314062a740539676802f084c06880b5083a005c62483e71b9636343ea8df0802f107410980d1016a005c1ee83e71b19005e20e8323064a0a44b0481df016a018c0338065000a108c1f38e091be22e1c70183f30a3e10a4a9c8859002e59b2211c41d016a0f9c6e5441d86460c94148960903be02d4624841d07da37d43028e091c262e1c3a08c44883b31241f68c1e883300143018a310a1a13146e48da90c1a3402191c32304250a4610982910647037405a8e0501b60fb472642918832084c06d80d11b2612fc191816908ca0a4437886fb0982151c2b3441987da0c8e10980db01a202d46c68df3098212fc05a832507ba2e1c7098e03009e372c23280cf000a100c37886fb0c06181470885470a4633f44f68a35263a091c21d81650aad0a4610980b505220c8c2f885e31c190c8e06e80b50be63812148c6f10df60a442d385408523084c05a82910646107421184191b9617ac6f144239c1217ac75f441d800a100c34c868b0bd212ca20cc5c301b6034405a806300ce001430186050bea36346f98e03064a0f741f9851f170e10a46508cfd10a2102443d855886470a4410980dd016a1a4434c8e051d6e176426542918426037405a81df03863812109c2131afa02d46b583231aca03541484323816a35ac25f8418842735a41098d6701fa1074291800507e60c8a20ecd85016a064c6b544199afe038c148c3ed1ae1084e05a8d6b05a6084c0c98d848427)) (q (ReplayFast.packedGroup 6 0x1c4497d450588ca54ca1f3c44b08a648921d7c039006e3b9a0cec16503390d961b296b9026d0dc61739473059e4ad48574317870e096417b8800821319a41bb40a58a4218da03fc02d006205f203ec01f0dea1bfc08c97e7006901e60a5813280b7145c369851080b30f5ca3e40459f26437c15a90ec8087007c02893488083035c062403f868e284a011c70f27265aba010c03d090a112c9d9401f80f2007c17981091161007e4ce8043014a00841c7801e8043007c0218041014a0e4401f8900803f010c01080a526c62394334804511d6229c020835700fa007c011821f0e1a22a439483af0e89011600f89611152268a021c043014a4fac010404380b6262c4de8729003e252c02c89c100820d5c03e8023043e0294010870d0d4617ec3a688ed11d61ec445988a7119e593c64497070ca218443a485071355010602d89b700f2010c020833307520e140528021062e011400f895b076a2672022c6db06e1008602d89b700f201140109401143d008603f80a500f2006c1f38937004224b449889410a0a0e44480450591524c4492843e787ce02941c7807f133a22a496288f10a0a1d8203fc0790036007c021804512ae00843159401129e24a418b80a5071e007c4a382f900b2259c03e807f0a162394334837107665be4337450b814a0e3c00f925112c10f9e052807900860114350953b07cd1416a1580a480b7016c03c442b9dae05fc7bd4425a19643cc30690fe807f00fc02183e107d20a8a211c69d095d01e602c8079147d0c8e1da88d080f30f243c38043008a5ddc372807f00fa1cdc337862b0b76029433b832312f61c441b989f1143e01e4acd40a5814a28e220cc31121950ebe02c801f12ce1944329970712b10c8e2828a18857b096c15e40a58f0a029218bc01f04b6096449442698236154482f40a580b228fa03dc0a523ce0c4c81940798ca628aa02cc373064609a402c899d084610641d08a1f00f201f403d836d007e010c4bd893b03c60d6c8b282771e4901e603c801f00fa0bc418b92f511f2229c03d836d0e4625ec49d835b075d108e19182690d6e0eb454b82630e460c5c4db897b079a0e2448a432380b60c8c4ce8419803a26da191c26900b60c8c18b86c31282268c4de8797280509a61348a3887bf0c4c1888f4087a7006c93943cd85ee53b21d7c7070086142c8ac860d0e890d0e2bf817c8647010402183af06865bf218bc01f12b5029618680a484d327544ce801f12b60dcc00e92f5136e23e402d881312f634e448a405b8082010c00d839d24e5008602180450d6218b200fc323003e0dcc382805b004209a44c7801d135650c438e897084d326741918373003a1d9c00f837306461c8c01085fb0e9e016c02b897a8213006c1f097a080af498c1ca835b05ea5dea010c05b0646007c1b987050e461d3c03d804500fa09a447588a700420db402b89d3132e25d41ad8395062e1d1a02bc0570042007c021804507a618a435889d5021225b44b794a102ee25ca084c26911de1f5c47588a700b60c8c00f83730e0a1c8c1ca81090e8e0d6c4c694891209042600f805b072a01f403d802106da09a4475810906460dcc38287230e9e01142a683cd062f204c1ad82f52afa0c5c2868e5887a709a447588a7003e0dcc38283230e4619443a283d306b626721e9c97b004309a447588a7003e0c8c1b987050e46010c022807d00fe006ca1883d30c56194433787450e860d5c2a488b10dfe00844d5854d0dae26b21e9c9d3132e07fc4d94269803e016c355820ba88e0dca084c01f00b61aac1b987052796007c02d86ab06e61c149608323003e0dcc02d87230e9e23ac1058a1f0bfa010c02286510c56006c4ce89d512f60e54084420b91da22cc105405b86e60c8c134893300b626ac00e898e84d3007c1b982692862016c4958901285e23ac4098d39125909a64db805786460dcc010c01d1339007e00f8a390042015c4a040219472007c1e98057126624c41348021125509a602b893304d224d427a8323125a1e241ad8418803f007c51c42698d6a00fc02284750b0e12ca00fc3d3003e016451189c300b2274c1ef8975064601ec03c807d00fe265c211835b04d20efc2c28a010f1213d420cc4f70a090f7ea188422803f0f7c00f89d512f60086a18842a803f007c020804300425f5408d89d48043241c00f878903c60c1c1ef807b00fa0db403d8041008601fc2b784c5201645e4187916a803f0e841ef89b7064600744c683a10d6a1db401f8021003e0114259847502f90f7e4ec89c90e260f7c4c081e308320e8448d89bd023617e220cc3df130210641c9891a883327640208043084a400a1efc021003e50c4293817c87a70c8c020804307be275420c840900ae1ce44a089a30f2250c41d589bd06660edc1e98797871a246a1e9c03f008601148ba91fb1e9a0f4c5af479193021e5c48d473980ae2754204807b0082010c022807d0e7224b40ff892f28620e841b6892b06b640a48b3831323b91ce64ce89d503fe1ce43b3d431136d1ce64ea840900f601f41b6897b008601141ad873888330f7c4ea805900f601f45118997084650c420c836d12ea24dc1ad890d008200fc054811b1ddd1ce60f191668a1700fc021804522ce3d1413a91b0884b046c48d43df93ba291438483230e4612043a7807b008200fc022807d134a) (q (ReplayFast.packedGroup 6 0x209400d808704920cac19b434987262c2a0fec153036a59ba02dc9650f120dcc0fe878500b62fe20fec72907420f04ad881770f0a50c417d866325564fa451d92c90ed61a74136816f0b161e7c3cb81fd0692290c5ca8ce71aa2241438484c50d820844328882e8693174c1a480551422278c369864b0e1213144ff86511d6a1d0a1a4c035120a104c33283490dbe139404681bf06d60fba1a4c4af2a8210e426743198e1213c202dc3c100b50c56183835b06060c547a18f1306a20604781885f1ddd0c560c281831fd6440c42f835120dd0c0e797818321bd078e81f831122f5016e1d095b103c6212c38c87890d5e0c1c0bb87850eaa53242c5962900b634b4a6b8ceb15ae1b7427a830307d20fb4628831504c60b9ca32831905260d2428a929717fd1c567f781831de514567f381831dd50d2681a9027068a405218ac2f5060e59a459b84030726145481a8db7204e21b41a487a486071e140bb83a103c6016c6968ceb09ea0c1c36e8ad70e32535c524962910961e242c594c92b621abc14a8303062a3142181c3a12b621c6442586af0eaa0c0a18ac2f5060e59a459b8403094e0e4c28a90351b6e4084778886d10ea1e9413a881706920c52312c35b0e521d1a181c26328fa490c37f8303118202ccaa884a7006a189420087078c725a32353c1730069016e0f187890f0a1c64357805b19cd0c6e0c28f1280b7131462683070ff6016a0f1c7850636336c3c4831b0f0a1a9c0bb8d4b03c631041ad86b7060e0e84563858b2c52046c3b7902f0dda0162353c7850636352c0f18c410e520bd438581771a3a1d4435b82630eaa1e2466d84c5158e13d408d8513252e21b4b708d4286370dcc3c28c4d0e2a17ec183878506361d4467387fb09ea1e4443685130f12131218dc1770f0a34a20f1c1770f0a34a44b087850d4e0bd40f18d4b06b61ca43c283a1158e0e4c563830719b6046c47f8db7024a39520f1c7150bf61a9c3a8870709ea1e240f184c506b61ca463941e392c21c1c35384f503c61c542fd82f50ea20c1c3c28ad70dba0e4c18d87fd101e19443d287350e663434a438d548e0f1e1467346a78f0a1a9c27a8c208d4f1a9c3c28c208d4f25843c283a10f1231040f18c510e2e1d4418382950eaa13143538c470e0e304435a8a89072611c494b80bb04d65e7c103856522f11c1e204938117e11a9e35381e30bf61c5c39286531c161c1c45188ab0f4a21cc99f405b8e2e0bd41ad872900b50c66974821e80b71d1c46c886f1022016ca45831892cb1e1462649618f0a2cd24aec3550a4618da4adc0892811256612582510671255e35f94488837118c1fd841a92a72da41db83bb1679253e12682490545253624e841692970d1c0dd932f026101e60a5855d268a01e24a3c7230b321dda14ec0e10e8e1d0c14e93ee8cf719f433d97cc928b1d242cc93ce92871d242cc979692830e74343493d8072053406f8792842708ec1094805845a201249dc347026d24de1dc94a48ae71cbc3a4888f0b321d3c27a85730cfa1a043bf92e311ed1d262cc88fd29260dca383c7072b121d2249ac63f24f524ce354839914ba1b42498d4e3270924be3a88e8e925b00dc01d803d0072403477484a720091e9e36b871709e61e9a356c037007a271450386ad292924ae01d803d0072401c310904a924f1b841bb401f803e249a494c01f139d249600f8b6c882b007c20a4921803e5c5a48ec01f257d246e00f927690af007c42b4915803e5dd2486c01f14c5099600f82648efb007c3be4907803e5ada482c01f24d513ae00f84ea9033007c40c4179803e05e2481c01f2639240600f8dd891eb007caf048e9803e48fa469c01f2989234600f9374919f007c9c348cd803e4c3a464c01f2655230600f931888fb007c23e4473803e11ca45dc01f25b922c600f9290915b007c9444035803e00d2046c01f0119227e3618c5690fb08b411c918c907308b411c8fa4906b09dc1398ed2904709dc1398f2890432d441dd83b918110c76351870727d60c74979441f803e11949894131829204c20fdc08b093a59fc0fd841e89ef170c27b481588a248d2400c1812e4902c602680b08ecb1d443b240138466004a3bac04d0ee91a1e17d86868e3700ec38d4281986a0a023fec6a7102910168a1800481771d6c05d42eb85d610123f5c6c312a51f9638494408fab11c445645b9876a16e22d8c70f27f500860a2802080bb0b1402e400b84f2002a244c5b109111f0e2db934a89ff13fcbf347bd8036501a3d8c01b10f90cd600d83348677006c19d433780360cda38fc01b0e3d0036024800c8f53006ca86425f84be5ac23cfc01b29c91b163a686c48f2f006c50b47918e165dc23b3c70b28fd1ce600d956c8e6f007c234824f26550476aea85c92e7902b611c95e4804303f408e4015890a36ec3d580ad00120054010471d85262ee2058c0e101611c4e5fd86dd166e2b5cbea8d4a8db70e641ca8a7a864f0c9c9bf46d78e2e52ca369c73b2e911a86039805500a201dc37286eb2e1119de11695f28c573c7c8a38485226918461d2884a853b05540a9874685170a7414582c88673006c19c45f9a66603fa2c2c5851ed6111c7b24585888a11447b34521803e4f02009c27529fe004c0f34517890a53fa288c03701a21e4a285c085010619ba1e5c0cd0d9e0f2c9d545078e0a) (ReplayFast.packedGroup 6 0x3e0a28acf3d02fe4092255c68b0d3212aa259c68b0d3212ca199c3370a2a0cca2c7c57b0b1d2d7e56c8313061e4562402c34b10092d6e1e8878096b31e1c2b24aa99e7205fc8114a3381222aa2517ca33145e456411b91b696ab2a94b374b51a5325c725a6cff5030a3c6a5a5cefd1eae05fc8204b498302060c77b4b43811654d259ec24f12cd2cc6784817f1fbd154e2a992ac8a6314c42ed4b2d8f42202416f82b305723e3a594c17f1ed12c9e1b0912685571a2c34d82aa96431a2c34d82a8962f0d6405b4b0ba2aa48440c0906495ff1a34a0e4ae58d125f2256fcae515be3fe2572cf530306060477c4adf9a7a3c7a506d1211ffa061479149fd93fa283256ec17f1dc52b6eb5681ae95b3456c8d7831120412b5684d91db06a2462a0f0c29f03c12b3e3469746958f113c224921e9553030c15a82b92339196e32d8fe51fd60c347f64a9d95522a7481c831122ed2afe0af96ac957b0c448fa4aa7954e3fd220ccfe9083243b2554ca9d061e0c348044aa7a2120c4486a4a9da2d240ac18991de952f013402580471f552a569c584691471298e01c803d006e3bd2501ca0314c52a1e11c8233200128365068fd102923faa53dc229044a26aa536d10522024444866886f1e2528ce5178a3294cb012c024906a9407037c5014a639406038c06d8f1a94bb00e401d80371dd1292e5b88b311655292600282a31ae23914729886f1c2d291e124836c87cf11141f34a45948a47a4858834b23392916522909d068a4232522c34706a24632520c039007a413251fc239045a437a510c049144128e6337866704965da221fc4cd08f210fa515c03d01c228aa511c049144527c606f89f093c7278c4f849fd829a27f251ac233047243324f1c0e313c528be11d8233047228c48b84a05945e2812519ca2d146308a4ae789aa945f112c22991ca945b08d411e91629457112c99e45118a224cd4aa34a23809a012c8454a218096011c7c247918f22434250fc0530482023232dc65b061e0c448674a1d943a40cc11b9000943b08d411e900e94370f241f7499d8b92172c8ec41f783ee0cea2a1c99d0a8507ae11e81ea8bd725ec2f54a198122575250bc22f2cdd28360a7814d028a41ba4b3c04f12cd28168ea844f239107e60fc83690665280e50180d901c23ce2501cf1101ba43da500c47d145927b64f68f9101a23c424ffc9ff1402037406b8ed094033c6c0688f9693ff036407080d31dbd07be0f783388137475404d91cc93fb054c0a38fd493e7013c072808c93e35354a698fb093db03640698ed693cf065c2a349cf829a273a4f1c0d51f2d278624e95a893bb015422b808c83ab075493d833a93b305340db49d584ea2caa41ac2751069274e06a80db1da115b63c5856d07ae16ea4e7c151028a41ea4e4c14702aa3f724e2c1930559026e026809a83d711540f540aba65a002405549c385660ae47bc48e781e213ba455c8e7289d1c5645587149383057c2b649bf88ba132a4dec18f09a126de3458699095d0c8600d83210e0102e614980b89367012c0238f8e935b26b48da823322d926b611a823922bd26ae4d589ad047608b48c749ad9356460c11891b6935708bc11e8239231126a60e692b09343443c11790e88197032c548499d834614f238ccbad17aa0ee459f4361828a0d1c01f96b906c11c1e38c86af2d1a4e2a290c3a1109626742c383bf0e321e24357805b0c060dcc4d383c102de26844d484730a4251f40b986ff006a5f142098707271526a60b78d330d4d26864d0897f141a275c1ad84f789ea13da4d3c54519a52696063827a934713d44a2499d8742212c3c497ee93331cec2a1435386b608441a943bf878256c205dc3bf2b6202ec0b7847c900b0ad44024997845a08e48424015889600524c9c7b52d65264600e8372931f13d42cc867b2f1d263609e816c88ff05f423f8034925324a405d452188e64b6a0b3c16701ea14824c5c6030d661a7a4c3d43525e9260e22f953293031114b53428d851a073c100497b82a205540ab8fea92eb00e4b224973894e53e2163c62110ee106c38041cb839a0b1c02984630c424a7c0e584732d1d25c62e6829d0b9d25be0438abc8d9f1b3c94649538d9e254a38bc377262e231a014c02b00511b7636e871683ab0754111496d9f2e438c15a90f692d7022c27749698e5e1cac3968c248e2f1c5c5854857acf2215a0b6c1bf02d9259e074808c92630964498402980520c124b2c89b0b9d258602982450119254e06693a0815b054c0564823ad3e1c049e9817c9023208c4084927830a060c7fd48ff89d2139c04648ab915616642cd8bca91572f5c2ce8bcc8e2b2f8c5ee859717a91b36ad386cd04e609e479f46cd8d9a3cb2332c6651e2e444c0c28fee8ccb19940c0871491470eec52f487597620edc5d248739eaa40fc0bf911e90df09e441ac60d165520be57383bb15b520964a98b9c902f021404582f0902345dc13a8f4e901f09d47a847fd906a3e8413a8eda8e2f2b7c1dd8afa8dbb1b7438b47fb8ff6320461c83b517051fee3fd8b590776300a3fdc3b9076e2d321a9c72f06a51e46896860d22451cceb4a969902f91ca6602821116b51c5e57f83b515c91b761dc83b715b915d693284770aee15d434289268da70e241e64665964240d228ac2fd040513c60eb869e86eb096c1dc83748657)))) (q (q (ReplayFast.packedGroup 6 0x30c42ce8c6e8317344c1e285ab038603340d7812f2eb251dc3e188db0842135ca1594370e5a0e4427c87611836303457e88ed11d623bc27980a910c221e43eb8529031614342434d139a0e1cb41c88d2305f2344ca6c4d23969e1de460d4d078772341a68ec7230e5a31b268ac37318d60de463a4d118e461b4a684cb53003a2e5a67ac2f719e9341e1db8b4e984700746114cfd8daa1c5a67dcc8305e65e6a67cd49f11ca221c475874d09f65c3a67ac11b264d1b1617c83b724a633242ce926086eb0ee41ba46818e220e5c3b086c511ca1a04b894cef8d86289a3b2c8f911ee5e343b24aeb88e224a238bc7170cfe4902292c7530a4927ee3288986924f1d3438784f328523502335c9fb0cd622b423384cc8cf719ec92041e383c6479232fc65f0eda21ce493887286eb5e249338374924f249c79081811df5270e4e1817f15d505267e191e5215a47148cc80d581aa052210dc21b059d27564ea91b899db41240c28f60867b272419e9171046646da0aec15d1a6911d63ac868d0d2a11d4b69494d929a273c7fb494988ba25244b0433d84760cf24dbc005080626da671d10d1ff20c4486c427584ea46e2670c039006e3bc213acf4b23b60e0481a827522e51c3638697ae987f09241004a178dfa277c19d43df9de20f7c793430f861e0d1450b49d5987e45cc4ea8f4a90fb08cc11c887d2b7245a266dc45f27bd0fe622f83f899ab48648be91fd1eb221bc90945118a22030c9388f1899a7118c4b040b981720a4c015945a99a301340238f9482630d1c0984ccd87824872663d3370375330e04a8bcc969758643ef46b38d662d2a65dc3e9066932e61f7894f06d9322e38882f712a11246078849126e5034e06990f91f32442c83d814921c9031615c80c4901f322c8bc880f23812f0615c82b31f5912469f3849096a32b945a84a919ee63dbc2e38f1e8aa703642a94a599e1e2f047914387952229e41c38a5899672a345688cb1871e2952652c17718cd3216642921c9943588458283931761197632e8372993b1cb43978a7e8917122c9004c95a82e29d4568838b151925a64b487769917322c79d827922b9322e13b82731e55034e64580df01a63eca645d0f901aa3e62642d21b0b8e44aa5e0c6311e3107ae0ab81ea8e1b1c3c3868711178125ae4ad828712d60db2326c64d1ab932061cc8ae898ff0e3c1ca8a688e8b1c8cab3874498fb50b43bb4c79ac1a025495948df91be3314639c54f0a9633aa56bcc7315ae171c2e4923298e745348a985c5228d2b5e91c85cb2475197632e8ce683df0da40f74a8995122b5a4f3c01d03fe339a2dfc5bf13ce1e02633cc6706e531be25a865e85fb0be44a841ef85fa07ba598cb3120f920167e691d323ee46a440290c298cf2a349378a8495bb2b747cd4bff9e66406c0bf90e6973308ec119822d22ad2bae57582b305723b52575cb991db9270e4e19017056a3dfa13ac31104ea2baa551cec517fd2a265448aa295271ac4b344a89952607fc54443238d560c8a630c4450896488a62fcc5f21f6036c78f4c5f81be036479e4c599fce0acc7f74c57800a113c2218eae879b32345fb83cd17252f1e3858709178d314e0278055099931464548a84988f31d45be88a9186131062fe82f50ec930ee1bd81ae9873326c44d4c3798ea0edc6184c33886e00d2617c44506cd30b61f9844308510cf611b823d13560cf48ac46278fb6189a5b6cf1b16da43da54fc545153d30ae06981b8802b037400a411d81c2047240ac5cb10292f86a0a8be0971b05bc5c645eb829a17aa1a1c0a1068524ee0a3893a845708aca7b4b9d828a5552563c0ed173914c62988362945b114c56349c9847228b20fcc3a903f125360a689c88a0b117c4a644ff8bde141200fc04f003d11e623c84fe984b034c9ac4677809619da109c0e3042530863a892c6922b1cec48a426580360992486c01b1219307e0d796a3021600d260cd0ed029e3fa2609c04d008e3f22608c0df01c24742607d3df2d86151a605c6e52ef9301615c8c00980758b42a345d39a6a0a0614085d29803035406282dfa6760b7a5ffc4cd06c64d7a518d34717fd0d8e34c8362945f28c45174bff8b7a1332380c75b06fa24943804bf58006583a5ccc2b51e610d662388358946b28d4865823521d9106683690ed1fd243c420c8360904320845cc8c93076a31425ccc82117312fce6d68dcd1bee37fc5c48dee96532ca482a4bf185364a1c04182028d131a2434782d097d72fac07080df23a52fae87e80e32291047e0a6811e97c7408c8218d5f20312f865f2822705fa0cd25ebd697060a075c1524bd597722b7a199c33304112f36082817c973b5854aa74b9188d2495a03dc07b0236403a5a5c1f50c592b665a5915493db05fc79249d382fe3cd2237c9d313d9008e2378022861b0c3456c4b8f800a4cf451584431d4d2e360b9830100692de6903818120b52d7e5bc912693e3074c10f430d96be407c1868ffe93a7037c4e949e393e2278a5c4c31106c12e0e117919a96ff08e49804abda2fe2af482d4b7ba28e416c0bf8f6c96f33d640bf904296d32de45b48eed030640825bcd0ef1e2206147f44099aa821b2c268936701312db613a90d4829305244024b6982fe060479b44238d1e108a5b1d51d09552d2e832817f1ee9145628a90fa941b2d2c5064add95ba) (ReplayFast.packedGroup 6 0x217444d88d70b9e17343a3862503620d5c1f782db15fa1ab433f89c7053915d66548b230e06345a2a6c1771942170c2b285b70b360dcc2a7920d0eda48ea184c747061219ea295c89b11ae25c2292c8a70539121e1c88c8082130c2c1b585c30212121c24086df00b6149438a8bfb131226145ee8af9176e1c9c2a786750aea096444e88d92bee173c2e68891258a0ddc36a829c8a4b016c1a4810906d61494393870b0a560ffc647452b86d6042402d83490a4a153c2e18c7b0ea615946678cf52fa639e2292cd2d1926149459b4487861604241b586df17f2016c243870b06921c9c6478d2907ff13ec17b83fe890f32dc5fd8d2d19262cdc1a485aa82130dac2e185b7021215946398a092eda161cb1483e515ae5ad48a6905f02fe2a42084c5b702ee0dac2e184870aca31cc0848bb715f22efc33a85078152141c2a68f50821305dc1a485b7021214aa1a4c675069114ae6398e790a9a3d44295889f18b51536a589373240904260848c730a0e14ac62d8c9f0ea60bdc08d876d0a9914ae0548b348a0f5594bd44109992633ac59b867504b20bdc36b810910d9121e1b5850702ee0ec42e185650b2631cc90544778726096417b8d3f06ed0ff64538624879b34245b0430b8e7a1d84238836b06160f34a40848707fa14ac23b86c316e914ae2e1871517962eb459f87190fd6251223bc59d08ee1b6468e87230a56251223bc5990eee23dc23b8717102a317238bc59928d516766348b731a2233ca1fec1170b860dbc97583c10d7a4b241fe82f306e626946788cbf128e506c3b28bce890f11c4a40859d0e2e2f6c2438bb08e2f166c39686db09f6326c38b886d0dae318a36dcc750da62df22cec59b022e1d5435c826325d64a5c35e896911f223dc4388477118e332436b8bda879b0c2c39e836b0db651dc497872d06e632542ce83cc8db70c2c39e87610d7211c41b585c306de1d6c1318929252e1b6c1fe89a51a162f3ca1d8cf08db7255c396859b0eee23dc3ca86da914b237c662882b114a2aba3b0c36b0e7a0c2c3b094770f8a24be1b988e1179d1f163e2871717b6121e2438b408e2f1cb41c482f70da61c5c5be47c598ea31546778b5c8b3b16741bc8bda8ec3170c50483a78d6e0e9c1e0858b0f8a51f2185c73d06d611ec2db81770dbe5204185876117a22eb400e8b9e8ec311eca4081770ec2238639187b198d61b4c5ba476188f652040bb8c6d16ee0ff4369430b8b8615941d6830b06e61d845d8430b8b360dcc2a78ec1241a0e242a7859b0e5a1d3c6318b5d09e61b0c18592ca86eb0e441ba473d8dbe1cf41b585c30aca237c1d688e10f623432470cbb717f62f240ff8ba88f63323c1c48e790f61227e3a98cb719ea327a3d8c75306e633d4673473d80b61b7e504836a8db749045ed942f1a4d1b1617b87a68cff5bcc33f8a268d030bdc38b464995de1922294c64b0a522ed2325c39307120e5c58445ab85ee24c22cec59b0e5a50bc38888e51a36491c5be893718e9137606683c50f86236c22c84dc8a4b0bdc12c8377262e57da283c8e10db60e5c57c44e78572145226ec95b0c7a2b6a1ffc5252bed0fee1ec81a503420f441eb8fc12156478c8e180d5232d0dee817910d02fe3d221b5c9a70f120872195cf4129ea4402135c37b26d108764d387870193269c0c5821d078216ac0e196a3073a05bc9f0826d04d600d434e869b0d2e1a3c17d947d28621d6c51d80c90e7a1ec419583fb07fe1e5c26592a309ce19ba064d6a30872193c32584d509961bcc06486df0802548c1f7836b26050c062fe86c1125d08760c589a7060208746ad81771a5e2fdc2d5817717260f041b98c4b1a16349c1dd92f509f6167474b84dc843b08741e544dd8ece23e21fec72d0d890c060c583010796227c28384dd07fa2f3a26ec711285e2794472924709ba2dd2283c18b0796227c0bb8bdb16fa0e5c68f83c10a0e30c4a3e839f0776084496a919087970f0496983cb07c60ba4340489f831605dc6948bf91a1a13eca1788eb0e221d3444f970b1aa1227e17a8c4c8d0349349ce4301934e16ac0c581c3043a0c040bb94110a0f0dcc38285071a1a2dd46138b190d8a0eecae545078e0a141c4f28b7d164630c41dd86c30d562642283c72717f2313459a8d290d5613ec340421d878216ac0e196a302de03341e5821d02e6307c21c8a0087fb141c4f2430187825a8c363860525d651f444f86f506020ff45c64aef872e0e645774af7a96e527ca468b0e93231cb49e348e197fa0e4c59c464997a60e4c58d443185de16d21fec39f277610c41fe92cf2b660a8c17693fd043e192244fd6ab29f2020456d486184b25bcc3fc88870cd2238240ac6d316d51dfe12c825b15c515362a693271b8a52d475e4761803a2e920c5c9a70f12062a362c7230e5e30a20c5c18b191a269c3c3818b1896279c1b945afa3fe47f440a91128a530e241c68af689f30f8c2f48ade890f0ee444f418b934e1e1c32e89a70b56070c0c58c0718d61cd42438b5d019a5d641e29477035e3154582812f0732318c38784f3293a16bc4758c7510f2031ca5c87c2890f31ac39a86c30776318c2798d1518c61c3c063877f11f223dc4388795293a2c143b18385282e1c3c57893eb19f5062e0c58991184d062e1c881c30b56344c0669759078a51dc0d795bb2d5a02040c586c50b22)) (q (ReplayFast.packedGroup 6 0x1c5e11c8997045a232c8094715889a115491547118c924702386c039007a41422cec59d22351c2e01788d3027e05f2381c5c720b115d62ba91da8de721cc36785c90b8a3c740c28ff68dbf172c0c090608daf01240238f868dab05fc7c046cf86ee172c90241518d9e3fb40a8911a8da3012c0238fa68d9f05540a6903a8d8b16f402b45ab87de0a1c2d584b48d7721d435d46ad99aa204436e4681a9f210c4ab2467f87120e4c57d436b86d62d245a6457da3be429c8df857d1f790c6e18d8fea8b5716aca3e467b9fae05fc78243139fea0c4c86a434987260e241a48b01160e13dc5814675980e1974631857318e919268f090a91f7e03548ca45759f72428406a919086d740e42ba836a8c8b3fd483c9131119645143e587bf2aad18961fe91e08b5721dcb3545a3849608022ced03b02fe3d422bec0d5232515d60bf8f4e8a9b516402b452b96822e941b98bc317da1d7c5f3450786e6139c27d942f11d6239440986692f76318c69c8c0689f71d2c67244e796ba2dbc0ff8b4e84d72b7c1358add07c6139a278c76f15be1bb404a838302f9139630287ad2d3e15f448a834309e1137602680471f69127e885902d02fe3d1a24ac4510f45124e02580471f4911deaa98590827704b409594b502750ffe2e385c522310ff681d831122f10dde1b584d715ae1db488f85c522350dae8a3876d22310c5e75891e08617116431e4309937a446217bc6b515d50b7e64d896485070b7c0614109a0be45340bf8f6e815348242e5911e814b2a0c47188af0149015e054878500ae2f3c02b80a906122fdc2e083c928aa1c84084830b05ee0c5c382828328222f6c5d2941f19f10a0e38285c128aa1bcc37296f90b8611ec24982830b2634cc38688eb114e0d0455c8bec862f5be42e094550e422e9c5f78bb30bfa0be44938bc48617170408485c302ee0dcc2a7837717b50c262e083c928ee515437a947d17ee0bde1b9941717622d045d2825991524c44a4f4057815209641848d0b0b820f24b7c945506121c84084830b00ae5be42e094550dca1bcc32486f10212170c365875708f6124c17b88db0506164c699849f28da1a7c1298c8b18d50c2e2e083c92df251541848721021205dc02bd42f11d6170c2c6830b0b8615943a68b192922309c65f8ebd00ad0c2e6148d0519e63104660430987920c2418b83b10b82515439096f90212192c1b9854f0b8615941858ce51cfa39e43624317821250bc47588710dae229c38883170a9e189460d431798ca0c5c5894309861217041e496f902ee515439081090b860dac2a78d2706ef165c2b2877a86d734ac6278d530ea20bd42fe87a719d10c262e083c92df205dca2a872102121d34388942f11d6239443888a70dae170c2b2858d0612153c312923b0b2e3052184cccb19be307427d85fd2ae9096605485c1079251dca2a86f528fa325412c8d0b05ef50bc472866918d60bdcbdc8b7484b31704a3b83c92df2515437a947d192a1c840848309192a096417b836b06ee1c2c1ff8d2686ef34ac5cb8c4f09f6165c1da864484b34db46448c8d0e2250bc47583770a9e09621bbcc770b4630221b5c711285e0ffc4728669188d0c261e485c128aa1bd4a3e86f10e425be408486cb0eae11ec18486b90d3e094c18582f706ee20ac962887111e21b5ca178ce4861732242fe830b0a9e0964646430b99223194604874d05ea1e9a184c3c90b82515437981090b862ac216dcbe524ea505415196d107dd0966385942f11d60ff4603421d8e161892084c9a70f060872054c30b01521b7c5e7836b0212096458c82db0726170c1d085652c52524424a8cbe85b70dcc39182db0b3211dc63542db984631a212cc10906d609641b581090b6e05dc2e185652eda1ad42c383e507a205c40ba96290a062b5c64296a3006a22ec27286c918de1dcc3d842598b6e05dc2e184dd04b109a64ad8ada84b323841b9410986d6170c58e8d0f00b60d243858c7105ee096408488a506ed04266878b1d06d6170c2db856511be33140848507194d04262c3962904d102a618581090dbe02a41b5854d05b60e142cd872d061213ec1b98c9b0a9e226c2e684d72482231c650897f0d86222c1df816f168221e423e879b0d9d0c265ed82db8726166c3968b2309f6326c43686d716261cb42cd84fb1936235c3a7854f0e160c22054c2db06d60c2c08486df0a9a166c3968bdb09f6326c44d88d706e6153c2e785cd015212042958bb112fa25e467e829c8a571ad4238892924821b0c5a040a986d60424396830b0dbe153416d8bdb0b3613ec64d889b06e6153c2e781b3036a21743fc80a90f8a0abc5798bb112fa25e45dd825910c2418c9de86d081531cb42cd84fb1936226c2a785cf036606d442e87f90a420e841df9565040e2bcc4be89791776289c054867f20c61b0c9de8f2685b70dac18581090dbe0b6c1b9870b0a9e166c39685750902167427d8681193626e44da852a8b3b0dac2a683308aeb0dac18581090dbe0b6c1b9870b0a9e15342cd872d0f8a0abc19884fb0d02326c3fc889b11ae173c2e687430e8e06d40d98453047a26e44da8b0518aa4e6433f4331866231d216dc521074215341df820706e61c2c2a7859b0e5a170c16d84710d6a24a42b2962922f240ec08d83111ec631f216dc3c10e16153c2cd872d2aca15d427d8c9b0ff2) (q (ReplayFast.packedGroup 6 0xa3c15081af118a1c2c37786f105910bae553864483c3038c070841881830f64111809d918a2f3203dc02900f60fbc1e2807d00ae1b142a6878b0bca00bc0d29723044e03ec082941713fa278c510853f0b861464388857d08660274114866f13550276228809d0902164204ec09d0e7e06ec01c8fec813b1f643ef87c910d204cc04e84db214d01ee02b86c5005215343c585e507ae00bc29f8055118a1c2c39d95bd0de21bbc03e828729f2125c0be812512e606bc1f4802b04e2170c28c843309924e8c0f094d1192a03042d78b9900f6038c06f911880f7054403d81bb083a1f6415987c9210e232c80a407ba2a201ea03ec0570d8a00a42a6878b0bca00ac03e83e107c60f44bc388c502fa04140b689fd01f614fc02a870b0de21bbc0d78a030b862c3414584330e6608a4175849f1eb60c244a58fdd02fe3c1a184cff721ae2e2483d42eb8a7e0154462870b0e76170c2c886b9090200bc11388c502fa04144fe8a03159e24b415384af0d2e115c3ea873304520bac22884db0e7e21ac53287e303750bae5af8a4505c3301c6838c4c80fb1b14015807d07b22b9457f81a509a101f602b86c5005215343c585e50a7e015401585c3118a1c2c017817d0e760414111941707de253c1b6814300fa1672111c1af0a7e0fa4176816d0866259a03ecce10cca09c41f78a0316d22b9457f894f2b7a0db404493a3141a115411d807b083a57941598049210d01ee1848a65269d00ae02b807d027e5c8c01483b100fa217c2a6878b0bca09bc0a88057027a04fc02885c30342067c017817d068627fc047859d19c20b841f7832b28b60c5c15782eb119e0ba42208591090200ac21a807b046a400c867817f1e4d01ee03d81bb0fb21f7499a877501863eea03dd11919a21cfa015c3b107de516c137832b19c215343c585e50b3a27fc0a885c300ae146403d8223095e1b44981802a862f00a41d8807d10be09bc01781a10a9a015c09e819f027e05f404782e107de0cac3c585e50b3a19941a186c527ca02ca170c85f0cca0fa4aa48c3f06da2da416782290dba0b843fe426f8a52192c24340b39042205c3a09257141901f61d8854d0f1617942e180290d8a015c29f805500fa0f141ec83d7016655044f19565096a00bc3a58481094e12a404180812c261b94377873b15260e4c335833313fa325451087110afa29ec49696c4816701f41eb83d9078a15343c585e500ae170c01485910902411c059402b941a00ac0f540b394060ec464a802f034a58a411386d716d227f42ce8ce1065615f411c96c480fb15343c585e50d8a015c29f8055005206bc46295410e1600bc0be86ef0de21cec082859100f65d64137407b876219942a6878b0bca170c02b85190d62081c3338a0d2dca1aec1cb81510b3a00ac1f495bd0d12141a015c45506560f7c54e865b0e82037499840298a9a17b40e083ed07ca1e2c3b5876900f600a425088e729d6157c9b995eb2a7e022c152802b2b9900a603d85ed07ca0f6c36280570b16129c24b8029077e05bc04a84c300fa51f2014c07b0bda015c2a686c507ca1e2c3b5876907da02cc09f81950051086654e81e30b8a0ff418b40298eaa00a408b8bd7084500a6b678029099a0d8cae140b380f617b402b854d0d8a1e2c3b4858b094e1d540e084b5022e02cc0be969f0e7615d402b854d0bda1e2c3aa807b0d8a0f6c0e084b5022e1da41f2858b016605f4b4f873b07d60fb4280818f06e2086408885d3092e06c455184d109ca1af429585d3071215cc24784c518c515d654a87070a7d15ce1c48c89091e1c9432e926d0db5123e4108c651812324c2b98c768847570c266407b8bda0f943628057031a01ec1df816f02e6108c2c5832f093214fc02a8148884715342f6878b00f614840c6876b07ca0f6c0df86c500ae162c151977f2a5214fa151c423095e0e0c46086f50dfe04620a4c479006901ee0c6818f193215342f6878b0ed21dac3aa83e507b60fb41f581b10d8a015c32184d70b16174c2478499065e14fcb04807b0842116421e84bd16a2490c30e82a324f628e438397d90e42094c0a4852b0ba60e242ba8281191233b431983f5190d15d664485d11136491c985865c829303040a482810ae90cbe23296a080f700bcb3482070ba614fc22c843d147201ec1978349071a203c5d58551176501ee4ea807b06920a04366407b83c618942e987130b3201ec2628cc880f7332c6908d1907ea01ea389c713098a339a140c37305021972321c18f07ca0fb4362864315ca2bfc26846438d8a0f6c32183ed2f95190e2a685ed0f161dac0df86432efe19febbc858a843300bc10c82270e76208a324c6cd15e5190e017818d031e15342f6878b0ed21dac3aa83e507da0fac36280570a7e174c1c984e50e520cbc1a4838d17562ebc4d18bb689cb15f40a485c50c921f021c9c2270e76190c272434995d22bb457a81ff15cd0cbe1c9867f07120cbc1a4475f897e151a394c6dd071a0e4c412463392ae4b6447d88f711664994394838915762e9c5d0863317451ca664494c3159a0fd439447538712301a140c2810b3230da137c26f05911d2e04a870a860708f4118830306551d0e885814f02a63fda36acee10daa3e6239ec44b08a648ba396c447089a487a393cbe5256a4b4238bc7170e32407c11790108e33232c780817f20d9) (ReplayFast.packedGroup 6 0x2a5c4f187a10fba06ec1fe8f97227625b42c0404587821e2c2f2805f07de0e7caa081af10be011202fc3e1050e12d4131969c808b0f04b5189250eb6170c1f78333073e55044f180952a320dfcab284b50902129c24b84a9125a5544022805f0c521c7c19e95c3018a0c243d087dd03760ff41829108818b013402384dd1f8e3e8c7e28a251f95017e31d850a808b5a8c0ec8c1f11a2100429d8486801300ac01486c507825a8c2a6878b0bca015c004804507c6091c1df820128fa05cc0624045ac5200ac004816d0a9a1e2c2f280290d8a011402f416d87c209241df82052b1a080202fc3c100ae170c501836f0a320fbc199816d073e56e402f89ab05a20ebc532915100de1e4c43587c91076026c18b85c30972164218bcb5f21ee107488442d1866606ec3ec87c9062e086c1688a45026e0f7a10dc1bb0fba086c3d04317807200dc00181331dc9086e0258049210a424c84781f18e824cc202fd5b90666015c29f8a030b861464a84827f0b4655dc28581c70c161644317848100be01b438b87cb0f92211c3ec81bb147e3fa487990f90a1a104202fca630666280c02f8a65062e4bfc3c987cf0fde026c10a81f10e323fa20f8c09b18b20acc4659072813741ac4658fe680bf06ec3ec87df0f921fbc04d805f148a04dc10b908c80bf017c30f845123da42dc49d921481371f6c42387dd0f42012c024800f081a4222022c00900560f0402b8029027a01141f783bf197230fa022c02b0782015c00480290a9a1e2c2e185e5033e1c9c0b98a030d8a5a8c492875b06de14641f0839f06fa0ccc0f88a97043626ac04d83af22a207143d092ff0f6a20f44408419084615743a08f93008a144204dc9ab152e0ccc50181bb0fb21f743ef933508561e842578585013628cc1ed442b807200dc0008ecf2baa3bda184c3e70e5a28b491b421b80ae0c241998a032a12092c33784410b22120410d842b147e268487990f7086b43e4b2890f4885706ec3ec87df266a21a421a89c31072010443e421b94c62a5c1998a030f421f7441e81bb07fa2d7c87b9109083a438a0f8c33301f2015c09e8a032d46146429d827f2b8626ac474821b14c607c44d9915100de1e4c0e2886b110a4cd441d84190aba1644240842309c21d048844423904e43ac20e911088331b548949145178201020f8c21b14c603e413f89ab066607c210dc6230e3d07c650181bb01f207c43ed88470fba022c22082090f42182c007859109020d0a0f8c08d03e21c7a004c02b078200241f1816f077e00a436296a30a9a1e2c2f2805702e600d420c819f0a9a1e2c5b3802900120f8c02b802b078205bc1df86c52d4605cc6194009ac5200ac0b9816f00521b141e096a300ae15343c585e500120f841df80350436106621b853e843700ac01486c5078215343c585e500120f840cf821b07061a5c34e84d08437153436280290f161794015800907c2015c1e081732d460efc062c6f511d100260b9816f07825a8c49280570eb60dbc1f7837f073e0df4062853f1876002410d8590877b280c26f42d188a6114441382d11276127a10dc4a50591002629f833314ba280c2e185190012086c2c88481077a4aa417583172a9601ee43f87a1009241ec7e8807b20e90ef61998a5d140606ec3ec87dd0fbe1f244348419077a108c38c8a1c877b280c1de441980fa2d7c1ef893b119640aa1efc2d108aa42fa1dec87f0f42012427090bf1fb601ec85a42d19e1a05fc7f1421b9292190428540098a7e0ccc52e8a030a3207644698035120e1b942c884812aa656ac168866714f6002453282eb062e1cfa004c33314ba280c0dd87d90fb61f743e4883b265a002450287190f4201247e940098666297400495e500fa2d7c52283bd026e0acc84640098096012400490811dfe423428b9088818b0ccc52e8a030b86015c28c813d033e03e40628a3508ee123c6699151038a1644240821a838b43b47c890f907be011c0e2421bad46170c5b38a3501f2297450183f713ba00d410d841916be2db4553882f15f1106626d873f10ca011c004932d1da253fc7c640c580ae11dc2c8819f01f204f42e1848f19a603144e48a1d0846274a062c19f01f204f46698333140606ec3ec93350fba2974062842b008e1e842578aa8818b067c07c813d19a612041998a0303761f6499a87dd14ba146420c805f095e2d7c06283db8daa0f6c8528fce895f114c22886d514323dc220cc33303761f7c43484db0831123e0ec8c1f07ee2d9a23bc4770b21121eb5181d911d111de0cf95532dd110d626d8aa8884708cc543823913d9106619995e5008e1b547db8419266110761598345077901ee28685588057015c03d813f2e4600aa1fec73f007200f47f843438f42103402580471f510c5e18b9145089a44c218bc451089644ca182c655154e0ff45f4407d88a21cf2015c07b00ae04fc015854d0f161b1403e83e3033e00bc0be8343060a10745b38591136e0c5c268441d813e142415344198daa1d047e743fda28a1d048a543dfa1f21d0487f43db9db23df40bf8f92872f270c20e43338bd625ec3a143178d26554cae186232a510c2639d92b70c9e542423b40c183da023203ec07b00a200ac02b813d0052068465c88cd086601ec0cf854d16ce1e2a03dc02b0a9a1e2c2f280290d8a015c29f805500fa5f5c060807b07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x44fc5988445068e0062131c23914062dec2e1848102490886299935e826f145411c8a0316f614643728c0b0442303c5988049068e04dc3e787c90c3e1f640dd9134844311c4256421f9462015a100c1bb088a2d2a080c057000e04042d485f70ac2158c5dc81e387b25a8c46641018f120402099c0490fb21f743e48bf50f4104967fc913f029e0134100410180ae16a400385f7296a170c28c810102660f041eb81a1034a5c8c4fe89e301f604940dd87d90f92583c0f0c8d5215505767cd90e720fa443406a90fa8267040402b85a9000e17dc2b18561296a170c28c83ef00be5c8c00780fb027e5aac4f9848104a22c2c0928c1102665d445bc413390ce21ac3e687e32c1e06ec0a68fde824b505c88e405f948e017a080c0570b52001c2fb85630ac252d42e1851907c20f440809723005e0ec400780fb027e0a3c150829b2d5627cc4fe848116c608a48239759044e04940ae82c9144612044fe892d182206ec3ec87c9026642ec0f090c082bb399c74a8c1112963792092cbf314ca0b240ae81e3024a07864fe81e10403111439f41e3807200ec7f24125824a41e20aed077224a3fcc8838b8921a5052683e8ce3221a3fe41b0912a824b3fd45538b272211040602b85a90bee0e7caa08a30813b534460989ad012606ec3ed87dd0fce1e846308abd03d245fa049c153029a5c32015c1af005312fc29f400780ae001c2f4854d0f161da408080290eda58a4362865f0b161264015802f0ba6024c1d983c5013a5e7c131409d8052015c00385e90a9a1e2c08086c50eda00acb14865f012606841e283b30ba6162c24c853f087a1c1c1004093ac520a04332402b80ae001c2f4854d0f161db401486c507820efc0b796a302e600d42c5849908f1001e01580070f12024c01486c5024a0f6404e876d296a199432f854d05010276003802900561b14049876d024a0f64b5187890ed6015c29083bf02de305c0b988d1006a0274bb58478813b05bcb518755054611ccbbf83f7027a151c0d786f505824fd44b74093800e00a401586c5024a0f643b6854d0126052442f809c82931e240ae4093800e00a401586c5024a0f64b5187890eda153402b8521077e05bc0b9803511a258a40494125829200ac00387890eda00a4362854d03c60f5c092836b051a199437997cb0ff5078e0a4802f00fe00ac0148a03000e1e243b4876b0eda1b142a6805707de0f140d081e3296a0dac32f8b6913fa174ca12867f0b92087c7488461075e299451f92ed0cde5a1c506827108a64aba0f1c029000e1db40a486c500561e242a6962902bb0dac37985d2829300ac00387890eda00a4362854d00ae14841e083bf02de5a8c1f7939f02e6234401a809302d65dfc23c40938eda0dac3b586f301260fdc2a1873b0cce057450640938546162a015c0070ed21dac01580ef00ae1b1401483d90a9a1db40a4800f01265b5caa082930c5a0b9c3aa96ab05124a5c08b82c905da0fa43c4802f198608842e9816d03c62a7429541e38cce172429581e307120604644905720ce18c480e416d8cb614aa0a4d6a301de0efc0b7809512e60522015c0070f1200ac0b6828d82d650941b64263952a08061b9865d09ce14ac39186d30ce905b601480070eda0fbc0d280570ed60024015972302221da43aa86c5154502c604a969124fd00ae01480070eda1dac0048cc3005200ac1eb83330d8a015c058853f000e1db43b580092fae05b413883c50f121da43aa854d0a3200bc0d297230726278c07d81b512e6142c4d5820109ca082402281810e062012104c0d303e2171493c8f9712da3002100c54d0ba506d64f183330e0e199c2e989ab00fa06d402280d30b8a07c683f90fd221e43a406a8f9c836b288452092ff0f9e04cc7c490970cee42320b6c02b07ae0f1402b8029000e1db43b580090f121da43aa86c50a9a5504058853f005e0e4c2e98ca109c902c60d0802b80ae00a4003876d0ed600243c486c50a9a14641f7800f2a82039404996ab04e25b5ca2e8125033e14fc383802f2e46199cade85d301f601f4aee892d016205b40158beb036a0ddc0f883130c8907c607185c521f105b60d989cf129a052c7e840b1973243244ce8801204500ae01580450162012c024908c81631e8497f88090f9e2f8c0998181214d011636785c90dbd00ae532837725fe1e743e787e7013604cc7e8858920d1003e0d7813f2e45002629083c10b55001e01486c50a9a015c3c585e500560f04b518009001e04fc09e800707c603bc1df84b5012a51f44668035085e4a9a003c78b0bca003c2e180070089003e1e096a3035e2314aa0839f28fa0efc37a88d2800f0f04b5189250eb60dbc28c813d10be001c1cf947d053e0fbc37686e310ed001eadc954113c612d4ab28083050e1204253849709520a3410483330d3e182c003807d001e00e401e9029209e3fc40f89052801f01f44d589e3001e06ec4d987a110ce02c48a59145221203163a0975e8163278c270407d80fa1c5491b844f244d003e3ed88470fba1e840078342800f0ccc4f1850b0c5e18e400380b102da03140dd8a3f134210d4879416d90fa461c11791b2818b1f7c434806d09b502c654b833313c6031489e81bb0fb21f7c41d80b10e5a473c90b91a7083a47ca058c61f016211449104007807200f40038a410e1a24ac9ed904e818b) (ReplayFast.packedGroup 6 0x14fcb618101001a1e2402e807b07b2088a03dc5c303861e242f285e9001a028402b80072b0e16cc29f96c30a3213f42a0873b020205dca0b807a80bb298c02b80070b6614fc27e85410e7605dc2a6851904de05442ce8061089a01ec1f483d9131a0cac0d78665016603a402e82e9115a28343a0823d00fe41c485380e1043501ee030859d02a2298c5018b69015a06941f7807b141a11749d1407b96d2280c2ce8061089a054411d807b037604cc33d407b84760544531911500f6552c88c40ad889a06bc36b83d7065608e405687a30a1a3fb2080c5712d5606bcb1494f9078a0f641eb8083019e142c199822514f601f4080821b037600e401e81331fb10406510833303e2034c2cf8895112e01ecb2480391fe102860038057001a17942f485b32b0e067c05081012d861332080c1c300a2015c09e81a12b0e1a0465c88cd02ea04fc2d9817709fa0404ac8920308fe11ac39d86b30ccd04060288057027a070c0d095870d0232e421988cc8143067c0e185e900ae001cac385e5001a0684340885f0cca04f43c481770b86153413781510b3a02841f4832b11b6155405940a190be33844ff866507de2da4aa4836d04920b3c368822904a21b74506881108a64d3a006c00700ae17942f487890b6605dc0e195870b8613f43ac85710a320f8c1f083d107625a8c47a8101035e02842a0853f2c525aac39d96c30666280c531828b27fe199c19e807d020a06ec3ec87dd11261e842cf800c820b01f45318a0306660bac03d8867077904060e18057000e16cc1e896a30f1205dc1d883e107c617942f495870b86146409f813d10be236c23d855502ea067c26884cd0a12003c34b96c30866071c08080f901820a9a080c9e3066609c414d94f929a2020c285822514f601f405881bb13664abc0e240c593662cb2058c7db0fba1f9c3d0804b008e124c7cf955b1ef1027e01a88d1298d003e6298c330999001e362800f013e070400381bf0ade509403b818f1235001e02b85bd000e027c2a6878b001e0f940c680570a7e0284219876f0d6a18f40c7850881431b943758540813f070c007402f92ae4bc4395978480571cac622400fac52015c2de80b10056001c56f96b500ae153404f80a128ee58fc24e8479001e0f04017979f044e06840d283d707b20fec0ae818103c2409480d970d01aa3e0a007d6b52d460314b91800f027e14043af40c5971a51f2050c6e5091a1e2a04fc4e32c7d01fe1a3836480570f442a6805700561e2c1d0807f10be04140be85bd118901fe02b854d01620404015878b07420f442de800726d215343c582810cbd00ae1e880b100ae16a42f7807f10be00aa03fc3d100ae16a405885ef0a9a04041f083e3000e14541bd8239013e09c41cf802f00fe317c0508029833e00a2050d369183e2b7404782b90505027e02b8007016217bc04f854d02020f8c28a83e106f608e44c6833307a24da42d496a30f120ec41b7875b06fa05cc49280a10a7e067c23780c508ce042456e826b024a1c0439d866f048a0b3c5ff8345022230045a98b3b168e095c0ee8932824b001c56e80b108ce0dbc9b4851500ae16a4b5188d1038e04445ff84e912c1044611c83452aba10743fa883e8213119c0b9837d06fe05bc27684eb12c2092c0ec803511a234cc380873b0ccd031602b85a90a7e067c2e1851915b20424609874108aa031499883ae8143015c2d495c329f9027e02b80b10bde16a43c486e50dd615042a1813f02220e7c0be809f01421b9c38f84bd131504461f180570a9a02c408086eb0b5217bc3728541033e11bc2a184590dd21b9c003851507c20dec11c83330f12170c1d8837f275219cc38f81110c2e2b62088c5192af2298c0848add008e0312080d63f2d6a0eb4271878a816304940038111296a2b7c05880ef29f22f5414c8289012a0f64080854d0f16212c27880311d220d62088c125000e04440588bb9053203bca7c8095024a0404003854d00ae1e2c425876f0dca1bac2a1952906b104961f180b1800e00240588111ac522b7a058d62900120404003854d01621e2c1e883ad07424da402b96910b7a0a0463740b18a9a04043c583ad07a20f8400480070a2a0dec11c833316f6280c02b8519021202c456b85cb034e068c0a495b902b902c669a8c35139a274424a405f8a9a1e2a004c0950202001c2a6878b0222212c004805f00fe00bc058848d2d2250947488b172c46549202fc3c107de05ac02f4009800e04042a6878b0222212c04a8057024a1adc24680090dca1bac350802f0e96150c0d4952907de5774a928431162d049600381010a9a1e2c08880572aca12d435a807100121dbc372874b035216d2088c1010a9a1e2c02b83d1075a0e84aa086c5001d040600380570b5217dca5a810115be0f8c3c481011406015c2d480070bee52d428a8adf0ac2170c1f083d106f64da411c820104e20e7c10f88c513fa05f409b80fb022204944a58b30824b17dca5a807f0a2a08e450195e716f615842e183af1c1e088413184170c560492131c3af04c6145210fc19f180a2b72100c0570b5217dca5a851506f608e49b48a032bce2dec56f85610b8614641d8875b06fa087c0cf89fd026e0884147820116510a3e02b85a90bee579ca5a8adf07621d6c1be85c30ac20dec9b4821f033e27f409b82210a2a08e45018b7b0a32)) (q (ReplayFast.packedGroup 6 0x3724b058181171d06d600396530df61bc42eb8541012a170c37e812b067604b43c383d728fa0324633412b8d36587c09541578c061814a0c412b850e237206ac6fd0676508c5348a6b14ce07fc53b400985a60d8a003c007136e23d42c84007abb20f8c26983e1036a160c3018609012a2fc406a86fd067204ac09086050cce0f4400480072c0e055c0248dea836b175cb55836283230e3c16641859d0a00143018ecd1b0a21bc714417b800a38743068e8882f305e411e82311c5d05e6734822f1c7d05b60b286fd0c061824a5a8335297a091c4ef841f022e26dc2c94157800a00f40ab415d84e609dc6b64157a60205340ab40fb81f605020abc1531b69052e05a933c824b04941ee881a829337b45b88b571655040615580050c06040209bc0050c0635e470e88351d1104ce73d85c71d09036e05a8df301b635aa096c00508061a2c3048249254504ae05a8e0501c637ca093ce7b080a36e206ac0d5158208cc70c40c5903a031206ec0dd0fd23822092c04d008e3672090c00508961134759411187363b0a084d6ab0a6104161c893eb190504066f68dfb1ad621bc70940b38166382207cc50d024103760ab81551be903565608e4081a71824303817b02f10316704814b1b95030602580491b9d02ce6c081831cf502c62e185a9031502b603b807109dd02a6b0d8d348143009c0398126813f18c44f7409d80ee01d4336409b80060eac2e0878a812f28546b58dfb030a36aa049d5e91c1901fe0d4838280fb1274b61405d80ba2b54850834b232101ee81c8f4f02fe4462034c43308d5017e11e8b8280bb2b541a38345210d015e3208b24808b04b40958081041d00ae1e68b9a805323d4364891c80331c8c397802a801f48141ff80a8800f372c6d58df51bfa576c1b04003800e015c934800f07da003c0c78007001a015c2d981bf0382000c1979425082a1332001c00700ba003402b800f031a16ccbb383e5031e000c29f830b00322b94ae24019801a003c003805700ba5d9c0c685b30a7e0c2c1f587692d8613f42a0873b0ed65a4c3338a2f0a9a05dc0c885d307ca063c64c80031942139493d821904ea19241a48019101e17144084019a12a0c348108361235d003e001800700ba58a402280572ece003c01484ff06d60034a1296910b660f64b5188f50cca0fa432f87690ed605dc2bf817502e215342e985c900be213c2aa8a3105b6067c0348533172227f41d780570a322834229830300320c6c03d8a952e020fc403e80dd14b2558203eca650f2621443e496bd01360c3c7f9407b90421aec1ad82e080330c0c22989fd06563c5488b90e120e203741a2801880d313f43ac89550a8e027c0eb82c880bf16cc97b82f08053000c003805d2c52011400783d90cca015c2d996a307d25d9c0bb800d0a9a26342e9805f13062404a99938b0aaa283421986bb0f86208493a8029062a1d4a014c59d0e820caa007c02900060114003805d2c52015c2d9865f0ed21dacbb3817702ea05c400687590a9a5a44a8d836b051a0fbc0d283c50ba617242aa84cd001e2a8cb4981d102d900a6003805700ba000c2d996290cbe1da43b59767008a05dc2bf800d0eb215342e9805f12d600a41f78555034214fcb0480552d86116421b84bd2d2628e43be869f141a09840e781d300d2171c650859c80d32884531846f14da196c0f580d280bf1bcc1b5405d801a017a022c00d0a9a1db43c540038006001c006854d2da2161c3c54003801a015c003854d0f165d9cb1480032d2253e2001c007001a15343c580570b6605dc2e997672aca09c4b5587690ed61db428c81712c8253e43408083019e0bbc14381a1078a2f5c199853f19ee5b0c285822514f601f40da8a2109ca000c3c987c9008a201402e907924f2026c88480d51f2d01760c08702808b0a1cb55878b008a0822006c057000e561c2d98759038605dc3c4800d2536140c34686950d3205c4b14807b04e2017403485610ac617bcb8081e300fe2b7c5bd8a63159e145450183e107a20dec4fe96a304725a5c49081f5039a07b438f867104420f9c51192ae80ff070c02b80070b661d64ac381770f12003494d868d0d2a1a64b14807b00ba01a42b1856103c6140cb8085ef02e21a742e185192d5658ec23a81af13c6248404183d107ae0a940f98bd713fa073438f867104422c2c5178a2d02ba078409981ba80d317dc25b853e80bb001c3ac80572b0e070c2d981770f12003494d868d0d2a1a64b14807b02e2140c028813d033e068449081c700ba15842f795052e024fcc4668069159e03e4060406980ae4a6c34a87592b0e070c0bb868d0d3258a403d827102e2170c23a868101060a1c14d807f0c161c7c3388955145e574403494d113c6024c0dd87df0162202c1728a048127278c8978791018a109203fc2712c5201fc034c09300d2306404b8f77180a3fba04bc14f221901fe02b962929a2278c13885b30ae2146404e89e3225e334451a92ff0f3a225c3f381e70b3e436a03dc3b1012e2b7a02ec00700ae16cc0068051124206840cf962925361a6434a869d0f1205dc0e195870b861d642fb83f92c7e2b7c27c936914c60f841d8851508de0b541bd833304e22b3c5f2823903a207d40f683970e3e0314ae184410ce244e2006d62900ae146400385b30b86561c0e185e50bd2028427e85410e76) (q (ReplayFast.packedGroup 6 0x14c40a3804503725aacb4d8092808b001422580b50fbe21a426f40358c06181464b401f800e53e4049401580121bc437d80150bc2007c8c281de803f001c76486050c06199c7658ebf0de21bec29e8eab0a3602fa00ac0070c0a180c3338ecb0bee1e1c2e196070017169c06440098c0a180c3338007000a3afc7658dc70a1a055a003c6f10df6001c03b80090016179ca9581930231002e005876d000e01d43048603022e080c00486fd002a0fac19a800280170024003809d00aa00940278075000a100c37e868b0c12007c1f583ed07ca000c19a92a31642157c2ed4009800e01cc03b8009006a043c0038009006a002c00a4035813a015402980510de21bec301860502320bfc30d89f913d227ac4f78653299a2e1a00fc0070c061814491891f121e244400a870527d61c9432985492b2d002e004800700e601c403a80770d361bf404d807f00150056171809d00aa014430186051212247c48789110ca61eda005c57b0e6500263488007009e1a6402a85d709a9001e04283ed003e594c04a80850016002437886fd006a045c4ef800707d20ac406e8335030a04ec0ef8c49024a315c0bc89df020202d4002803d0f421f7498081bb0b8e02ca003c085006a045c4ef801f2ca602540058009000e1bf475c809701ba0cd40228101189205e469a8c3501160b646c381830029025e1f480858016025c0b08084812f00d43b68117012e0ac404a965300160024003800508061a2c30480a701564a8c060c0872a0102ae00284030c06292c5248133018a5332053c2d91ca6384c6c394611d11025e04a9653001600240038eb905b2384c00f8e89023a060caec8d86812b002c00480070de21bec2b2965b08b6598c2a34085aa02002a01ac00711ea1632005c00b07da002c3018085012e045c0539653006a292409b815d0dfa045c01a833b00060252053c1170985025e0058009000e1bc434886830f1502161f2800b8012002c05380ab010a025c060811713be285c1f494230c0618145388a7314ee29340bd8653025903060538085012e002400580ab0dfa180c30280c108760cdca1182ab14e229cc53b8a4d14f205ec32981271d2503061f4800a81571a4434c8325137e2d92053c00b1772001c004800b022e1bc434894050f1502161f1800b800a00f434d86030d16594c00f80850552025c06d803501aa292409b815d1656002c22781390c1a35b46d782e5029a201c0558cbc801705740028e2b1b92361ca5d8233001605344ba84070f5d02563018b2b0c0a293452b8a530ca652ea042d653003e021404a8035022e001c50d878a812b594c04286fd003e0cdc06a94230d361a2c1528009000e0ac42418e531d9a3a2475d8e2b1b9209cc2e4818114a1021600f96530012001c3788691010a00d408b878b07ae1e02042c01f0dfa0cec04a812a803f001c004876d0de21a445ad878a801303041f6801f018200240908007014e594c0a4814b13be048c25d81250296539c18380dd18ae001401e83d92c0e0b9c7098e691d322b8405a817916a9007eb2980090976315c06081250242001c09180a7000a00f437e86030c12000c1838149066a0374a5e89df01662f641738ae102f206a40d1801703d659bc5528e988013048405396530182001c00284030dfa20dc00f80d3022e277c0a4816d066a03740228101189205e404280092c0e578a0a5c6fd066a581c33c8a7482930fa4060401f814e030437e800301a6045c00f40d381a60482096ce2b024f09e46c341218182029c09086fd07d20cdc21d942314e9044607b811082431bf430186090006025ca5e833a8223119448140c183260302062c15d0221030606080c52ca6048408b82b10eda16543c28295024e06a41f74127800a180c30283572c720354524813702ba2cac30981111c56361c30781830e8a295a090c007018a0304b29876d2d36045c00284030f0a0484093811d00062f64aec82d3060e1d744db8b450e6232aa093ce1307aa37d2090c691000a100c34d86fd0c0658e41eb80d507060474aec82d3149202cc16a86ad0b96174a08ec0052c0e394c75d8ec72bc612c40aa890b14550446301860516560fd459740d3800e576406940d58d361a2c15280050806180c0a440d3936e163a062c0c1014e045c30186050cce031401ac6fd0c06182401a8206818b1a6c37e868b06760a9400196071ca63a2471594bb04e62932060c0072dcd029e14280078bd217940034085800a180c0258e3f1c5e38545128e3a806b04b419b4009800a00f40a540078f1217b40049663000d007e4ef8cba802b001475d80151b0d001e2eb8009010a001c3048607012e044400f810b006a023cb2996071c263aec766811d1b4d00262eb8009010a26dc00380970b22034c05396530182277c1f480d48183025c06280052c0e049c7098ebb1b0e394c13b84850aa5029e4db86fd164231e41f48336811726dc00284030c062d140bd8cac810b57642698111000e04842e18005007a1a6c301868b0c0a182400b80850cce52f466c8bb9090209c41f494232c6e03040bc806f10d6138471c871b1c45021637d86f1000e175c2a080950222170c34886990dfa1bdc30186050c121ba4b2981b5066e0214102808b014d021600284030dfa0cdc3748a2f002e00f4378869b0dee181446e9423010a120c9bc8e891c26) (ReplayFast.packedGroup 6 0x1bd41e78787134e51f40bb805d156a2954555937d2bed017636583c32b3a1bd42e083cf0f0e269ca3e96f907961c840bb800327c209b40b7805d16322dd44fa8c271a060e64a5b945f11da33fc4599457120901769f0857904da1c142a7805d289e5ebc5918afd165e2b8c49f859704222414a9b91ac80bb153c1ce870511d6239445388870e8e57dc1ab8b23186202141cc95bb00b901ee36583c32b3a1bd41e78787134e05dc080947d2df20f2c390943700f64f841ce82530246049c1b987050a9e4b0447588e5114e221c3a395f706ae55c40ed8ca912662c8a093d4371946340c1b9942111da2dd41808cf0824750dc52f812702462aaa093c88d111e23bc9608705156e2a6c1808aca824757dc55a407ba8fa000c03d88e5110e048ca3e807b11ca221c47588a7024e2aacafb854f043a29ba093cab72bee2ab2092c21d14e9048e5408a7f270a29f2080c5c1079e1b2cb7c83c30f0e0f2c4d38d2715a22e4c6258d0b1a9e0404001859704224f842bc8565235902ce2ec80b280471aa401141038c42106c00240638206018c0a04121865256e208ec3070005018e29b852f00c504662338960822f001c0288908821f1b1c976801925d227c2084c9450e921b64370888f0aee1a1433e9474820b0edc3978749111e15dc342867d10622aea080d48f1a6d01a6137806881bb0e4452f40db89ce0dca06ac4652a05034e35593910ffe09f2028c05126d5032e308879e818b001c2fb40c189ea166416f40bfa616558205ecb8507ea2e2a05dc38f04b901a60348386816b1c14acc40b38baa001a01ac03506e5001e3c485e9000d001600283208157001436440a9800a1242053c0050175027e00281ca812b00141634093800a0672031c005025100ae00295c28033001434f4007800e00640158583156900ae3c3802b0032319a015c01915a2175c3a88019000e160c550870f09ea2b4c04b945d2eb2297c1b98a8515924bd445185fd063a23e4979876715861aac53a83a314a900663c380190126001c04a9759005613ec62795fd1921003600683728033001c0318093012a006447b879506e650aca4f881f07223254082826516090066823801906e65d644ab84e725b24bd41704095800e025403140938126001c031864d012b0254001409d87e610a2049c00700c6000c82383731aa25d645ca865d189a0e741e0945f02de01840498d48812b0bec1ce83bf078205bca3e80610f3e024e2098478808b235c14e40078f0e001c2c896c3008a16840494045800e02542c8809d15125b0c20185d70196026c10588eb11ca21c49238c9d08f6236c26586bd25b2011455087e515160ee452d409d82ee164204dc6a91531025e55a837315a20de4555407ba86e2bdca23807a812b1e1c00385d70b860324b6180938ad214fa005c5c30015022e450819a810b0e743de407b94ae0e5453b406998fe293c1c58a4c80c356c43534059981a007462a400d866234a2003c591001a001cb3185910b8601640bb818b0912197202cc3730b221dc40bb84fb285600d402c88db09cd01663bc8084806b306c4f38c62800f001c2c8800d8f0e3292003c00d0b22170c1b987870006175c01a865d09f650ac064890d00d201640458a6310e6199450680c7003a0e4468383b9133e303460d80610b3a054403d8007090a143410980bc81171c8cb55956506e2139c1ba8085980e0c9c62a405987c20f8c1d4898d2aca0162034c3d707a2156cbd2400785ce0ea40fc81d5000d016623c877d161a07bc034808c806b0e7417d83d3066e09241eb805927c256c434792a2801b164400685d70116021401a408bacc613f42a0853f0e761174060866e810b1e1c031c5c3019100362c8817700c60034035c78718cd00362d28177001a243433384fd00d60f1c337817502e2117495381f708fd01ae48686670a1613f41f0898d02ea05c4035819f08f21424ab4406b8a8214fc37a89591159018e2c881770b86062c01ac6510069011654783b914c100d61b98a9915a22a8414b8aaa80130bd4004401f8e0a2f1a00bc73512b900560b5856c80130eec1a940078d12097a002c01f000a00540b480070de21a4437d9691284a159420a80630b7e1e2a002c0071d7e0054002803d2ca63b2c0048c992cc60c1c00b8de3009207ac1f58e64803f001c00284030d16594c7658045260a001c00f8d83006a599400a4035800e3afc00a80051b8e143401a84850bea3ada022c5f30029007eb688015803e01cc03b80150ade011200fc0071c1a02d40358015000a100c2b29691284a14640428093011a11942558015000e509458a8ecb1d6e0014045801f056e12140848d82812700140038b151d96113c01e86050c12050c0b2816b02be371c7328de301fa08f42ab834b0269022e00f80050c06024c54d401f802a5a4400f4085800e01ac00a9425162a055c765401fad36007a035c0050806001c03584b3010a3afc0ab850d2bb2371a035c085011601aa049c4091589022e00380150c0a180c04280a92c02383475f85c71d9212ec00286f10df6022c2a5850d098a10246e397a31a01022e0ab8085aca6001c765404585c6027402a805300a2001c3028ecb1c7a3aac406809e802b1e2400a85ef008901ae3028603195a0fd46574045800e001420184ab002a170c7068eb7016a1774419806b1bc6)))) (q (q (ReplayFast.packedGroup 6 0x28600a80a6811b005447f4085802a107a03fc015290901ee00a873680ef00543dc4075802a218a039c0150ef901c600a890480bb00544814055802a2402029c0150d0d014600a9302809f00544674027802a2322012c0152549005e0468015809e015400a84cd1232000c00b82fb0b82009400a8055009e1e2c1d2805100fd005e2e08027076626ec52185c1004a269c2ca81090b6e005a028c6970d3a133a013c193004d009648c800b8006002c05881a90bae198a00bc0a914210056039807100ea01dc00b8015004a014c056805d2ece0144399405d804a16f400b96a280a71e2400a4025802a005c48c800300ba02b402980250945009e039807100ea01dcb5185b70e65009600a80ad004e00942c3817c80a7246400b801500ba269c056807100ee000c039805500a60094027807527d20e9417b927f25560bc40508567055a064c042866516d22f044af405d8006170c0c585e90cc5005600a80171232002c0e196a2801716b4005401580e601c403a807700ba005452189bb147a1ccc48c80550f8601ec4af405d80ba1e2a028c91900aa013c00189c527c1005e039807100ea01dc02880ad016a06a400b8919000611c402a861502ee149c48c8a431376257c51e807b8ef2275a028c5c31232009c01281a9078205f40c5807b00a102d61e0873281532654507801d136102962cd8771017d026661c85cc811349143bb4085810a276c2a789ca810b13142a589f880f7178c934406980d201ec5c0815f292e521a03dd487292e1404375948725da1cec363974900f6132ca2e810d0d1a11f40e6862d2e3501ee37c86eb290e4bb4363971b12b611c435884d500320b2c0874069a90e11a497682450e761b1cba4856311fe215a00fc7850029005e027805518a60d3c05640158f0e269c2e083c92df2516402e80150202005c00f807b00060dcc64a806880f7000c546406994ea297c1ad85b91591007e03d80178b820f24a2c96f9002a0dccbbb872100ba0c1c00b838507ca0f8c1d480991406007c3828069133e309c4cd8c4315fa2a142a786ab272223ac47780b5114e1f5c32b86590e8e59bc0d9814f030d01a61e485c106e61c143a694592df20404bbb872100d232245828b5d0bfa1b0435582552722084447688b3117e18dc2368421282501a638282f904b21dfc0428ae2803f17041e483e5070a5164b7c801502025ddc390805d17263234a388c4b1a9e096c360821111520d54416812f10065e040d740178b820f24a2c96f9002a040402e8be1002e007c5c98c8d28e2312c6a78b33042246441c68cb2803f005c1e496f90b82516400a810117c25ddc39086f50dca017400f8069191231ac5828b5d042202248cc8399196501a61b9870500d20be45c58b2f076a0642034c2f90efe0dcc382806915c602ec042c6ab12a101a61da821123220e44658401f86e61c143a686cb180e2d3c6138c4315fa1dfc360854f0bfa1aac1c7939111da23ac45988bf114e11b41a0874709a2504c32883f506ae10849278c3d066a18dcb9d81db181a529c06982b30701005e1e496f90b82516400a810117c20dccbbb86f500ba0214034801f002e15242a780a5184d007e1e496f90b82199ca2c8015020201745c994711896353cb72840a802f01742e0945907925be41b9801502025ddc37a808500d22f843908017014a310c0548c3c802f51645ac4015802e007c1d48014803f01740018a8d003e000c56883c906e65be4a2c807b017a2dd46818bcf06b60e2c2dc40bd86e6153c03d80bd06e61c1402e88eb192a1d8a05ec003114e049203dc0031509005600b801f07920dccbbb87210dea5be4a2c878700ba02145f0801500f601a40528c27188630f42a780a98d46194c05a40a587925be4333837328b202945ba8d0319fe0ed41088653234502961e496f90cce0dcc2a780a5017a037490740a5876a467c8ff821124b901a66448c6b180e2d7464186c10422153c4614017803e135c1e485c106e65ddc39086f52df251643c3805d00d20c1c00b8be100f600540528c8918d6301c5ae82110a9e02248d640a586e61dfc0528afd071e049a052c0a516322dd4681838f076a503a052c3730a9e02a41da91ff014a0e3c59740a986e61dfc57180bb024d02968cf91ff04220e3c571401588ca079400a833680f70dcc02e84fa802f01a4183801f09ae0f2436585c106e65ddc39096f928b201743ab8385015202945c98c8d28e228dc6258d0b1a9e2ccc12d85b91152084415e86c106be0d74416807b0c6e005c16e86351006549c7af8993057d029638281230efe049c57e8b2f15c62c6417c8211076a1b040528354824f1c149c888eb11ca229c33481271172267c613899b1886153c1a088ab0e8e195c32c81fc824f314452f41238e0a31ac582854f272223bc3cc85cd0113031c2cb8c7480d3007c02e800314be29545428a75151a0c8c568401f87921b2c2e083732eee1bd437296f928b21e1c02e875728ee033409183e907c60fb417495c72f0e2b6cadd808912b60cdc1a7800325164eb4a8884fb003e094ca368069150a0bf45464123819a51dc1b989532f32021c1218b4324f62b6c1f295710152000c52a8aab0a9e203a080c0cd25ee5f2c21f83ed01122b6a042c3a9287250049ca836924b501ee4b188ae80bb0dcc03d817702021c1436583c32b3a) (q (ReplayFast.packedGroup 6 0x5414739804d088602744298851108e103424084ff292e390c743823b127900160158db72b76001428c80268057068c0cf8d97000239bc0198e79089a37e403180c5108e1f6c615805100bd0016add8df9000a037c0708e431cea11640454005ab7614e429d8df900c6358430085fb10be0c1c00d80050056386c18f8e55046a1f840dd403382be5ab428c8535004f39cc0008e6f088617f404e88431bf2018c0cf82d71b2d003e2f68e7e8003009c72180011cea038c0318033031a067c0d081a31bf2365c735800f0572331c0204033800239d40138e430bfe042c0d08abf033e541473585191b2e39cc15c96bd0f760102000c001031a37e2000c0330b86000473c815f2efd00ce04f80191ce6009c72180df000239e40af806300a206e43ec88512d5a17fc2fe8519085900664bb8e7e8003117c0258001007200dc6db8d7702b203c400b400180023a1c22a80271c8608ec025818d1bf2037c22f8063010a39cc25d8e830b8e006428c813d002e03c40758d771b2e0a4444080c08033018cadd84bf1b6e365c0288047267900060c68df9004e390c6b08043000238c400c8e730066021411c82331caa386c0e687a9126a0252019cd610bfa00e401d8a2900aa36dc70d863f0066040c8e34085809a037c03185ff0bfa4bfc3c987df10a210a428c95bb1b6e020e02889d880ab00ec01b8e1b13c235da00cc3f7097a126c00c4001845a0002021c0271c8606346fc80df00c6358403684471ce60fdc25d84bd09363a0c2e380191c62010c02a4019ab16074c25b801880ab18042fe80548097009c721818d1bf2037c03186010bfa020c043822900963a1c08c8e310002111c73984bb1d06171c0dd87d90fde015610a82b3056a39ac0d58d96809708a406f80630c0217ec22a80011c62090c11f8e551c36032c45b88550fce1f740f4811d036d000606f80630c0217f40008d97035a06ac7418e6b0b8e0acc10a8043ae9a06ea000c04b0c0217f415a82150fde1fcc3c987b50002030a013c6010bfa009c22f80f7008639540518df902b6206402a8a1f04523a1c71880851cf2032c45a87ef042e0d140cb8e6a810b0214adf40a38146029c55f8e78814f009c0d88e7f0a92126400389828147009c0218e5508be021473c80a70b8639fc24c8982810b03dc0af808500aa287c11482471d0e38c40518e1a8087093402140a7804e14640d880a701821154743813d00a903062a4806301fe02f60038e7e814f1524013845f011603ec28c8063110621ec43f87ed113221443ee80cb1d0e029c03381bc814f36dc07d81b1004e17fc2fe80bd0852019406c8e7301ba35dc1fb89e11c35022e28c80f700c605640538055002e287c72a8e870452091c7188e1b014639e43a084550116032a04fd6631b6d01460bf8d772c8239fa013c0271bf2014404f8519018203eeb318db702fe35dc73f80ef12e503066fc8e751cf2172c22880e1017b39e46fc80631cfe001c2fc409f8216067c6cb80472b7636dc01c80271bf239d40288e790b96114407083e91caa018c04f87dd0372000c3de818a813f018c6b090a50f423a1c11a822f1c36027c718405f8162269a028c0271bf20fa472a8e7502be118402f8e87049e2cf40288d9701de35dc2b585ff0a3214d47398a190f765af202fc15f01c2018c30085ff047a114c02f8e1b048e005c4b380ef1b2e35dc02380370c32024405e80fb0f19017e11e803b017a2afa013c3e91caa17f42fd81091cf2118403d802701823a1c02f82471c62386c05195bb032e06546db8e6b1b2e0c4415d8e24814700ec2fe85fb014602f40e48858821303cc0ad83e91caa39d403184510212287c00b8e310452093c123804b1d0e386c065803b117a01bc06b81951b2d04262ff846308ae3a1c73980cb116a214499481991d05010e22f80f70085040622680c481bb18042fd831103d1032e2fe85fb0e8208f422a8660818b17fc2fd850d081d03061208026817b14d4739804d00c6028c2248bbc814717fc2fe85190a6a39cc2248428814308b41188e4300f63a1a031c0a11bf2051c6ea814d1b6e054c72a81551cf2050c6b08062814306346ea8145013359946db40898146122a030c16f00c101163c489a7008a02f435a878909020e841df805b06e602840658089018a09ea044c5510e121c8c04c8a0b140e2df436180890eed02662a887090e461d3c27a898f09ee030404c8c9b05e60d5c43688d72956144c14e811502360cdc4be40cb877e33247b19241197e031606283c102de000c9f4817300e21e7a062c3c102de018400187392a1211e2022c0bd0f12120402d8a9f06e62a8455a891712261c8c2a887090b3213d402280c0817b1e2406283a1077e016c2c589a706e6032c0018aa1156a037405e8a8481bb2a8455a8943153103163c483a6817f194c64140459936011404c40bd8e121cbc3a7898f067e13da044d5a511f21494044406b8b360d04a60930a809f1e1c569804f0bca49a2027cab50f122b4455084f500d60f041b9872315421c242b18561150a013c52f88a325ea2bc447b82f30f2a51f4a278a548177169c034404f809e4b4a034c43d00d102160af80848167175c2f485ed0bca02c200ac015016502d600a8940816300540624007802a001a030c01500c102b600a8110815300540b34029802a00a2053c0152579) (ReplayFast.packedGroup 6 0x32ca008c5990209003e317802e800f1d444c74005800a0e441c68b32800b2c141cc8c8c8003003c0088d97000a39cc0008dd5000e36dc2ff85fd09823a0c291842d10b61f4c4654011802635dc0008dd5000e36dc07e80110092005a002c0051cde0064007401781a202440204013800a39bc0078505005a003c002852d1cdd001e003816501aa003a003c00f000a39bc0008dd500c639e40098e7f093225dcb1e8e730062111c01e954f10a237e443d80070b1603fc2bd80268027003c0008dd50a3a147c74184bb1ce500460028e6f001e00e46db803b1c3600dc6bb80111cf203c424e85fd1452117c0008dd500fa07ec66d92551ce600944cc8e870a3e39543a089f6802303c422f816503f6005a007c0051cde35842fe800f1cf211840088039145236dc0b280930e7615aa008ce75002237e4070800f1cf2001473780011baa018c2ff80331aee008474185c9002636dc07e817f03721f643ed87df10a21f243f388691302583c7398519005500860d38020806700840028e6f01ca25cc73f402b87ee5b0c24093512ea201b474395132daa00ca010ce75000237546cb80131b6e03f401080911aee39fc0078e791cea001473780011baa129c4b996c31ce600ac29185191d0617544144013801e5a6c73c4011800a39bc0078e7908c2004428c952b0bbe063c0894011800237540028e6f2cca36dc07e80391cea012430085ff11961f2c3e7878f002200ac73995292d861ac400996f5000a39bc0078e792cca36dc01c84611cea00046ea804900c601fc0c782291b2e035c97f4013800a39bc0008dd51cea003c73c96651b6e00ac73996c309020fdc46587cb265a1f443f686010bf601b42298e8700f6544c7218e1b03ce004c13884c31aed00ae2ff85fd185d004601f818f1b2d003e0088df91cea003c04c402181ae00046ea80490081003e0008dd5009200e407e800f1d0600ac0108d9701ae010401f8e7e808318042ff8106807f0014737808f01225b646bb402b801e3a0c0008dd501fa00e422880051cde012430085ff0bfa232c1b387cb1ce61e3c0478e7f2db235dc048802a801f00046ea80fd08a214742e2893900f2003c26240218002375428f84c71ce5004673a80110a92008201ec5ff0bfa147c2144021836202f2008c5cb134d00162ff85fb000a004473c844d020210342078db7090239fc0108e75090a35dc5638df9000e172c2628d34804300140088e79020236dc01081610bf617fc2268e7f081a1204003895a804f171c7414021800a004473c81012a0236da008c0050bfe17ec0088e7508ca00846fc85f1004e1034240863c804f004473a8465004237e40b480f5002e08a4b4d8db7089e110c0138e871ce61fc4054827f0fce00ce72a80dd1c3500860088e750042178c73f4021802239d423280211caa05ac2b740219cfe17fc2fd8005006635dc0108481081a110c73980111cea5a6c6db80011baa03f401f402181b2004473a80011baa5a6c6db80fd007a00842218e73007f12fc6cb929d0c4d00ce00896411ce9008602880011baa01240318b7f09fe390a008c5ff0bf60014225840d090a35dc24080112da237e2008c5ff0bf60014225840d090a35dcb4d8db71cfe00f424080011baa03f402486010bfe5aac6cb8011016e023c3c787b3184900462f29690800b213442288470fee4cd43ed80051bf20044220806d00ce1134225844f1cf239d474380831b6e008407580f11b2e5acc6bb40218002375430085fd02ca01dc4b08e550c8e38c2008c0111cf20084b4d8db6804300f442080111cf221143e488510002375402480630c0217fc2fe80fd0f1a232c28c802100de010c0198d971c8602446bb80ef007e395402e845b008100fe0008dd5046a08bc01f8e1b1c6226a47354021800a37e442087c7109a1fb40008dd500ca037c06c80e11c8635dc73a8051015a008472a83071cfe037425080b91c35010e0008dd511961464024806300de00cc7218043034a39aa021c0e90002375450980fd02620d4472a8e31058a22c45f28e87046e386a019c23904763954b6a8e86802300146fc88410f8e00046ea8063002236dc07e80f90a1a047408f40118bfa00046ea884510a2010c739803d108200146fc87c9266a213444c87ed0092018ca80808102c639540658e87006601bc11a822f0472386c7188e43039a190402b82c3055e0b147358d970262004406140438a3e30b2019c6010bf6019406f80d91c8635dc25a871d04e2079c70d402b898e365a002c005005639e42868098805721343fb802710921eac4208845007a00046ea804900c618042ff802b1cea00cc06780f301ce03b40378e431b2e35dc0508239046602bc0488e311caa386c138878d024203f46db4033805639d40b4884d0fee009c4228851007a17fc2fe80330083109c7394033908221340008dd50092018c2fe85fb08b61054114806f01ae038c6cb8e43167a287c02e82471d0e38c472a81c91c3500ae0b484650be215ba013c0011baa17f4226844b089e110c73c8e751d0e39cc0b480f5023202a413f8e311caa08ac70d400590821f1c0008dd52cca36dc106811d173900060c6800103463a0a000c001000a170c6fc85c90b8e39d473c846513810006b318db7000a170c6fc80011cde17fc2fe85fb0a3204fc09e81a31d0617242e38e751cf2))) (q (ReplayFast.packedGroup 5 0xe443bc800901b500161b987870cba1c8c0068021000e1c3c00e801519120c7435f802b004e2c1400286ab278e0eec5ae8009aeb2008c02c4007801e002401985bb000d002600487710031003e004804100ae00bc01c83c1079200c4008803280131e1c01983730096003c1d9803f0f0e00cc0048029000600e4b3d83bb006d003e00385a701663334004c0570012010c01d4009800e00842ca878700660dcc00b80090dea1cec01c804b005a0f041e5803f28fa00dc00183bb0422261c1ce93e1001e1944022816f2b6228ec0448173084201c479894a70559002600383730f0e00cc0108039009600541e0802d079602d401b803d25ea4ce400440078072001c01dc01f0065001e01d8057005e01440208007006e0eec3a4888f118d001e003943100a901463b885c300a1015e0bb800680ab000c01f4051808e00fa003c01f000e0dca015cc3d28f2335a014c385007200fc001839d075200ac0148030804b170c0128046809b170c00c4027956650e44fd8b5c800f001c0134017800e005a025c007065901260038096808f001c0644045800e5b92002c0070009010e0038bde8083001c69b403f800e2b4201ec00717ed00ee0038d0a8073001c6254037800e2e4a019c0071ab500c60038c8c805f001c693402d800e353a015c0071665005600a80bb25da521c09e80b1048a0232003c789000d00a61db8faf24ce2222013c32d1ab5009605992688037007c00cc78b000f001c0018026800f00940158373134e001c013802d098a006401787090756006c603803118d6159427985b7247648343b5803300522d7436192f52b4a23e40c097c680671c243b89561014a01ac47c88f3017d00c601587710aaa55841b984c50056009c293801b0e461afc98595a511f206c445392bb0ca202fca1c86af0b6e5594ba981150cbd00be01380070032031a014c0ab0f8610e403940198056149c01689a70032166c1b9802b003a1c8c3b88c0d184e1554ab086bf04ce30f4357802905c22d3c96c88f911ee3d7493286a480330dcc015801d0a4e00b44d383070e461dc4606899f133611ec2db802f126e4c2c3bb949301b6062435e83b311b603342aa801904d100be26288f911fa229c3cc92bb063217342e78453047a13640d9966e800f00ac3b8803506e600ac4d383ab0ee2131400687090e46166400384f509ee0bcc64d8357066e21b4b9a402d8ee200d2013c02b0ee2009a015c05b0f0a1972010c1c30042000c00f878b004f319c012c177008900862de83eb07ca06340e181bf2cca0cdc37a86ff1806150200cc30b09a9005e059878a802b10f403492a08027005408b4005800a) (q (ReplayFast.packedGroup 3 0x33741dd821107324642006c01f0002339a004c0011541001600f80350003007c026854500021e1c633878715a605dc55a83730386001c387804906f216a40278a8500264ea400a809b15920f2c45192f280031514003870f0f0e000c023800b004a00144d7839d07820becb6395b10706014c03080750f2e089c12986970e42076c00480011a52354459a8b950bfa1b046108cb5086e4e22000c00700020e645918ae30b62143a000c0070e1e1d34a3d800111ca02cc9239201232e4bd41a68b7d09ea1e92004c007189a2bf45a789570d560e6406993c701662c7a002c00306e61e1c012800b000e003432e8005180e) (ReplayFast.packedGroup 1 0xc0008c1a8007001400f801b0b86000400380090016000c023800d0782070ca1889af073a00545b78b1117c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36715 : (runProg 6 (evenMask 217) (s36715,get4 s36715 0) p36715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6551 := (m.poolC false [29, 43] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h46 h56 h64 h77 h78 h79 h91 h96 h103 h106 h120 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36715 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3539,Z7084,(R u1 Z4 1)⟩,⟨Z911,Z4626,(R Z7737 u46 46),Z911⟩,⟨Z1706,(R Z5423 u91 91),Z1706,Z1706⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z168 68),Z3729,Z7202,(R u68 Z168 68)⟩,⟨Z1100,(R (R Z4805 u78 78) u91 91),Z1100,Z1100⟩,⟨Z1924,Z5571,Z1924,Z1924⟩,⟨(R u53 Z2731 53),(R Z6554 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3978 u78 78),Z7434,(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R Z5105 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),(R Z5804 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z6752,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z664,(R Z4302 u124 124),Z7558,Z664⟩,⟨(R u77 Z1485 77),(R (R Z5294 u56 56) u120 120),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2342,Z6010,Z2342,Z2342⟩,⟨Z3263,Z6896,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3583,Z7108,(R u65 Z21 65)⟩,⟨Z966,(R (R Z4679 u56 56) u120 120),Z7798,Z966⟩,⟨Z1765,(R (R Z5472 u91 91) u106 106),Z1765,Z1765⟩,⟨Z2602,Z6370,Z2602,Z2602⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3763,Z7248,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1122,(R (R (R (R Z4864 u56 56) u78 78) u106 106) u120 120),Z1122,Z1122⟩,⟨Z1965,Z5675,Z1965,Z1965⟩,⟨Z2753,(R Z6614 u46 46),Z2753,Z2753⟩⟩,⟨⟨Z464,(R Z4042 u78 78),Z7451,Z464⟩,⟨Z1322,Z5167,Z1322,Z1322⟩,⟨Z2204,(R Z5829 u124 124),Z2204,Z2204⟩,⟨Z2999,Z6790,Z2999,Z2999⟩⟩,⟨⟨(R u79 (R u77 Z743 77) 79),(R (R (R Z4356 u56 56) u91 91) u120 120),(R Z7601 u46 46),(R u79 (R u77 Z743 77) 79)⟩,⟨(R u96 Z1530 96),(R Z5321 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2428,Z6082,Z2428,Z2428⟩,⟨Z3353,Z6949,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7135,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z4719 u56 56) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5498 u91 91),Z1818,Z1818⟩,⟨Z2649,Z6450,Z2649,Z2649⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3801,(R Z7279 u46 46),(R (R Z303 u15 15) u39 39)⟩,⟨Z1158,(R Z4888 u78 78),Z1158,Z1158⟩,⟨(R u103 Z2012 103),(R (R Z5758 u106 106) u124 124),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2819 53),Z6677,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4178 u124 124),Z7471,(R Z543 u91 91)⟩,⟨Z1343,(R (R Z5204 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2238,Z5855,Z2238,Z2238⟩,⟨Z3072,Z6829,Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4418,Z7647,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R Z5376 u106 106),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u103 (R u79 Z2447 79) 103),Z6146,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,⟨Z3415,(R Z6997 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3675,Z7164,(R u4 Z149 4)⟩,⟨(R u117 Z1056 117),(R (R Z4781 u78 78) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),(R Z5544 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2690,Z6514,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z352 4),Z3866,Z7413,(R u4 Z352 4)⟩,⟨(R Z1205 u56 56),Z5065,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2056 u56 56),(R Z5781 u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2928 57),Z6726,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4242 u124 124),Z7509,(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),Z5233,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2273,Z5914,Z2273,Z2273⟩,⟨(R Z3180 u64 64),Z6854,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z879,(R Z4586 u106 106),Z7692,Z879⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5401,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u128 Z2488 128),Z6214,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3473,Z7050,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7089,(R u1 Z8 1)⟩,⟨Z916,(R (R Z4634 u56 56) u120 120),Z7756,Z916⟩,⟨Z1729,(R (R Z5428 u91 91) u124 124),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6330,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3735,Z7219,(R u68 Z172 68)⟩,⟨Z1105,(R (R Z4812 u78 78) u91 91),Z1105,Z1105⟩,⟨(R Z1948 u46 46),(R (R Z5577 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2737 117),Z6562,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4016 u78 78),Z7438,(R u65 Z422 65)⟩,⟨Z1289,Z5113,Z1289,Z1289⟩,⟨Z2140,(R (R (R Z5811 u56 56) u120 120) u124 124),Z2140,Z2140⟩,⟨(R u57 Z2949 57),(R Z6760 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z676 u13 13) u46 46),Z4311,Z7576,(R (R Z676 u13 13) u46 46)⟩,⟨Z1506,Z5302,Z1506,Z1506⟩,⟨Z2388,Z6030,Z2388,Z2388⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6911,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z7120,(R u65 Z28 65)⟩,⟨Z970,(R (R Z4693 u56 56) u120 120),Z7805,Z970⟩,⟨Z1789,(R (R Z5478 u91 91) u124 124),Z1789,Z1789⟩,⟨Z2609,Z6390,Z2609,Z2609⟩⟩,⟨⟨Z248,Z3780,Z7252,Z248⟩,⟨Z1126,(R Z4870 u78 78),Z1126,Z1126⟩,⟨Z1970,(R (R Z5683 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u53 Z2761 53),Z6634,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4122,Z7456,(R Z490 u106 106)⟩,⟨Z1328,Z5176,Z1328,Z1328⟩,⟨Z2213,(R (R Z5834 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u57 Z3003 57),Z6800,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 (R u77 Z747 77) 79),(R Z4368 u91 91),Z7620,(R u79 (R u77 Z747 77) 79)⟩,⟨(R u96 Z1537 96),(R Z5326 u91 91),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u79 Z2434 79),Z6102,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3373,Z6963,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3635,Z7143,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4728 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R (R (R (R Z5503 u56 56) u91 91) u120 120) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2661,Z6462,Z2661,Z2661⟩⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z3830,Z7398,(R u103 (R u79 Z316 79) 103)⟩,⟨Z1165,(R (R (R Z4894 u56 56) u78 78) u120 120),Z1165,Z1165⟩,⟨(R u103 Z2022 103),(R (R (R Z5764 u56 56) u106 106) u120 120),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2845 117),(R Z6690 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4195 u91 91),Z7476,(R u4 Z554 4)⟩,⟨Z1348,(R (R Z5212 u91 91) u106 106),Z1348,Z1348⟩,⟨Z2242,(R (R Z5859 u56 56) u120 120),Z2242,Z2242⟩,⟨Z3076,(R Z6835 u46 46),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z814 1),(R Z4502 u124 124),Z7661,(R u1 Z814 1)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R Z5381 u106 106),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨Z2463,Z6162,Z2463,Z2463⟩,⟨Z3422,(R Z7018 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3692,Z7188,(R u4 Z155 4)⟩,⟨(R u117 Z1064 117),(R Z4785 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5551,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6526,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,Z7420,(R u68 Z366 68)⟩,⟨(R u96 Z1213 96),Z5074,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u103 Z2065 103),(R (R Z5786 u106 106) u124 124),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u121 Z2932 121),Z6734,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4251,Z7516,(R u68 Z590 68)⟩,⟨(R u96 Z1431 96),Z5256,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5962,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u128 Z3196 128),(R Z6865 u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z888,Z4596,Z7699,Z888⟩,⟨(R u128 (R u96 Z1650 96) 128),(R Z5405 u124 124),(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u128 Z2494 128),Z6224,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z7095,(R u1 Z12 1)⟩,⟨Z935,Z4648,(R Z7764 u46 46),Z935⟩,⟨Z1738,(R Z5453 u91 91),Z1738,Z1738⟩,⟨Z2581,Z6338,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3741,Z7224,(R u1 Z176 1)⟩,⟨Z1113,(R Z4824 u78 78),Z1113,Z1113⟩,⟨Z1954,(R Z5584 u124 124),Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z6582,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4032 u78 78),Z7442,(R u77 (R u65 Z430 65) 77)⟩,⟨Z1302,(R (R (R Z5153 u56 56) u106 106) u120 120),Z1302,Z1302⟩,⟨(R Z2158 u46 46),(R (R Z5819 u56 56) u120 120),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2953 57),Z6781,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u79 (R u77 Z734 77) 79),(R (R Z4332 u91 91) u106 106),Z7588,(R u79 (R u77 Z734 77) 79)⟩,⟨Z1510,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1510,Z1510⟩,⟨(R (R Z2399 u78 78) u106 106),Z6050,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3321,Z6934,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7125,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4708,Z7815,(R u4 Z980 4)⟩,⟨Z1794,(R (R (R Z5484 u56 56) u91 91) u120 120),Z1794,Z1794⟩,⟨Z2623,Z6409,Z2623,Z2623⟩⟩,⟨⟨Z254,Z3787,Z7259,Z254⟩,⟨Z1130,(R Z4875 u78 78),Z1130,Z1130⟩,⟨Z1974,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1974,Z1974⟩,⟨(R u117 Z2785 117),Z6653,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z514 u15 15),Z4142,Z7462,(R Z514 u15 15)⟩,⟨Z1334,(R (R (R Z5187 u56 56) u120 120) u124 124),Z1334,Z1334⟩,⟨Z2220,(R (R Z5839 u56 56) u120 120),Z2220,Z2220⟩,⟨(R u57 Z3013 57),Z6809,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4392,Z7635,Z758⟩,⟨(R Z1551 u78 78),(R (R Z5336 u56 56) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2439,Z6118,Z2439,Z2439⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,Z7149,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4761 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R (R Z5507 u91 91) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2666,(R Z6478 u46 46),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z335 4),Z3840,Z7402,(R u4 Z335 4)⟩,⟨Z1177,(R (R (R Z4899 u56 56) u78 78) u120 120),Z1177,Z1177⟩,⟨(R u103 Z2027 103),(R Z5768 u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2914 57),Z6716,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4222,Z7481,(R u4 Z561 4)⟩,⟨Z1358,(R (R Z5219 u91 91) u124 124),Z1358,Z1358⟩,⟨Z2254,(R (R Z5865 u56 56) u120 120),Z2254,Z2254⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6843,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4563 u106 106),(R Z7674 u46 46),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5387 u124 124),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6186,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3428,Z7038,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3710,Z7192,(R u68 Z160 68)⟩,⟨Z1076,(R Z4793 u78 78),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5558,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R (R Z2718 u120 120) u124 124),Z6538,(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3879,Z7425,(R u68 Z373 68)⟩,⟨(R Z1231 u120 120),Z5081,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2083,(R (R Z5792 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z6738,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u79 (R u77 Z638 77) 79),(R Z4274 u106 106),Z7520,(R u79 (R u77 Z638 77) 79)⟩,⟨Z1469,(R Z5275 u106 106),Z1469,Z1469⟩,⟨Z2295,Z5982,Z2295,Z2295⟩,⟨Z3211,Z6876,Z3211,Z3211⟩⟩,⟨⟨Z894,(R (R Z4606 u56 56) u120 120),Z7709,Z894⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨Z2498,Z6298,Z2498,Z2498⟩,⟨Z3500,Z7074,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,Z7101,(R u1 Z16 1)⟩,⟨Z942,(R Z4662 u124 124),Z7785,Z942⟩,⟨Z1761,(R (R Z5468 u91 91) u106 106),Z1761,Z1761⟩,⟨Z2598,Z6358,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z208 65),Z3756,Z7235,(R u65 Z208 65)⟩,⟨Z1118,(R (R (R Z4845 u56 56) u78 78) u120 120),Z1118,Z1118⟩,⟨Z1961,(R Z5667 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z6594,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z453,(R (R (R Z4036 u56 56) u78 78) u120 120),Z7447,Z453⟩,⟨Z1312,(R (R Z5161 u56 56) u120 120),Z1312,Z1312⟩,⟨Z2189,(R Z5825 u124 124),Z2189,Z2189⟩,⟨(R u121 Z2977 121),Z6786,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4350 u91 91),Z7594,(R u79 Z738 79)⟩,⟨Z1520,(R Z5311 u124 124),Z1520,Z1520⟩,⟨Z2404,Z6062,Z2404,Z2404⟩,⟨Z3337,Z6941,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3603,Z7131,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z4714 u56 56) u120 120),(R Z7837 u46 46),(R u4 Z987 4)⟩,⟨(R u103 Z1803 103),(R Z5493 u91 91),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3795,Z7269,Z277⟩,⟨Z1137,(R Z4882 u78 78),Z1137,Z1137⟩,⟨(R u103 Z2007 103),(R Z5753 u106 106),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2789 117),Z6662,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4173 u56 56) u120 120),Z7466,(R Z519 u15 15)⟩,⟨Z1338,Z5192,Z1338,Z1338⟩,⟨Z2230,(R (R Z5849 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z6823,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4407 u56 56) u120 120),Z7643,(R Z780 u15 15)⟩,⟨Z1568,Z5356,Z1568,Z1568⟩,⟨(R u79 Z2443 79),Z6130,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3388,Z6992,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3649,Z7158,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4766 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),Z5530,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2675,Z6501,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z345 4),Z3859,(R Z7407 u46 46),(R u4 Z345 4)⟩,⟨Z1181,(R Z4903 u78 78),Z1181,Z1181⟩,⟨Z2045,(R (R Z5776 u106 106) u124 124),Z2045,Z2045⟩,⟨(R u57 Z2921 57),Z6720,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4234,Z7501,(R u68 Z574 68)⟩,⟨Z1396,Z5228,Z1396,Z1396⟩,⟨Z2264,(R (R (R Z5870 u56 56) u120 120) u124 124),Z2264,Z2264⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6850,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z859,(R (R Z4578 u106 106) u124 124),Z7679,Z859⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5391,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2484,Z6196,Z2484,Z2484⟩,⟨Z3469,Z7045,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3719,Z7196,(R u68 Z164 68)⟩,⟨Z1093,(R Z4797 u78 78),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5564,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2725 53),Z6549,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3883,Z7429,Z384⟩,⟨(R u57 Z1248 57),Z5087,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z5796,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2940 121),(R Z6744 u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 Z644 77),(R (R Z4297 u56 56) u120 120),Z7526,(R u77 Z644 77)⟩,⟨(R Z1473 u13 13),Z5283,(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨(R (R Z2320 u13 13) u46 46),Z5990,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨(R Z3233 u64 64),Z6888,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z901,(R Z4612 u124 124),(R Z7723 u46 46),Z901⟩,⟨(R u65 Z1692 65),(R (R Z5414 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6309,Z2507,Z2507⟩,⟨Z3527,(R Z7078 u46 46),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,Z7085,(R u1 Z5 1)⟩,⟨Z913,Z4628,Z7739,Z913⟩,⟨Z1712,(R Z5424 u91 91),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z169 68),Z3730,Z7212,(R u68 Z169 68)⟩,⟨Z1101,(R (R Z4806 u78 78) u91 91),Z1101,Z1101⟩,⟨Z1928,(R (R Z5573 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u53 Z2732 53),Z6557,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3987 u78 78),Z7435,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5107,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R (R Z5807 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,Z6753,Z2946,Z2946⟩⟩,⟨⟨Z666,Z4306,Z7567,Z666⟩,⟨Z1495,Z5297,Z1495,Z1495⟩,⟨Z2376,(R Z6014 u46 46),Z2376,Z2376⟩,⟨(R u128 Z3293 128),(R Z6897 u46 46),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3585,Z7112,(R u65 Z22 65)⟩,⟨(R Z967 u91 91),(R Z4682 u124 124),(R Z7799 u46 46),(R Z967 u91 91)⟩,⟨Z1773,(R Z5473 u91 91),Z1773,Z1773⟩,⟨Z2606,Z6378,Z2606,Z2606⟩⟩,⟨⟨Z228,Z3775,Z7249,Z228⟩,⟨Z1123,(R (R Z4867 u78 78) u106 106),Z1123,Z1123⟩,⟨Z1966,(R (R Z5676 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u53 Z2758 53),Z6618,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z466,(R Z4044 u78 78),Z7453,Z466⟩,⟨Z1325,(R (R Z5168 u56 56) u120 120),Z1325,Z1325⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨(R u57 Z3000 57),Z6791,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 (R u77 Z744 77) 79),(R (R Z4358 u91 91) u124 124),Z7603,(R u79 (R u77 Z744 77) 79)⟩,⟨Z1531,(R Z5322 u91 91),Z1531,Z1531⟩,⟨(R u103 Z2429 103),(R Z6086 u46 46),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3355,Z6952,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3620,Z7139,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4720 u56 56) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5499 u56 56) u91 91) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2658,Z6453,Z2658,Z2658⟩⟩,⟨⟨(R Z304 u39 39),Z3806,Z7280,(R Z304 u39 39)⟩,⟨Z1160,(R (R (R Z4890 u56 56) u78 78) u120 120),Z1160,Z1160⟩,⟨(R u103 Z2013 103),(R Z5759 u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2821 53),Z6678,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z546,Z4186,Z7472,Z546⟩,⟨Z1344,Z5207,Z1344,Z1344⟩,⟨Z2239,Z5856,Z2239,Z2239⟩,⟨(R Z3073 u64 64),Z6830,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4490,(R Z7648 u46 46),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1583 96),(R (R (R Z5378 u56 56) u106 106) u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨Z3417,Z6998,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3677,(R Z7167 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1058 117),(R Z4782 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5547 u56 56) u106 106) u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2692 u56 56),(R Z6517 u46 46),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3868,Z7417,(R u4 Z353 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5069 u56 56) u120 120),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u103 Z2058 103),(R (R (R (R Z5783 u56 56) u106 106) u120 120) u124 124),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u57 Z2929 57),(R Z6727 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4244 u124 124),Z7510,(R u68 Z586 68)⟩,⟨Z1418,Z5234,Z1418,Z1418⟩,⟨Z2275,Z5923,Z2275,Z2275⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6859 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z882,(R Z4588 u106 106),(R Z7693 u46 46),Z882⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5402,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2491,(R Z6218 u46 46),Z2491,Z2491⟩,⟨Z3475,Z7051,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7090,(R u1 Z9 1)⟩,⟨Z917,(R (R Z4635 u56 56) u120 120),(R Z7759 u46 46),Z917⟩,⟨Z1734,(R Z5445 u91 91),Z1734,Z1734⟩,⟨Z2560,(R Z6333 u46 46),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3737,Z7220,(R u68 Z173 68)⟩,⟨Z1107,(R Z4817 u78 78),Z1107,Z1107⟩,⟨(R Z1949 u46 46),(R (R (R Z5581 u56 56) u120 120) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2738 117),Z6570,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4023 u78 78),Z7439,(R u77 (R u65 Z424 65) 77)⟩,⟨Z1291,Z5114,Z1291,Z1291⟩,⟨Z2145,(R (R Z5812 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u57 Z2950 57),Z6761,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z677 u13 13) u46 46),(R Z4314 u91 91),Z7578,(R (R Z677 u13 13) u46 46)⟩,⟨Z1507,(R (R Z5303 u56 56) u120 120),Z1507,Z1507⟩,⟨(R (R Z2396 u78 78) u106 106),Z6034,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6914,(R u128 (R (R Z3311 u120 120) u124 124) 128),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,Z7122,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R (R Z4694 u56 56) u120 120),Z7806,(R u4 Z973 4)⟩,⟨(R Z1790 u39 39),(R Z5479 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2610,Z6394,Z2610,Z2610⟩⟩,⟨⟨Z249,Z3782,(R Z7253 u46 46),Z249⟩,⟨Z1127,(R (R (R Z4872 u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1971,(R (R Z5689 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u53 Z2762 53),(R Z6638 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4126,(R Z7457 u46 46),(R (R Z491 u78 78) u106 106)⟩,⟨Z1329,(R (R Z5179 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2215,(R Z5835 u124 124),Z2215,Z2215⟩,⟨(R u57 Z3010 57),Z6801,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4382 u106 106),(R Z7623 u46 46),(R u79 Z748 79)⟩,⟨(R u96 Z1539 96),(R Z5330 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u103 (R u79 Z2436 79) 103),Z6110,(R u103 (R u79 Z2436 79) 103),(R u103 (R u79 Z2436 79) 103)⟩,⟨Z3375,Z6964,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3637,Z7145,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),Z4730,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R (R (R Z5504 u56 56) u91 91) u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2662,Z6466,Z2662,Z2662⟩⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z3833,Z7399,(R u103 (R u79 Z322 79) 103)⟩,⟨Z1167,(R (R Z4895 u78 78) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2024 103),(R (R Z5765 u106 106) u124 124),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z6694 u46 46),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4198,Z7477,(R u4 Z555 4)⟩,⟨Z1349,(R Z5214 u91 91),Z1349,Z1349⟩,⟨Z2243,(R Z5861 u124 124),Z2243,Z2243⟩,⟨(R Z3078 u64 64),Z6839,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4556 u106 106),Z7665,(R u1 Z817 1)⟩,⟨(R u79 Z1593 79),Z5382,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,⟨Z3424,Z7020,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3696,Z7189,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),(R (R Z4789 u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1865,(R (R Z5555 u56 56) u120 120),Z1865,Z1865⟩,⟨(R Z2715 u120 120),Z6533,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3876,Z7421,(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),Z5076,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2067,(R (R Z5787 u106 106) u124 124),Z2067,Z2067⟩,⟨(R u121 Z2933 121),Z6735,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4252,Z7517,(R u68 Z592 68)⟩,⟨(R u96 Z1432 96),(R Z5268 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2292 u106 106) u124 124),Z5970,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u128 Z3198 128),Z6869,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z890,Z4600,(R Z7701 u46 46),Z890⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5407,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2495,Z6226,Z2495,Z2495⟩,⟨Z3493,Z7071,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3566,Z7096,(R u1 Z13 1)⟩,⟨Z938,(R (R Z4657 u56 56) u120 120),Z7770,Z938⟩,⟨Z1744,(R (R Z5464 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2582,Z6342,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3750,Z7225,(R u65 Z202 65)⟩,⟨Z1114,(R Z4825 u78 78),Z1114,Z1114⟩,⟨Z1955,(R Z5585 u124 124),Z1955,Z1955⟩,⟨(R u117 Z2743 117),(R Z6585 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z4033 u56 56) u78 78) u120 120),Z7444,(R u77 (R u65 Z431 65) 77)⟩,⟨Z1305,(R (R Z5154 u106 106) u124 124),Z1305,Z1305⟩,⟨(R Z2159 u46 46),Z5821,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2954 57),Z6782,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 (R u77 Z735 77) 79),(R Z4334 u91 91),Z7591,(R u79 (R u77 Z735 77) 79)⟩,⟨Z1517,(R (R Z5308 u56 56) u120 120),Z1517,Z1517⟩,⟨(R (R Z2400 u78 78) u106 106),Z6054,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3325,Z6935,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3599,Z7126,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z7833 u46 46),(R u4 Z982 4)⟩,⟨(R u103 Z1796 103),(R Z5486 u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2634,Z6410,Z2634,Z2634⟩⟩,⟨⟨Z264,Z3789,Z7262,Z264⟩,⟨Z1134,(R Z4876 u78 78),Z1134,Z1134⟩,⟨Z1975,(R (R Z5703 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u117 Z2786 117),Z6654,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4150 u106 106),Z7463,(R Z515 u15 15)⟩,⟨Z1335,(R (R Z5188 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2223,(R (R Z5843 u56 56) u120 120),Z2223,Z2223⟩,⟨(R u57 Z3014 57),(R Z6814 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z771,Z4398,Z7637,Z771⟩,⟨Z1553,(R Z5337 u124 124),Z1553,Z1553⟩,⟨(R u79 Z2440 79),Z6122,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3384,Z6977,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,Z7150,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,(R Z4763 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1837 4),(R Z5508 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z6486,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z339 4),Z3841,Z7404,(R u4 Z339 4)⟩,⟨Z1178,(R (R (R Z4900 u56 56) u78 78) u120 120),Z1178,Z1178⟩,⟨(R u103 Z2028 103),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2917 57),Z6717,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4223,(R Z7483 u46 46),(R u4 Z563 4)⟩,⟨Z1363,(R Z5220 u91 91),Z1363,Z1363⟩,⟨Z2256,(R Z5866 u124 124),Z2256,Z2256⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6844 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4566 u106 106),Z7675,(R u65 Z849 65)⟩,⟨(R u96 Z1637 96),Z5388,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6190,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3430,Z7041,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3713,Z7193,(R u68 Z161 68)⟩,⟨Z1087,(R Z4794 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z5559,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),Z6541,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,Z7426,(R u68 Z377 68)⟩,⟨Z1235,(R (R Z5084 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2086 57),(R Z5793 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z6739,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 (R u77 Z639 77) 79),Z4282,Z7522,(R u79 (R u77 Z639 77) 79)⟩,⟨(R Z1470 u13 13),Z5277,(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨(R Z2316 u46 46),Z5985,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3230,(R Z6878 u46 46),Z3230,Z3230⟩⟩,⟨⟨Z895,(R (R Z4607 u56 56) u120 120),Z7718,Z895⟩,⟨(R u1 Z1663 1),Z5411,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 Z2499 128),Z6302,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3501,Z7075,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3575,(R Z7103 u46 46),(R u1 Z17 1)⟩,⟨Z944,Z4674,(R Z7787 u46 46),Z944⟩,⟨(R Z1762 u106 106),(R (R (R (R Z5469 u56 56) u91 91) u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2599,Z6361,Z2599,Z2599⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3758,Z7238,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1119,(R (R Z4846 u78 78) u124 124),Z1119,Z1119⟩,⟨Z1962,(R (R (R Z5668 u56 56) u106 106) u120 120),Z1962,Z1962⟩,⟨(R u117 Z2748 117),Z6602,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z459,(R (R Z4038 u78 78) u124 124),Z7448,Z459⟩,⟨Z1313,Z5163,Z1313,Z1313⟩,⟨Z2194,Z5826,Z2194,Z2194⟩,⟨(R u121 Z2979 121),Z6787,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4353 u56 56) u91 91) u120 120),Z7595,(R u79 Z739 79)⟩,⟨(R Z1526 u32 32),Z5312,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2407,Z6070,Z2407,Z2407⟩,⟨Z3341,(R Z6942 u46 46),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3606,Z7132,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4715 u56 56) u120 120),(R Z7843 u46 46),(R u4 Z989 4)⟩,⟨Z1805,(R Z5494 u91 91),Z1805,Z1805⟩,⟨Z2646,Z6430,Z2646,Z2646⟩⟩,⟨⟨(R Z279 u78 78),Z3797,(R Z7274 u46 46),(R Z279 u78 78)⟩,⟨Z1146,(R Z4884 u78 78),Z1146,Z1146⟩,⟨(R u103 Z2008 103),(R Z5755 u106 106),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2805 u120 120),Z6666,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z523,(R (R Z4174 u56 56) u120 120),Z7468,Z523⟩,⟨Z1339,(R Z5193 u91 91),Z1339,Z1339⟩,⟨Z2235,(R Z5851 u124 124),Z2235,Z2235⟩,⟨(R u121 Z3039 121),Z6824,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4408 u56 56) u120 120),Z7644,(R (R Z783 u15 15) u32 32)⟩,⟨Z1571,(R (R Z5359 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u103 Z2444 103),Z6134,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3390,Z6994,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3651,(R Z7159 u46 46),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4775 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z5531,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2680,Z6502,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z346 4),Z3860,Z7408,(R u4 Z346 4)⟩,⟨Z1182,Z5057,Z1182,Z1182⟩,⟨(R Z2052 u39 39),(R Z5778 u106 106),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2922 57),Z6721,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4238 u56 56) u120 120),Z7502,(R u68 Z577 68)⟩,⟨Z1398,Z5229,Z1398,Z1398⟩,⟨Z2266,(R (R Z5871 u56 56) u120 120),Z2266,Z2266⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6851,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z864,(R (R Z4580 u106 106) u124 124),Z7688,Z864⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5393 u56 56) u120 120),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2485,Z6202,Z2485,Z2485⟩,⟨Z3470,Z7047,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3725,Z7197,(R u68 Z165 68)⟩,⟨Z1097,(R Z4798 u78 78),Z1097,Z1097⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5565,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2726 53),Z6550,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3884,(R Z7430 u46 46),Z387⟩,⟨(R u121 Z1268 121),(R Z5088 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),(R (R Z5798 u56 56) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6745,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u77 Z645 77),(R (R Z4298 u56 56) u120 120),Z7528,(R u77 Z645 77)⟩,⟨(R u77 Z1476 77),Z5287,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u77 Z2325 77),Z5998,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R Z3234 u64 64),Z6889,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z903,Z4614,Z7733,Z903⟩,⟨(R u65 Z1694 65),(R Z5416 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6310,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,Z7079,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,Z7087,(R u1 Z6 1)⟩,⟨Z914,Z4631,Z7754,Z914⟩,⟨Z1723,(R Z5425 u91 91),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3732,Z7216,(R u68 Z170 68)⟩,⟨Z1102,(R (R (R (R Z4809 u56 56) u78 78) u91 91) u120 120),Z1102,Z1102⟩,⟨Z1937,(R Z5574 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6558,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z3990 u78 78) u91 91),Z7436,(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1282 u91 91),(R (R Z5111 u56 56) u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),(R Z5808 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z6754,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z669,Z4309,Z7568,Z669⟩,⟨Z1500,(R (R Z5299 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2377,Z6018,Z2377,Z2377⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6904,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3586,(R Z7114 u46 46),(R u65 Z24 65)⟩,⟨(R Z968 u91 91),(R Z4683 u124 124),Z7801,(R Z968 u91 91)⟩,⟨(R Z1787 u39 39),(R Z5476 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2607,Z6381,Z2607,Z2607⟩⟩,⟨⟨Z242,Z3776,Z7250,Z242⟩,⟨Z1124,(R Z4868 u78 78),Z1124,Z1124⟩,⟨Z1967,Z5678,Z1967,Z1967⟩,⟨(R u53 Z2759 53),Z6622,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4046 u78 78),Z7454,(R Z487 u78 78)⟩,⟨Z1326,Z5171,Z1326,Z1326⟩,⟨Z2210,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2210,Z2210⟩,⟨(R u57 Z3001 57),Z6795,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u79 (R u77 Z745 77) 79),(R Z4362 u91 91),Z7609,(R u79 (R u77 Z745 77) 79)⟩,⟨Z1533,(R (R (R Z5323 u56 56) u91 91) u120 120),Z1533,Z1533⟩,⟨(R u79 Z2431 79),Z6090,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3357,Z6960,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,Z7140,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4722 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R (R Z5500 u91 91) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2659,Z6454,Z2659,Z2659⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3809,Z7284,(R (R Z306 u15 15) u39 39)⟩,⟨Z1161,(R (R Z4891 u78 78) u124 124),Z1161,Z1161⟩,⟨(R u103 Z2016 103),(R Z5760 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u117 Z2843 117),Z6681,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4193 u91 91),Z7474,(R u4 Z548 4)⟩,⟨Z1346,(R Z5208 u91 91),Z1346,Z1346⟩,⟨Z2240,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2240,Z2240⟩,⟨(R Z3074 u64 64),Z6831,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4497 u56 56) u120 120),Z7649,(R u96 Z804 96)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5379 u106 106) u124 124),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2459,(R Z6153 u46 46),Z2459,Z2459⟩,⟨Z3418,Z7009,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3690,(R Z7168 u46 46),(R u4 Z153 4)⟩,⟨(R u117 Z1059 117),(R Z4783 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),(R (R Z5548 u106 106) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2695,(R Z6518 u46 46),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z361 68),Z3873,Z7418,(R u68 Z361 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5072,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u103 Z2060 103),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2930 121),Z6731,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4249,Z7512,(R u68 Z587 68)⟩,⟨(R Z1419 u32 32),(R (R Z5254 u56 56) u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5954,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6863,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z885,Z4591,Z7694,Z885⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5403,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u128 Z2492 128),(R Z6220 u46 46),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3488,Z7068,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R Z7091 u46 46),(R u1 Z10 1)⟩,⟨Z922,(R (R Z4636 u56 56) u120 120),Z7760,Z922⟩,⟨Z1735,(R (R (R Z5450 u56 56) u91 91) u120 120),Z1735,Z1735⟩,⟨Z2576,(R Z6334 u46 46),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3738,Z7221,(R u68 Z174 68)⟩,⟨Z1108,(R (R (R Z4822 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨(R Z1950 u46 46),(R (R Z5582 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2740 117),Z6578,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4026 u78 78),(R Z7440 u46 46),(R u65 Z427 65)⟩,⟨Z1299,(R (R Z5134 u56 56) u120 120),Z1299,Z1299⟩,⟨Z2151,(R (R Z5813 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u57 Z2951 57),Z6762,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 (R u77 Z732 77) 79),(R Z4322 u91 91),Z7582,(R u79 (R u77 Z732 77) 79)⟩,⟨Z1508,Z5305,Z1508,Z1508⟩,⟨(R (R Z2397 u78 78) u106 106),Z6042,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3317,Z6932,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,Z7123,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),(R (R Z4696 u56 56) u120 120),Z7809,(R u4 Z976 4)⟩,⟨(R Z1791 u39 39),(R Z5481 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2611,Z6402,Z2611,Z2611⟩⟩,⟨⟨Z250,Z3784,Z7254,Z250⟩,⟨Z1128,(R (R Z4873 u78 78) u124 124),Z1128,Z1128⟩,⟨Z1972,(R (R Z5694 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u53 Z2763 53),Z6642,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4130 u91 91),Z7459,(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,(R Z5180 u124 124),Z1330,Z1330⟩,⟨Z2217,(R Z5836 u124 124),Z2217,Z2217⟩,⟨(R u57 Z3011 57),Z6803,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 Z749 79),Z4386,Z7624,(R u79 Z749 79)⟩,⟨(R u96 Z1541 96),Z5331,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u79 Z2437 79),Z6112,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3376,Z6966,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3639,Z7146,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4752 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5505 u56 56) u91 91) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2663,Z6470,Z2663,Z2663⟩⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z3835,Z7400,(R u103 (R u79 Z327 79) 103)⟩,⟨Z1172,(R Z4896 u78 78),Z1172,Z1172⟩,⟨(R u103 Z2025 103),(R Z5766 u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2847 117),Z6702,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4199,(R Z7479 u46 46),(R u4 Z557 4)⟩,⟨Z1352,(R Z5215 u91 91),Z1352,Z1352⟩,⟨Z2245,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2245,Z2245⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6840,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4561 u106 106),Z7667,(R u65 Z840 65)⟩,⟨Z1594,Z5383,Z1594,Z1594⟩,⟨(R (R Z2475 u46 46) u64 64),Z6176,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3425,Z7024,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3707,Z7190,(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),(R Z4790 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R Z5556 u124 124),Z1871,Z1871⟩,⟨(R Z2716 u124 124),Z6534,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3877,Z7423,(R u68 Z371 68)⟩,⟨(R u96 Z1219 96),(R Z5078 u106 106),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2071,(R Z5788 u106 106),Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z6736,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z595,Z4258,(R Z7518 u46 46),Z595⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5269 u106 106),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2293 u124 124),Z5974,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3200 128),(R Z6870 u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z891,Z4602,Z7707,Z891⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5408 u56 56) u120 120),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u128 Z2496 128),Z6294,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3495,Z7072,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3568,Z7097,(R u1 Z14 1)⟩,⟨Z940,(R (R Z4659 u56 56) u120 120),Z7771,Z940⟩,⟨Z1750,(R (R Z5465 u91 91) u106 106),Z1750,Z1750⟩,⟨Z2585,Z6350,Z2585,Z2585⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3753,Z7228,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1115,(R Z4843 u78 78),Z1115,Z1115⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R u117 Z2744 117),(R Z6588 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,(R (R (R Z4034 u56 56) u78 78) u120 120),Z7445,Z440⟩,⟨Z1310,Z5157,Z1310,Z1310⟩,⟨(R Z2161 u46 46),Z5822,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2955 57),Z6783,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4340 u91 91),Z7592,(R u79 Z736 79)⟩,⟨Z1518,(R (R Z5309 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2401,Z6058,Z2401,Z2401⟩,⟨Z3331,Z6939,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3601,Z7128,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),(R (R (R Z4712 u56 56) u120 120) u124 124),Z7834,(R u4 Z984 4)⟩,⟨Z1799,(R (R (R Z5490 u56 56) u91 91) u120 120),Z1799,Z1799⟩,⟨Z2635,Z6418,Z2635,Z2635⟩⟩,⟨⟨(R Z275 u78 78),Z3793,Z7266,(R Z275 u78 78)⟩,⟨Z1135,(R (R (R Z4879 u56 56) u78 78) u120 120),Z1135,Z1135⟩,⟨Z1976,(R (R Z5704 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R Z6657 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z517,Z4158,(R Z7464 u46 46),Z517⟩,⟨Z1336,(R (R Z5189 u56 56) u120 120),Z1336,Z1336⟩,⟨Z2224,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2224,Z2224⟩,⟨(R u57 Z3015 57),Z6818,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z773,(R (R Z4405 u56 56) u120 120),(R Z7639 u46 46),Z773⟩,⟨Z1564,Z5338,Z1564,Z1564⟩,⟨(R u103 Z2441 103),Z6126,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3385,Z6985,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3645,(R Z7154 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),(R (R Z5528 u56 56) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2669,Z6493,Z2669,Z2669⟩⟩,⟨⟨(R u4 Z340 4),Z3854,Z7405,(R u4 Z340 4)⟩,⟨Z1179,(R (R Z4901 u78 78) u124 124),Z1179,Z1179⟩,⟨(R u103 Z2029 103),(R Z5773 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2918 57),Z6718,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4224,(R Z7484 u46 46),(R u4 Z564 4)⟩,⟨Z1367,(R Z5221 u91 91),Z1367,Z1367⟩,⟨Z2259,(R Z5867 u124 124),Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6845,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4574 u56 56) u106 106) u120 120),Z7676,(R u65 Z851 65)⟩,⟨(R u96 Z1638 96),Z5389,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2481,Z6193,Z2481,Z2481⟩,⟨Z3451,Z7042,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3715,Z7194,(R u68 Z162 68)⟩,⟨Z1088,(R (R (R Z4795 u56 56) u78 78) u120 120),Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R (R Z5562 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2722 53),Z6545,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3881,Z7427,(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R Z5085 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z5794,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),Z6740,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 (R u77 Z640 77) 79),Z4290,Z7523,(R u79 (R u77 Z640 77) 79)⟩,⟨(R Z1471 u13 13),(R (R Z5281 u56 56) u120 120),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R (R Z2318 u13 13) u46 46),Z5986,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3231,(R Z6879 u46 46),Z3231,Z3231⟩⟩,⟨⟨Z897,(R (R Z4608 u56 56) u120 120),(R Z7719 u46 46),Z897⟩,⟨(R u1 Z1666 1),(R (R (R Z5412 u56 56) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2500 128),Z6306,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3503,Z7076,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,Z7104,(R u1 Z18 1)⟩,⟨Z956,Z4676,(R Z7791 u46 46),Z956⟩,⟨(R Z1763 u106 106),(R (R (R Z5470 u91 91) u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2600,Z6362,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z213 65),Z3759,Z7242,(R u65 Z213 65)⟩,⟨Z1120,(R (R Z4859 u78 78) u106 106),Z1120,Z1120⟩,⟨Z1963,(R (R Z5669 u106 106) u124 124),Z1963,Z1963⟩,⟨(R u117 Z2751 117),Z6606,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,(R (R Z4039 u78 78) u124 124),(R Z7449 u46 46),Z461⟩,⟨Z1316,Z5164,Z1316,Z1316⟩,⟨Z2196,Z5827,Z2196,Z2196⟩,⟨(R u121 Z2981 121),Z6788,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4354 u56 56) u91 91) u120 120),Z7599,(R u79 Z740 79)⟩,⟨(R u96 Z1527 96),(R Z5313 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2413,Z6074,Z2413,Z2413⟩,⟨Z3351,Z6943,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3609,(R Z7133 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4716 u56 56) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1808 103),(R (R (R Z5495 u56 56) u91 91) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,(R Z6434 u46 46),Z2647,Z2647⟩⟩,⟨⟨(R Z280 u78 78),Z3799,Z7275,(R Z280 u78 78)⟩,⟨Z1151,(R (R (R Z4885 u56 56) u78 78) u120 120),Z1151,Z1151⟩,⟨(R u103 Z2009 103),(R Z5756 u106 106),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2806,(R Z6673 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4175 u56 56) u120 120),Z7469,(R u79 Z526 79)⟩,⟨Z1340,Z5194,Z1340,Z1340⟩,⟨Z2236,Z5852,Z2236,Z2236⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z6825 u46 46),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4410 u124 124),Z7645,(R Z784 u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5360 u124 124),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u103 (R u79 Z2445 79) 103),Z6138,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,⟨Z3412,Z6995,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3671,Z7160,(R u4 Z146 4)⟩,⟨(R u53 Z1043 53),(R Z4777 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z5542 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,Z6506,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z347 4),Z3861,Z7409,(R u4 Z347 4)⟩,⟨Z1185,(R Z5058 u91 91),Z1185,Z1185⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z5779 u56 56) u106 106) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2926 57),Z6722,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4239 u56 56) u120 120),Z7507,(R u68 Z580 68)⟩,⟨Z1403,(R (R Z5231 u56 56) u120 120),Z1403,Z1403⟩,⟨Z2267,(R Z5872 u124 124),Z2267,Z2267⟩,⟨Z3158,(R Z6852 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z869,(R Z4582 u106 106),Z7689,Z869⟩,⟨(R u96 Z1643 96),Z5396,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u128 Z2486 128),Z6206,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3471,Z7048,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3726,(R Z7198 u46 46),(R u68 Z166 68)⟩,⟨Z1098,(R (R Z4801 u78 78) u91 91),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5568 u56 56) u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2728 53),Z6551,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,Z7431,(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5098 u56 56) u91 91) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z5802,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),Z6746,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u77 Z650 77) u78 78),(R (R Z4299 u56 56) u120 120),Z7533,(R (R u77 Z650 77) u78 78)⟩,⟨(R u77 Z1479 77),(R (R Z5288 u56 56) u120 120),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u77 Z2328 77),Z6002,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R Z3235 u64 64),Z6890,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z905,Z4618,Z7735,Z905⟩,⟨(R u65 Z1698 65),Z5417,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6314,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7080,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,Z7088,(R u1 Z7 1)⟩,⟨Z915,(R (R Z4633 u56 56) u120 120),(R Z7755 u46 46),Z915⟩,⟨Z1726,(R (R (R Z5427 u56 56) u91 91) u120 120),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6329,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3733,Z7217,(R u68 Z171 68)⟩,⟨Z1103,(R (R Z4811 u78 78) u91 91),Z1103,Z1103⟩,⟨(R Z1946 u46 46),Z5576,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2736 53),Z6561,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4010 u78 78) u106 106),Z7437,(R u65 Z421 65)⟩,⟨Z1288,(R Z5112 u124 124),Z1288,Z1288⟩,⟨Z2138,Z5809,Z2138,Z2138⟩,⟨(R u57 Z2948 57),Z6759,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z675 u13 13) u46 46),Z4310,Z7572,(R (R Z675 u13 13) u46 46)⟩,⟨Z1505,(R Z5300 u124 124),Z1505,Z1505⟩,⟨Z2382,Z6022,Z2382,Z2382⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6907,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,Z7118,(R u65 Z25 65)⟩,⟨(R Z969 u91 91),Z4691,Z7803,(R Z969 u91 91)⟩,⟨(R Z1788 u39 39),(R (R (R Z5477 u56 56) u91 91) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2608,Z6382,Z2608,Z2608⟩⟩,⟨⟨Z243,Z3778,Z7251,Z243⟩,⟨Z1125,(R Z4869 u78 78),Z1125,Z1125⟩,⟨Z1968,Z5679,Z1968,Z1968⟩,⟨(R u53 Z2760 53),Z6630,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4047 u78 78),Z7455,(R (R Z488 u78 78) u106 106)⟩,⟨Z1327,(R (R Z5174 u56 56) u120 120),Z1327,Z1327⟩,⟨Z2212,(R (R Z5833 u56 56) u120 120),Z2212,Z2212⟩,⟨(R u57 Z3002 57),Z6796,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 (R u77 Z746 77) 79),(R Z4366 u91 91),Z7618,(R u79 (R u77 Z746 77) 79)⟩,⟨Z1535,(R (R Z5324 u91 91) u124 124),Z1535,Z1535⟩,⟨(R u103 Z2432 103),Z6094,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3359,Z6961,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3633,(R Z7141 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4726 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),(R Z5502 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2660,Z6456,Z2660,Z2660⟩⟩,⟨⟨(R u79 Z315 79),Z3823,Z7290,(R u79 Z315 79)⟩,⟨Z1162,(R Z4893 u78 78),Z1162,Z1162⟩,⟨(R u103 Z2021 103),(R Z5763 u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),Z6682,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4194 u91 91),(R Z7475 u46 46),(R u4 Z551 4)⟩,⟨Z1347,(R Z5210 u91 91),Z1347,Z1347⟩,⟨Z2241,(R (R Z5858 u56 56) u120 120),Z2241,Z2241⟩,⟨(R Z3075 u64 64),Z6834,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z811,(R (R Z4499 u56 56) u120 120),Z7650,Z811⟩,⟨(R u96 Z1588 96),(R Z5380 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2461,(R Z6154 u46 46),Z2461,Z2461⟩,⟨Z3420,Z7017,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3691,Z7170,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R Z4784 u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z5549 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6520 u46 46),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3874,(R Z7419 u46 46),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R Z5073 u91 91),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u103 Z2061 103),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u121 Z2931 121),Z6733,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4250,Z7514,(R u68 Z589 68)⟩,⟨(R Z1420 u32 32),(R Z5255 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z5958,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3183 u46 46),Z6864,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z887,Z4593,Z7695,Z887⟩,⟨(R u96 Z1649 96),(R (R Z5404 u56 56) u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2493,Z6222,Z2493,Z2493⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,Z7093,(R u1 Z11 1)⟩,⟨Z926,(R Z4640 u124 124),Z7761,Z926⟩,⟨Z1736,(R Z5452 u91 91),Z1736,Z1736⟩,⟨Z2580,(R Z6336 u46 46),Z2580,Z2580⟩⟩,⟨⟨Z175,Z3739,Z7222,Z175⟩,⟨Z1110,(R (R Z4823 u78 78) u124 124),Z1110,Z1110⟩,⟨Z1952,(R (R Z5583 u56 56) u120 120),Z1952,Z1952⟩,⟨(R u117 Z2741 117),Z6581,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4028 u78 78),Z7441,(R u65 Z428 65)⟩,⟨Z1300,(R Z5135 u124 124),Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R Z5815 u124 124),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),Z6780,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u79 (R u77 Z733 77) 79),(R (R Z4330 u91 91) u106 106),Z7586,(R u79 (R u77 Z733 77) 79)⟩,⟨Z1509,Z5306,Z1509,Z1509⟩,⟨(R Z2398 u78 78),Z6046,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3319,Z6933,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7124 u46 46),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4706,Z7810,(R u4 Z978 4)⟩,⟨Z1793,(R Z5483 u91 91),Z1793,Z1793⟩,⟨Z2613,Z6406,Z2613,Z2613⟩⟩,⟨⟨Z251,Z3786,Z7255,Z251⟩,⟨Z1129,(R Z4874 u78 78),Z1129,Z1129⟩,⟨Z1973,(R (R Z5698 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u117 Z2784 117),Z6646,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z493,Z4134,Z7461,Z493⟩,⟨Z1331,(R (R Z5183 u56 56) u120 120),Z1331,Z1331⟩,⟨Z2219,Z5837,Z2219,Z2219⟩,⟨(R u57 Z3012 57),Z6807,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4387,Z7633,(R u79 Z756 79)⟩,⟨Z1544,Z5332,Z1544,Z1544⟩,⟨(R u103 Z2438 103),Z6114,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,Z7147,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4754 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),(R (R Z5506 u91 91) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2665,Z6474,Z2665,Z2665⟩⟩,⟨⟨Z334,Z3837,Z7401,Z334⟩,⟨Z1176,(R (R (R (R Z4898 u56 56) u78 78) u120 120) u124 124),Z1176,Z1176⟩,⟨(R u103 Z2026 103),(R Z5767 u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z6713,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4206,Z7480,(R u4 Z560 4)⟩,⟨Z1353,(R (R (R Z5218 u56 56) u91 91) u120 120),Z1353,Z1353⟩,⟨Z2248,(R (R Z5864 u56 56) u120 120),Z2248,Z2248⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6842,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4562 u106 106),Z7673,(R u65 Z843 65)⟩,⟨(R u79 Z1595 79),(R (R Z5386 u56 56) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6182,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3427,Z7025,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3708,Z7191,(R u4 Z158 4)⟩,⟨Z1070,(R Z4791 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1879 53),Z5557,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R Z2717 u120 120) u124 124),Z6537,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3878,Z7424,(R u68 Z372 68)⟩,⟨(R u96 Z1222 96),Z5079,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2082 u120 120),Z5789,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2935 121),Z6737,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 (R u77 Z637 77) 79),Z4266,Z7519,(R u79 (R u77 Z637 77) 79)⟩,⟨Z1447,(R (R (R Z5273 u56 56) u106 106) u120 120),Z1447,Z1447⟩,⟨(R (R Z2294 u106 106) u124 124),Z5978,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3209,(R Z6874 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z892,Z4604,(R Z7708 u46 46),Z892⟩,⟨(R u96 Z1653 96),(R Z5409 u124 124),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u128 Z2497 128),Z6296,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,Z7098,(R u1 Z15 1)⟩,⟨Z941,(R (R Z4660 u56 56) u120 120),Z7782,Z941⟩,⟨(R Z1760 u106 106),(R (R Z5466 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2597,Z6354,Z2597,Z2597⟩⟩,⟨⟨(R u65 Z207 65),Z3754,Z7232,(R u65 Z207 65)⟩,⟨Z1116,(R Z4844 u78 78),Z1116,Z1116⟩,⟨Z1959,(R Z5666 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2745 117),Z6589,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z447,(R (R (R Z4035 u56 56) u78 78) u120 120),Z7446,Z447⟩,⟨Z1311,Z5158,Z1311,Z1311⟩,⟨(R Z2162 u46 46),(R (R Z5824 u56 56) u120 120),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2956 57),Z6784,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4346 u91 91),(R Z7593 u46 46),(R u79 Z737 79)⟩,⟨Z1519,(R Z5310 u124 124),Z1519,Z1519⟩,⟨Z2402,Z6061,Z2402,Z2402⟩,⟨Z3333,Z6940,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3602,Z7129,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R (R Z4713 u56 56) u120 120),Z7835,(R u4 Z986 4)⟩,⟨(R u103 Z1802 103),(R Z5492 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2639,Z6422,Z2639,Z2639⟩⟩,⟨⟨(R Z276 u78 78),Z3794,Z7267,(R Z276 u78 78)⟩,⟨Z1136,(R (R Z4880 u78 78) u124 124),Z1136,Z1136⟩,⟨(R u103 Z2004 103),(R Z5706 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2788 117),(R Z6658 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4166,Z7465,(R Z518 u15 15)⟩,⟨Z1337,(R Z5191 u124 124),Z1337,Z1337⟩,⟨Z2225,(R (R Z5848 u56 56) u120 120),Z2225,Z2225⟩,⟨(R u121 Z3036 121),Z6819,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4406 u56 56) u120 120),Z7641,(R (R Z779 u15 15) u32 32)⟩,⟨Z1566,Z5339,Z1566,Z1566⟩,⟨(R u103 (R u79 Z2442 79) 103),Z6129,(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,⟨Z3386,Z6986,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3647,Z7155,(R u4 Z143 4)⟩,⟨(R u53 Z1030 53),(R (R Z4765 u78 78) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1848 68),(R Z5529 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2674,Z6494,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3858,Z7406,(R u4 Z341 4)⟩,⟨Z1180,(R (R Z4902 u78 78) u124 124),Z1180,Z1180⟩,⟨Z2030,(R (R (R Z5775 u56 56) u106 106) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2920 57),Z6719,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4230,Z7499,(R u4 Z566 4)⟩,⟨Z1394,(R Z5225 u106 106),Z1394,Z1394⟩,⟨Z2261,(R (R (R Z5869 u56 56) u120 120) u124 124),Z2261,Z2261⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6846,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4576 u56 56) u106 106) u120 120),(R Z7678 u46 46),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5390,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2483 128),Z6194,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3456,Z7043,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3718,Z7195,(R u68 Z163 68)⟩,⟨Z1090,(R (R Z4796 u78 78) u124 124),Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R Z5563 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2724 53),Z6546,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,Z7428,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5086,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z5795,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2939 121),Z6742,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u77 Z641 77) 79),Z4291,Z7525,(R u79 (R u77 Z641 77) 79)⟩,⟨(R Z1472 u13 13),(R Z5282 u124 124),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R (R Z2319 u13 13) u46 46),Z5989,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨(R Z3232 u64 64),Z6886,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z899,(R Z4609 u124 124),Z7720,Z899⟩,⟨(R u65 Z1689 65),(R (R Z5413 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2502,Z6308,Z2502,Z2502⟩,⟨Z3505,Z7077,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3582,Z7107,(R u65 Z20 65)⟩,⟨(R Z964 u91 91),(R (R Z4678 u56 56) u120 120),Z7797,(R Z964 u91 91)⟩,⟨(R Z1764 u106 106),(R (R Z5471 u91 91) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2601,Z6366,Z2601,Z2601⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3762,Z7245,(R u77 (R u65 Z218 65) 77)⟩,⟨Z1121,(R (R Z4861 u78 78) u106 106),Z1121,Z1121⟩,⟨Z1964,(R Z5671 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2752 117),Z6610,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z462,(R (R Z4040 u78 78) u124 124),Z7450,Z462⟩,⟨Z1317,Z5165,Z1317,Z1317⟩,⟨Z2198,(R (R Z5828 u56 56) u120 120),Z2198,Z2198⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6789 u46 46),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u79 (R u77 Z742 77) 79),(R (R (R Z4355 u56 56) u91 91) u120 120),Z7600,(R u79 (R u77 Z742 77) 79)⟩,⟨(R u96 Z1528 96),(R Z5318 u91 91),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6078,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3352,Z6946,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3610,Z7134,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),(R (R Z4718 u56 56) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5496 u91 91) u124 124),Z1815,Z1815⟩,⟨Z2648,Z6442,Z2648,Z2648⟩⟩,⟨⟨Z281,Z3800,Z7278,Z281⟩,⟨Z1155,(R Z4887 u78 78),Z1155,Z1155⟩,⟨(R u103 Z2010 103),(R (R (R Z5757 u56 56) u106 106) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2817 53),(R Z6674 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4176 u56 56) u120 120),(R Z7470 u46 46),(R u79 Z532 79)⟩,⟨Z1342,Z5199,Z1342,Z1342⟩,⟨Z2237,(R (R Z5853 u56 56) u120 120),Z2237,Z2237⟩,⟨Z3067,Z6826,Z3067,Z3067⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4414,Z7646,(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1581 96),Z5362,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2446 79),Z6142,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3413,Z6996,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3674,(R Z7163 u46 46),(R u4 Z147 4)⟩,⟨(R u117 Z1053 117),(R (R (R Z4780 u56 56) u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),(R Z5543 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2689 u56 56),Z6510,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z351 4),Z3862,Z7412,(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),Z5059,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5780 u106 106) u124 124),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2927 57),Z6725,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4240 u56 56) u120 120),(R Z7508 u46 46),(R u68 Z581 68)⟩,⟨Z1404,(R Z5232 u124 124),Z1404,Z1404⟩,⟨Z2268,Z5895,Z2268,Z2268⟩,⟨(R (R Z3179 u46 46) u64 64),Z6853,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z877,(R Z4584 u106 106),Z7691,Z877⟩,⟨(R u96 Z1644 96),(R (R Z5399 u56 56) u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2487,Z6210,Z2487,Z2487⟩,⟨Z3472,(R Z7049 u46 46),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3727,Z7199,(R u68 Z167 68)⟩,⟨Z1099,(R (R Z4804 u78 78) u91 91),Z1099,Z1099⟩,⟨(R u117 Z1914 117),Z5570,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2729 53),(R Z6553 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,Z7432,(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R Z5101 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R (R Z5803 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z6751,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z663,(R (R Z4300 u56 56) u120 120),(R Z7553 u46 46),Z663⟩,⟨(R u77 Z1481 77),Z5290,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u77 Z2330 77),Z6006,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3237,Z6892,Z3237,Z3237⟩⟩,⟨⟨Z908,Z4620,Z7736,Z908⟩,⟨(R u65 Z1700 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6316,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3534,Z7083,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36715 ok36715)
