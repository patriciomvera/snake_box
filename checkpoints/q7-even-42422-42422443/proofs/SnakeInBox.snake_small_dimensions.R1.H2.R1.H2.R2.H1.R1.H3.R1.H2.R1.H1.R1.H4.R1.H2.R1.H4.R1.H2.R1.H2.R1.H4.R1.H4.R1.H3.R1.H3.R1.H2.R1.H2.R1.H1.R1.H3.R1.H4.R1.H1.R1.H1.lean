import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39416 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9335178535360133824700) (lf 1153030366324899862) (lf 90117)) (node (lf 3422904355) (lf 1008905281637974068) (lf 3422904355) (lf 3422904355)) (node (lf 13893181639) (lf 12483231802) (lf 13893181639) (lf 13893181639)) (node (lf 123709890896033) (lf 1022401787740766228) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793767374980) (lf 3277083) (lf 140750106165284) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 1026933971449659399) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301325) (lf 918836586618650682) (lf 121510062301325) (lf 121510062301325)) (node (lf 66527500738601) (lf 1022424878559035428) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5570207763) (lf 3375437) (lf 1153043562746331192) (lf 5570207763)) (node (lf 16174686353) (lf 139646433427463) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906933904) (lf 1080976068808933452) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 15906676909) (lf 1044959921408114758) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684894363) (lf 3359091) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648939) (lf 112162266251316) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610379350227) (lf 9372026973210245202010) (lf 122610379350227) (lf 122610379350227)) (node (lf 2023651) (lf 990893082621181966) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335431) (lf 141304358904033) (lf 1153035864151556122) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 688135) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 125358150811726) (lf 7047159881) (lf 7047159881)) (node (lf 1876195) (lf 1022401787874983958) (lf 1876195) (lf 1876195))) (node (node (lf 13624369291) (lf 3211559) (lf 1153025969352065062) (lf 13624369291)) (node (lf 97318390292645) (lf 126450682986503) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1135009369000935482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1049465172316979368) (lf 140752723427366) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 3473749) (lf 140753059151976) (lf 12147925139)) (node (lf 1482805) (lf 119858310889516) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623812) (lf 9371927887421373104206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17114718439) (lf 124809469722718) (lf 17114718439) (lf 17114718439))) (node (node (lf 14832607381) (lf 3473789) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 837768494790950964) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9372026978707803340900) (lf 16980386013) (lf 16980386013)) (node (lf 8389566549) (lf 1153049057485979662) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 122887) (lf 3178761) (lf 990893083829141536) (lf 122887)) (node (lf 15503532199) (lf 983047) (lf 15503532199) (lf 15503532199)) (node (lf 6107553867) (lf 126458467762266) (lf 6107553867) (lf 6107553867)) (node (lf 9003056068993060733092) (lf 1022418280818081818) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9961593089371192508422) (lf 3375413) (lf 1153025970023153712) (lf 9961593089371192508422)) (node (lf 8707709974640019669132) (lf 1035947770123173978) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1144016568390189114) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1022431476971077688) (lf 1958125) (lf 1958125))) (node (node (lf 5972893717) (lf 3342687) (lf 1153035867104346182) (lf 5972893717)) (node (lf 101716973625493) (lf 8265060173910305767468) (lf 101716973625493) (lf 101716973625493)) (node (lf 14161600663) (lf 1008926169741606996) (lf 14161600663) (lf 14161600663)) (node (lf 132507191877809) (lf 6493974566855176880140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966595727) (lf 11543085063) (lf 14966595727) (lf 14966595727)) (node (lf 4765294659) (lf 1026919677798547508) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 1022407284762116108) (lf 17114603743) (lf 17114603743)) (node (lf 66528440295513) (lf 7010591491709087449108) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 598041) (lf 3326223) (lf 1153040262600785952) (lf 598041)) (node (lf 12416524455) (lf 927853682484691020) (lf 12416524455) (lf 12416524455)) (node (lf 44535388921869) (lf 131956831289446) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076843046387410583718) (lf 882793494539173920) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3350935) (lf 972880885953790008) (lf 3288604689)) (node (lf 1071953479747289230) (lf 1144037459110920199) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595533) (lf 1144026463994544204) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584194661) (lf 127558584074344) (lf 7584194661) (lf 7584194661))) (node (node (lf 50031738707979) (lf 3228009) (lf 1153049062854688862) (lf 50031738707979)) (node (lf 8120639513) (lf 1144008871808499756) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865689) (lf 1144040757645852756) (lf 66526426865689) (lf 66526426865689)) (node (lf 958547) (lf 1153035863212032012) (lf 958547) (lf 958547))) (node (node (lf 999903581619536014) (lf 1144008871808172039) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926681115941660810297348) (lf 8855473082258443518004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315872) (lf 1022401787338113038) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 2072701) (lf 1153006177068728342) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286727) (lf 14093884496544902529086) (lf 140752253534230) (lf 286727)) (node (lf 12013838499) (lf 98964099989511) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 13690896460) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441441) (lf 1022413882368851988) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 2885787659) (lf 3277089) (lf 1153035864822644772) (lf 2885787659)) (node (lf 1532075) (lf 113257751363591) (lf 1532075) (lf 1532075)) (node (lf 8117504253868195217548) (lf 8043708259921224646714) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 108807751456828358694338600) (lf 124809335046180) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10403094675) (lf 3490125) (lf 140750643232836) (lf 10403094675)) (node (lf 1466419) (lf 98967589650476) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1144026463994839116) (lf 5704933395) (lf 5704933395)) (node (lf 9298240007367613317292) (lf 124809335406672) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14832328853) (lf 3252619) (lf 14832328853) (lf 14832328853)) (node (lf 9224218816401005428890) (lf 123157382692916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 8855464099248444571744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056403) (lf 140750105985038) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597587) (lf 141304291885280) (lf 1153049058291286042) (lf 1597587)) (node (lf 125906229469349) (lf 15033475168) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012103) (lf 138552290541646) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 1022413882503069718) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3162411) (lf 999920074696146982) (lf 9887652990688889487364)) (node (lf 103915728511141) (lf 131950455947348) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609573945543) (lf 981886981401952314) (lf 122609573945543) (lf 122609573945543)) (node (lf 893027) (lf 1022421580829409328) (lf 893027) (lf 893027))) (node (node (lf 1252013892092182534) (lf 3211609) (lf 1153035866567475262) (lf 1252013892092182534)) (node (lf 31339638464533) (lf 131952938975276) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486509076) (lf 8486529207877977800782) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2089199) (lf 1044959923018727518) (lf 2089199) (lf 2089199))) (node (node (lf 990895282853200020) (lf 3383707) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 17114325179) (lf 8265060178308352278580) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034767) (lf 9372026979807314968678) (lf 53332690034767) (lf 53332690034767)) (node (lf 7852433461) (lf 1153006176934510612) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1171591) (lf 3293449) (lf 140750106132512) (lf 1171591)) (node (lf 2751782949) (lf 17046683653) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 139652607492186) (lf 13893214411) (lf 13893214411)) (node (lf 61029942616103) (lf 1022425977399590938) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 13892722831) (lf 3506485) (lf 8560181059691454447664) (lf 13892722831)) (node (lf 12819243175) (lf 119855693889626) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192783) (lf 8265069198701746569292) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941675) (lf 1044959920468590648) (lf 1941675) (lf 1941675))) (node (node (lf 10268893333) (lf 3490145) (lf 1153043563685855302) (lf 10268893333)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577519767) (lf 1026943867054456916) (lf 16577519767) (lf 16577519767)) (node (lf 141303419314385) (lf 1153011673955860492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14966546583) (lf 927836090298646572) (lf 14966546583) (lf 14966546583)) (node (lf 14161584323) (lf 1144013269855010868) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 124807187365900) (lf 14967070927) (lf 14967070927)) (node (lf 13872496543863466164280) (lf 972880883537870868) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384583) (lf 3277077) (lf 1153049058693939232) (lf 1384583)) (node (lf 15637749925) (lf 1080976068271767559) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 16107110512) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500755045) (lf 1022431475360464928) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715087) (lf 3547567) (lf 7969849224932702535736) (lf 10805715087)) (node (lf 1450033) (lf 125352379449351) (lf 1450033) (lf 1450033)) (node (lf 123709085573265) (lf 981896877006602316) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389501029) (lf 140750239850558) (lf 8389501029) (lf 8389501029))) (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 12416614552) (lf 9371927868729675431980) (lf 12416614552) (lf 12416614552)) (node (lf 12691900407449987383320) (lf 139646433427540) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 974931) (lf 1153049057351761932) (lf 974931) (lf 974931))) (node (node (lf 6509830161) (lf 837768495663366196) (lf 6509830161) (lf 6509830161)) (node (lf 918844288368394372) (lf 9372026952319524274228) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025212113) (lf 1022413881966198798) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598884972) (lf 7305658333195195957270) (lf 208915598884972) (lf 208915598884972))))) (node (node (node (node (lf 548875) (lf 141304358756543) (lf 1153018271965249562) (lf 548875)) (node (lf 29140078338083) (lf 12483338298) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416071) (lf 126457528238156) (lf 5436416071) (lf 5436416071)) (node (lf 9445746397716005191840) (lf 1022425976996937748) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 5033385995) (lf 3457315) (lf 1153043561404153892) (lf 5033385995)) (node (lf 1417261) (lf 1144027563506122757) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 927843785873408058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 128108608659625) (lf 1022418281623388198) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 7748434236364146507923) (lf 3178833) (lf 140751448539216) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 8043591158634331406380) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 1026933971449708622) (lf 1728707) (lf 1728707)) (node (lf 7584211023) (lf 140752723771472) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805747853) (lf 3449251) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 12080578612) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 1080987063925211232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1728691) (lf 990900779202691086) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 3162371) (lf 8560036935707285307424) (lf 172037)) (node (lf 8412526037914533249156) (lf 15301640199) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564335817) (lf 15301640276) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 1022435872735952918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11610988683) (lf 3440941) (lf 8560118009296671146032) (lf 11610988683)) (node (lf 130304812916909) (lf 138547525812308) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405666967695) (lf 1008908579166224442) (lf 131405666967695) (lf 131405666967695)) (node (lf 909411) (lf 1022435874480783408) (lf 909411) (lf 909411))) (node (node (lf 1237139) (lf 3359067) (lf 1153049060707205182) (lf 1237139)) (node (lf 11363716797751741415444) (lf 7527109346167288709164) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14967054535) (lf 9298194954321929224270) (lf 14967054535) (lf 14967054535)) (node (lf 62129454063665) (lf 140754334580840) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805797015) (lf 3506559) (lf 10805797015) (lf 10805797015)) (node (lf 4228325409) (lf 927840484922605620) (lf 4228325409) (lf 4228325409)) (node (lf 1576329145255452750) (lf 1135039055815180400) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 138554908639412) (lf 846766899831537684) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 139271) (lf 3244301) (lf 8560172043696106668064) (lf 139271)) (node (lf 3288670245) (lf 927843786880041018) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 15033368672) (lf 13893198019) (lf 13893198019)) (node (lf 108203214782563847118798918) (lf 1044959918455324698) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3359035) (lf 990910677089189936) (lf 1187857)) (node (lf 16040583345) (lf 1135026961925505114) (lf 16040583345) (lf 16040583345)) (node (lf 53331750395921) (lf 9298086866831360507980) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958059) (lf 124807321976894) (lf 1958059) (lf 1958059))) (node (node (lf 12416393365) (lf 3424613) (lf 140752254009424) (lf 12416393365)) (node (lf 9002839869819446395028) (lf 9298086849239174463532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004269683425430) (lf 1035953265466703956) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445818464107210014928) (lf 7010591487311040937996) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12819030159) (lf 981879282806915077) (lf 12819030159) (lf 12819030159)) (node (lf 46734412128323) (lf 8412724202890844700724) (lf 46734412128323) (lf 46734412128323)) (node (lf 2089183) (lf 1022431474018287628) (lf 2089183) (lf 2089183)) (node (lf 1024123) (lf 1153025968144105492) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384581) (lf 3211543) (lf 1153018272636338212) (lf 1384581)) (node (lf 1400875) (lf 1135019265344110668) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 17046683768) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129454243913) (lf 1022439171941974048) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14026940557) (lf 3195205) (lf 8560172056890246201400) (lf 14026940557)) (node (lf 7583703085) (lf 126452897874022) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353741) (lf 9371954907919625748556) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389500973) (lf 124809335308356) (lf 8389500973) (lf 8389500973))) (node (node (lf 12550627467) (lf 3285391) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9371954915616207143002) (lf 1794139) (lf 1794139)) (node (lf 679987) (lf 7674566188674247294990) (lf 679987) (lf 679987))) (node (node (lf 1843361) (lf 918833285130780679) (lf 1843361) (lf 1843361)) (node (lf 1026932878649892996) (lf 112162668904506) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 141302345490649) (lf 1022425976594284558) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304224653501) (lf 7674674279463350894614) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1138821) (lf 9445881521099197104318) (lf 140750106083354) (lf 1138821)) (node (lf 55528894308389) (lf 13825515598) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 139651667968076) (lf 5973286981) (lf 5973286981)) (node (lf 827491) (lf 1022439171136667668) (lf 827491) (lf 827491))) (node (node (lf 13624254603) (lf 3260709) (lf 1153018272770555942) (lf 13624254603)) (node (lf 26941055082509) (lf 123154228576340) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271347279) (lf 1008908577555513402) (lf 61029271347279) (lf 61029271347279)) (node (lf 132506789388457) (lf 1022431475763118118) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10182836929063844724740) (lf 3342673) (lf 122060556173406) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 102266124582956) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1144027563506171982) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194343) (lf 1022439175700070488) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832377997) (lf 3375485) (lf 14832377997) (lf 14832377997)) (node (lf 139100905971885) (lf 7600896326860307644468) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832853197) (lf 9298194966416557129828) (lf 14832853197) (lf 14832853197)) (node (lf 8121131109) (lf 1153040261392826382) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1220741) (lf 3416479) (lf 1153018272367902752) (lf 1220741)) (node (lf 1324080283297005574) (lf 16107217008) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1663051) (lf 16912449620) (lf 1663051) (lf 1663051)) (node (lf 134705543946405) (lf 1022405086678351898) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 13758734477) (lf 3260721) (lf 972880885416919088) (lf 13758734477)) (node (lf 6936768500368374268044) (lf 139647037456468) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781587041621250719886) (lf 1026922977675739194) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811083) (lf 140754334122032) (lf 811083) (lf 811083))) (node (node (lf 3825410071) (lf 3490139) (lf 140752253911108) (lf 3825410071)) (node (lf 103915996995733) (lf 9371783753541599313964) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564253847) (lf 9372026966613175435342) (lf 14564253847) (lf 14564253847)) (node (lf 13577312605488242360368) (lf 6051198665889813790732) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805764239) (lf 8926461959) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652512) (lf 8855364995867386429492) (lf 175926021652512) (lf 175926021652512)) (node (lf 15101321423) (lf 1022398488668962828) (lf 15101321423) (lf 15101321423)) (node (lf 8523800679) (lf 6789194534027151147028) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 204817) (lf 3211535) (lf 1153030366995988512) (lf 204817)) (node (lf 7046832169) (lf 1008908580172857402) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 131956697071716) (lf 14698504331) (lf 14698504331)) (node (lf 128108608413863) (lf 1022408385615937568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435957263) (lf 3506491) (lf 1153043562209460272) (lf 5435957263)) (node (lf 12819161231) (lf 1035951068658057312) (lf 12819161231) (lf 12819161231)) (node (lf 101553901283135817486237712) (lf 1035940071327039564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056363) (lf 124809066807384) (lf 2056363) (lf 2056363))) (node (node (lf 14564139161) (lf 3359079) (lf 1153043564893814872) (lf 14564139161)) (node (lf 3825639465) (lf 1035922479140995116) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332425) (lf 1144039658134208596) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464106941382832) (lf 990896381021896716) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 855771900466610318) (lf 94566926450732) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 55531042054213) (lf 8486529193584326639668) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690018337) (lf 1044959917515800588) (lf 53332690018337) (lf 53332690018337)) (node (lf 2072827) (lf 1153040261795479572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646737) (lf 3326231) (lf 1153022670682914852) (lf 1646737)) (node (lf 3959775267) (lf 113255335444487) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642341) (lf 1022408385884373028) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1204243) (lf 3162439) (lf 990910677626060856) (lf 1204243)) (node (lf 11879686313) (lf 1144046255204073477) (lf 11879686313) (lf 11879686313)) (node (lf 8855446076609906966728) (lf 9371972922318135263308) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177933) (lf 1022431477910601798) (lf 16175177933) (lf 16175177933))) (node (node (lf 14698111115) (lf 3457393) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957909034) (lf 1135001672419835948) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696389844703002650) (lf 9298185953719744233562) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007267) (lf 1153012773601722382) (lf 2007267) (lf 2007267))) (node (node (lf 2617548835) (lf 98965106884660) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 123157785346106) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 123709890961617) (lf 1022439170734014478) (lf 123709890961617) (lf 123709890961617)) (node (lf 9445872513900345131228) (lf 140750106050582) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 1153035863883120662) (lf 155653)) (node (lf 87650737709102135901454371) (lf 1026919680013271092) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503794375) (lf 138550948364346) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474209) (lf 1022405086275698708) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1138699) (lf 3178785) (lf 1153025969217847332) (lf 1138699)) (node (lf 12550774955) (lf 1035941173053407310) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 9298077849736501100602) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642313) (lf 1022425978070679588) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812127763) (lf 3391821) (lf 1153049060304551992) (lf 1812127763)) (node (lf 132503030833321) (lf 139647037456504) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609772716176) (lf 9298239989218691383372) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484301) (lf 140752723689542) (lf 16980484301) (lf 16980484301))) (node (node (lf 14832378011) (lf 3391859) (lf 14832378011) (lf 14832378011)) (node (lf 9224227824150620029098) (lf 113261777895476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 122610379350219) (lf 1144034160576233562) (lf 122610379350219) (lf 122610379350219)) (node (lf 2023635) (lf 1153022669206519822) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597575) (lf 141304224686305) (lf 1153040262198132762) (lf 1597575)) (node (lf 99517413499043) (lf 1106004) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 126457662455886) (lf 13490512069) (lf 13490512069)) (node (lf 1892579) (lf 1022405086409916438) (lf 1892579) (lf 1892579))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 1153029267886997542) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 126452897726548) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912858300615) (lf 1144016568389894202) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080992019110232232) (lf 140754334040102) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12147957909) (lf 3490133) (lf 1153029269497610302) (lf 12147957909)) (node (lf 31339638579237) (lf 123156845821996) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544182333624451366932) (lf 1008919574282502222) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16040911055) (lf 127558584336488) (lf 16040911055) (lf 16040911055))) (node (node (lf 14832607373) (lf 3506557) (lf 14832607373) (lf 14832607373)) (node (lf 8523341883) (lf 9297996781644673400884) (lf 8523341883) (lf 8523341883)) (node (lf 16980353229) (lf 1135032458745413732) (lf 16980353229) (lf 16980353229)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 188423) (lf 3211529) (lf 8560118000500578123808) (lf 188423)) (node (lf 15503515811) (lf 1106040) (lf 15503515811) (lf 15503515811)) (node (lf 5302214667) (lf 131956025983066) (lf 5302214667) (lf 5302214667)) (node (lf 9003074083391570215076) (lf 124807187480602) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1216014781417381894) (lf 3391797) (lf 7969876242132420296752) (lf 1216014781417381894)) (node (lf 8707709976289488437388) (lf 1080983764853276677) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750412365) (lf 9372080998813587701818) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941731) (lf 1022435875017654328) (lf 1941731) (lf 1941731))) (node (node (lf 3825475609) (lf 3375457) (lf 1153040265150922822) (lf 3825475609)) (node (lf 134702591025301) (lf 8855355984270085161004) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577716423) (lf 1080983764853276756) (lf 16577716423) (lf 16577716423)) (node (lf 132507057856721) (lf 7674566187574735667212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14966841505) (lf 11543830572) (lf 14966841505) (lf 14966841505)) (node (lf 97322144410151951708749891) (lf 1080962874132299828) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967070927) (lf 1022408384273760268) (lf 14967070927) (lf 14967070927)) (node (lf 66528440295481) (lf 7969822183543728963604) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 79791760605869320014184452) (lf 3178773) (lf 999920074293493792) (lf 79791760605869320014184452)) (node (lf 15637749927) (lf 112159246417996) (lf 15637749927) (lf 15637749927)) (node (lf 59928820162629) (lf 15436021862) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 1022424878290599968) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3375425) (lf 120958897029176) (lf 5436088337)) (node (lf 1071961176731369614) (lf 1144037459715145824) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 8265123241897275113548) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389533805) (lf 17181728956) (lf 8389533805) (lf 8389533805))) (node (node (lf 1270046982567772170) (lf 3309929) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11511308765289616048152) (lf 8855419034664868462636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 131949449314388) (lf 66526963769369) (lf 66526963769369)) (node (lf 958515) (lf 1153040261258608652) (lf 958515) (lf 958515))) (node (node (lf 999903581216882830) (lf 1144008872412823596) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681115943860034904068) (lf 1035926878395613236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1585320401457250336) (lf 1022405085873045518) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1711436586065756268) (lf 6789122477532624715798) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548871) (lf 14093884496544902398014) (lf 1153043560464629782) (lf 548871)) (node (lf 12013854883) (lf 1144013269854748677) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 119860458373196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345375905) (lf 1022418280415428628) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812062219) (lf 3326241) (lf 990910676283883556) (lf 1812062219)) (node (lf 1400971) (lf 113258758340686) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 8265069188806141919290) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 108807751488355205487591464) (lf 1044959919126413348) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 12013707411) (lf 3539277) (lf 120959568150598) (lf 12013707411)) (node (lf 3959857203) (lf 6862999537914772619308) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 9372081008709192351820) (lf 6107586627) (lf 6107586627)) (node (lf 1957999) (lf 1022439175163199568) (lf 1957999) (lf 1957999))) (node (node (lf 12684845197) (lf 3375481) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 125356405981236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 9371972933313251541088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056371) (lf 990896381156114446) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597603) (lf 1157564759124345056) (lf 1153011675298037792) (lf 1597603)) (node (lf 125906229502117) (lf 15033491552) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 139651802185806) (lf 14027399365) (lf 14027399365)) (node (lf 59930430971941) (lf 1022418280549646358) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9887797105876965343236) (lf 3244331) (lf 140752253665318) (lf 9887797105876965343236)) (node (lf 97318390243469) (lf 8926462036) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858267791) (lf 9298140900131284402234) (lf 114912858267791) (lf 114912858267791)) (node (lf 1007725) (lf 1022424879364341808) (lf 1007725) (lf 1007725))) (node (node (lf 1252013892092182534) (lf 3227993) (lf 999920076306759742) (lf 1252013892092182534)) (node (lf 11363716797751741530148) (lf 11543707692) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967054547) (lf 8855464089352839921742) (lf 14967054547) (lf 14967054547)) (node (lf 1958095) (lf 140752723886174) (lf 1958095) (lf 1958095))) (node (node (lf 990895282853200012) (lf 3408255) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325179) (lf 8412634130898297126964) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 1135033558257041510) (lf 69825498701915) (lf 69825498701915)) (node (lf 16980549861) (lf 6789122476433113088020) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1237127) (lf 3326217) (lf 990896382364074016) (lf 1237127)) (node (lf 3288670247) (lf 17046741118) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 125359358771296) (lf 13758980291) (lf 13758980291)) (node (lf 65427989127239) (lf 1022431474957811738) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1171595) (lf 3522869) (lf 1153030368069730352) (lf 1171595)) (node (lf 11879637135) (lf 119855828107354) (lf 11879637135) (lf 11879637135)) (node (lf 53331750395977) (lf 8412643151291691417676) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958115) (lf 140749837197368) (lf 1958115) (lf 1958115))) (node (node (lf 10805780631) (lf 3514795) (lf 1153049061244076102) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 927836086876094508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568621060294) (lf 1035951066443415636) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 141303419314353) (lf 7674638245168773726220) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12819062927) (lf 94563637493765) (lf 12819062927) (lf 12819062927)) (node (lf 13624729795) (lf 8412697181293080428596) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1022421578413490188) (lf 17114587355) (lf 17114587355)) (node (lf 13872496543863466033208) (lf 120958896734228) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1646727) (lf 3293461) (lf 1153012775078117412) (lf 1646727)) (node (lf 12416589993) (lf 112159112495180) (lf 12416589993) (lf 12416589993)) (node (lf 12249124497688531386380) (lf 138554572243056) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 57731273498697) (lf 1022435873407041568) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456911) (lf 3359043) (lf 990896383974686776) (lf 11879456911)) (node (lf 3288703017) (lf 1144039658134208519) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595473) (lf 9371927886321861476428) (lf 132505178595473) (lf 132505178595473)) (node (lf 7315693645) (lf 1022425980218163268) (lf 7315693645) (lf 7315693645))) (node (node (lf 1532059) (lf 3457387) (lf 1532059) (lf 1532059)) (node (lf 101716906541208) (lf 8412724198492798189612) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101272265) (lf 1144052852273938516) (lf 15101272265) (lf 15101272265)) (node (lf 974899) (lf 1153002877996924942) (lf 974899) (lf 974899))) (node (node (lf 1297089471455625232) (lf 837768490630152199) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8412634141899923931268) (lf 1135006070466347060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345490653) (lf 1022418280012775438) (lf 141302345490653) (lf 141302345490653)) (node (lf 1711436586065756268) (lf 1153012774138593302) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 286739) (lf 9445881521099734106334) (lf 990893083426488346) (lf 286739)) (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973286983) (lf 131955086458956) (lf 5973286983) (lf 5973286983)) (node (lf 9445746397716005126304) (lf 1022431474555158548) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9597722763) (lf 3178789) (lf 1153049058962374692) (lf 9597722763)) (node (lf 26941055131685) (lf 1144027563506122759) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9298086856935755857978) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 124807187578918) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3211601) (lf 120960776110168) (lf 1220629)) (node (lf 3959840787) (lf 8264952087519248678956) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 1080977167783460942) (lf 1728659) (lf 1728659)) (node (lf 8523735143) (lf 140751448006736) (lf 8523735143) (lf 8523735143))) (node (node (lf 12684894357) (lf 3473785) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021037) (lf 138550545711156) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890977997) (lf 9372026976508780085344) (lf 123709890977997) (lf 123709890977997)) (node (lf 9224480056518695862450) (lf 1153030365788028942) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 3195139) (lf 7674638256163890004000) (lf 303109)) (node (lf 8412526040113556504708) (lf 15436128358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 15435874388) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 124809334931478) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758472331) (lf 3457325) (lf 1153022671488221232) (lf 13758472331)) (node (lf 130304007577741) (lf 139646433132549) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609439662223) (lf 9298167921729048674362) (lf 122609439662223) (lf 122609439662223)) (node (lf 1007727) (lf 124809335144496) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 3391835) (lf 1153030369411907652) (lf 1253401)) (node (lf 103916265447603) (lf 837764094328520748) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577716441) (lf 9371981930616901648462) (lf 16577716441) (lf 16577716441)) (node (lf 13577312605488510992464) (lf 5903597691702104670220) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805797007) (lf 3539327) (lf 10805797007) (lf 10805797007)) (node (lf 4228259873) (lf 8043708256622689763380) (lf 4228259873) (lf 4228259873)) (node (lf 15101321435) (lf 9372081028500401651824) (lf 15101321435) (lf 15101321435)) (node (lf 2023543) (lf 7231862348601457147924) (lf 2023543) (lf 2023543)))) (node (node (node (lf 204807) (lf 3260685) (lf 1153029267484344352) (lf 204807)) (node (lf 3825541157) (lf 102260219002885) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 138553498501216) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 140752723329050) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3391803) (lf 1153040263674527792) (lf 1140973581)) (node (lf 16040468623) (lf 1144034160575987719) (lf 16040468623) (lf 16040468623)) (node (lf 62127843418129) (lf 9371873843126332932172) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859787) (lf 124807724630084) (lf 1859787) (lf 1859787))) (node (node (lf 14563877013) (lf 3457381) (lf 1153043564356943952) (lf 14563877013)) (node (lf 9002857884217955877012) (lf 9371873825534146887724) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568620961942) (lf 1080989262411497556) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 9445818464107210014896) (lf 1153022669072302092) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14966513807) (lf 981879282806915079) (lf 14966513807) (lf 14966513807)) (node (lf 55530505150531) (lf 8855446060660679245876) (lf 55530505150531) (lf 55530505150531)) (node (lf 17114587343) (lf 1022435872064864268) (lf 17114587343) (lf 17114587343)) (node (lf 1040507) (lf 1153029266679037972) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646725) (lf 3227927) (lf 846777896021721124) (lf 1646725)) (node (lf 3020251171) (lf 1144026463994478597) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 139654889193596) (lf 121510062301387) (lf 121510062301387)) (node (lf 62129454243881) (lf 1044959918857977888) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587985) (lf 3227973) (lf 1153029269094957112) (lf 11879587985)) (node (lf 7583703081) (lf 1144040757645852677) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556881) (lf 8486529206778466173004) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 1022439174357893188) (lf 7315497005) (lf 7315497005))) (node (node (lf 14698373275) (lf 3375473) (lf 14698373275) (lf 14698373275)) (node (lf 34638576115739) (lf 9371972904725949218860) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 8486529214475047567450) (lf 52232909905947) (lf 52232909905947)) (node (lf 111830139851395718072385586) (lf 8191075022739054264334) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15100813465) (lf 927840484519739399) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 113262180548666) (lf 1630279) (lf 1630279)) (node (lf 141302345490641) (lf 1022431474152505358) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224522429) (lf 8560117995003019984918) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1335429) (lf 9408965512754617893054) (lf 1153025968546758682) (lf 1335429)) (node (lf 55528894341157) (lf 13825064967) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 13825114190) (lf 7047028805) (lf 7047028805)) (node (lf 843875) (lf 1044959918052671508) (lf 843875) (lf 843875))) (node (node (lf 10403045515) (lf 3309861) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 11068532859376786292772) (lf 123151745449991) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784527) (lf 1026922976333430842) (lf 52232238784527) (lf 52232238784527)) (node (lf 1080992019110461640) (lf 1022435873809694758) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182981044251920580612) (lf 3375445) (lf 127558114312296) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 112161729380396) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 8855419053356566134862) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114734831) (lf 1044959922616074328) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832607393) (lf 3391869) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 837768492375031860) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 9371981942711529554020) (lf 16980353243) (lf 16980353243)) (node (lf 8121131093) (lf 999920073085534222) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1351813) (lf 3514795) (lf 846777895753285664) (lf 1351813)) (node (lf 10847144904496058220550) (lf 16107233392) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302231115) (lf 17046683732) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229124) (lf 1022407285701640218) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7527046280383705464964) (lf 3309873) (lf 120958896963632) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 1008926172358901850) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125297806) (lf 9298239979323086733370) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 811051) (lf 124807187726392) (lf 811051) (lf 811051))) (node (node (lf 5972893719) (lf 3539291) (lf 1153043563551637572) (lf 5972893719)) (node (lf 99517816152213) (lf 7600977387255553949740) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577667223) (lf 1135020364117508174) (lf 16577667223) (lf 16577667223)) (node (lf 13577312604388730732592) (lf 7231790286609372577804) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12819112087) (lf 810742499852582956) (lf 12819112087) (lf 12819112087)) (node (lf 175926021586976) (lf 9298086853637220974644) (lf 175926021586976) (lf 175926021586976)) (node (lf 17114603743) (lf 1022399588180606988) (lf 17114603743) (lf 17114603743)) (node (lf 17114783975) (lf 7010555462912068419604) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335889) (lf 3244303) (lf 990906277968871456) (lf 335889)) (node (lf 7046897705) (lf 102263507845178) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 15301804132) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870068535266394310) (lf 1022413883174158368) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3522875) (lf 1153049059767681072) (lf 2214731789)) (node (lf 16040583311) (lf 1135030259721961477) (lf 16040583311) (lf 16040583311)) (node (lf 101553901350691461298454544) (lf 1080976068271833164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1663147) (lf 15235514556) (lf 1663147) (lf 1663147))) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 1044957174105440350) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 1080958476085788716) (lf 3825639449) (lf 3825639449)) (node (lf 66526963769429) (lf 1080990361923141716) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445818463007429755056) (lf 1153025967607234572) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 999887088542466190) (lf 94567060668460) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 55531042086981) (lf 8855464075059188760628) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 140752723214348) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089211) (lf 140752253517844) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1384601) (lf 3162395) (lf 882808892064038948) (lf 1384601)) (node (lf 3959775243) (lf 113258758045774) (lf 3959775243) (lf 3959775243)) (node (lf 121510062301381) (lf 8265060181606887161914) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227529) (lf 1022413883442593828) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1543675923) (lf 3227975) (lf 1153040264211398712) (lf 1543675923)) (node (lf 11879686289) (lf 1144046255204073479) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 8855473095452583051340) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175177901) (lf 1022435875957178438) (lf 16175177901) (lf 16175177901))) (node (node (lf 14698373275) (lf 3482023) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909018) (lf 1144008871808794668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844702937114) (lf 9371972930014716657754) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2007251) (lf 846773496498749454) (lf 2007251) (lf 2007251))) (node (node (lf 2885984291) (lf 981883680853491717) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 125356808634426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474265) (lf 1044959917650018318) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445872513900345131196) (lf 990896381692985366) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 90119) (lf 69826438225983) (lf 1153040261929697302) (lf 90119)) (node (lf 11208532131) (lf 1080962875541815348) (lf 11208532131) (lf 11208532131)) (node (lf 13893165251) (lf 139650460008506) (lf 13893165251) (lf 13893165251)) (node (lf 141302345441489) (lf 1022407285298987028) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1006739467) (lf 3211553) (lf 1153029267752779812) (lf 1006739467)) (node (lf 11611234443) (lf 1080977169327194190) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 9371864826031473524794) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642281) (lf 1022431475628900388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3422773267) (lf 3440973) (lf 140750240579646) (lf 3422773267)) (node (lf 132503030833297) (lf 1144052852273938439) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 9372026965513663807564) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 140754334302278) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403094669) (lf 3424627) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 12080283700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610379350171) (lf 9372081016405773746266) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023603) (lf 882808890587643918) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1597579) (lf 1157564759124345056) (lf 140752253567002) (lf 1597579)) (node (lf 125906229436579) (lf 14630821978) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 131955220676686) (lf 14027399367) (lf 14027399367)) (node (lf 1859779) (lf 1022407285433204758) (lf 1859779) (lf 1859779))) (node (node (lf 1155085) (lf 3309863) (lf 1153030367398641702) (lf 1155085)) (node (lf 97318390292621) (lf 131948912214021) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945547) (lf 8412697184591615311930) (lf 122609573945547) (lf 122609573945547)) (node (lf 1080992018976014504) (lf 1022418282294476848) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 810731505810817156) (lf 3539285) (lf 990900782423916606) (lf 810731505810817156)) (node (lf 31339638579221) (lf 125355869110316) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308436063486623764) (lf 9298167932724164952142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1958119) (lf 17181728988) (lf 1958119) (lf 1958119))) (node (node (lf 846764701211852940) (lf 3539325) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 174830805049402) (lf 9371783757939645825076) (lf 174830805049402) (lf 174830805049402)) (node (lf 1135030266232520908) (lf 1144039658134372452) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 7852564565) (lf 6789077440436839301140) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 319495) (lf 3227913) (lf 1153022670414479392) (lf 319495)) (node (lf 1035920284480454790) (lf 16912523388) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107521091) (lf 14630715482) (lf 6107521091) (lf 6107521091)) (node (lf 1892455) (lf 1022421579353014298) (lf 1892455) (lf 1892455))) (node (node (lf 1216014781350232070) (lf 3424565) (lf 1153029268558086192) (lf 1216014781350232070)) (node (lf 12819243179) (lf 1080983764853276679) (lf 12819243179) (lf 12819243179)) (node (lf 62127843434573) (lf 927853679062138956) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056429) (lf 120958627897400) (lf 2056429) (lf 2056429))) (node (node (lf 5972959257) (lf 3408225) (lf 999920076843630662) (lf 5972959257)) (node (lf 103915996881045) (lf 918828890037256236) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966907031) (lf 119854821228628) (lf 14966907031) (lf 14966907031)) (node (lf 141303419347153) (lf 1153009474932572172) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403111055) (lf 837764097616855084) (lf 10403111055) (lf 10403111055)) (node (lf 13356277955) (lf 98964100251700) (lf 13356277955) (lf 13356277955)) (node (lf 17114587355) (lf 1022413881831981068) (lf 17114587355) (lf 17114587355)) (node (lf 66527500640313) (lf 990893083023835156) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1187975) (lf 3195157) (lf 140752253616160) (lf 1187975)) (node (lf 11879653541) (lf 981896878013235276) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 138553901154406) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 891800693793931296) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3408193) (lf 1044938479991849016) (lf 5436219409)) (node (lf 1071961176731336846) (lf 1035953267547095140) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595529) (lf 8412697194487219961932) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584194637) (lf 17181925564) (lf 7584194637) (lf 7584194637))) (node (node (lf 1270064574753816586) (lf 3342697) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 101716906541208) (lf 981879284820557868) (lf 101716906541208) (lf 101716906541208)) (node (lf 12691792317210304249880) (lf 1144046255204073556) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007735) (lf 140752253452300) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 12080685108) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 9371981916323250487348) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401054597152) (lf 1022407284896333838) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436586065756268) (lf 1153009475603660822) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 155659) (lf 14093884496544365527102) (lf 1153049058022850582) (lf 155659)) (node (lf 8338730055520019054755) (lf 1144013269854748679) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 123158993305676) (lf 1646665) (lf 1646665)) (node (lf 9445746397716005191888) (lf 124807187431444) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 2885804043) (lf 3359011) (lf 999920074561929252) (lf 2885804043)) (node (lf 12550758563) (lf 1135020364117164039) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 8412643141396086767674) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807751488355205353373736) (lf 140752723410980) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 14161191059) (lf 3359055) (lf 140750777450566) (lf 14161191059)) (node (lf 3557187619) (lf 7527082324569524437036) (lf 3557187619) (lf 3557187619)) (node (lf 6107586579) (lf 981897974504915022) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 1044959922079203408) (lf 7584211047) (lf 7584211047))) (node (node (lf 14832328845) (lf 3408249) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 126455917625396) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 8855473106447699329120) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795)))) (node (node (node (lf 7158066364012550996100) (lf 141304291786976) (lf 6789149504627947126816) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 15301640197) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270277) (lf 14630469716) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 1022424877619511318) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3375405) (lf 7969822198936891752496) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8053751815) (lf 130304007577765) (lf 130304007577765)) (node (lf 131406606508239) (lf 9371927876426256826426) (lf 131406606508239) (lf 131406606508239)) (node (lf 893003) (lf 1022425978875985968) (lf 893003) (lf 893003))) (node (node (lf 152833727062022) (lf 3277145) (lf 140752253861950) (lf 152833727062022)) (node (lf 11363716797751741530132) (lf 138550008840236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14564352199) (lf 1026933972792016974) (lf 14564352199) (lf 14564352199)) (node (lf 1974385) (lf 140754334498910) (lf 1974385) (lf 1974385))) (node (node (lf 990895282450497676) (lf 3441023) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 2089151) (lf 8855355988668131672116) (lf 2089151) (lf 2089151)) (node (lf 69825498701903) (lf 1144040757646000230) (lf 69825498701903) (lf 69825498701903)) (node (lf 16980549813) (lf 7969714097152671875092) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1368199) (lf 3178765) (lf 1153025968949411872) (lf 1368199)) (node (lf 3825541159) (lf 17046683655) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 126458870415456) (lf 14698520779) (lf 14698520779)) (node (lf 65427989127207) (lf 1022435873004388378) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13892706443) (lf 3178809) (lf 8191291214212866113584) (lf 13892706443)) (node (lf 16040468647) (lf 1135026961187028997) (lf 16040468647) (lf 16040468647)) (node (lf 62127843418185) (lf 8855365009061525962828) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056431) (lf 140752723574840) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 3375461) (lf 1153040265822011472) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 8265069181109560524844) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917878626533526) (lf 1080987063388209236) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 132506789224625) (lf 1153018271025725452) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14966546575) (lf 94563637493767) (lf 14966546575) (lf 14966546575)) (node (lf 8338874188302428700867) (lf 8855419039062914973748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587343) (lf 1022424876948422668) (lf 17114587343) (lf 17114587343)) (node (lf 13872496543862660726840) (lf 140750106034196) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1187973) (lf 3326229) (lf 7231916400593078714404) (lf 1187973)) (node (lf 15637815465) (lf 112158239719431) (lf 15637815465) (lf 15637815465)) (node (lf 12249124496039062568972) (lf 139654083887216) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 57731273498665) (lf 120957017284640) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14026940559) (lf 3490115) (lf 1153025970560024632) (lf 14026940559)) (node (lf 62125695672361) (lf 1144039658738401380) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085556937) (lf 8855446073854818779212) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 1022431477776384068) (lf 7315693613) (lf 7315693613))) (node (node (lf 1794203) (lf 3506539) (lf 1794203) (lf 1794203)) (node (lf 12416516248) (lf 8855446056262632734764) (lf 12416516248) (lf 12416516248)) (node (lf 15101272217) (lf 8412724223781565628506) (lf 15101272217) (lf 15101272217)) (node (lf 811091) (lf 1153003977508569102) (lf 811091) (lf 811091))) (node (node (lf 1319065) (lf 918833285130780677) (lf 1319065) (lf 1319065)) (node (lf 1026930679425286276) (lf 1144013269855305780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123710025212065) (lf 124807187382286) (lf 123710025212065) (lf 123710025212065)) (node (lf 208915598835820) (lf 6789194535126662774806) (lf 208915598835820) (lf 208915598835820))))) (node (node (node (node (lf 548899) (lf 9445881521099734106302) (lf 1153022670011826202) (lf 548899)) (node (lf 29140078370853) (lf 13691297868) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047028807) (lf 13691191372) (lf 7047028807) (lf 7047028807)) (node (lf 9445746397715736690848) (lf 1022435872601735188) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 10403029131) (lf 3195173) (lf 6789194543922755797030) (lf 10403029131)) (node (lf 26941055131661) (lf 1144027564110495822) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 9371873833230728282170) (lf 52232238784583) (lf 52232238784583)) (node (lf 132506789404841) (lf 1022424878693253158) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801122323) (lf 3244369) (lf 999917877149286488) (lf 46732801122323)) (node (lf 11289668610479358230546) (lf 8855247897879028072492) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 14698569923) (lf 113257751412814) (lf 14698569923) (lf 14698569923)) (node (lf 7449927759) (lf 140754334384208) (lf 7449927759) (lf 7449927759))) (node (node (lf 14832378005) (lf 3187075) (lf 14832378005) (lf 14832378005)) (node (lf 16980091067) (lf 139650057355316) (lf 16980091067) (lf 16980091067)) (node (lf 15101305051) (lf 1135030259722158176) (lf 15101305051) (lf 15101305051)) (node (lf 2007157) (lf 990906276760911886) (lf 2007157) (lf 2007157)))) (node (node (node (lf 565253) (lf 3227907) (lf 7969786161343779700768) (lf 565253)) (node (lf 8412526040113757855876) (lf 15435874311) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638143177) (lf 16107044948) (lf 15638143177) (lf 15638143177)) (node (lf 134705812644037) (lf 1044959918186889238) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 11611021453) (lf 3522861) (lf 891816092124102704) (lf 11611021453)) (node (lf 103915460010125) (lf 139646903238740) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 9371954898024021098554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 909387) (lf 1044959919931719728) (lf 909387) (lf 909387))) (node (node (lf 1677910037) (lf 3440987) (lf 1153035866970128452) (lf 1677910037)) (node (lf 101716973740181) (lf 8043618180232095678508) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967054487) (lf 1080977168320561230) (lf 14967054487) (lf 14967054487)) (node (lf 13577312605488510992432) (lf 7674485122781442850828) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12819112091) (lf 8926167047) (lf 12819112091) (lf 12819112091)) (node (lf 3825606689) (lf 8265069185507607035956) (lf 3825606689) (lf 3825606689)) (node (lf 123710025195727) (lf 1144052852273938552) (lf 123710025195727) (lf 123710025195727)) (node (lf 8523817079) (lf 990882087907393556) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 335879) (lf 3326221) (lf 8191246169420499304480) (lf 335879)) (node (lf 7046766629) (lf 102263641767994) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 139653010145376) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563297027211302) (lf 140754333941786) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3440955) (lf 999920075367235632) (lf 2214731791)) (node (lf 11476983951) (lf 1144034161180262490) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192777) (lf 1008918473160163404) (lf 62128917192777) (lf 62128917192777)) (node (lf 1859755) (lf 124807858847814) (lf 1859755) (lf 1859755))) (node (node (lf 12416458905) (lf 3506533) (lf 1153049061915164752) (lf 12416458905)) (node (lf 9002857885867424645268) (lf 1008900880974118956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568218308758) (lf 125352379449428) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 8892402629997261095088) (lf 972880883000999948) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966841495) (lf 981879285827190828) (lf 14966841495) (lf 14966841495)) (node (lf 55531042021443) (lf 9298167918430513791028) (lf 55531042021443) (lf 55531042021443)) (node (lf 1843297) (lf 124809334849548) (lf 1843297) (lf 1843297)) (node (lf 1007707) (lf 1153030366190682132) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1253521) (lf 3277079) (lf 7231952429390097743908) (lf 1253521)) (node (lf 3959791659) (lf 1144026463994478599) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 7600977394952135344186) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500755017) (lf 140752723378208) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027071633) (lf 3260741) (lf 1153030368606601272) (lf 14027071633)) (node (lf 7583703057) (lf 1144040757645852679) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353737) (lf 8855464088253328293964) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 1044959921273897028) (lf 16175177957) (lf 16175177957))) (node (node (lf 12550627475) (lf 3408241) (lf 12550627475) (lf 12550627475)) (node (lf 34638576050203) (lf 9371981911925203976236) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8855464095949909688410) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023669) (lf 1153009475066789902) (lf 2023669) (lf 2023669))) (node (node (lf 15100813465) (lf 927840488345157684) (lf 15100813465) (lf 15100813465)) (node (lf 56630151028807) (lf 12482936890) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025113761) (lf 1022435872199081998) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664395965) (lf 1153022669743390742) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1138823) (lf 141304359002353) (lf 1153029267081691162) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 13825531982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 119860592590926) (lf 5973352521) (lf 5973352521)) (node (lf 811075) (lf 140752723279892) (lf 811075) (lf 811075))) (node (node (lf 13624270987) (lf 3326245) (lf 120958896881702) (lf 13624270987)) (node (lf 11068532859376786292748) (lf 125353386082388) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104501263) (lf 1080966172667183162) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080992019110461608) (lf 124809335062566) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 83418980840614172431630340) (lf 3391829) (lf 17181671612) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 113261241024556) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 981897976518230094) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194319) (lf 140752723837016) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684796045) (lf 3416479) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 139103322218701) (lf 1080989262948466788) (lf 139103322218701) (lf 139103322218701)) (node (lf 8121131061) (lf 140752253468686) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1613957) (lf 3547567) (lf 7010591498306157215776) (lf 1613957)) (node (lf 1324114368224616454) (lf 983045) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 6107537483) (lf 123159932829786) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229092) (lf 1022408385213284378) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3162419) (lf 140750106263600) (lf 1171471)) (node (lf 8707655931444491223180) (lf 1026940570734198874) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125265038) (lf 9372026955618059157562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 614443) (lf 1022424879901212728) (lf 614443) (lf 614443))) (node (node (lf 2214797333) (lf 3162463) (lf 1153049061109858372) (lf 2214797333)) (node (lf 103916265447589) (lf 918828887621337132) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967005383) (lf 1144027563506466894) (lf 14967005383) (lf 14967005383)) (node (lf 132507192074417) (lf 1153002877862707212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14966595735) (lf 11543085061) (lf 14966595735) (lf 14966595735)) (node (lf 175925618933792) (lf 9371873829932193398836) (lf 175925618933792) (lf 175925618933792)) (node (lf 1843423) (lf 1022401787203895308) (lf 1843423) (lf 1843423)) (node (lf 2089207) (lf 1153018271562596372) (lf 2089207) (lf 2089207)))) (node (node (node (lf 598033) (lf 3260687) (lf 8191291205416773091360) (lf 598033)) (node (lf 11342766245) (lf 1144016568389681157) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 138553766936676) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 1022418281220735008) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3211583) (lf 882808893406216248) (lf 3288473613)) (node (lf 855780697633505422) (lf 1135030259721961479) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 101553901350691461164236816) (lf 112158239785036) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9224444023323630321834) (lf 16846127292) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1269787) (lf 3424615) (lf 140752388325470) (lf 1269787)) (node (lf 8120639541) (lf 94566053740588) (lf 8120639541) (lf 8120639541)) (node (lf 53332287332377) (lf 126451891093588) (lf 53332287332377) (lf 53332287332377)) (node (lf 974965) (lf 1153029266142167052) (lf 974965) (lf 974965))) (node (node (lf 999903581619568790) (lf 1135001673158066220) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 97926090784102505085681668) (lf 1026919679140855860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332287299617) (lf 140754333827084) (lf 53332287299617) (lf 53332287299617)) (node (lf 2056411) (lf 1153043560330412052) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1646745) (lf 3195163) (lf 972880884611612708) (lf 1646745)) (node (lf 10994520700901422022666) (lf 981897977524863054) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724033677) (lf 8412634134196832010298) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454227497) (lf 1022418281489170468) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 3260743) (lf 999920075904106552) (lf 1812111379)) (node (lf 16174686381) (lf 1144046255808168048) (lf 16174686381) (lf 16174686381)) (node (lf 8855378520966094717072) (lf 1035940072535146572) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16980484325) (lf 124809335324742) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805797013) (lf 3506545) (lf 10805797013) (lf 10805797013)) (node (lf 11585104751532957843482) (lf 9372080991117006307372) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696388194831515674) (lf 1035947769116541018) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007219) (lf 8191147080333092323342) (lf 2007219) (lf 2007219))) (node (node (lf 3422855203) (lf 981883680853491719) (lf 3422855203) (lf 3422855203)) (node (lf 12027736542807803314182) (lf 126456320278586) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123709890961569) (lf 140752723230734) (lf 123709890961569) (lf 123709890961569)) (node (lf 9445872513900345000124) (lf 1153025968278323222) (lf 9445872513900345000124) (lf 9445872513900345000124)))))) (node (node (node (node (node (lf 155655) (lf 14093884496544902529118) (lf 999920073622405142) (lf 155655)) (node (lf 11476967587) (lf 98964972961844) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 113263388508236) (lf 15503777987) (lf 15503777987)) (node (lf 123709622460577) (lf 1022408384810631188) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1812045835) (lf 3244321) (lf 1153030367264423972) (lf 1812045835)) (node (lf 1400995) (lf 113258624122958) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 927843783457488954) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 108807456308923179341512744) (lf 1022435873675477028) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10134659219) (lf 3457357) (lf 120959433932868) (lf 10134659219)) (node (lf 1080961228892078224) (lf 1144052852877934716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107603027) (lf 1135019264605880396) (lf 6107603027) (lf 6107603027)) (node (lf 15906480301) (lf 1022435876628267088) (lf 15906480301) (lf 15906480301))) (node (node (lf 12684845205) (lf 3539315) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 119858847760436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 8486529217773582450784) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056419) (lf 999902480899489806) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335443) (lf 141304291885296) (lf 1153043560733065242) (lf 1335443)) (node (lf 99517413531813) (lf 14630838362) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 13825409102) (lf 14564270279) (lf 14564270279)) (node (lf 1859747) (lf 1022408384944848918) (lf 1859747) (lf 1859747))) (node (node (lf 42334217707533) (lf 3326247) (lf 1153035864956862502) (lf 42334217707533)) (node (lf 103915460059277) (lf 131948912214023) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 8855419042361449857082) (lf 114912858300559) (lf 114912858300559)) (node (lf 909421) (lf 124807187660848) (lf 909421) (lf 909421))) (node (node (lf 1237015) (lf 3178841) (lf 1153030369009254462) (lf 1237015)) (node (lf 29140480991253) (lf 126455380754476) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 9371954909019137376334) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114718415) (lf 17181925596) (lf 17114718415) (lf 17114718415))) (node (node (lf 990879889287708812) (lf 3359103) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564859) (lf 918833285667848244) (lf 1564859) (lf 1564859)) (node (lf 1826911) (lf 9298240003512342544486) (lf 1826911) (lf 1826911)) (node (lf 7852564533) (lf 1153003977911222292) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 581639) (lf 3260681) (lf 120958896832544) (lf 581639)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (node (lf 6107521035) (lf 138553095848026) (lf 6107521035) (lf 6107521035)) (node (lf 65428391796839) (lf 1022424877887946778) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1187983) (lf 3473717) (lf 8191246178216592326704) (lf 1187983)) (node (lf 11879669903) (lf 1080983766396960858) (lf 11879669903) (lf 11879669903)) (node (lf 44535523155985) (lf 8043708269816829296716) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941707) (lf 124809335210040) (lf 1941707) (lf 1941707))) (node (node (lf 5973155865) (lf 3473761) (lf 140752253927494) (lf 5973155865)) (node (lf 134702859460757) (lf 9298077842039919706156) (lf 134702859460757) (lf 134702859460757)) (node (lf 16577716375) (lf 1144034160575987796) (lf 16577716375) (lf 16577716375)) (node (lf 132507057660081) (lf 7231862344203410636812) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819062935) (lf 837764097751072812) (lf 12819062935) (lf 12819062935)) (node (lf 13624713411) (lf 1135006070466052148) (lf 13624713411) (lf 13624713411)) (node (lf 1827035) (lf 1022418279878557708) (lf 1827035) (lf 1827035)) (node (lf 13872496543863466164312) (lf 1153022669609173012) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1253511) (lf 3227925) (lf 1153043561135718432) (lf 1253511)) (node (lf 12416524453) (lf 1035940073541779532) (lf 12416524453) (lf 12416524453)) (node (lf 59928551661581) (lf 139653412798566) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454243941) (lf 1022425977802244128) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731956877) (lf 3522881) (lf 140750106329144) (lf 9731956877)) (node (lf 1071961176328683662) (lf 1035953267681312868) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 8855419052257054507084) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194605) (lf 1022424880303865918) (lf 7584194605) (lf 7584194605))) (node (node (lf 1269907) (lf 3359083) (lf 1269907) (lf 1269907)) (node (lf 12416614568) (lf 9298140892434703007788) (lf 12416614568) (lf 12416614568)) (node (lf 12691900403601361141784) (lf 138546787582036) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 974947) (lf 1153043559793541132) (lf 974947) (lf 974947))) (node (node (lf 6509830169) (lf 12080701492) (lf 6509830169) (lf 6509830169)) (node (lf 125907840344261) (lf 1080962874669400116) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025212121) (lf 1022408384407977998) (lf 123710025212121) (lf 123710025212121)) (node (lf 208915598884980) (lf 1153011674626949142) (lf 208915598884980) (lf 208915598884980))))) (node (node (node (node (lf 286731) (lf 115457101795695841518534718) (lf 1153009475872096282) (lf 286731)) (node (lf 1351717) (lf 1144013270459334708) (lf 1351717) (lf 1351717)) (node (lf 4899528773) (lf 125358016593996) (lf 4899528773) (lf 4899528773)) (node (lf 8302034753247350751392) (lf 1022424877485293588) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 2885902347) (lf 3424547) (lf 140752253648932) (lf 2885902347)) (node (lf 12550758539) (lf 1135020364855738446) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 8855364999165921312826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404901) (lf 1022413883576811558) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403111059) (lf 3457359) (lf 120960239239248) (lf 10403111059)) (node (lf 3557187603) (lf 810742496564248620) (lf 3557187603) (lf 3557187603)) (node (lf 1794259) (lf 1008919572671791182) (lf 1794259) (lf 1794259)) (node (lf 8523751535) (lf 140751447810128) (lf 8523751535) (lf 8523751535))) (node (node (lf 14832607387) (lf 3424633) (lf 14832607387) (lf 14832607387)) (node (lf 139100906021045) (lf 131953475846196) (lf 139100906021045) (lf 139100906021045)) (node (lf 9224362949183415074970) (lf 9371981940512506298464) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1859763) (lf 1153029266276384782) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 141304157569248) (lf 7305658338692754096160) (lf 106501)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 15033172052) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 1022425977131155478) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9887797121270329483268) (lf 3391789) (lf 990893084902883376) (lf 9887797121270329483268)) (node (lf 103915728511117) (lf 9060679764) (lf 103915728511117) (lf 103915728511117)) (node (lf 122609573945487) (lf 8855446063959214129210) (lf 122609573945487) (lf 122609573945487)) (node (lf 892971) (lf 1022431476434206768) (lf 892971) (lf 892971))) (node (node (lf 1253527) (lf 3342681) (lf 1153043563148984382) (lf 1253527)) (node (lf 11363716796102272647188) (lf 139649520484396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564352151) (lf 1035941172046774350) (lf 14564352151) (lf 14564352151)) (node (lf 62129856913489) (lf 140753059471464) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 990895282853150860) (lf 3473791) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4228325425) (lf 9371864822732938641460) (lf 4228325425) (lf 4228325425)) (node (lf 69825364451407) (lf 9372081023002843512934) (lf 69825364451407) (lf 69825364451407)) (node (lf 16443547829) (lf 1153009475469443092) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1630343) (lf 3195149) (lf 7305793446681575456800) (lf 1630343)) (node (lf 7046766631) (lf 17046757502) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 57731273252903) (lf 124809334964250) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695887) (lf 3277113) (lf 1153035865627951152) (lf 1695887)) (node (lf 12819243151) (lf 1135026961187028999) (lf 12819243151) (lf 12819243151)) (node (lf 62128917192781) (lf 927853681478058060) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958091) (lf 140749837393976) (lf 1958091) (lf 1958091))) (node (node (lf 14563877015) (lf 3391845) (lf 999920077514719312) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 927836089292013612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621060246) (lf 1144037459110920276) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 141303419117745) (lf 846777894411108364) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14966841499) (lf 94567060373548) (lf 14966841499) (lf 14966841499)) (node (lf 1613893) (lf 9298140896832749518900) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1022425976460066828) (lf 1827023) (lf 1827023)) (node (lf 13872496542763149099064) (lf 990896381558767636) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1253509) (lf 3162391) (lf 8560081973902582349860) (lf 1253509)) (node (lf 15637881001) (lf 112159246712908) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531337228) (lf 16912449656) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66528037642343) (lf 124809335013408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456909) (lf 3178821) (lf 990899682509619256) (lf 11879456909)) (node (lf 3288702993) (lf 126451891093511) (lf 3288702993) (lf 3288702993)) (node (lf 132505178579145) (lf 1008918474770874444) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389501005) (lf 1022435875822960708) (lf 8389501005) (lf 8389501005))) (node (node (lf 12550627475) (lf 3539307) (lf 12550627475) (lf 12550627475)) (node (lf 101716906541208) (lf 9298167914032467279916) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866572952) (lf 9298167939321234718810) (lf 123159866572952) (lf 123159866572952)) (node (lf 811059) (lf 1153006176531857422) (lf 811059) (lf 811059))) (node (node (lf 1319057) (lf 918833288956182580) (lf 1319057) (lf 1319057)) (node (lf 1026932878448541828) (lf 9372080995515052818484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123710025179345) (lf 1022424877082640398) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304224719037) (lf 1153018271696814102) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445881521099733975230) (lf 120958896783386) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 13691314252) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436416069) (lf 138552156323916) (lf 5436416069) (lf 5436416069)) (node (lf 9445746396616225063072) (lf 124809334915092) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 11476770955) (lf 3227941) (lf 8560081975002093977638) (lf 11476770955)) (node (lf 24741897609229) (lf 119855827861588) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 981886979388637242) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789388489) (lf 1022425978204897318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801155093) (lf 3260753) (lf 140751985410136) (lf 46732801155093)) (node (lf 12550840499) (lf 9371756731943835041836) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1135020364117213262) (lf 14698569875) (lf 14698569875)) (node (lf 8523735119) (lf 124809335472216) (lf 8523735119) (lf 8523735119))) (node (node (lf 12684894349) (lf 3219847) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 7527109350565335220276) (lf 12685058221) (lf 12685058221)) (node (lf 139103053766861) (lf 1035953266674679908) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389599349) (lf 1153035863346249742) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1155205) (lf 3260675) (lf 990888685782564896) (lf 1155205)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 983124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108474179749) (lf 140754333909014) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13758505101) (lf 3211569) (lf 936852088397889584) (lf 13758505101)) (node (lf 130303739076749) (lf 139646433132551) (lf 130303739076749) (lf 130303739076749)) (node (lf 8191291231262545068174) (lf 8855464078357723643962) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 909355) (lf 140752723509296) (lf 909355) (lf 909355))) (node (node (lf 2214797335) (lf 3473755) (lf 1153040265016705092) (lf 2214797335)) (node (lf 103915996995749) (lf 837764096744439852) (lf 103915996995749) (lf 103915996995749)) (node (lf 16577667271) (lf 9298239990318203011150) (lf 16577667271) (lf 16577667271)) (node (lf 13577312605488510795824) (lf 1152999579327774732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14966595739) (lf 125353386082309) (lf 14966595739) (lf 14966595739)) (node (lf 175926021652528) (lf 8412643138097551884340) (lf 175926021652528) (lf 175926021652528)) (node (lf 15101321435) (lf 1022395190134030348) (lf 15101321435) (lf 15101321435)) (node (lf 8121147495) (lf 1153011674492731412) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 598023) (lf 3162383) (lf 8560181050895361425440) (lf 598023)) (node (lf 3825606697) (lf 981886982408585274) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 126459138850916) (lf 14698504387) (lf 14698504387)) (node (lf 135805324288167) (lf 1022407286104293408) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473615) (lf 3473723) (lf 140752253747248) (lf 3288473615)) (node (lf 12819193999) (lf 1026943867054456839) (lf 12819193999) (lf 12819193999)) (node (lf 101553310987325458780586000) (lf 1026932871938080844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056395) (lf 124808529936464) (lf 2056395) (lf 2056395))) (node (node (lf 14563942553) (lf 3539301) (lf 140752254074968) (lf 14563942553)) (node (lf 1515577) (lf 1026915279752036396) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 1135032458745249876) (lf 1777753) (lf 1777753)) (node (lf 9445818464107209818288) (lf 140750105968652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14966841487) (lf 1080958476085460999) (lf 14966841487) (lf 14966841487)) (node (lf 46734412161093) (lf 9371954894725486215220) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690018385) (lf 1022439170599796748) (lf 53332690018385) (lf 53332690018385)) (node (lf 1007675) (lf 1153035863748902932) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384593) (lf 3293463) (lf 990893084097576996) (lf 1384593)) (node (lf 3020251147) (lf 1144026464598868044) (lf 3020251147) (lf 3020251147)) (node (lf 121509793849541) (lf 918836584202731578) (lf 121509793849541) (lf 121509793849541)) (node (lf 66527500754985) (lf 140754333990944) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 3342661) (lf 1153035866164822072) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 1144040758250029158) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353681) (lf 1026932873280389196) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 140752723673156) (lf 16980517101) (lf 16980517101))) (node (node (lf 14698111123) (lf 3441009) (lf 14698111123) (lf 14698111123)) (node (lf 32439015923739) (lf 9372026947921477763116) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002698) (lf 1026940569861783642) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056437) (lf 1153011674090078222) (lf 2056437) (lf 2056437))) (node (node (lf 1335331) (lf 98961684070407) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 119859250413626) (lf 56630151012419) (lf 56630151012419)) (node (lf 141302345490593) (lf 124809334865934) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104127525053) (lf 120958896750614) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1204359) (lf 141304359002337) (lf 1153030366593335322) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 1089620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 123159127523406) (lf 7047094345) (lf 7047094345)) (node (lf 811043) (lf 140754333892628) (lf 811043) (lf 811043))) (node (node (lf 11476885643) (lf 3162407) (lf 140750106181670) (lf 11476885643)) (node (lf 11068532857727317475340) (lf 126450682986501) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929465414) (lf 102262635135034) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 1044959919260631078) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10182981059645284720644) (lf 3424597) (lf 140752388063326) (lf 10182981059645284720644)) (node (lf 12550824083) (lf 11543412780) (lf 12550824083) (lf 12550824083)) (node (lf 48933972254741) (lf 9298140911126400680014) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974511) (lf 140754334449752) (lf 1974511) (lf 1974511))) (node (node (lf 14832279693) (lf 3441021) (lf 14832279693) (lf 14832279693)) (node (lf 1135011022429913260) (lf 8412553066105004310580) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101305037) (lf 9298240002412830916708) (lf 15101305037) (lf 15101305037)) (node (lf 8389566565) (lf 1153043559927758862) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7969822190140798730272) (lf 1105927)) (node (lf 1324114368157466630) (lf 1089656) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5302214723) (lf 125358956118106) (lf 5302214723) (lf 5302214723)) (node (lf 8707908163813707907236) (lf 1022413882771505178) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1215980696489771014) (lf 3309875) (lf 990896383437815856) (lf 1215980696489771014)) (node (lf 8707709976289488486540) (lf 1026940570868416602) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092016033906830) (lf 1135009369001230394) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 109412288176133264657432618) (lf 1022425979412856888) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3825410069) (lf 3318163) (lf 990906280519008326) (lf 3825410069)) (node (lf 103916265447573) (lf 8043699245025388494892) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967005335) (lf 9372081009808703979598) (lf 14967005335) (lf 14967005335)) (node (lf 141303419363537) (lf 1153003977374351372) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12819112079) (lf 11543814188) (lf 12819112079) (lf 12819112079)) (node (lf 1597507) (lf 1008905279020630068) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 1022405085738827788) (lf 15101321423) (lf 15101321423)) (node (lf 2023655) (lf 846777894947979284) (lf 2023655) (lf 2023655)))) (node (node (node (lf 335897) (lf 3293455) (lf 1153035864554209312) (lf 335897)) (node (lf 11879653543) (lf 1144016568389681159) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921925) (lf 139653278580836) (lf 44535388921925) (lf 44535388921925)) (node (lf 8781695141208057757862) (lf 124807187529760) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 3244351) (lf 936852088934760504) (lf 5435957261)) (node (lf 1071961176731369638) (lf 1135030260460388448) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573325) (lf 1135019264605585484) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941613) (lf 124809469460574) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707987) (lf 3457383) (lf 140753059414120) (lf 50031738707987)) (node (lf 8120639529) (lf 1135001672419541036) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865737) (lf 1135033558256894036) (lf 66526426865737) (lf 66526426865737)) (node (lf 958563) (lf 1153030365653811212) (lf 958563) (lf 958563))) (node (node (lf 999903581619568782) (lf 1144008871808172037) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926681079912863791333380) (lf 9371972909123995729972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457315920) (lf 1022398488803180558) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2056379) (lf 1153049057888632852) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646761) (lf 3244315) (lf 120958896865316) (lf 1646761)) (node (lf 1417387) (lf 1008919575289135182) (lf 1417387) (lf 1417387)) (node (lf 130306960662733) (lf 8855355991966666555450) (lf 130306960662733) (lf 130306960662733)) (node (lf 66527500738633) (lf 124807187562532) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3422724115) (lf 3342663) (lf 140752253812792) (lf 3422724115)) (node (lf 16174686377) (lf 138547525812344) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966672) (lf 9371981929517390020684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 15906676941) (lf 1022439174492110918) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805797005) (lf 3539313) (lf 10805797005) (lf 10805797005)) (node (lf 11585104749883086422042) (lf 102266661453876) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825607806998102042) (lf 9371981937213971415130) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056439) (lf 1153018271159943182) (lf 2056439) (lf 2056439))) (node (node (lf 2886000675) (lf 981883683873701940) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 131953878499386) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 141302345474257) (lf 140754333843470) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513899808129212) (lf 1153029266813255702) (lf 9445872513899808129212) (lf 9445872513899808129212)))))))
set_option maxRecDepth 524288 in
private def p39416 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1942422c989108a018a95fc91903d6238444552bd89b64a2e9458062a51b018c946821ca5771e7c374861906a2083c31887e5257325444c8899ea56f053404052b58a6214e40f052b3924e21be4ca886ea56305547824983933a260c3b952af8a3e211e4238062a55b07ac94dd29b10e54aae4948865932e2192954c0630152213e94a8842825703ec095410d821a213a953c4f701014a96024804d05c14a8e3d38985932226143b948c3933a230a495c98912554a864418857932a215a94fc1eb253b24ac94dc989110d4a661d18c02a52f244c94ac997109d3cc60ab8f0581e60202751cf311d46193c782529381ea0202948c84f132e21c255ecabf157a0202947c063043e4a3644a8842908f211c08d897110d1473e03191cf12594a2e422898912294a2602482e6912f262444b528781da0202942c3010101459e8b383b6a5070564040528184ea0df293fc2fd0e3e0b8a8d5d1690f4246aa93ec16b22e30e448b8527b863e0c7490a527991b623a449d527791d2236a4afc97b12bd49d6302854c934f269c46888098fa620243b58378a4e7467c4cc527181ee140c937c07f060d240e481926d933a2512486c9a9121949ae3dc8713100d46b6369878d0b1d24ce49991aca4d30e54933c16b24cb0a243ef83a7070d498e34e926184d60dba92fc4e1097149762248486a4b710bc04052598dee20b292bc1eb02c6220c43dc99510f549568e780628a2f1f7c36d828d051e145a929c6590d4120fe41f88aca4a31be43a8524f8e1e201a4b5c96b0d7d493638d8812a4971ef440952178fbe1e4418e831f242e1642924c7df0b161e441c548399072266a923c4c50e6d47ee3ea843d0dde47ea922c2890db9490e21e9168a483033c25d523f85120e4491ec70701720afa91dc7df07521ca43de881aa41b26a449851ad8faa15ec2bc86b5241920363e9880c92931c5c40649338fa2269c4d5883f1072266449991ac907720ec4a452298de248a440343ab8fbe0eac40d52398fbe0e9c1c552378fbe0eac394881aa46b1f7c0bd92088aa724c441f89730e6d15362a987830a9948ce22a845100591f8e3e987e323d648c63e987b90e26202232ac61b0ca948be311872308121efc331522d8f422f12915c6ef0fdb1e843f65229a3d61fa2913c81d10294896131825d0c79259e41f89670d7d488e37d82fd057524e641d8938a4431bbc90fc5af0fa648743f18999107e24c44d3916ea43b16bc22087170fa61d743b0880709fe15da90dc99d1265486622c921788ae00b290ac44f089600b2909c80709ff13fc499521185e21cd2907c95d135948363b48806a4171894313802ca413143c2e38590a40f2684483c97b120d48162ce87030ffd480e39a9201933626744ba51ffa2ca25ca8fec707237d47ee4d588391266269c41f89990fc61d842bb51f98e1e47de3e98808a3eb0bc439b51d78fbe0e9c14491d6a3e718843d586fd0c7947c60678289074e0b8a8f7c6210e0246fa8f6c0b9057947ae8e989a692bb26444ae436986d21afa8f4c4c10e6d479e35f893712f625aa8f2c0b90581478e37191e18fa21f8a403c7d3100d477e2608732a3bb20fc3f551db8aee11ac8ecc931135224028ebc16b0715475649891d3935226628e8c1070249233e03188cf239f25c442351cd878a102a8e5c03d013211e405d435580760974102823086970d2c3be8354a3932194086c9971109042e086810b0f25471e18b8382a38b1e143c8854a9f933f2419290e0a38714ac2998792a38300e40a88080a0af0814117505184be097415d504fa09e415c2079050a09f105420d904ea37f1f7c14186dca37b1c8c22486dc80030044000851f07b90ade01b82b7090602ea8ddc04d04c202028dcc27f0e0e150e22686dc8a7b150c29e8792a36f013c2148080a36b41a4398905ea3670abc1834895932e225200dc04d003546c612e804d040a091200dc245003602028d7c011000a000403183f9108223e64ca88f889db13b404047eb93321faa8d6c5790af61d848d5c6ad0fd546a63ec86fd0f561fea8d3c433010146968d087eb2347266441f88d113020de435d8772a3431aa4357877306f226144c888d492db242435f883b12d905e639584be82ef05dc0bc802ca33f26a4468519da312177a27fc839135513e627c807909fd466e261843b08d5145628a8590a33309fc06782e2a2f318643d386ed22f1464e3ee85992325465e498850707b620fc48d8520a32b077416781daa323166c0b687d92321464e0b691918b8e463e287858a8c77188431d518d90e6262442d518b841e0ba414d516f8fa61c5c22088070ed215da473c7dd22dd20f641e88e6a31345944a151878fd21abc1bc51858fba143c2e184530b11460e3ee850f0b86114c2c851818f461bc43f2517b8fa64602469c7d322f620fc4cc917511a620e44d59181901620343ae86a70fc945d61bd876322e945fe4d5917d933a234a8bdc7d311a2269c1bd876b101545e610d8632a2ef130c2ef517586fa1abc3f251738fa624c4499883f107226644d587e30d4e201a8b8c283070d45be229850f0b2125a635f89ab06d326744b4436786d201ec1b3516d8f2e1bbc3f2516b8f3a0d743e551698faa141c2bb516791c645964d489a6a2c71bc43f445178b1e145628a851700591a7603a807b060d1a6e34d807f0d39) (ReplayFast.packedGroup 6 0x4782993c59f0c2d4c9612d824d09454c8e1ed91389303486c41c8980a64304a44378836a63f1eac31d531d8e061fe298dc6c70ff14c66394924a90331ca440c53178c5e4c4e29092d592462552969c6ef23c14b2e22991e4a5831c9c92552bb8b461c0c3ff52b187b644ea940c7030b461fe2914c43d0aed489e2c98588a3cb16542c451db84ca08d28d9c26d0d3d46ae2208576a34b148448f8934a3431e6c2ad87c6a30f1bbc3f1517587b618ba8b7c6210c7618fc3bb87af04ca1b74150822ca2c709b435144b78d9e12da4d4c9390aed26760239312932f00bc96949958fa24aea4c8c7d523b5263e3e8922893131f448d249878fa2461a4c0c7d1235514563ee85148d571aac8d0497b8fa245d24bcc5af22dd128e30d84a292e31f7c96a412b808604aa4b7c61b25811f6e3ed92ca92d709ac95849658fae4a024b1c7d122c525860a6836492b31c1c8f249518fb6489a000c4190001253e07791b286fb1f5c1be462f8c3218ba08cc0310231194630d8650843f00cc10f42218066088210ec03304390f7e01a83de87bb00d41ee43e1806a0f82056c02f015902a601780a8815700bc05540af805e02ba096c043025904a60218128823b00c408e40bf808202fa060c0410181031602080c48477011411d4239808a08e211fc045047d047e018811e87c700d41f1423d808a08f208dc03102350fee02383fa87fb011c1fe43f9808e0fe21ffc04707fd202e3e9880a8ca7186c32948af933a22ba48ec99d1239252e4ce894e915326a4454489193522242424c9a9109125064d48958802f25c400b48f592e223d244cc9711131214e4b88852917325c445c485d92e2217248bc971122d23f64b888fc906b262441a48fb93122582479c98911e5228e4c488a290e7262443948679312219a474c98911f5232e47488ca916b23a445a43c392960f0a491c94b124524264a58908927f25ec4b5420392f6080a49ec97b12f1212e4c8884a925f26444c748c59322231248fc991123d24664c8895091c323844a048f791c223da47fc8e112c923c6470892e91db238448c48eb91c223fa447c93f111d22fe49f8962917724fc45d48a5927e229244dc93f113520ce4cb8832917b265c478487d932e21f218ac995062909f64ca827c9063265441848ab932a24f244fc995113d1dce4c38772915326043b946bf92de1afa1e1c8ed0785224647583c2862b22f418a488f917e0c5213ec8a904f92236455827c84072244101484b911e080a424c88d0405018e42580629087212403148419086018a41bc84100c5005e41b8016906b20d400b48339066005a98ac3db0dd61e9423680a50582083c31949498fa625221bcc7d706f10dee3eb837a86ff1f5c1bf47e98fa21fa28b6c7d122d9203e3e9880e8af71f542bd457f8faa15fa2bbc7d50aed15e63ea85788afb1f542be46318c3218c2319c6190c650f2e02783caa5ef189497b52cf8fb64b3a966c623259949b637c926ca5df1be497751718fbe45c293ec7df24f949fe13f927ea49b1f6c926524b8fb6492a912c6212449474601c91d0a39b013c8e651f18e5647c2902c7d9240948263ee9208a31f1f748c751c78fbe471a82bc25d20ad0ade07882b6848b0134122440b809e102a40bc7db102d20563ed881490331f6c40c48138fb6204a40dc7db103508be01d822e8b1b1f742c6458b8fba162a1c5c7df071516463ee85908b131f742c4458f8fba163a3fec7d90ff90836313820c879b18941e646638c46198a05dc0370175049601c81248c7b188431e46418c421902330c6230cc1197e311865e8cbb188c32e465b8c46196a116c03b045908d601d8234846300ec1184233807608ca1f5c03d07d50fa601e83e887df00f41f743ed807a0fb21f8c03d07e10e0e3ef8382870b1f7c1c243878fbe0e1a1c4c7df071146063e891808c7f188431f46438c42190a400c7d910011ffe3ec87fe8ff71f643fd47f98fb21fe26c2c7d11b094b8601d92e0a5bb1bec96e51ad8fba46b2418c831002d4c4e072841125794c46031811910ca210a987c79302224c1a986c6d5051e0a343c9930b8a22144c0165309a09244442ee9116a60f1b5436980a324154c1682490e7076a42f2981c1af0352025405d44a38e26194a1e5c4a30796102a980c6ed04360a6a6c2c7d50fa6361297fc04f0a994bf621d84c309414bee88083b520cd34966928d6f8b5a16ac68f4d259a4a16bc6b752f9819a028a97bc427085a0f32970c069004208c2936c71d09c21d5a46dc8db11d24b828eec7d123b9266e8b2894c91a349b44cd47e58fa21f9241fc83f11a11fae3cf86e90fa21faa97ac79f0dd24782979c8c7116725ec45952f1a1023f3419490e6a5df00dc01e84f109214bb62209168a5d7383473f83291d754ba638e84e709794b9e43d81628fcf1f443f351d385461b724d3c71d09ce1d5a3f2c7e523a6269a487c97b121d47768ee88d0a5cb269441e83b68a5b14b43c952e386160caa970c9b324614b7e195895392a625ec46352dd806e00ec17e827f05794b6e4a8899111614b6610d8e7ea5af092474f484f909e018a96ac2c7059e0e2a969c063109e02ba968c71d09ce1d42967c71b10294b3638c865ca597174492652c9a33e238a498c9311352250c2ef52c7a3b211a2962c97b12a54b0e2df86148187010406152c18e26)) (q (ReplayFast.packedGroup 6 0x53ee2d9918ea9f34e1c4ad54bb8dda0d7410d94baa9ef16cc91354f5a3ee1adc1bc451b918a24bc4c2832d0a361f2aa79c7c929e324bc4bb54ef85e20a6aa76c35d25c553ae3df865aa4231b9c90854e98d1e1c643a854e783e615b430a524b8e36492aa72c7c50a41538ea0091f6a9c3147c87d54dfa58a24daa6ed4d908d9536e317846929b324244aa54d784d208d2a6ac42f07e1534e411931ca9a31c3c1d1943aa99f46ac49c89a30fd14b2696483b6a99b24244be54cb84ea0de2a64c5ab24d5531e33282e90e69529e38787b50cf2529c8fb54c589be49729a5c9af135a4b1449786310f92083c9a554af85d252baa61c785069952d6a5a89aea98308ac38082ba9297252c4ba54bfa83a26b2a5ec679297718c4a5b87c8a97319e431754b7929626329b5d36b13254f4e96293d2a96b24f439a54b3a2ca201aa58d1ff100d52be10782baa95b05ac9a054ab8c9e457aa54c50f27214eb638093aca94f47fc39954a586520872a51c4490e56520aa50c3f910c323ac43044918e4a0b7a244c4910d8e122295fc0e3257e135aa4fc31d051a0e22a4ec64f0475526e071888703d552660a6826106d5229e327823b07fe23ac45353af8ade01ec9d786a2a92f00bc06f8836a4b71b2436d848c81d30554074925a8003000405554958bf617e43ab48798f5e190a25ec8eb10f112de25b84bca9271c8440d48bb908622ec17b54918bba4562338c24f008a00cc0fc86710476227c44988370cf6087aa47c3dd11ee2152a46c07f2805522e07b8502a913120428154878252004c11c53978b324e5aa42c6c10d9e1232a41c7072789520647b886ca8ff3f5ca3ec0fd287d51ee8cf928f91c60ee28b0c73122c119c601986710cce4a3aa3cc5d921f551de3719202a8eb105442254738dc651c63d191e0a8df1b1c36d82baa8db1c14a35c7ad100151a623a84830db9519e0a0812aa8cb1cac25d542381ce508aa31c0fb023508261048230a8c3046400680a8a8bf23a442d80c0a8bb225c42880a8a8b718dc1f6545988f60fa2a2bc0fd02355156098802ca8a74a54450545190ca046aa27c00d0155513607d811b10c6512e437812aa893227c449486b913621aaa20c0852881511e94a8858a88b04649fdd3fb02515106060944110b1510e0818165025221cc43f5441a52a02aaa1fc0870152059443d884c901345948cf8808a87b2394471917d22ca2022a1dc7d7287224fc46b89af101150e63b3876f286f47dca1ad17f06f150ce22985c90b2150c61328230a407480c8f0542f86a650b6133822ea85704dca0881032853216c4398128a4b700f492d5427883a177407192bca84b18dc1f85423812602eaa10c449283f167c9bc541d925e1f225e2c7a50f4e1e645e2541b8d4e47daa0cc76b06f1505e0818128a82b0544a09c33f06dd504604580c0a187107420b90c2a81f00c401a80331f65503620e8f0ca81705441a9468d908622fc3465409829a0db2a03c7b92462483c4b75405822200b2a01c07d06d9500649789aca7ff07e410e53fd855608ba9fdc86510e14fe6462832ca7ef1b241c453f58512471a9f9c25524a94fc63cb87e6a7df1e8499453ed8dd64efa9f5c85310d14fa6144838aa7cf10f423653e3a4aa4f8a9f2c7b510154f8e4968566a7c31bbc3f453df8ed21ad42bb53b185124ec21c1c28307220e0a9eec9b1134645ea9edcc8f098631fa9ecc20f06614f5e38287faa7ab1ed49dc53d3841e18c29e8c7230f7e102432d53cf84361e9c31853cd8f421f9a9e5c7ad0ff54f263db8984a78f09fc15f53c584fe1b729e1c21b06554f062838578a77f0f6c31953bd84560d4a9c5c38d062e4e2a8e3c38d238d0e161c68384a77748cc36e532f8f5e4cba9dcd1e123d6202a9dbd30d07114ed626f844927031c8c9c053b38f5e18ea35cc6b90aed4ec61c5818f07054ebe3df8662a75b08ac31e53ab8f7e19721c2c31707094ea64548998a74f01fc03d856ea74b199431e53a382aa0db29d0c0750a054e7e3de881aa6830e449a0539d90ca21029cdc22b0e02190a9ccc7a125a64754921438f871e20029cbc44d26f14e56382839d10014e4e39586dca72311342cc858ea71f0c5c3c9538d91a217829c5c28907110c9648f892f130a149419287caa713107c12d928ba51613628b9c7b50f2e45ca9c3c83923c14e162d18800a707141c9b65227889a489a9c0c40909694dc69b885e0a6ff0f241f4537d8f761c84409537b814a0a7a9bcc707017212328b9d1730aee1ab435a9377a3c247ac40353758f5226129b6c7a1130245cc2bb89ab26d94dce4748914a6e325144a1883922ca47843538806a6df45942bb936d8d6a201a9b5d2c50c5d4da649c8578a6cf19942ab87c6a6cb47ac8f053638e4a196a9b0c20904594d7e8f0927306f54d761ed852108d2241c490531d8b3a4c729adc5a10ff1416682f9059092e3dd29acc51f1fb94d5e2d0860ca6ab0f749a9c8f700c54d4637e87ab0ff10f9e37f83e70c754d3e4c189aaa69b0a24173534b86ae0d3298fc6fd263d4d261ed9330a68f20e44c6534582b215ba9a1c7990cd21f229a0c28307114cfe421933d914a08e299dc24f10894ce61448382a66f4cac2bd533586160dea97dd2fb21b14cce33491758dd645d2998d1a524854cbe115834ca65b26ac90d9242a65747548f053298de2) (q (ReplayFast.packedGroup 6 0xd420d80db2b52050c12d8851108a011401f8e9305964c1a6c4c85103ce2112233c1e50f1e1de40d2834f02ba119a2a9c2cf1bdd119e31186212b663b847068dc905fa188431283ef1da60ba4311959b08ce154c6798d871aa211942ad8ed71db210c4a4545538c4218941f78ed32b3619bc6c48cf51aa6156c2328ed91dae056428ec4310add119eacd86210c4655ec6cb8d7719ee367428e870d087a15f423284670aa556d649e8936ab37188cacd957b07b63404acfc66719f9566e33c866919f60f6c6ad52238c4618843828779073a1fec95795b31002168c31283ef0daa56ac3c7818d0162067c15583532446566c75d959f1dc23b4c5ec862d1cfd2f66310862317b22f743378bdaab371e343c7826b06de019c0a681112415488e1ce92af05561b549115597ab2e3bd420b8f0ca5af566c96b8e8aab671d2c34d52af8c421c143bc839d1002168c31283ef0b421b54ad5878f0c460afc15d818d0162067c957955704d20d3ca01d4030d4156be0a2813d1c294abe95795aeab63414412255afab22188c3138ee11d4e3aec7218e0d1da609640708267275a04f407e841b064204644349255008a091474952afab221e3c31086270ef20d5c0a1834f04624b841aa807f00f6091c905856f01f23b847538e0d1da63a4c76c80e10836011495755ad90d2046aad5c03b006e0b02ad4c0db2b4f021c05455a58c42189ca1855a382a615baad0c0e501ae37ca5f3c1c105cd2f8e5f38be2ab3f38341948e7eab3b3b5c2ee8ed8a8170d9ca05836cab3709541278e78ab3300d40198e80ab2f107c20d8eeca51b07e4946559581b6038c6e8546190ca5182ac9c48507dd564601880351c1d563e3c0878d0a9556361a093acab173c342ee8f1aab1301140208de6ab0f1cc445d4e8f9d1e3ad41258e9e9d1f09641278e8e9ce33c647358e710bae39a278ccf191e0e17647854f198bba176c78c55859c2a1774709558382b2109c2b7558190ea04a2abfc07d00fe0dbaabecf090e623acaa53c6e1294d55ee31086231ac655e66aa86671ab9336666e8cd90cd2335aabbc13b02524acc2b24be78cce2f9aabac0db010e02a4086c10d03d555ce310862304de1a8403e836ea75b188431393acaae33b1c3e28f169b1b36246c386791b193626334866f1b1155be8cf88c0aadb3b0475e84651b8d55ae7208e3b06523802ab4c4ab0815559e3168e62aacb04dc09455638f021e3431186250aa2153c254840aaac33cbc78e87c51d99557e21a86a0aabb0d745d5555b9cde556678485dd1e2d555e310862704d208c298bc6eb07b64c5aaaacef70a3e3c72aa9ce630a3e39aaaa8c6210c4a0fb245fc8bf1085553e78e8f110bba39d2aa6c47b08560faaaa5ce8b1c360ca4764554988560fb2aa3c42b01e211f428155458c42188c6ac8d650cce3582aa1c9ab22fa0deaaa0cec9076a3ad2a9fce6f1d8e0ed4759548981e25222a9ec35505bd54ee07884faa75b099c11852539cba395c1948e02a49b39d476683b51d6d473e17e8752933b125c4ce4ad7903a4932504c4330e9a26e607b8500936b0e74473c7ab100121b638787b523ed19663d793ac8c6b10a492940538086014c7b64349a39e159202bc7010c75014e32c80471f2614e47cc8ad706923dac0298f8f078a3c143d7863513723e82029c3491ed62b5c0238f930a723e642a28f9f0cb201147bc851f136a014c4fb8057141218a41aa8f77065252647c14057809617642eb8f751f2e052c07a8081237609747c183291eed014e28f8f9f0016001c029805706421eb408e886910da23d447883dd0aca11742ea85d90bae3e747ba8f970b4a03d427d818311cd0d2656b80471f2614e47cc8659008a3de48e8834906861ebc7bb8f831e0a3e3ca9c8fa124a7098c92955398f8a18b45744f05878a0fb256bc0471f2614e47cc85451f3e19640228f79080610a4212842323623e847cb8f8f1eee175c3168a090a3e3dac7ce91d1032a1ebc30a8ad69413002c02980570aca0f8447a892c937319640228f7929323e0c3e28aad1412147c1948f8f1eee18e41f64659808e3e4c29c95391eea052c7cc80451ef2011c7c9804b2a7a19647d0840303763e34a9d93a31f060ebc3e28f7f13723c12a9ec0451ef2011c7c98dff1bfa15040dd820b1f1a0914a9dc25f04c23dfc1d78f828a8315042a48792aa7301147bc95392a7650247c1553b876a0ec47bf82c91f1954e612f82612a6f3dfc1da8f82aa6b2214a99c865023154c61308244a3a305248e8552f840a08b2a96c25f04da1982a95c7850efa18ec1e29362aa53190c134863aaa4f1bfc1f28642aa4b1c1c16054b98f3252e23a0c7470e821b72a91c04b0092078a28ad21702f614541c552178f22485a28ac6db051a0a3c28a552187b6536aa8fc26f02aa0dba9b6c5070b5e4db2a8ec44909c24e02a59d4b31315546e2268588aa33053c2b7551790ba2202a8ac98b0f951d6e1d887ca8eb31d6c36087588b0f1be427887508b031e442c085870a2e0e2aa89d1d50af954468f091d52355543e39385d30755543649891aaaa174ca49009210aa134784a83d3470f8d54162e2881aaa0753c4399550187e6130425a54ffa68e1f2aa7ec9a1127a1cca90bc59108b2485a9acc4090f7e152a91ad23502f61b6c1c551bd8cf21f1a8acc623237944ee89d935922b1) (ReplayFast.packedGroup 6 0x50c415f5337887a4cdaa79d4f30e695ac60b68590ad5f50044365365916a2692953d36523ed13d627a92a6a9970c2ca6556ad802e22040b252af8cf24abaaf5c61b2bd54ebe21a93aea76f1f7c9db49698fa625a2b09c13d2c2557d606f95f48acf05042b355e9881e57a2ae9c24f2ba50cd60a88334ab9b04f4ae654cf8b52533a453c415114d52ee3d394baa84f0514a13530d8fbe4c324c8c43d13210a061cb8280a2c710948b156538dc6594a956c103255959163da9644ac4b040cb1256ab826e07aaa1cc6b128714cc62839330a6931e949a4529380964a4a1c1c39d0705575609f95d4abc70364af140ad81ba02b2af2c0d92bc95aa609d8128a9cf04f408d54a581a65102074c26f01d15276127949ca687094ca5248918b7a539a425c7b72685187630e88908c3f187c42542038c3e080a424c61f10910f0e30e83c2ad431bfcb5056958f765a52b47c0ef2d1d583e134960eacef09a4b3b565b8736596aaf7c6072bdd543e3de950ea7ff09249ff54b98dc252e24dac6fd136956de36195b6a9d31bd4a7453fd84ca4ff2992c7b92649128e3dc84a292df1ee44b747db8f7a1f6a4a8c71b12a1253e135894e80a701040294f0588463c12b53c42d2aa1524e3dd9492a7371ebc9cd43cb884a0f2a8e6c4232399415e01d9056ad4b1cac06782e6ad471a3c41649698c3625a4918566d863659b2a76d21524f605bc1c454838f3a53b223cd48308f20af2b50c5a313694aae0a092aaa78f0bf49e3569f873a1ffa0f7c1ef03da0202142d19f06f10a063d7822b12b2549c1428281005a0c6c0908352ad3b166c473569b889a16642c653cb87324f2ab4cd6070cb55a5e2d7857aa4f349e41bf54378d4e1abca1b56958ba2524ab49c4350add4a0e1359282ad230fac01280baad1f09941558306ad1b0994116568b88661d3413686a4ac5b0fa4b1683ecad1310740728836ad0f1c0c400560f885e583a330c7bf0cc15a16021813b10895a0e11693b3045d5a06127862d043f07e410f567f8b9e1532b3ec3f900220302b3dc6c7097559e639584b8a84b10bca1256778c6e08c2b3ac147108959ce37d8754ace300d4479884500160f728d3c6d10db612fa8b1ca090812458a050c26d234d027e050809f0db959be07a8502a2c71d348b1566d863200b2b35c02b045d51661e29458acd312bcb33c0ed09f5599638e84490df21b72b31c6ef087a11a2949c14b25254b3e3de92cea71f1f7c9c756618e520eb440a565f86ba4bd49a39342acbb0c6418d9232acb7168ca3551bfa68246fcb2cc17102de482ab2bc43b08d159562ad87cb0ed21482b29c2f1265248069008736aca31894311878d0f02152c172c42508150b7617286d105b91d963b387650d7d593e30d870d12cd5936144838691cf1bf4473438387061c143be8800ac9726cc4065649a58a18cab23c50f0b8a1622b22c79726ed590e38c865aac83059443d8862ac7f105c1e0849507f1518e09a9462abeb57cc24a95f4ac7b49544968568ac770fa4b0383c7096958e694a9600ac6f1bd431e5635908a216c05f563390b6572ab18c08501a602aab17c07f0add4cf699e8876ac5b1bfc31e562b878257fab14c1f9047150ae01a841724a94ab604580d5026e50aca2185a92559589e2138080abc7022caf15625805e038c09b962380864c82b10c45d2c01043608680aaac3f22140f5544ba89620dab0ec45d0155586e92a888903d5586639684f8ac2f021c06f884f2c0558562fe82c382ae15ba15cc2b90d920b0ab09c08500ba4a5443280ab07ae046ab08c0f92ac9514625e83fc8acf159ca288928ac1f18dc3505535aa6a07aab06c42f07d9015e11680570461582e47c83fcac13021405f5607878a108c1f4560588fa13eab01c0df08ca02aab00c0870155577e3de85cd2bbd57d648a891311d24a54afa95ff88220fe2956c137255957f61378080abf7021406980c0abf30f041fc55f7a31a5042afac011015551d602394748033006400e8080abe7104424a84d6a8c34a54a3055f180ea01e42b755ef886203d427d55ed878e0faaaf5c98312b61952af4c04707824d521a1c26f0d410cd6092833506861e4aaf3c7230cb9026609e9456812f025c04c86dcabcb126c060545b885e516aa97c25d2a5d578e24b80c0908f01dc03f80bb004a0fa2258c031108d129e25384b10db9578621886050a05577e393881aabbb1cac25a55db8f2e4782404c3a304ea2022960c5cd258151b61cc946cabb30f241f755d7858e0b4c36e55d581fa0ca408c40ad853202b294ec1eb253a1592ae9c045082a193c42188a50475574609b8103255b4ab409452ab82364aac2b24221849207e411055cf84de099c31e544d826a5132ae6c1eb2392046a8d3c0f7234d51662159458ab97022c05f55c987623b42ae3c3b31d4d571675383b51d75570e04d920aab830354a1555bf9c9a177472555b78daa56daa86c5072a1956f61d18bf8ab77177476155b981aa37caadbc2c12b4a0afaabdc7311cd1367670181411cd5119e233839d1b3a397a957c66f1aa1488e23280df015d36763828779073a200436a878f0332065416082bf04ca56949d1834e825704d409544678c421c143bc839d1002168c31283ef0b42166c36a95ab0ff6188c14892af2b66488c16095a508ce06241a081211dc2390c7698dc91d76)))) (q (q (ReplayFast.packedGroup 6 0x4fc292578781c6586ab9bc3db2e6d5e1630781a90aae5d52bc1c3b70776107c12d80e30286586abc0c43b127d233e46783628a331f1c28c94b8aeff083c174827105755df6026804f0cc55ba638696e8aef70ebca3b55258a0e5492bbcc43d08d55d4e06784b6a17f5d4c85f5297a52e135a329c70d0cde1edc32950ef879e43babbbc4d301b61cdc35a846a88df00d4017846eaeeb0304950d2a103d5043604380db02195dce1d783b520955dc607e8118aedf5d4441b553581fa04f4a9a51c9a39207aabb6c031006a149abb5c66f0f6e1f22bb4c5b111562442320c7af0c815d9e3378c10aecb16ec1135763875a206abb0c143083e4afabafc4c108d15d762629656aeb7114c92052d5a5aa18cab9bc52727ce044c05281a488b75cdc22d8c70aeb30f6c3d28619087a1b949628907127e45d43978468aeaf5cdc413575582261492ba9c3b1206d46be8d780aaad97059cb6554d9a9b24f9aba8c8ab0b61573e29085a72b9d5d3e379879b04360f6ca4189530c655d360b685b70b155d2e30d8715127d5d260b694faae8b1c544b355cf8aae4cbe0f8860e816b0e5c3d7939b0cb208ac9de932f2b9e10bc15c80b52381116eb9b845b2e8a5d1e4118c6cae8b5cdc639574380560f94b6d574184ea0a6c9799482a9e353c4908573f8afa1af41be56eb8f365baa4a5c71112955cce35e837eadf70f6ca5c568787da1222b2dc7032cb5549e43c835129270f3c0898526a5931c4439951e981c6574287ec07d202701ec3524ec58dce086c33c94bd0c621dac96f494b898a1cca35fc94b0e6515d613f923c88b75cdc396882708b6524c5978c0505e25a1c3f9973f2df62e5496483a12e8215d4b598c488aeb0d9cb7d872d104e1fcc3f787f11d8a0bc45ca92c903e20e843eb82750dce141c2de90fd202605742ba96df03ba30ac8e88711034e1afc05288b50539404e17881f1061609d4373901306fe062c46b88d923d224f449c96b9053615f462f820f0d6a549cb99574183e22e541858b2f04ea3064ba08c490b7a5cec0ae9279a4f25c72ba0c1f10b6e05b4b9d52c9a592532ab9fc72d104e0e6cb4351e9915a22d4906897f0afa10e435a91e909195ca6b94848cad0f2cbcb9f859d2d0e239c3d68c5f2df60d9c5ca821b0cf24394a6b9072ae7f168460c88e718be19e41ed911b29aa441ab9ec72527555cee0ee81df23a25c7ea1181a6a9275cdc3968827073a524c1b397372df61cb441385a121c5524eb9b872d2e3e209a113c3ad2925048e2cf80b90246089ab75c61b0f6e5baab9cc59f2da15cde2e0939f8e520eb49cf5735822e0cb228dc79b0a355cc621683e8835f0e5c383859f01722564ad581ab035a08ac111860b0242507c244844b242a01ac1f64123872e07d409181aeaa4b11042be42278e0e1b44a4295252b56089c276447984fe5c4c383827f0c424e6c1158478ae271884380939b2e265cc2106c28704860832230c4610e6d5cbe43c972f0c795cce90887370cca1304320962d085a183ab98d39b0cb25cbe21783e8ae5b112424653bd8f5e4ef2b8dc3db2e355cae1d393f48a871be42a15729887215f2b93c46d05320edab92c7bf25995c5607780baa4771bcc49f445ba4765c521e3c3c708b506be2cf80b9035d40ee81d860321c5491e3889246ae4701dc03a836cadd319bc39a4da7add231ba6cfcdb11b3e19a46d357218cf236aa9f4c3a927d15c663d283db2e325c76283971ca62b4b144839314ae3f1684a3654bd8dc252f2b8ec43d0af90e0e2d083a70705438604280a9288e57ea7dfcfbf21c2147c86e571b8dc219e4a5c894b0e695c66a6f8632ae2f11249205715a4d231cab89c3c70db95c46360970f8d9e121ab86c3c707dd5c2e135836cae13089401656f1adb65bc41f45707878e0fa2b82c06311da135ab81c63d0c82108c1e286ff07d15c06b7d8c70adff054c09256fd809e101c01650f985ce0994b7150ef89821222856c26d060d40d685683af076240d26cdc66f1b353f1687c8fc50a3e43ba856d0ad076640fab7dc35d17295be6283857cadef012c02481e0adeb03dc1835249a4921b6c2c64657aa5e195c31e5225a44a0912b79c04d25115bc6b6d807f085e08b431e56ef82d60e1ab76c6e705395bae3ea850713055ba61ae8b92a477170491d54f1a9e21f1ab73c36d06a15b9617396e381d60c1ab70c20f0c815b7e2df96dd819e077ab6dc6432a5208b2920c72b248148e61449238ad0f1674b4353d38cf21e6437094b510da0ba44d793d305755b6637d8756a9871dd4a6156d797ea5b561d18c3aa98f1c9416f94c70cb9032606484b6ada716ec98c56d1817207c40d5535fa5ea26648cf91650f3e1ba49af837d0ed61adc8fb56cf8f6a30da90cc6e90f3e18c218dc791063648642c856cd90724594a0dd41b23c15b2e37d859f09e202e44ac848d04464852b64c44d01721c1c24756c7807601c401c806f06da0d2a279c16b062e4d02276c4f309d95b1637d828305755b0e33c94bfa97e21b2b60c7990f3e359a4a8c6f712a21dd43fd56bfaafe09bc35254b58e1e1b84436867929695ad63df96b4ad7b086ca65956f29055aee37096b9107e532ab5cc21b04ea53ba142c9990d6e0a12b5bc27f0df61b72b5ac725019e10249ac8663097e144c1219232a843137ca1056b38a1e53daa18c7072a4a) (q (ReplayFast.packedGroup 6 0x48c44368c4d2a3a313abecd05b18a95f5e37391f4afab11242709240afa71c3c37192a6afa30e74b9457cf84361bb431957cd89fe46aabe5c3a30f6a1f4c1ae830b2872146c46ac8d52f951dcea1c8773130a49dcbe5c9ad29e95bae91896eb135550e635d9438af931c3cb2257c790ae030a922c71f24895f1688b91090a3e3f32be1c42f2aa15f060b38110ad6f1c7cb5b57bf885a15babdec77b0aa95ed683290ff2f670ed486b57a98b9e4902bcfc61b08825d12bcec7bd0b8a205abc6c5d1102d5d8e3819762aedf1ef4b3057638b460e543ff5757a6a20fb2ba4c68f0ea95cee1c89728ad3705b4b4d572d8df21384b9656ad887e5ab2b97c4e10892122ab94c2fd0ae946fe270844926f1088e1cb8317050646fc4ac822329d95c2621583f0ad2b03ec09a9444abd7444c32c90e2ab9f438cb5f911aaaff0d747625013ad2610d480953c58e0a119c9e25529885a0fc24b6c96d2cad53c6386866f0f6e53c2a93c7ab0dfa190aa7dc3ad2d2953962e8881aa77b156c3cd96fb0cf24ef4962876913261f1a498c4c30b5224c49215493807a00ec32142258c4208929e4d7092e5d4e3e0f281a4844b4e3c18b8511276e5cbc0b8822526154ef63cd83db26265bea9a4c35d1711462e2d492eca15f19949e8505b8f7a40ee2e890178e525d8a7dfc50726911966abf934488b7156cbda429d8b2a5d22063c0c70b2a53ec0b680c6842305cc9c541af83e206a2063d7571042312422d82112eae031c0d787a10fce1be427883710fc217542cf8659053a0e7c887901703e2411c0d480e323a257447fb429d8b3e1e843f38999241a267c48f850709e202e4a0f848908720f3cae79168835f0c8422d87a104221f9c4cc899f123e2684bab80c70df213c44108659035e0a72736c61b0e2a110449f429d8b3e483445985070f421f442ea8b2f03e25c5c13a86f118561104a9292ed0b4e183c2ab85210a4a0f3c24480a5053a0bbca9a8e6d20b6126449f41af8b3e02e492d81ae818f5d5c41080c7189139968ba83db29c93986273924091bf186c9e4463d8dea1d548c5863c8abf5e3429043858cd233fa1b9c22b10f2524c9de40c7aeae208463897571042031cb80836708b608443d087e7133207c44cf891f0a0e5db48cf920d118a26844598907258a0dc43f08a4d18322e54377979d2f3e520c185815d065a4ecc089811718be1bd41b9839f165e40ec0d28275299602941d9829c86e7083c396829104fe0bf415e82bb014a068c9f3846b208242bc1eb80e304a222ea063d757104231c42ea845b2eae20841088321070a1e843f3899903e2141c906899f123e268448392c50fa2292c5278c19165e1bbcbce979f248609d40ae85a711be157c1d083732dbe07740ef8c2b018e04bc7df93b318be1ebc73083cf2a5218ec34b80809cc31bbc28389070f421f449f396630a4e029c24c84952a6a24fc73296071cc14ece48f87a10fa218648ba83db130a1f042904fbf920e1bd47df97a918bd157e13a8999241a490c526871f133e247c283976d134a20f48cf892f134222cc48392c52f360de449f83090ed63efc9d98c5f0f5e57ac1ab836106be549c107829f0536029c17487550cca1a3c3e38c670abe1c54bb755eb934a20f44cf892f076e5ecc3e453b38a0e4efc8ba83db27ce148414c87c5076d3efe2d386c70dea490462f8c2b07b61264b2b48df89821d143a49663079e0f6c9d98c5e870b116cbab88210f421f9c1cb86fb13424b1438f827f05fa530415d820f070a17fcb3986652432317a1c2c71f1dba3b6cb5b970d220e30641ed8c5e84235d5c4108c4904225d5c4108c0484230e141084659933248344cf891f0b3e141c3d0815d0afa4f0421c85a7091a121c0bf83cf0c1e155c2904385aeae167c97787df0a0e116c37c84f110421e84b9583672e023b1c3f390e3133248341c2865907421c7c144838b0dba293c93d465986ce5c041d390ea870b05740c59728842b053493040b58cb21d2c05a4211aeae208460c975710420e147df8c492eae2084602845b0f421f9c4cc920d2e3a057492185a70a0e267c462975710425c041d087d122e231c45258b95165e07c40ef81dd2e7604c42fd83a527625b7c06588df06120c748e28c2b11460cac1f996fd0422085463382390f6e1c54af557b58abe5ed292bc0fd010e036c92b57bb861248e21c2cfbf07425d5c41097bb070a4fd464257bb87424fd4656438588b61e843f38999241a0e84bab88212e3a05741c28c04af6f0a649f34fbfaeae2084bdb8c192eae2084602845b0dde5d5c41097010f421f9c4d2883d076e0ba44cc920d133e23144d0890706ce31245ca971d1f7e0574597828924720e9c184838721d60cac0d182991ea13efe37d828307220afc87180a5033e17ec9f383cf1f7d5ee6b03863aaf6f5d5c410972b18095ed62b0961aaf6719941748754af63475497a575788b61f84bab57af8da61e4abd6c4212c795eae26f860e86370e8499c431986320c6abd4c619127d5b462cf83972da15e9e61597178b7e5c5abd2c113034d5e8eb368792af430514aba579f887a3122bced71d18915e6e35d876f06f15e66260860eaf2f20c44265297883e4a5abcad0bf215d5e4e31683dea52f037c94b80aaaf23107c422578f87b6595abc6c665079e18eab8bc4df2e2d5e2e1d396deaf13) (ReplayFast.packedGroup 6 0xe1a8bbc5ad22ed60fe2048554b07b16b426485deb0771c5c5dc58398e2e16bc407531b8b1616343bd931ab06f09fc17058358d8e1b3c3a942ad85420ab436e58338e6a1cccb4487c6b0631c6432f46938d261efc38c84030cb560be2cf84f10c254ed62dc93b4b05b0574b6f582b82d2032c0ef582982ce04c40ee5815af0a06ac2609814af331f1c39985572f31609e059844f09196096337896eb04720e43f353c98f5e4f2228cc92f0f36186428c5821a86e4a9a354c5070d51607e39593c48a3314644c254eb8e4a53aac0bc7bf302d5d1600f981ea3bb47741bc541b8e325d12354d41b0d521ac4953581f80ce0492c0ec26b23814e163819384a75318649d492f4b03710141e646578eea195abdcc6f50d1e5ee29fcd3f9133d60662b78550b02f18ecb039362b02b02942354407880e05dabfbd7f710d95ee6bdc865eb0271bdc3d59258b0231efc2e3850f0aaa152c32d980f825e5a4aba2c6f52e89603621984fab01705b48c1580984fe530228cc79b0cf21462c03c2892ddf0e54b77523b887648ea999c79b266560160bd85c70a29506e3e88983130a26ac4cf941ab00719bc32858018f6a493a35cc7d5100e26b435c89aaafff188c34d8f2eaffb4b6c980556f861609d410d837f2ade0cbabfdc6790dc21ed43cd89af135a5fdc962892f064718c419187c8a8d70e6ca3557f9930a24d42bb57f78cf218643da87d30f3626bc4d692c5125e14644c257f5a33e2532bf3c7ad07361feaba2c68f0ea55b762e496dcaa371664a8d57138dea18eab64c6fb057953d68b2919f29e94d9e9e8936726b1547630d97449b0f19a49e746558e2619525eac54f2b0615525b5c6791b0d28a62cc96c887530c2c9d49470870f5c4c5148b6b070e0ea41c98bd4875354749a4838710520d9cb898a290722439a1c3ca292e260a0c5b5817307220ea41c3571397f2416cb8997cb18a95e6e06b95caae272e24a8ecb6b2a3a5e6c514551daa3a2dac514839720b620a4bf387dd02da09fc90486cf08ae5c4c1f78c4b07b64422bf9c16d17695fc6b8695d90b215f9606a81ea91a70e8c46957dba9aa0fc42158754af3b1bacbed579b8b3651b2ba7c809115956f622995bc94532dac0b68a28ae4f083c1954a2994522dac2cd8bb4ab7b17242c64bb58b8e463a514d5bd16d62ed41cf81732fbe28a451585c7242d56f65b5816d18a62ed41c6905b18aa56f482d8b230f3631543da86f116d64a9c38b9183183d4efe37993bea793524c9e4569d866e1e4aa82d17d2f360da2626c589031e164240bc8172fca206a5dacb6b176a54146268bd58b362f543be9212ac8f143c2e28590aa0b2ed45b58c4d105208441b3934921cd31365da8b6b02e6143c3de85c50b221b3c1d54bd58b362f543bd921297ab05cc2cd83890db6163a5dacbf917aa54144018b6b2f96313413a8b6b2a0a2f54be583a32a3a2ed46064c4dae4e2c4a5dac6f3277e200cb938c4d230a2ed29dfc717087650ea626cbd50b362daa5eacbf92a0a2c8c1d197cb0f3654746068bd50de631345b5850f0b8e1efc9df4bd5afe22f52626cc5307461f8c626550596d65414b4e8b6b0b36591c3d683672692438ab23c8010d8e591ab4eccb516e25a745eb97278f5a166c909569daa3a33c45b5974f2d3a362aa82cb6b2e4e0e8462a95052fca5e72b93d7e718aa2fe4b938c532fe31e6c969899917122c8cbf7d19f29955c9e5b587bd0a1e17149dfcc5316d61f743cd86ef25a626844cf8999134a2c8c9628907233e20f413a896506f20574184859108721b4c3c987af18960f6cbed9727277d54163de9504afcb1c6c41757db86ae0f6c3cd8919123e4efc8ba820f0f8a0d2c0898528989f19648734b6b989e2dac1ca8b6b02d649945b557d98e2625a2996d32d1015313ebec8803105254742d28c4f06ce4d2487f4c4f989e5f6ab5ac9a325a55a660b583a722e1496638c9698a4271ff492c8800989f0e345b54bd3830207825b6d21324852dae5b58bf886e71c041b94b6bafb25f2c5c48b6b07365ad25b5d7d92d6a5f9cbe583a30f36313cbf291a916d61fec3d68b1317a2537413f93d317a52dae37b870516da2dacbf5c86d13365beabf2cc4f2fb25ad4be58b89100620b461e97e70a0e0e8c3da879b0dee1dcc1848a2b164602d4a6e8c4a989f5f64b5a8c3d2fce10f4be583a32a3a09d437994d128761c2cbf58c4f23521bdcbf287fb22121eb4bf6c3db17a15faebec97e7187a10f41d186f304ea50ec38b8713100620b46268c1f019e173c20493d10e9212dabf4c68f27a15a6634796990c75537637583db0dee1f6438f82fd278a09fc21c946f057e083c05294dd277d5ad6bec83a30f6a1e6cbf38c3d18a628a451587e726da1bbc9c187e3133e307c2d38c4d2d6a24bc9b393d0afcf547460657e5a9aa0fc42158750afc324e492157dbaa3a169482d8829223952b638185a310021df4a56551dafc254741ca97db2a3a4d241b397e38b46438abf0d7d92fb62e24be58bf8aa3b5f6c1b3934920b620a4bec87b52a3a3b2c767879b21ce0e445c48c5316464ca40b59239133e0c2428d551da3262fe4a8e97d8afbf05ec91c57dd8b5e4bb2bedd72b2fb51ae64c2921b0d711dce3e98772aa3b547461e57dba32630f4bec8bf92cb654761d187b50f36314c9b69383183e169c3f3899922ca))) (q (ReplayFast.packedGroup 6 0x88c3da98ff244e0e1cc6d87af187e1e5411187b531fe489c1c3855b133e24bc3e591a104b6247cc8789a3107626648b285d30f5e1914c859371100e177c0a1871701c6107c34388ff00c6613454052cb8f2a1dec9b341238e0e048a913d72b244d471e1d391c6a44f088c3da87af244e169cc83899922ca201c38b85b91841489e11187b531fe1ebca838c210e2e489c4cc9165259647da913c2230f6a63fc3d7950718424db43bd922b181e489c61f550784461ed4c7f85d30f5e1e543bd93b526b24f4460785570cca541c915591d82ba6452c8dd82d3229646637187ecb22f4f443a49380844f4f44c31980f307d088e11185d3044e17441115915ae3a475491542238f5e317a091c1230445644e2d399088cab011c0228654b21f00c401a8528b21b643491859098efa1dec1c6817307121b6c2c8582583d20464431886910f649540028164b0474b9c4314ce58b3e02e438398a6902b1be492245d3b04633943d78c5f19ca174c1c387750e52031c40a582399ca1ebc1d68c5e99cb33941d0982299cb3394c11d8ff0f5e1e54c1189ab2462315a672c7af18ae174c1c38ce527ea63fc3d792cb8f6a4db43bd83a32e9a3292672cce50f5e30828f2c5b5259533962e983870b7e5c5c3d798ff0ba60e1cc8493f5321e1dec8f28ce524564904c4b89a109ce0fcc4af98251ae9643e22983a319496426c7f87af0f2a1df4c848289071605743f38999241a5c74b8b8c0eb2131ebc1d18bfa8ba7174cc879908b2230e8c8fb91eb2799643e3ca98ff0f6e1ebc62f87133216201cc86d8231355642e2d698ff31b61ebc61f980b184164263d78c568ba71ebc3d68775320e266490685d5075a205c2d385cb0ba630fc9768c20b20f63fc3ca87e6b20b1edc371866f2a11640e37194f90ca55f3628397ccb2031c5c2d78806b1ff1ebc3d68c5cb1fb07c430958fb8ef65d32c7ccd531ac619a46ad5579a55e55e2c7bc803018d63d633786671b4563ce14b846c917f22fc34557fbaff66002c78d0d723b6423ac77d24329be4fb29b8c7a10ab61ed49b858ed8b324612c75d1fb27ba202c49c8769308d234646885e281e703cc18358e986ba0edac73c497200557f621995fcb1cb0d743ce87c8b1c70bc49234445888a111cc5e58e182da50cac6fc7b5100d637637b87f8b1b716ac9c158d98b562db2c6bc431096d63569e88bf2b1a71d543ac86f710514a36124928cb1a321cc4519486b19f10b401e804901d64a0ac66d0d31f7a147c86258cba0a6418428f8faea6d7212c334936ab1930ecc876411d828203f408e58c781de0c1ac62c6f90eaa1d4c2788828b18745d41ed94d8b183141c29058878aae147cc4358bf818e20a2c5ec0171102058a93dc6f924721e3c93d9244a4a3138438e9250a7270a249c956b592725ad2bcfd79f133162ee90c92b925e962e620c841d2cc5251e4a385deb16f03ec25854c184fe0bf41cb94c0b16b10f449f58b3a3e654bc32e58b18b4220b2a13d4270771361e3768d86afff1884bff579f8faa5e7a922c7df248952b61ce94acaf27106cbc957438dfe5d0a2a1c7dd0a855d2637a9748ae9b1654ba653ed8f4a4fb232ac7b90ca95e363de978cae5f1be4b9753c58fb24f128bac7a522e95d6e2e4975aad831e94b6053cf8dda4f3a4a8c81d12a103a602480e8b15f46dc0408049096d62b60229320a6971e649a543258f3a0c92c55c0770d494b7e37693cf04364b7aa5bc6ed0cd24f3ca5b884ab0271bacb2b44798f7e604a1e3c71f05fa11e204ec09d078d4c6e2d0816d0b6e4c6ac54c43109f55a7e382969eb14f13c42468489290a112cb068586b14b1c7c2c358a389c212d2c50c4c10919627e2d385deaeef0384bbb588587366212c4ec5a126a162162d098649307156c3cd898331096236c4692f4a9271bf4a49565787b6595ac4dc9a1120e595a41fc83f06f162663349333296e4682c26c72330996236334988cb12f033c0bc496d887625b2b2bc4c32cad540e386866f2a056256c458934b1271c442648732b1231c34399588f8116510ac46d3472341622e37e87ab0ab61e6c48f892f0abd62261e78665263d16ee41085baaa07540c8d0588788d2130430a57ab8b725eaac42c8a9131a246c2afc55f2341492e0b681da8b7716ec925544581f65112923c6e5248d620e2ca9184b1030d9c87f581582ba6052c1fc7bf307d61fe13f82fd05c1353637b88230b421ffa6a1cd430b563532ba9c4e708125d4ac3ed2b923c161ee17e9672b0f30f141f5587785fa1d525f3c1c317cd473e37d871f239d61d638e84b8b0e7132439b5871899e1b9439b586f8e1e1ccac36c717247546e63ee86230e4a46e2c35c4c91a055d2638c9748ad9b2634b66898ab0d305740d553bb8e3a4eeabc0c6ef2f01619e367848eb0cb1eb43fe58638b9e4d6244ec8f1113961863eb82750dce24fac2fd3d3178146f63cc91bcb0bb24bc46a4ccb8992133c665585b8b5a2522c0fc7d9303d616627385bf0c255c3e37c84f1086a10b4b878586af9b60e42d797ccb0af012c09784f4af731c64bdc5855a8465c5422a84bab0a71e643758630b0a316e430653cb8e0a4f2ac22c72b3089613e8c695cab09b1024c08584b84fe1c7c17e82deb0930fcc4b7539d8db60b8208ed39d0239611e2d59228b08b033c17058438dee208c4d358418ab6) (q (ReplayFast.packedGroup 6 0x4dbc9c88c6b0e4a1ed4401879529ee5c5c2de8c471852141c2209901135a26ac497921b0f8e15fc332815d2e7a631416582c903e2077a9b7c7b5308253dcb8b8c4718524bb6c8089ab24364bb2996cca104221ed411187950ef61dd4334926b135e26b44af892f12de1f1c1f98557308216f42a54d31a41a4dba27fd18b09fe6402659c77b31c1266e4cd933292071df448197df27721eb461c821127721ed411187ad182e311c7df924316da610449a87130e2e24bc63294191851240e9dc87ad180632cc481821127721ed43d683a3182e4cb46234cb3a77232863d68c3892071dec481974d27721eb461c877b31c208441c3984104221e543da83a3101626b449787cb06c2088c8d086810cd219fc3329391136220ec9dc87ad0642177c2f081e9182e26b448f89af120e4b14375965726ee34c2481c2112772088c3d6877b19063284375974d19666104c708c931206595a9dcc22325ea4ee4a8d82230422089c3da877b1332459440398e10e2e2fca9dcd6b104221ed43ca82230dd253649dc56b18446084411386e90f6a1e54b58938317ed089e3da8226ad631ed440196d72771546e3be97deaa0f5d341c34903920645daa75c15d07425b7aa6cc3a127e950662dc92ca844f4bd44cc9165044d4e463da9801280246f29bbd90f26ee2104945886507b63994294850902314dde9e88a8c8eb720a492845898f6a156c3ad9370844f0e8c4054211b1fe088c1088d6725ea26648cf91652e56300411385ab2701089ec7f822325ea2664b958c0122ca1dec2c498e10422359c2ea877b0b9e089c1d192311af9162662287ad31fe08446b3822325ea5cac60085890e3e268448392c50baa416c374877b02da4e442e385910d8e10e49bb9419199e0f6c8ba84690cca13044148750a83326648b285ad074625229bbd8ff044608446b386e90f2a345438b85ad2d9e4dda9eec5cf044d4e061d19226a64f47ac40652c78dd21fb2903c4490e3a13c437c84b50b3e3c14a62458b8d7a63ca108c58b04223002658d16912724f72108c21131fe481c11186e90efa314461b923902ba487cc8a9921184d0846108858b2e5632a2108c58b042263ec6585207a0b6162cb958cc08b17416c11198ff0dd216243ca858b18a2481c6b480c71b06141c8f089a1133e2664483891f241a4b1c2d385bf235634f2963c50703e260bc684843d07b6341cc438520a40f63fc11183a325ea26648b2919f244e169c9035227901a202c35b9418a40f63fc11192f51332459490686e907461e543f18589188a318c4bc9753184d16ce17482e28b173144c7f82230ef6359c1d1935f02ba16cc2c54d918cc61a826b3d05b18e1358ec1f980f27a122fe1ed86eb117d34d627893269a4702e427897390b3e496cb654d078a0e0f6c2934d018b7e12da677c5af129125b627084492f5122fe261896c8bc710f428386eb07b61f4c30c98ef24863efc49b8935258a241c49f891f22ea11b423487130a4e095420f80df028222fa2e9c3db29b24fb22c4d2270b12358c3878d012d9e088c3d68d670dd21e5495345898ba6341c2d3877b2a3616242f1980b1a69178e1118cef244e200c3d685d5104a341c2c485a70f5e178c66784f907b6133c89a816d2fe1178e3bd85e299df162468385a70ef663ec69185e388a65ac22c4d2271a0e16b4c7f85a70ef6481c2c485e30b2a36422f1c77b0446178ca8d877b19dd48d61d1935ea40f489c68385ad0ef611349038cefae9a33ba903cd07244e16b411198ff0ef6178cba68d909a0f1eb46838c6e9b631dec6cac5c72a35341e11192f5244e31a4387899922ca2034680c5d30742489c3be92350746300244ec83925e9174e2e98c448bc71b841ed92072455174e6349227113a174c2d58c508ba7174c1118d0125ea178c4d04d01a44e174c11192f513324594b67924e8bc7227462892270ba6088c49e85e330fa13042e9922704464bd44cc920d22d210e49c187b918c6173c9c045e3a44e174c3878981135620344a282230dd21cdc1d985e28ba7227491382230f5a359c6d88d950dc21c3c2d58cbf1a0e174c69d84410992462c49b8939121e24f44d8849f312649ac1f9866529d636aa65fc6e107b610f492184cf258d174e913889d0f5a36542d58db10e1e088c6b3877d0ef21ddca518b791a0248444ba8973243620249e085d3197d227611187ad113a36c49138d671006209cc8385b91a02541cb8b8d06aa0f141c11187af0f2a1dec3ba83db262e155c9ac854b0d363c1489e4d018cca199c9e88daa913b489c40187ad104e641c2ea822306421e543748c3725ea16e4c918d01113a3052680c99f123e268448385071a020f6c21e85272a0e1482c91d717320d6486b8b8c14b23f16bc4a489ab24365f72c85d1eb25e9641e913822330fa63fe3d68c6eb0fb1ba490f8c26b09b1c3c406575d8a0e54422c5c5950b15481e903975c913b267c48f89a1120e4b1428386e90fa20f6cbac93ed22ea4f9c293852103f619f433d82970282087444e8568b07b61f48ba57378cce6242913d22718e1541e0f89886a44f1dd491393678b82405a913c7ad0eea20bcb304a818a0e16a4a8846878a0e5cda111c7af0446316a2e9c15d2471088e3d78c3131fe1ebc2e982230f6a489c1c3855b31b61a1c37187ed134620ecc1e8c3f309a3082343d8ff279a) (ReplayFast.packedGroup 6 0x88c20386e9042219a41a387950ef6142467f8d7f1ac20f6c32d8d8f0fda26844cf8907123e24bcb2b96551a665e7422985c31899196e11182110cd20d1c2848d7f0ef6196c8f28d328cb7101c11182110cd20d1c201850919fe0fc46b045098cca4f44284865b0eb6101c2018589068e0fc4690475b880e100c2c483470ef60fc48f28c2a8a13142432dc347187514263d787750e32199432d8f050806162411184070dd20844190879507b60e1cc2087ed133e247c49796550a121dda2c3c6db090d14263d68828880736c41118407042219a433c8665068e100c2848c611aca36046c992c7133248348c593d11a7114262018db10446101c37482110cd219941a387ad0a1235fc6b08d8f0fda2664906918b0eb634ca284c7190cca1be42018db1080e0d1c3d6882924a21d442608c4918760844111838730824b1c4d1883b313e286a201c223042219e41a38c6d0a120d1c33287190b0e031c27886f90eaa0d1c55a87750cca4b3412f87192efa196c20192850b7a1dec3ba856d025e153a284cdb1080e088c1088669068e35fc6b085072f62142469991ab0b4e286a284c223042219a41a38d610cf236a433280c724a1101e1a387ad18e50fc611183db08ba1ba41a382110f5e1eb43bd98bf25ea2684483978f2cae0e1c20384c10b2a0fc2203c21104461ba497a89a1120e5e3c21d83db08da037c96293ed006645d4340867f133e24bc48f834706421e5465585570a4214a43b485070a12101c56993109957088c374821125ea2684483978f0982595c1c383470f5a62fc2de86150422130c0f8838687e344e4b8683ef07e24bdc0f886169437084411186e9068e1eb4c5f92f5134224f450d83870b3e07c4c178613098231b461586792591286e11183470f2a1ba45408c2a8b130d1ca7d8c18880f15843e5813f0a510d1e10883470b12101c3bd8a1b1cc232ac1a384070b4e64242c48223258e267c4978223042216241a387b5226e63ec1c391a1311a199468b513784460d1c20385a70ef60e8c9af815d286616442268c069cc308442c487b504460c843ca86eb07b632ac91589a1133e26644d292c5120e247c8b2919f107a4ccc8ba86651cc247dc35b86b508d211b406f91371a2e0df48ee87710a423994293855b2a6a0ee289bc3473226101a730c58904460844655922b13424b148ba866526660d1c3be83a32fbe345ec6a8bfc9a1b0f6c3da870f0cf252e4b8d894d258a45944c991f7075e1f22655c3470ef663843d68c28946b1ed4655499b933648c250dc5ad2a0d25be334896e9283477c920477787b614a489b813f0a7251147ff4347868e08444a082230dd21ddc20385a70f6a1e541d187e325ea4a9c620899f0e2e24bc9658c1c868f08444a082230dd21ddc2c484070b4e1ed43ca85ab0a0e16bc1c392f51342267c4cc88b3123e24bc8b28a35143632cc1d191f726be309435b815d03e2343460384f12da2167c58e860f2f0a155c1a385210f8e069c316937a9a1b141c97a899f123e5db44d2883d1342241c96286e91a1928d610887b50b12088c97a899f125e1e5420385ab070e16bca0c97170746141c97a899f123e5db44d2883d133245944d08907258a1ba4436990d146a3044686c3db307a598c73285210d02509a655d6af237925061088589080e32ac2d583870b5e1eb461489412e2e305a4a0c4070b5e1eb461485890a0e169c1118d0d12823192655c7ad188d1dde3d687771a2e5cac6554d178eee5cac68b4941844608443348589080e169c3ca877b0eea250268bc2110b12101c2d583870b5e141c2d382230f5a1e543bd877519265c5c6418d0d17fa19a44a0d333262e25342ab89413092152a686c7950ef64f449ac86650aae4c5a3bbc2110b12101c2d382230f2a1df43bc8cb31a1a16ac2d7838725ea2664906877724720574b7c99150872345c6098e61180d345eb8b881518491dde10882230b124bd44d092c5080e16ac1c385af0f2a32cc3bb86691a2e2ff23bbc589080e169c111917517e22fcc3bb8bfe9a2f101c2d7866531a93436b958bf699671ba433c92f519431c3c3da89a1133e266449e892f22ca1cd43e483af10d924ceb7d8903a57248aa402c9932f3116264028589185d201649984070b5a20143be97df1942321c1d18902994332cc4024933880e16b440287ad0ef6638468b48058b12101c61685ab185d16266508211080e088c3ca8589126620143748d0d0982139c61a86790e6622744ba4d0d819e1ba468083f3081230cc33494f912dd24ce2c4822319421ba410884070b4e1ed43ca92f50fc6267c49792cb18651626c7d8589080d240e11186e904221ed43ca92a70e2e306a3bbc7af240d162661685af1835101e10884070446162438b86e92c891626108840704461ba4be4840704464bd41118211080e089c4cc920d0b12240c3be87790eee4e44a8d9239051205744998c352cca34329c8c58917e94dde14f80dd05354cb6340825324311626108840704461ba43da8795265a202c9bb83870fda267c4978588a6ef08443da8407265a201c38b938312061deca7b971718394dbe4cf92f4a65b088cc8584078f5a088c108877b120632849968c6526de4e446358725148e29143da877926ee0e1c9ee8c2909fe311c2268543302248241438406a6ef1eb411182110ef6240c650932d18ca))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec612982571cf55ebe748864f1d7d5ea673c862d1d295e9e2ed83baaf4759641c54385870a34225bacb7b0cd22dd2bcec42b2aa15e663109799317e3562bccc623317e5e266b086691ad14b9697292f4af0b4ec41cf5779acb20e22ab3d5671cad5dd60c8817d260d5d4eace8e5eae731b5436182fd0579262636986c3131146b6313862523595c6e1948e869a671c343888d32a6b71b0c3bc935aae1b382428f8eaaadf71fcc75956e78d861de40cb819910015b2e039806b0f021e343c787870ef206540c1930eac771884311869b1b5358ec6d456b18332121a75bce8d1d6e0a646ed56af9d1a3b341948e1cad2f1e043c6878f0f0e1de40dd81b5261d59ee310862300f201dc34f5665818e35aab2bc0c71ab146b60bb91acacab5504739563b8c463cbc6cd86790cce36b26cdc6210c46366c6d2557d8e623adaabdd5c51cbd545631086270552541e132822ea9fb55f479154fb9ce655ec72d54f7b1622002a32c21b16ed36a6310862328ca1a6c6d45465a8ca53eca8383210c423684313846716ee08cc10d8e7d06ba31a241fc27506160ed41d8883f260151965f494fd28ca36a41cd95069b5318846d0862329ee36a2a83c82b018e3592a7dc6211b42188c6d494fb2a0e5452b13c30b0f4e09d410d930125e60caaae1ce890c5a3bc2aa2c6d30c421b0c312842b2a3712341f755078c4236843118da918d219a4a8384670736498aa8ac6211b42188c6d494fd0d3631a433486211b421b543619515275a2fa4745821b16ee0af40d18f22aa2b0e6ca83c8272ffd53f63108da10c4636a4a7dcc690cd21a6c77054f9821e570aa7bcc69297319a479754658c42188c34d54459056031caa25437818e20aaa13d5f1283b10c42804d4f9a9e31425f6c43314352f965f68bdf0cd22f926a7c3871a9d50663da84fea78f16f42a653b9886213d42b7528788624a1a9dad41d133d4ece371921ea74b0e1c62853a38de2576a9c8d06522a2176c8ae537da0ca455c2ee9150a6f7435c89683b320c94dd6360967a95330e1c54c536f885e58ea9afc7b50b561e6cc208d312a294cb6c2087caa6234fe48f052f78dde1e5c33794fd25a54b2e3ba877b23c94b2627e85f931b9453e8a78f9b092e4512963cf97093a4502946c797320945268a99149092e3e7a942c727089212fa92fd26b17f948ee38e804f0092112492f520f8e2e637a390c7210f765df2252c71d0d8e12943a85207884e10c425a4ca18dc61e5c65095daa3db1edcc4c51e58096013c2aa51df82da48228eec0852ee946f61d99104a26f013cb134e618e0a20026d8c4c322a1364e416969e9aff441c7e5851f222534e61d194ca92d31c4c13a86f312d1348605297a49a2f1124a3244a3a462483c25148d5918a235267fc76323c132ae0fe87dd0da61164bd14af58fba5ebc2c8480f8f72203a579c39b30c92b4e2839374819b115406684be956b20743ed49898166123a3b2c76530711d7e3b6875f0ece1dbc4c44a1b8c46188435049938dde5de249dd22b25724fb2499c27507461f963f289330ec650d2499d1f70eba1f92481c6f72fcd22fe49c89b1127649dc9c0431d84d208ba146c31d051a0e2a44ec1fd06a60d3c13393a28af315ec2bc86b50ed2203a3d7c7f1274a1cd23d6c4412d2d1dde04a802c8eb71cb4416465b8ee21da43b083a3050b50dcc10828523c1164e0fe8071007600e403796e68b131744417937c8aff186445f45618892628a28cc045251914260819576868f1c1c8f641fd8eea0d1c80b81fc880f1dc42bf43478ba207f61a381fd1875100e07e982487e31bec9e343778ac25e243e74297a2ea4b144c9855b23421da498b42118422121a149c6e92eb9088e37c84f1089a164c24342118346122a0fec1fd06ee08441c39841080e088c37487ed134620ec14b89a1258a1e544cf891f125e1f3c90c862f079e1f1c3b48525041e0d5c089834b0526100c1f887b7068e1de461594cf18ce312438c854288071eb441486f9052e1ebc36d8403090e457c260968b2f661792201c3f104461ba41a38c2b299e166462443f18df21384224972f0346121a1bbc7ad068e31cc1a387ad317e07f414985bd03e260ba18ac90322e90a4e11186e9052e0d1c3ca983d183107f61a38c6d080e088c0fe889d131907f6111840726de088c20392f50f2a088c14b84070dd224643188211297200d41f889330fa20d1c30c877b1342266490682930a321f240fe932d07e2088c108840712661ba43e88297068e186419087950ef6293460c94f718925e9c3e38561127a1c442209525306624fc082837706290a4e4cc920d134224f43e887690f6e319c60c93b529ee30ac624871108821cd449f857d05260574b688b2e87e3088c20386e9052e0d1c10887950ef60e1cc2087ed1342641449e989318ce4f7461542978422088c33c8347052e101c2018d050cd236a46b2866527a20fc469c42978446101c28484030f2a08441a3875b0b120c8461d86e90fa21a0433f86650c32141c1ed922b322a26844cf8999258a241c48f920d27da4eccb3193e71a0e1484bb69243020a037c04381410cb6046443493d110a62a4c0548499052e48ea3adc6810cd219fc1908cff15ea2bcc6b0865b87b6141c374922b322a26844cf92c5120e247c9d9966327ce341c290810501be050498845098806) (q (ReplayFast.packedGroup 6 0xe146d494051d920ebc75a4da9932a0e8436586d5285e0b7a4cac3850d861de496c8995249a3b8c6d4819b0ff136a61c292d9132a3b8c926862118be1e3c3bc8c731b52199476692f513424b1490c820f2fe25c024cad2d91dc64b643618779282631cc23387f9132a42b43a6935b18aa637c21a98dca6b74b649ad5413a5b2188c633862118be504ca5c8c70a8274b64b1d874d0cca188462f879f0dd25454a2282e9149229341c28ecd1d1a3a8497a8f1104a607e44d089a5258a20f431783bb082e050c071933ea5b3188c633862118be2654332954d18e61ba497a89a1127a4b64174874b282631b2ab3ce0b076a382296cc6d50d86188462f954d18e6265433292d925ea26849629219041e559c15e8385032e60faab3c62118be553463989950cca4b6497a89a1258a486410783850f1e1de45979477279e2e541a88193307955364ca8467165e4b64332862318ce188462f8c710f6e52eca7b54778e9642b296cc9950c42317c1c2878f0c4e1de4a3b8c7308ce2cbc18e834d25b151de332862318ce188462f879f3176083caa682e90e9631b43869476932b188c633862118be2654a02c66918e12656525862118be26546398467165e3b84a028e8b043653de1cd8b94a80b119c31086272a2a501411949958c42317c77092f513424b1490c820f29ee188462f83850f1e1de4aa58995172955363108c5f070a1b543c786c30ef20aec1a68b2f25b34b645ca54458c46189c12f8244a513511402686cb0daa0e9c94494458f1e5112a02c6d50d964a943c6878f0c46189c31291b1068a0b8416f80cb03a2072ca024da98d961b0c3a98da8821300e431386250136042401650adacf642b2a17c6230c4e098c12254138e1a1cd2a06ce271c6a193c717416982d2482a781c6210c4a596c1f74d8b9b163be21c2c385291a5542741ce830842107c7834e83a81a3c6a6cdc6210c4a55326c5cf0d0c9e3a62575c45d07dd1576035955088073c0c7974385870a100c19e93ac88070e1447f8d9b28065e242018159324e6482201d7890c42100c575866b28064b5cacc83852826366c3968d59018e362c6c78e830aba3c5c3f998be8abb147c2ad855d1c2e1a340f4819b1c053a0e6c78e0f1dde156c0a08ef10d1a07a40cd8e629b1f106c2108eee8d173a041108e9488070e1434594152f12504c33597a9070a1a2ca0a84031d06193cbcc86231b5e0d5cc46468ba82619acbd486230d163a0c3278c6691ff0cfc1b3468b8d961b0ca018d9b04d61d543a9807f282619acbd483852b06100c19f91d12ac519ae31186272a61100ea018d9b070a5e24ac1959128261cb43118045049e100c6b0942f018e383c7778d8f0842156c0a095c30d1623fc0cd806303d2559a201d78906ae5e64201988d2cc9100ebc4878d2806366c1c2958328265e64335824f0da6641cc898571189a570c0c7819b2ace648c03e807f084a0d941908c552b5e5644adf84032b09648e31186250b86102ac89c5a52b85641e36986c30c461894108842509c2102abccc3850d861fcca358366ab07649cac15789af12644caaa4e839dd618b47415789af12504a1c2d4131b36500c36586c3320e0e14c91542f8c5a3a1c28f8e0496e737346e9851f1b710e16bcc878f0c42189c3bc83671052119ca1794132f3220a41b386c30ef220040a88341033e5c2c1c28b72af33504c6cd992910465e62c94d9072826366ca0186cb0d86648e3a9970b02a25554bc4c6210c465e246ac59079b36500c36586c302b2648cc83992782b21b2c3618605324b5c2c3aa592382b26486b17836cb22705646cd94030d961b0cc83d70b0ea53c0e750864f1e05504e6cd94030d961b0c797941302b20db4b85807f0eaa5966302856ea88b596491c5413a826500c770940304c23a7c022826b1d6a099c74582471dea3c6c20c80350c425114a7b8e1b0a3e35645b0821b05de0a6408e8dd903163942a7bc1a11e455116a018f1b1e5e3bd436a86c304d6099c15e9403288a067470d544588ce0d5ca7b5413a80651140a894131dc15116a0194451e363cbc77a83571c3653de28f988d1ad55116a018f2f0f1e1884313877908ce08bcc83940a9b37189c3108d9b04ce08bc2339403288a209c79754458c4e18846cd8267045e119c9d6833d288a3b8a6cdd9131b361b0c3bc94f7104e366ac89cd9b104e643e1cd8366aaa7554c701590d9e5e3bdc3168e8cb217559c7394d9ba80618847978ef71d1a18b46cd8da0ae1b5c3475854659b4251945f457798daa1e3cbbc54038c4609bc3109402afeb4f3cbfa94cab21310d4b49807b1435641e3f98f22b20b10d4c6f42978f4a0a5ac7fc6cb0d861d4c3ab924d31e709bc5f658df84da286ab7dc6210c4e541a1c2c6230c4218942d183852f120fbc1ed8ed296e72dcc73f87f31d112dce233862116e65bec6e487f31ba95bee14c96fb1d4d63760cd954eb11b188431198bf3119628e6e48ed308ca3b5ac4fd5b31dc5626631086252aa20fbc2cf9544b11b35646b08d69311a4bd2aaad5551c3962369a3884ab0fb36fc72d82991cad6196117833d057d612671f8e41076a38e2c1fc1a32a7d597e3db965eb07b55ec0d0953eb07338ec71f82991b7960ce05882c0b04b0d74ab65821886a286ac08c78f0ef20e7cbf8c19306a15f261c5839eaf673acc74482991ba9) (ReplayFast.packedGroup 6 0x1e2a98eed00c21a7c16f8ebd027e001c6f7800910d2044c3c7877909660c841a7811901fa58ec72344b385be044c3458eab00823af409f80310c42189caab82331dea004e1489586800f154c7768061001221a434f804b05be3af409f80310c42189c2598eab000e3a0401d94f91c8e03f408c832106aa555c1198ed31d2a3bd414882b506c6373494a94da800f002443484b31d56154c77680610d3e012c16f8ebd027e00c419495d50232391c003801329f2210401b88951b9a0a6410e44b385be3af4089868b1d0257540e28e4680c30b7c75e80e501b23aac6f78061096500262a9933f001112ce1658e948013154c776869f05be3af409f80310d961b0c92a8047008a01047758e951bde002421384291dde3bd416587c51d561d543988c68801300c42a98eed0d3e0b7c75e813f24aa01046f780471dd60024002889910a6245c08986230c4a102c29c849309663bbc77985d709b63bc4466934301523a046e6868b0332068cabd48cd808237bc0228e9505e20b2c755469f883a10444668eee8aa70b7c75e813f02261e3c3bc85531c8e03f434f832106a2046434588631d56215c731979b1bdd398e16f81130f1e1de434f83510d163aac75e83b5075e398c0df8ee68d3f0b7c75e95691cc651dcab48e6305be3af4acc869f1bdd56661d882cf1dcd1a7eab48e630aa6391c07e82df1d7a04fc34f811910c6215cac8c0d52b9555a616f8ebd2ad20184a228e94aad355a474085531c8e03f416f8ebd027e1a7c08c886910a63aacb328dcd0532536aab4c5531c8e03f416f8ebd027e1a7c08c886910a6044c31086270d1608cc755829129b6373415a8ed2a9b7021c06e80a88d3f154c72382df1d7a1a7c09f811300621e043c6878f0f0e188431186270c4a1de41948e811da600ec34582312aae4b841198355056a3aac03f8ef505223a546e680dd008a569c428884528ea56447759569261d154e769855305be3af41d883b51dce3aac16480611d291a7e3108623048e096c12b8ef51d561d34219869ea9731baca6d42df85be50b6b1d8ed2a15b0964a3a4ef7810a02a26c7c2bd073d154e0c08e6285bf42b477b8e6305be4a547238d8f1b9a03f42a988650d961b4c08c8059028204d4b008eef1c5a14d422e95ef0a72033c25f50ad85be4a547238d8f1b9a50b48568eaaa85b0374a1695a6a15b3bdc731832102aa498277bce471b1e37342a982df252a56a4148942d1d5609ac07b83070e9e3bda6c7d6651c8e03f416f88651cc604f408c832106cd154e018866b1d2a011499f8d8f1d56092cacc8e63027a3bb48568553108a216c45d8291285a3b4c6e686d30d8608440c594231c8e572c6f7542d8c42189c1488299285a3a026c7cd8f2b32398a6c7cd8f1bde58d46e6808505be19ac74a933f008a154c7769295006204f4a5c8e812c620924422888710b6030426181eaac6b363c6f7866b1d2a4cfc02285530062188431393fd1d020924769818b1c8e022c0cb8e63027a58d2a7bc0fd29ed572636986c3055e068c24394229b1f19ac74a933f2b92154cacc8e63027a363ab1dc18f1de1363e74082491b1d5726024826b05be4a54310862700764eb411793fd06420a446e694612b4e04d472394f91c595666769819b1de14cfe77680df01c659ea2a9c40d0aa50b7e33582df1c5a21c409545538c42188c99f42df85be154c755554d81a6582216fc2df1dce1b2c36a82e903a20b8299fc3432b2d0b7e1d086cb0daa154c16f50ad8c42188c39687310d363bd22a9c14d2e150d8e022824f108101861b18061028604e47318e2d0096041c0dc90ac80c3154c030824d008a18843138d8f2df64ff41488dcd005e210441b9295113e08e400780a89b1f0114740959903f24cfa030c24d0c42188c2068ef72a9a5724716806100ba103477a95971b1e105407b874f0c0a3bac2808493095637bc06198d110b557263108623081a5644aa68ef4ab23363c20a88cd8a723baa1b1c35706c61a2e3c787792a2a0d3cad243639c1e04fcac8824d046e011474081f9065208e4450889f112a233434583630aa6572441b867f1de9572631086232b663bdaac1c40d31be565a2a9c24d2c763a040fc968b1d56154c44f82388aa7154c73188932b062334b1d8e8100b209341b18ed30652064c7075583ac763a0411b835d0d16560c9ff8e2d05de3aacae48e630aa70ec406a85531dcd57260dc8def01b25724776563bac763aacb45c0e101ba59ee7318dcd2ccb065c769563baa2a3b4aac1c23706ba0934740868b03f24ffc11c829105de229475588772b06398cae48eed01be3734b1d80d91bdd58ee36986c32d62508aae4c6210c465a2c77a86690cf23bdc3a78c60ab07036c769812b1b9a0674707554d84da1d2c34f54f7827a0462a5cd6fb052202a2a3bc3b51d55504e1268238a80b03540708de8a6b71b543619832a5b3572475d50ad80725dd275ac26317d936a6334866718d10e1696c8384932b20a40638c3a870b3ad44ca83a10d961b546d4944505ce293c3108c5f070a1e3c3bc963b05fa2cbcb7d8ecd1d1a3b8c1d8821b1cea2e54c08835102120e2a75acda9070a119c75a94771d9a1b0c3bc87f90ff626541d8819b1ce93ad675a8da908ce5bec597862118be3a2c10d94f71dc13ad63118c670c42501462f4da98c46319c3108c5f132a))) (q (ReplayFast.packedGroup 6 0x15926abd42d0c421de4a6988211aae0e143899644a85b18843bc86e70de2354ca698d56a6d71e649b586ed0dd21b845af882316b52f8e9d28c2e8d3f55640f286cb0d86185c62887510d3e3cba051c007267e37ac0518be2a67f01fcaa84deb8da618843138625045e4de41f74be3813638147858e832ab2001c5f18dfb1bd6379412d80332c3647a60238e2d1be12f8e04d8be31e170514720c1431d852f8e5f1809b1c0a3a0caac80070da6188436186251d0239040c2951a9de700cc0178dc09d03399c04d4e41808239447208e3b04b600ccb0d4be3813638147419559000e1b4c31086c30c4e398cad7848d26f25544035807f045e37dc0208e671d02393c05686c3000e398cc13803d241603e4369848d013638140c58be32a663832740d2eb031655aa733d2a12b95381607195b897c7210496b92d905925712056c03100663812051c09b014602b479181e52ab218843118e671d022f8c778cd4b0cd23522740cbe318a1399eaac81e5274a2f8e0e9860e97c331441c38bbe815b0124003803d0d86398cc13920b0f1e1de431386212aa201fc3699379045e0d44aa2878d0222062c97580ad13ae3c8a056c09b0d961b0c3aa82cf25b1028e003809b2ab2079436586d30c421b0c312810907de12349bc819d17c6474405192d9059e1d540eb860f0eed028e7288f0d23d238d204dc0070136028c056955117c20644aa24e598c16395e3a7882e97c71e3c31086270ef20d34aa8807f045d2f8601e95511de655125ecc7f3105d02b604d80070146065405649d78c462f645f18da90cf22f82056c049007a189c3128ef1019600b2051c09b014602b4003455d8262482a056c0ad0aba00f43c0878d0f1e1e1c3bc81691bda065c9878131260d02b6bce8e808137028c00386210c4a378cb06979d1ce6399c72b82550066012401e86230c4e39a420f809b2d4e39ac4eb8e5b1e16039405688972d0a388c083920b012661f4a988e5927fe0c848e840ad821238e44288e6f0c421894ac983ef1b7e117404380ac93af39a4310862513ae037c99f8dbea7f70e8c5fe49d79cce395c1658e5901365a9c73581091ce639a420f82550066012401e86270c4a275c6df8093005a03e40838e23027662b24ebce59008a38e47398e69083e395c12a80330c42189404389d710824a548d9d61d07dd275eb538e6b028e04ec72e8e2323a20cfc72f409b9ce639a420f8e0327f636fc06f89d7013604fc0a08e5d319e39aa04dce671cae0b2c72c80451ce60954019803d0c4218944209295013638e4575960081370b2c72c80490c4e189404d94f9005a388c07c98ac93af39a49fd8dbf01be380c739841f1cce395c12a8033009200f436586d50d8653ec3aa987d057a275c8d994f91c4604d4310862515d6265a8d9c9d71b7e380c71c95a710a221140a091b2a7f71894310933f87de121473751b3ad4e39aa785ce5d1ce61f148d94e679ce63c2c72e825b2f3a39a420f86210c4e1894b538e6b028e1f148d993fd2df636fc14883ef1e0a037c22e8e67008e265a8d9c6cb0d8653ec3aa8c689e1739ccbce8e690c42189c3128267275a56341178321067a380cb538e6b02823bfcac980310522107c36a86c31b7e0afc06f946106c60b2c72c4eff8da64de47314ef584de4702779c6270c4a0124049802d0f1a1e3c0dc81b302213bc6024878d0f1e05a40dc811097c7188c5f18bd89d571e043c681c11bdf06e42aa410f8d96188436186230d36637c3ab40a3800e028c75580072aa210ac3118493239a37bc08786250c4201ac1f780bd000e3a0401e87810f1a1e3c3c3877902d206f498781110166482a76acf0d092e3c02769c397045d3aae3118493239a399c24b8ed28147001c3108eab01463c1473340a3800e5e74051416982ce05a2051c0071c5a028c0cb8ed49ddf18847828ef89d57001c7558ed32f3a3bbc740c191032a3a02777d7c32f3a3c3420a83f30d9602f436a8eef1de251141734ef1817a1b2c36a82e29ddf384c36986cb017a12e477782c91b16188c541803d1d2a5a5a777c0311e1a010405e8eaf2b420964b538f07028221144288eed8c4218941f78f0908ba1214b188dd09dd704d4c5b485f914a217a75ec6210c463af2773c4132ce93b4ebce8e689d7b1d348d94eab800e3aac73780d90c4218941f7845d090a51046df4eab800e130474a80a3817a3a040c186d50da6028c01e86270c4a554403594552d953a560cc81971db53a0636986210d861894a8d4e638c4218941f74e479e5e55f47884e2d8c423c12707d18d025517de2fb8f10821f3c2c24b8efe80c3012c08780609bdf126c24e8ef89b9b511c0544d8d81b6574250dc7810f1a012c0278550919b01a40358a1a91331734414477798a21a7e31086231b19154e083920a89671d2434d4007800e3bc2084c04902110b7e0a9851c800f001c70781a11da5004e94a95a680131594c208568800f001c16f8ebd0226095c1298eab0d163a02003c2df1d7a04fc0038e2d01f6004c6e684b300120462259c2df1d7a1884313832106523a0476982b50465004e0038e2d01f6010c2a98eed05be3af409f81130062188431380df0012046419083291d021a2caab82331d563bd4acb8012801303ec16f8ebd027e4fea003c2df1d7a002443480071d025754a168e4680c3189c31280370eed) (q (ReplayFast.packedGroup 6 0x4b5a02fc3ef11e2093c54f8821000e028c6cd809b16b23a642ee805e96b319ac4104b578daa188436186271cf661949d64aa18c42189c117951507e262643bb405f80be016c12386210c4e381c6e192d7275a08bc190829128c2587a478c82107de23c49d6833d1dc12a7e1f788212b1a23c633592d689bb3c6c12a8e8687df208400380a31b363a0c04d803d0c4218944788f071e36038c54f8aa12b265634aa883ef1ba6062403c807f08ba3934b1296011c6221542a988ed03424d6c26e872d0e620c1c7584aa191e22de477d8a9f0136001c0518d9b1e0e038c78d95af1c2a00c4a3a8e62953f001c3108f0510420d5c5f58a9f11e2374c04d80070146366c78380e31d0638b4550845d16ae39346c4960096af001c0518d9b0136063cace48f1813623c40f4809b11e2208400380a31b363a0c5bc8e2d1b560514310862516ae00c4420929507de001c0518d9b0136177478c814508ba12146e88b592c6207346f94b57813623c42ee8821000e028c6cd8e8316f238b40a283570c421894ac983ef1abe2a7c6e8845d15d758e442048f1800e18843128aeb000e028c6cd809b0c4218946f580a3000e366c74188211b562de47258e2d013605141ab8e8116ae2a7c478884100c64a5447696011bae38440c48e489baf366c6eb958d2aa2357c0c4807900fe137424b8e3b1bc21cb43988e3f060e0b2c14886711c79375e7098e01092e12546ef81cd1c3123c6716809b028a0d5c54f806311da23c46eb4b5796ae001a740c0a3000e366c741882116f238b404d814500622114731c8871cc5375e04d8145000e366c6e88dcf2be6375c6ed85eb0011398e0f5809a9c9738b404d814506ae001c6cd86210c4a0fbc2429595153e2104031929511da135c77c91af1ba12a7e0188033005e2a7c6dc4e2d8cd617026f5d5932b2936ae00386211e0a026c00380a31b363c34071958b028a3a0c780804717d63764017961a97d7001c0518b578c421894ac94821800e028c310862516ae20845f595931bb1355e07e84b097d7001c0518b571042026c6cd86210c4a0fbc2428dd31ba2371c3e285dd0b3e31425abc6d50c421b0c3118627048e2d5c12c825b04aa093c7528e7d1d2208bca8a95b096af091c31186271d9209341228e9e9043208404d8f0b000e028c6cd8e8316ae3c6c7868ec90136036c01780070c421894aa883ef1e0a01e403f845d1e02011c7738997122a550414884dd0e5a0c1a5abc0070146366c5ab8ec11042026c06d802f1e163a0c7168ebf008e51d448a86210c4a55441f7807900fe11744cb84dd05220bc439683071d492d5e410809b01b600bc7858007014618843128beb1aae38541f78f0508ba3beca3a885116ad357e70981891c95355e3e28c51000e1884312859f07dd2fae410809b014a3c2c00380a31b363a0c7168beb0f8a62646284beb9aae3bea410c09b1e16001c0518d9b1d061884ac588212b0a2fac7618d571e0a3bea6abc25b0136036c0178007008e51d4428802f1082219431086270c4a55441f7807f08ba02ac4cb800d05220464117971a97d7026c00380a31b36562c06d802f0f023c2c01e878d0bba3b0412d8b5916f23be4a3a88511dda55446f9806b29f215425bcce2d000d2d6604d80070146366c06d95bf1dde021c01786210c4a51d442891b29043026c06d802f1e16001c0518d9b0c4218941f78f0508ba0624adf80870156214441094751df6177477c48219042096cadd4b57815658c40438df50212393254fcdc12b1a371a410c25b04aa3b04ac68e848aa7012c2a940a3800e1884312960d000e5e74051469f81c2036c6e240ad828a04dc71840a38136001caac8e83267e37ac0518e05104202b46fa8de523d20514019825500c623b46f9933f1dfe1884312955100f2108c1f7845d09ba135c39683070d3d02b604d8007007a188436186270c4a02b40a295af026e38c4083804b005a609c1f740ad9042026c003933f1bd6028c7028e832ab200f474080ad25ae095402681691c7502b6003933f1bd602b4020809b2ab2586a056c033015a3bcc0c28e3a9043026c0518e05000e55646fd8f1b028a07ac44188572aa2030c2118ed48d3f1cc46f484971d59170602380451d2d089e1d196ba8147089c04d955918a2026c0f2860f014617041c240a3800e4cfc051955100fa2a7c11386230d3e36ac04d822703ca183c34f85a7000e00f402491ad0c42188c6cb8d7d1aba1ba43cf975d0b7234ba34fc09b03ca183c2d38227000e012401e91ad0c4249ac4d588390d3e4bd46bb89811aa91a7e04d81e50c1e169c051800724d626bc41092c5267e0124aa8807d153e089c01e8deb0da61e343c786c30c4e18943bc869f15421234c13802d16ae04841a9818b03a604425abcb792d825f3c5f54aa19cc6001a410ceff000d1a7e003933f2aa201f454f86211b45089e04d80a3000e1a7caa8807d267e37acaac81e50da6188431283ef26f22f8c30785a71042089a54fcf0306dd208636186cb324a1b0c1b7946b0acb63dc413422797c61894003862107de026c36586c30c461de42b28aa1153e2d646a88b57255e356c3aa94d31042357c167836f070a4fd41138bfc96af3a0c78d8f0d1d160514071949b042e21122b2c625000e18841f783571d06026c311936b16ae355c6a992af1e363c340a2949b1256) (ReplayFast.packedGroup 6 0x266414887e1100601b4396870f05e2209c1838809216628446f48dd080e726fc96e8a3904fe292c01c8a3f0f2e00dc01d803d0e1e1b8c03982bd05d2478c4d0893d0e6a199433c863f145d01ce5258039147e1e5c3808cb3145d00e601c8a4513b200e45228073072626fa039ca4516ae00e41cc80730b262d644e2459394965f2c50f407396f2292c01b803b140626ec4f7827f25ba1c1c15e8393140a0ba403989e88733291401c96c7073226fa039c3a3296900e65228b570b2e00e4038806f0b260c841b7821b007601cc1ae907280e700ec1ae8df48073164c10d8a4b155629ac01c8a5b00e62b2401b803d04ea0c2c1d183792d76168c46c8c6925de24e4b978c5123162a1a2c9c59314d6596c50340738e0600dc01e80728b27164cb6389e48b2728542c9965b072a27a22c9c27513ca287c525859303fa00dc01e830907465fdc1bc8a3924ee5cbca6989b31432378454c459796f228ba039c44d0b2e123a01ccaab00de00e401d803d00e641ec7d8851f20fa41fc686c5a10add2d5e5228b57147e287c5258dfd0f4a343451c4dfda5ba26fc50f807100de0db401c803b1bfa0e6c1a54dfd87b601c4037836d13ca00ec01e821b1ba241d26fad0790fe641da4eccb5913b137ae879846521ed296e1ca8a5a9bd30c5c2c94de7843662ea6f2d1772312483a6f1c769249d37862d6920e9b7736ec2474ddf8c324a8a6ebc6e30fd1374e37793369ba30d744f24dcd8f421b8cbae4dbb88921402525d05b149536de0a18fc29b57033c8d396a48b8b17142d24b57945e2de4522439387262d5a6cdc439303d362e04280d31b9a58226c4c275260135ce3d293169abf5ff49e74d4987b645e25f5c6e30fc52de63d5949291b7236ca654b59873a2d5e13f87052b552b9602680490db61b3c1734a9f81da2a7a211c42330f105d60ba831f24712a7e21284ab09f921ae9a1886b2ba9253e33293d117f9228689096bf21cd0a4e2d782928bef1baca90455d800e0f3caaa41098f6a1e84b6687c880bb12a44a7405b80b6014402e81090346397a084c0511cdd017674a805b80b6042402e41678a3e5132084c7810f1a059c2a8405d80b6042406980df00a239a46f987810f1a07042a7405b8da6016c02e855d0a6249022aec05d0212034c06f805b1be6014473486cb0da6070425a405d80b6042406f80dd1d5e034c6f982cb00a239a402e8435084e362c00383cf0da61b0c24586210c46315c60883db1865017616586230c4a102c3c086cb0f1a1b545f3855480b7042406e80d30aba17dc6f4805b00b917de08480d30aba228402d8aa11bf6013c2fb87810f1a1e3c3c3877902d24c3c0ca8df68bef001c310803b0bee28ba4b8c32106c922864508aa1288a3aac6fd8df10c9e379a450caa108623aac00386210c4637ec51b8c57146618b479882651bc917de3168de48abb10c42ae810901ba034c02880d11bc6396c2fb84af0a021d3c73a45f780b61e043c685548abb042406980df00a215742fb87810f1a181c2f78de30d3f016c2aa45f79cd21824788455d8212037c02887810f1a15442a785b9129e17dc7344167884a558a084cdd500a236fc0cd8dc880bb1e043c681c10aa9014602e800701b6035434f80512b2a36dc55082cb1bb2370c02d8dcf0782193c0b38dbb021236f408183fd097a5592084c00700b6373c1e081091b725144095416781b6014434f95951542376406a8db70596370c02d8dcf0c9e157402494f902cd157600386210c4600ec572862d1b81059e0b380390aa6014406d80d5019636da0b3c0db00a21a7c06a8db70596370caca8aa11bb2016c6e7864f000e1884311938f2a2a37043168c5680a3038c028869f000e38141e795c91dad014606a805102ce37c4003869f154237ec313862127fa37943168623288a379c3278c5682cf1a7c06a80510f021e34212894f095237dc0b3854f0bf252243a78dfc82cf035434f8051000e2a846fd86270c424ff46f2862d129e12a46fb8df90a7237d42ec8df51bf6001c0b3851f033e377a0b3c6210c46352427395791aa5016e255894e80a3014402480370126059c9054051809200dc049920b0d3e0b2c55086270c424ff4028878f153e033c4b8805b129e157407c80070da61e343c786231c4204447128e271c5e50340cf81f9078252745fe858f16ae22824a7c6230c4a0b922aec093009200dc2ae405b8d3e024c54f8049006e482c07c82cb1542189c31093fd00b2016c71a8e9f1d16154c70d8f2f0e9e253c08c8863113e58a24a7c6270c424ff4aa5894f1dc12d5e00380350c42188c0fc862d106605846b94aa188663af254fc093009200dc905878d0f1e049c08896110d3e067416586270c424ff402d8877114a3a4cb148e7e90434cf4094469f81c2501434f8821024e012401b809324161e343c78a9f1d52072c088819d1d4d2a7eae38a9f033a382254fc1270f1a1e3c08997c0904338a475981a32b8e074475444dd848e096412d825516ae3a92259c6210c4612ca118c6210c4e091c12882311d110fbe06d809927d65802051c0fd2b99026e208925480bf105492a4007800e5a9c00397c3000e028c6cd809b03ca1884313882107de091c02f8f1b09ba09649d6822f1d620cf423393fd15420fc42ea882f2a9d017e00380a30c421894ac9805e91e318843138e8f27fa)))) (q (q (ReplayFast.packedGroup 6 0x2fc006800f104128f606781da8bc716ac4d893e5309a178c634480f884a12acb3345e38bc616ac4d893e5134645622f1c5ab136261349f288d9101e203435b880b0eba25243ec922718020a2451e85e32d9d0dee3b8837aa2b3202c406875d0d4e4784637480f8b564f944078c62974332e45d093cf166d178e37b8c2714824564bf48c150bc6316a407c713101d4b7e13a870f05e25d3cb7652dd88465764a94854aa57310f4a8992d29a1f0e1c68752b78a4a1f2c0898357069d157e2ad855ea31b4634afd52af812e02ea951c4330a0520fe3d3821b107e589c97183b32fde23028fed59110bf217c11c4fb58faa62d21f3c0f714120f9c28043cd88960f32147c6ff0fbe1b748fe828f2e8600b27d9c02f006600d40188fb51e7212147d952a1a126421c327906aa53f10ac27e4987874647dc4d5917d10721f9c3b18986a4b700cc018925aa10b00bc0198035210a5a3c7ae5293a73a59e2944c10b2dfd4a1e2cf86128a4700d401898410a454a0e283976ca4f70cbc979829ea4b7247c462976d0ee20cba427c6e925ea4ae4427422b845641fa92cc7a10a0e5db44908907246700bc01a86ef27cd213e01980350f3e18ca0b4c0dd0496213ca6d4037806e05a22a9c0370aa548b601b9286a42f00dca7c5215806e4a22905c0372d2d47a601b9778a35b00dc8d651e7806e4ee2655c037195507be01b81eea26f00dc89b4515806e1452691c0371a45048e01b8122a37700dc93d51b7806e62ba8d9c037277546be01b9856a31300dcc024225806e08928bbc0372df90c6601b831889eb00dc27a50bf806e4a4a85bc03729d942d601b965c850300dc140507b806e59b283bc037250505de01b8176814300dc0504581806e160282ec037242d415601b93b69f8700dc9864fb1806e4c0a7bdc037261d3dce01b93069e6300dc798496b806e25aa28bc0370a2d3c6e01b92329e3300dc90a4f0b806e482a781c03723753bfe01b91b6805b00dc0164081806e0202171d0b7216a125c7bd41f39eae0a64840401b8e3a139c2de8a392482033c36d82e305ce4ba417f83010802006c0f9812f03c13be610282ab27fa5a0c37a968e9de704e40944eef8baa4d7a776c6e52eed026e023809a95a71f545694ee7808e3b9a28cc0330a313bae375978e8b171abc2c54ed5870e30ba762c5ab31d53b063d0975c95031e845404e838f3e3a0a75fc6ed2d712d5e0238b569473173c51c4ebd8fbe4e4a758c7a325c5341e3d28d069d5b1bacc6145d38dd6174a755c79732053aa637597189c5f1e647174011826a004222ac40f2bf10a2e22a828a9d330924b144543903a150a288c51130350d360fe834c86a707f41a9434f83fa0d3a3d8c1fd0f613a5e0fe934a9d171e94a6e4e658f323992743c7b72a053a1637c98a69d071f449d446a98f421aa205ac6f501693a063ce8ec49cf71f44bc04e678fa661b2731c7a72add393637a92589c971e74abf4e498dce53ba71fc7d52eb138ee3cc94bc9c6b5dcc85f4e318f6a52fa717c7b52d8538a601a95e89c4b566c00348a7849e229a710c037086a09b479849bfabca176c950401181f60462002c4652ce221440558005002226fa04dc0e3013538662328a1e9c2b04d407d8a992b01384e82483b121cd384641c917d061651c435783789c1300dc36a97a29c0b114cb3c4e018f7e5df26fec04f009237a26fac39511cd37a622496789bc3019c027804b00d61dd43bd98189ba31b0436384b89b0f0c1c9524d5f828a050c3e54d45809e012482e8f73092e4152659d24329be45d2645c1f910d50d460fe835096f34a7c0044b59806e57f25abc41514092bae0178aea959303540514aab81aa399a54cc85d11fa59f2543c3c1081e0f82535c417006a038c0a1884094b7054cbdf4a4b81b6038c7b04a45806e02843a6869c947f033c39583a7269928e601b872b0f7e10243319897019a090c919930b02621552519d25b290a122415e86372ce528be3cb87a11a8928963cb87a32459287e06d960094330dc46ac821b143223048cf96d729952866a418d68942b1e9c13a8d5f25be0ebcbfa4a11a9960d74a3d4a07940e41341d79044940f0ed4c644a0580664fca145c28b25f114a626784c51915148e29487610a45280e46c9277127226942be89ef8d5a1fa2276c03709da4de24f4c193030e07624f2c03700964ada4ecc0d9092e030a4e2c7a126565be2012c025089e609caa4848e937f00d4232841726a926ee0c790d690f30ca41de45978f4e4f0a2c9d81323b2462a2a1c6f70e361d4a1ccc44123ce462a1c9c7b5254d0a4e3da87ca84471e842d7975c80e7493c8f591e280770f6c01d4071a2ce2032037c70f0e6901b62d588bf308d00f638792108077460495c91788073010c7754037943e00ec01c8073149628fc3cb87b500da284413a93ef1342267c4cc892f22ca00f450a803714721c3c33c886d2ef61f2201ed2c50c321f4c18a933330da199451993d1143100de3cb8037007a5cbc50c82931bc228941118a9880db00ec0398a4b007228fc3da8037007a0a246f489e52302086c4d0893b258a28546c393cf146619e431187251472150cb978a2526da286201dca4b007228fc03987972652267c49787b500da00ec01e8a2f14721bd431f88790cca37443e4406d80e201bc1b68a4b007228fc03987972652) (q (ReplayFast.packedGroup 6 0x56562c285a4ab27562c0cf909a97b317ec5ec503384b640caac5c6c30da6121aac3c6c30da6123a8e4c78f0f1a4722a98d07b069d544e2169706a913410c7f48844a193104420f90c8a1d75e5471a83b321d5474e15891d2a09f413c72e95131c054f0e298948884bf0d1415e420b84be082a878d1b128dd3e9636186d5057d33ce33c866f19e53e8e7d28fa29fe70ca428c47cf8e0e12323e6c7cd0eba1f3a699c70f1a653fc61788b089fc7314c2648c289f8354c46284295852a362a7dcc1a7055e06a27d5cfc11f713666c7a97211b31355e09e8d569e87569413282a926c21e4a79dc6fd2db508260188035005e3cea02bc057041243c279acf351e853e8e7f18fa302723eaa7f6cff1026e050c7f687311fe53cd60708f349e873cd407280dd1e853ce60188033005e3ce29dcc43116994d26c85987d1649488e9a48c508b0f1b242c34ff1826e050c7f851c982223c2a7f4c0431fd13f061da83b31f813e9609e8fa487c7106c31683e3239143c63138792a0eb05c401650538c9e2e32819d0f104aa41d27f4c047008a3fa2818c04d04be02021f1c3e310a123ce9dc93c287c723cc1f1502da1ee0ec48944db7a91e36da5abc72d16ae2dae5b58c509997038c6654fe3827e04f409a8fe29b2f40b481846738d0a19f43398d969def3d8477b8f96a05f3da4911913c81d701240754fbba0223d3470c90c48033006405d4f71a08a414c817900f20be04fcaa54f4b9e96455420a91409e97107c208914a9e833dfca528f4c86970994135834a9e6b3cd406d80e31e953cd67a080df206505e678d81789e673cd47b880df01b23cca7b8cf4301a63dc279ac0db01c6035479a4fb99f763ee2ac2cfe120063db4af190009f770ec47dd4fa5828604dc7d25581875a0782abfc04901ce0202665c0d51f2d2dae3378b6a96af54c433c8cca8e7709941358350823f047c5ab88688e731cec3538738a4071b8c3cb9202a18342cc81c83b1218136ee7bf90391f7a2b248084b4d9b76140a5a0c1bb0aa92cee5a68b4109922ceaabec7252ef955be87b83b520bd55ae38492aea3930a640574caf853232ba4cbc13d2392047a02fc04700bd23d6178899687bb2194535400b827a02646ab8869001623d41ee544b808600c4a25556990de04aaab1c45d0b4955662d585ad183955466ff8d8b1bb9552e20b9616a1632044414509b8d861b4c2454861892e578c4308454a12f037c41b884510ae2144afd84c301550cee0fe833b0f2542561559714a05f011c022902ea087410c84a82590496426a84ad043212a093c8585043849a096c12b9096a05b093c12d902ca06340c41269042a5f3021497c5469a8d202eaa40d481150d552612d9790aa8b44dc21a9362aa835aa425e83feaa67141c77752ef8a0e4bbaa98cc69099e13246675521893a3852a3bd477204d33b62ed8f6099b7333466d8ced2316339aa8dc411092a3852a89c13f0961540e8a88f6508ca44e2a7dcf7f092e432aa7cd149093612547c954ef9e6e125c7af54ed9ed6125c7ea4005882e00120f9c1f32179537e35886b89ccf10ac281498f8b5a1c5c3778275131e1fa43b38e67134133fe13a86f119fe0de2a6ec6e5127a241c23498890e6552fe3d1918696b3055407a8b588fcb09d43f254bd83fa5a72a4dc725278948b6024922c8f8b108412d87c52c791426081841d0a12524ec2092b2a923096c018813f28e9523e0a08145028e3eaaa44c6d30d9612e2a42c0f10856581294ec14525390b362ee97a0855b03dc3a6843309f9081610282cd009a10bc31b9057055a3c64af6547b81f655921d4c7d107512d6ebe58b5a871f07f41c7455f8f36157a96dc21b26024b6c9f6420b84160912a3bd0210bb6403aa38c6c30ff151861858b94a8ab17748104b4d899e2d328dbc0c9236d03ae0758080a8a33f5c7d785dd1fb15106387983aa85b112439184b8a81b250c2f05405809a098c04053f7a2125c2488851978f4a465cb8e53f389d2138c04053df8d8e1b04024804f097d4f6e3d287a917bd4f0ea489152969b13145a649538b2e254c8bc4caf8c5a2c9263dc52927b632ba294c52918f6132463a5029a022408439890289eab0a647aa4a1997922d8450c8ca2a7773e5caa68f60a773176c2ec914ca76f07140d253a9899e32f29d0c6c90d825bca7a3c035006600bc7a3539d8bf262a29c9c62d08361a32356c6ad0ec215da9c7c7b531c946162cd9184a71316f43085379872a527a9b5c30b06f132ae22b8caa942b0c2c50a532d8f364cb29b4c6e5099e1cea9afc507087a0f6c9f698ef262625542eb890908d14c4e1ed931327d94d6e2d08b70a6ab1ff43ff877d27ed1186387827505e20e8c40492df287625cc230534d80fa4e829a5cf4520a6119482f534384d209bc1a8533f86ae0d4299ec6e5099e62428fac6f323e94cde3898986a6675df4578532b8616377a98bc68f2e2535561d191f722fe4cd25eecbc517ba1ea46aa530f867a08b21e4c3c907d91c6e37b871b103a1d42986c02f01ba4952959c13b0ad24accb54530b81be58026f2c5ad1bc90e261c4949f0f1e0c7c8d953078b364e52981c0e30f961f1c6af93888d631ad435897f8a5f3580c232948ea5e7040c0b252ef8bc616ac9b451598bc616acbf048218b5a2032007c5ab0bc6202c406893927bd003612598d110b6) (ReplayFast.packedGroup 6 0x56421a929b2b46281a94dd80f06d546d604589bea2970f0420783fc9fe7407cb008f5e9fcf4a6ca3d4fab9f4e3fd47ff8fe71fd6105c7f94f418bb607aa5ecd41d03b5281e22e87ef940e1fbc81c8f4501ba415a3f7cbd90fde0ed47a993c32029281e8da8531140d3cd60f5961b110a0bcc9634a079e6a42d482b8a0703ae3d041789536940f281c7d5914b1fdd46d67d18f35216a415c97d85db03d6220c442886f252a46d49f58fbca36b04ac7f0930b1e7d458678d95dca2973d34ad09010a16b3d84801905f219e551481050579f5e3d1480794fd1fc940ae82b839706a940a67d790451fca40ac7efc3292d293e062d4950c97b33fbcab28f4c91eb377472a8e1f2b4238da1b5c36b0e5a509c21881e12c2a063c0678f8086d723d40f0872d17b2068c85a804b0a5e14ec29a814f034214e4bdf856f00fe3f7c8b0818f033640a41cd836b1fbe46d409e95a5005e56acaf284652add40a60cd91b5027a063c81480fd2b4a021c79a9161005e16942b88c4d2b5657940b28cab08ca21fc1b5915521ee52448a048f583c2068c8a5853903c244f429a81a122c211740f0819b11ea46d28a5c1e1034642d689e81e12b4a063c0cd90b4a27b07843968bd8a1933da48a5913d1f421154042945e91eb3d2c7ef813d2b4a3cd4ad888f5219e58242ed90c8ab6345548a585db2be923d612c87312282011c47a55ab9e6a5694814810d143e176c42890cf22aa45041799474a89f220c442886f252a513c09453c3aa8a4f0aab2d01127871cb4081956510e24a5450f845d2b3613e4076849327855516081956510e24a5417895a8a16b46d481495452b9204dc081812910e24a5485a95a8aa8b572409b8d8d0206551409455a19b1a04acaa2c4cf2cd953f609592912c0152260819564a8c3053c28e541785220e7a9e1d5c11efd001606f8004937f038c4df402581660092905c1bf2415477609e91dc82470e5c0914db7827a36da736c7d51cd94c46a308c04a61f0514a0b525b8f52496a230c6e508c14b269e19616843f092410f45618e3a158290bc267261d38263c78e088a23012490b445188a21442343c6eb0d0d08961c682248f5f1eac3d74a33a63a4b221bbc79b06ed0476018811c8e031c045194aeb81b62baa97bc7a32621477606d91dca16f1c3497b4d278db642da678cd27098a33c29cfc45d2b6142d617890ce8a5b12dc29684bb009e42d25dac6d30d962ed4ae541e1a73e07840ac96930ade10c4ad0539f83c21cb4417839b0cb14a2670f96951c6d44fe249918c9fdb14cc29d81da8fdf0ed47fa41e183c2065c3f797b49f03173cb1a81da976b14e425f47efa73e1cb4b334245873a508a0f0d63b03c22ed412287ef2be656e47c08f4782a65a4a3f7d597048b3e040c995f30fde44fc9a8963b1f02054c12287bf2d26540c679915e848b57cc3f7913f03c23e041cd93512d3e5bfc01382331e8e474479a81532be215bcb49807f084e40a48da95ab1fda2144a44954504891fbe3f78f8102a65a4caf9872d2c3e53f43ec9288a8e31de4a38563babe63e040a997bf091157ce16f8f80a02f173c25b853903b53e067c080cf2c763e042e781e1096e069c21382c29f0358ec80b81e1176a3e04b3a95f32d2607b40d356758912069cb38c42d05853e06b1d90171f0159b69488a1eac7758ecb32c1570a39405eb1d901703824e7aa25c1352895405eb1d872d2cca06f429d901710595996b32872d03c2078cb33c5d110595996b1d81c3273d4dfe9bf96070aa9597607a8500ac7707840d3563983b214d40ef56298eea5ef27c0d3510e5a58a20f0cf81036607840e5937a9f03062c7c056358b9e04bc29c98d70add58a680995a09f0306040f090651eca3e0486b518d9eca3f6c7ce9009231a04aa7a0d0cf29f63d02a9bd537076a362c7a95627838e430650390c083c307840e6939fa73e1d6aa0ec0ed019e50720f0c18103c114b625b96170a59587e3de882cac2f1b4c36584ba83c3078439683ad105907860f09616ac3b173c25b41e18a6614ec0f056178e5a40ec416400380065592af2d13d2bca4312979c08b25e558467ba94a51e89432686492be9f030bc41da8d8b1f0158268678495219545868a9916121b147fe7cf94a51ecd44fe9a8842d2bb254a235fc6bf0c6133ce679913e85f747e48ff806e85f30bec17c8080a77303d40cb93b8abc303d4af054b1a9621cdab02c6e10dce2c92acfcf4d076a3d4aa7cd473268e45aa89fd59f19ed13f621884fc9f2b3e5489f52c7a52a3eea8a4d4f9258e4522a8dc0d92a35580e20a930c89fb03b427e506b84a6093483555fd827a04dc7d355f9827a050c7e352e791064b9c1cf55f38e5a13e4adc4f95893a3e52834d06916ae417aa44cf4b291157be06a80db1e6d0cce199839eabd3362c7cb55e58e6244d2973c37125cd5766244870326a2123422583ecab8b571486d55cb8ef21e3c3c68f7aab7f56fc0d455c9a01a3fbc3989002ab8b426432790caab7f069c05c839eab771b04c33400d81ae0032adcc5a52b4156c67ce94a51ec956aead29503143d56967a68f690e623d827efcfbd1fbe1cc47eb55a1ab424542944c39b2511568686b873122bd566e2188502ab331ca49e2556faade433a9f5cfaf076a3f1a9b0d3eb28ad46d68da9038866f0cdc9b055978e5a20ba04ac0950175))) (q (ReplayFast.packedGroup 6 0x3a3475096af321a088225cc71d09c212e49364d3386520a645864d0f9c6a43ac8204c3d983e16bc61e4cf1aaba33da676c6cb0d86043c3a84cd5800e0f3c05c9586991716ac6454cb18f6a0e8c185985d22d532aea65917f27c9322e28394de98f71d1436e4be781e251a25ecc1370206287c948812897a74004806864f1fd52f1e21a84310ea92ed638e84be96d710c4b344b57800e106c2078f00969b11941f749ef86ba2e0a4dcc69527a126063ce879b178d12e6aeb84b8928732c44c086b51356203247ad2772c9521ae024804f096d0e0618f83812365211e87f83b122591fbe5e9912e8d5b451ca5590aa860b10f44b4430185fe0c04040430386060c1404046a38fd21ab43f346638fa61ee49a7926a8c83196c1d185ab001e22fc4d58577107227ba31fc507234a462a2bfc4050ac114a690e87e7133248348b289788a2b34c44a142d3874634e48bf800e83c70c2c5c341e18dd22c92098c7170afd03be077813108ce078a098c0ef0da61b0c0988007079e084431086230e5a078441797ff25822d5c78841e18c42188c396882b1e220b4cbff41318e5a0784077813108ce04b2098c1e101ee10c407787810f1a1cb44dc81310b9a479483b948b000e0f3ca8a878f0d8614545a693b9031606741a8950f2b7d14560f080ef0e5a10c43c0878d137204c42e691e52bbe1e1c0c781a103460b3c5da436b9b8e36f46dc8dc11916370a098c1e101de0dac3968431291603dc00383cf0d8620ac23385a32dea2d344c4806903160674785813123910dae39684311372522c55084c10c42188c3bc82e925824a041c2870f06d63cba19bc265066d03be07781e10e5a0e74096448d9f82123223bd631288e55320f1c1e10e5a04b2077c0ef019e078a169cb6b099e33ca0f1c4770316063c0c381e305a603ba23bc0ef03c6405c0cd819701de078c80b819305a7587429c872d0d4644fa168cfb92e3d04b634e95f124de15ba077c12d03c6078439680ef00920b3c16982cb0196416c41582d122a244b423b83a318f60e4434e962f2dc511de3f78cf10992334a168d05b0e5a20ac0f0819b031e06842d2850f0b8e482428a919530521b1c22b95130a76053c29c802d1956198c0fb93af17c65c2c1cf947705220aa431f906910d640b2077c12d03c60784396905b105611dc8a88f9d01de0b447b2818b032e58e2168d54d10b24a54b1884cf098a307a077c72d10563c9c16883a70a5223d47b280ef2d1e0abcc63839f2ad609b4423864091eb362caa68859252a58c423087ee88ef416c396882b03c20ba40cd818f0346169479996391fda143c2e38d97074e47948ca86c71956544c0a78539073e3dc48a482a905f234cc21a863f21922d5c1b5ca071b3104b60f181e10e5a0dac16382d30596416c415812d08ee2f9c0e68ef70912296c0d3447783c6404c396882b19d904b60d181a1031e07840cd836b0e5a078c16582d31a1e2f6429a8531275e3354099869d02b20a4415882a920522f8c09684772bae23d478a412da052292c79c8f4b1fd211740964cd59e963fa40d181a1031e066c22e872d0ade5efc03f90852dc60a4415483970cb240a47d18a4b17c604b681684c91f5604b44388875252a23f492a8ff3205e58ac8194bd983c60dac687978d03c2068c0d0818f033601248c982e90e5a60a40ee853b029e14e416982cb0cc634cc2b796932e1601fcb718be317b25efca3b82a9052242142aa91d31e3207dc66a886b8bb63f74880886b2121415e3be81fd2f09343e16781e086d7078c1b595971a1e404e0cb967109113f0622596869a1f078c1b58fc1256a58e40c581871a1e14d46b74fc183c60dac7e0848919da10b40e795a3034d3f060f0872d1def02e4c63869d2c5d33b60f1939117c50dae396836b0d47416c415436b83c6066c0d18f33031e58e40d0845d19da14d4298905706d657f44418863109a07ac7f98ef705220e9c351839f09920c847e08f3d294a3daa7e0d6952ee23f8277bcef7015e10442648f3d1e7e385479b4ced83c6066c0c781a308ba076c29c91492c2247fc5f185db19da52947cb4f7185a20b243314f35a30616926cbc50f189935be7ce914722a2125c8c64d0fa2924e4460f4cd59e8a3ebc6cb8f7097b3454c5038d6f18e5078e39681e1086226e4a45844903c62f642b742c5858a0b4436e4bd9b03e1a725e9d067076244020f1c72d03c210c44dc8bd928c2173c0678bd303c52f6639681e1086226e4249948b08ba565c28e869d059e0abca518ddd294a37fa503c6e32402375a3fbc04b026207447b94209842216920f0c1e1033608223f7c4cf19e11a8e7eb93bb1c1e400a321d38d0fd108260f0818f0411155636286d70915082689e8208899b31441c38cd4841307840d1820886d757f442b886f2b0a04a409581031f51082694d836b086a568cb49820902b204cc39690391f5e41147a28fe50256095c02187ef10ea1174986934d099a42d2104c36b2d26056494d84352b461cb410485cf284e281c2aa42098e5a0dac21a969300f61a8c3df81590266404c94d95a317b2281c9a6937f041210242aac72d0fde42d426784c51a1e3f02104c20901c20784b1485550a1e16943fb839b073a1fbc85a86432a5e13342678fe91e692f66396836b086a4a6cad18fef20223d347de8bd92b42433a503c36b2d26) (q (ReplayFast.packedGroup 6 0x4b6472f4e53816638e60c691c8977f17e479a939c9753001c3108bbf2fda2ea202bc007079e1e043c687870c42189c3bc8ed300ad38b600383cf01fa355c8274e0b827a050c7054e1d93ee37c60038e751e223a3470e8e531d9a094c1eec3dd2ba9373e36a86c3057a001c1e7862128d1370673a8e1d1aae394a4fbcdf10596170208ece6b1c0638e4a8b89f7023936e67348cafaa2e00125b9d3ad1e0e001c1e79849076a382c761956d0a3e002a056cefb015a016c78b8e891e4638cc50288752d510f8e1f18ea6853309ac3a796f482d3001c01a8ed91c86388c6e48e7f1d4e3a4c20c8299008a05a219ec007079e1e043c687870c421de4133833d00ad0f8e00386211b9239fc6578ee082ef0634753805116e60f8c36986270c4a1694aca8177275e01ac03284fa96e70634753805116e60f8e22e83e296e7189c31285a52a0e05da1f1c0071db238346e48e7f1dc2147c1f1411fab8e3b42057c007006a38b477d8841252a047c0578aeb3071047e00383cf1b822dcc6dc8dcf023e376272dc0511cb603746df5553ab2a063484d550f800e0f3c36986c32a1d48f691e85a4aa8b001c1e786c30c4e099cb4153ad80a239a40728e5a9b1f1b5436193ad1b1d3bee77d80069cfb47440568007079e397cc518dc9021a390a72ece8d04923a82711ce5f028a3b6228cce7f0a323a4a09dce232f62094473e40ad815a04ea720ce5d1c8239aaaa1cf072a77001c01a961a9be3011c0208df0aa6f18843139557072e0c72783c007082e10647834d9dab5e3672a8ec2cf2b95545e00383cf2aa5544e7908f090bb639baa87c7f304113a9636586c330ed39760a381451cb9388ebd88ea4827739ac09d8e229c4f01140218e26aa1b09441258e78a5271cac949550780d601942814ef198a20e1c7785469b21a3adc592542d8d961b0ca1687529c5738ac72e81391c4538ae09b81431c5550b6c798756a5171134a344eff892e4a2a352cc51070e353c1d18c9880f31a6c03c86a51dfe10cca1654fd8dea5b6a9b9c41107f64dcc26d50c9a192408aa71c42b09f5537e240953a9df7103c20c8efa895b12b4b2e54b98f6a538c3e554b3849e017a849c25304b6424a7e9c031006a3f4aa55c1d5218150ae071942aa9535c049bf8f912f9a3eb2911d2232e0216ac2d6937f23063e42a48d7ff2d5e275aa47d5ef227e3d1285cd0b91ec5522e38e93750ead51dea549209230651a66e3980d3069415612d825520e540fe2a7903f0f224152a2fd7010b5a3e427cac7b51f2951563c88550a7d71edc633503f8eea1dec2a74fada7d62e127cac7b918c5000e0218883110e21bc00188448f631ec47ca4f9193de309a3d8c49509363e4231cc6390f6136de6db948f207e04fc0a18faca88f0964bd64b13962e2c4c2d58b10a84f031c5e44c3d987a3152a0ec5dd0a110d2620e8348a1bb10742b44f4f9e9e119486e541788565972a06cc150986309a9f5c35d186d1096212966ea633172c4179318a7ab086c376829e96db1c5c2d78b6ca58f4b1cbee526f82f649ba947c7b506ba0c2c1d194f5251d4f3e698940ca78709d43eb951ca777130cc3553b98b4e6002945c41125151afe37086bea75f01240278bb4a7271e9c1ae8fb896db1ed45b64d47818e351a9bfd37f170d2cf64b193e116794e361b390ed26ff0d74622534f818e3462995c67916494bce0a19704a58f24e44d8920ea56b110421e8c74a5471bdc41187f89fd316bc7f446638c36198a90ad4d10e6e029421c98a09fd311042034d9f896e10a48d24287850e3fa26cccd991b3d475617e9673306e5d2431a4dab8f2e1f1a501c7a10f2e327a329c7b70ca31c3433786530ca208dc1f98daa880f22fc20391d292f7196c1d18a0312f647541bd4ddf87b61c7c37d82fd239e1d5c33284c129710c8e497879d0dc219e41918ddea3771e843cf8c9a86f70decb9f4815a42a0e9c40a8ae52375374e3d18dd2a4df48540ba83a7248a0a34937529b8cf24f3a937c45908ae2b94016526da5ea47843788b24a40719bc90143a98f460ea2900c1d9095e07728ffc71f05fa5b628e9c3a32a8620328e0d277134a375a8dece132209469636386cf0ea145fe36686d7097512962529874a27f57bc0698f74a27b00bc92a884110d24a54bb895a70642505a875c7470589426e00383cf2135163e2c0858e91e71e3cb7d835280eb01f403a85008d3323cc34c50c9a8aa403a85ccf450bba3d82479c8f320f91a6647990608d2f1a6434b8080840f081ca8350b588565c1a848d00f0bb2409a3ffc6f70ffd421607b874d254541f683385d720bd41a607e96412ee141068de90bca0671d3c415502f81fa5904a7b502da5e6545ca085029882615a280bc0fb2aed078e0f18bf69d2f19e474b50139fb651348044f55a0fa3d5485c500d89ca13ac8e04ff390ce046a7f6c44d08a613e21f3c3e709f101e603c98aa812b03c404a4feb8f421e7c3d18bc083c31bc40f04fe984860b827e0c79727a93ee63da94b30f913bbe283835d1ddd3eae3eb932a9bcb156c6f24fa3905a1ffa499c6e30e1e24ca7b8c83924553d2e3898f398de224ca67fd17d107233fa799c25527253c5683291570bb24572780d7e52f8e220a77bc0ed315131ee39f8c7a9c6b0e9c8c44dc78d8e1b3c3ab4b418ba22d0440d4dc38eee5ffa6dec007079e) (ReplayFast.packedGroup 6 0x1b0c6ec42998c42188cc8295b32a9e4e9454d8df08277063c0d180010342043c3358367072e386c09d8e0d045f09ac36586d50d861d44b72413b8cd654543108623320a56cc6ce8e5c823f119c14c87fa823b03dc218907681631e043c385352a39015e29a8f7a8003000402b819f03420654058957b08ce0472058c00103420654abd815104de0db202bc001032a00040878007079e1b2c36986d50d86189c02b819f03120afc05882df2b46564c03f8435178e1694b419647104a373a058c0572af6043c0008057033e02c436a86c3057e0476ac683e281631b54361819f057e06243108627063a02c475a816881631b0c31086230d361b2c3ab90b1023e397a057c26f2829015e0d08001815e015c2338001021e1e3c310862701624e9c11783530cb255ea058c0570002043c3f9839b0cb2493202bc0af0002015c08e853502760cf47d280b11c710cf63c786210c4e3ca4119413b8002043c19e86c30d9604743aa8bc70276015c36a82bb07c62264a6f433d8276043c417413b80ae3b8a08ec057000218843118435068655ea02bc001021e047402b811d021e000409d833d0346063c703433d8002043c36586c302b220bc5e3856e8277068c6e78057a74e015a08ec10f3212000605780012af60474000813b0f1e119caa2817786a60d9a09dc46716990476000957b023a000408786d50d8604ec0c69553057e55140bb8e5e82770474000833d021e069436586c3105220bc3aa84810b89047619e8001021e1e3c2598f07275a554ca01834f2aae4bac09d811d2b3a2f8219ec6cb0d8636e42f480af830606647684001821e32bc70e8e2300ba3bec0d1819b1cb636740c787f3000e00d436a878f0c4242c41c585cb0b4a11740578e072056410c2e08063108223dc94a8dcb067a39ac6df80011c050cf677d8007309240d4ab3851f1c5902be72d8d9d000e0f3c36a86210d860cf46c782bd26920c84057866b1d1d381e36a878f0d860af47034e238fe61b2c3618755105d372e6e596011c89387665787f3021e12cc706c5cb2a1d381e1a88dc58daa1e3c85897c88b97172c4144caf8d961b0c6578db98ea636e2657c19b0bd3188c31098ff0d35043e2f4810f0bfe3b8a2f4c1a11b8a043c2ff8aa1195e17e42f486c325a259426e2c10f1b8a17fc6edc1a11dc5371608785ff0c0263fc657c5f90bfe36e2087ccaf21361b2c08785fb000e188436186231b8a64143a88f2f1e22376c71284651c45371665786cb021e17ec2fe86c3292a3b8c92686230c42390a657c10f0bf6068c77145198f1e0d44a48410f821e180c0cd8ee28197189c312815101964982087c10f034214640c485d50c4e189473e80cb824200b40658f72974f5634abd410f8b3e14640878b73000e0f3c3c78caf069e1a2c9758ed93146383428f8ba6995f168428c810f034a2dcc6578e070bd638741f887810f1a23cc6e24e1d8f021b2c3c688271036071c2a74e078d961b0c3a88db9800e0f3caaa8ea72ffd32be31086230d360fc45a64b738daa1b0c15f878f0c42189c5b9834f046634ca5b9c6d50d860afc3658b4d0eaa55148274b4d8f1e1884313831d06d70d4cab9410f96e654540c78d9d0a3216842ea80070f1e1884311810f0bd656cc703835106d60bf41cf8e0905923b0c6dc8b4d195d36e60038621008a3a7c7488e792a723a6a5a6c0511b3a550a1b5d5150f1e0d4431186212b661e0436588271006206c164836b052248dc1cf436b9d863674003836b169a36e2703c6230c422dcc28c818f021e56cca8a8d9d1e0e1754003866b25ae0d9c1908e07195f39a46578dbe9c0f014470e80451c0e54d471e4e1d80a254ea70dc26b0f021e343c787870ef250241678f7a9b8b08542a7410faa2a1b2c3c786c31b8a0d440878dd98ea25242087d515021e10a470e4dc5aa2a36747394b73831e14642d086cb0d86391c2f58dd920aa4eb4783953702762dcc08ec78f06a2494c08e4b73b0924eb47838007079e559c5b9970d1d5e3714232800a9bb3391c96c8007079e1b2c31086c30c4e485ca3487552692209c4018b4d818e001c7538f0d1c3637645a68e509d4f18843118ea6a8d3188431183430852563a96cc6cb0daa1e3c3619341072e0af4aab8d8f20ab1d5441388030c42188cb2a80c71d4f55e47534e478d96188436186230eae391c721c69b1bdb0cf46e745198b3e3c1c2ea81a3033e06347218ded0f1e188431393fd06a60a4405891c9042a4bac74682c90a31390e2cf81a3033e06342ea8e431bdb508c6f64f29aa8a0d3a721c6d50d8602c415d91c92af6099ca044ded800e397c76c8e0d1c8637b428f8ac899db01f4676869c9ce719ac72ec007079e555472e4dfb9ce63c3479489bf1bf5413e84d8007079e188431198a31d923b84711ccf319e914667118e5f00a21462753c6210c4663e272ec0071e22376c72e80049cff09aca0a4e478d96188436186230eae1a6c723956118d137261488d8a9a671e3c1a795b72136001c1e78ea71c1a39fc6e498a31a663aea79ad09b0b493b463c087871da13b4e36a86210d860af4bd98b249da307040de95ca9d93001c73f862d1dc13b0e761825b049e3a42761cec9049a3a7a749c0071dae372470c8e4287bb001c1e786d30d86122c3458e53031a14e47218e5f1c1a3aec73f8ee11dae41544fb83dc9d1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106480b8e328163015c00086230c421a6c79185651d4d020e31186210d3600040038f171e46385c28f8ea680af3c94000c00100ae019c035856f1436000202bc0010f021e348f280010bce286a000c7810f1a1e3c31086c30c461de4087800100ae020c0cf81a1031206548f48af5023a119c3fd85a32df656cc72f80b108ce3b7c3c0904f15ae032c2ed8ed681970e1431180ca823b000402b81950106043c08e82df1cae2a8408f812d04d64034b28411f823e370a08ec057033e0472096d561023e3142041c057032a015c041819f0259020e041846700ae000408787810c421b0c31187790d362b5c1c28f470b46166c0d091e90ff612cc73880cb98a20e1c3528c99099a35045aa83051a95020e02b81950196015c041812d83422e9c36a86c3057e0f8a065c083023a12cc065411d8f1e1de43c680010f02015c0c48af5021e3cd2065c0830daa1b0c02b81a1057e189c310831d0c461a6c0c4810f0d961d5c75a82df02d1020e0cf80578002043c3c086cb0d861de402b80cb0106119cb7d81990b46166c0cd87fb11e604ec97580b10532482c40d83851dbe16ac5c340838196015c096811d033604ec3458ee31cb2020a09dd48d12d5047609680cb00ae000408787810f1a1e3c3bc8aa12136060c57a85a48197047436a86c3025a0afc15e811d0daa1b0c09682bf00ae1e3c3108627063a0d4c06584b32a3e34ca065c11d0f1e1b54361812d057e189c310831d06a6188c34d80570002043c3c0878d0ef250b40c18af5019504b60cc8056823b066c02b4083a136084202bc0830b82043c00080570276001c1e787810d961b4c3c6878f0c42545408e8351189a04b43f988131e560e14c8696af17a216ac5e5412d8da600043c68c4d00ae54543c7811d06a204b4087813b073e382416481770162543a0bbc007006a39d47978ea11b7a0144705841b112a0d8a08ec12d00ae54540878001010604ec0c78e1b0cd64b5cc8787810d96206c0038829045e39d47978ea1023a014420d80450aba370209dc7810f1a6414c6f84290a9504b602b95150106043c096813b01625ce428c413b821e119c36980010f1a313400383cf0d860822096c0570002043c3c0878d072e08545ea411f9e5639d42ec8f1c8107015c000810f0f021e343c786c30ef2068c0c68af5025a05dc041874f09021fec2d2408380ae188431393fd0346047c975810f000204b43c7813b06a6001c1e79583067a168ca11971517c23a3404182c91d86562472f8007006a0144705883710ae02fc6fc85db1be50cf6087800100ae188431393fd034604ec0c6811f25d61e3c3bc878d0f022bd41a985a517c20f74738411f8f1e1de43c680010f02063457a81a300ae043c19e8481023e169219ec10f0002015c0d1818d025a188431393fd02761e3c1a98623042a498472991c902660564a1180831ce23bc46fd41778c42189c9fe813b0f1e0d4c0bb92eb13ae3b820bbc6210c4e4ff43c7835324c504b63c787790f1a00043c0818d15ea043c02b86210c4e4ff40d186d508ce25642d240578daa1b0c096805702ee0afc15ec33d07c505de02b957b00ae04b4000810f0f021e3436a878f0ef2063457a817708060cf20bbc0570f1e05da02bc1a3031e043c00080570fe61e0441488170fee1e04000878d0d861b2c096810f00ae1fcc4178755031e068c3c3869f2b9504b6096836b0c4e188436a86c3057e0c7415e436b825a000408787810f1a1b543c786210c4e1de40c68af506d60c74201c46724790dae09682bdaaf61e3c1b5412d80ae12cc000810f0da61e34626950e80af3b8c02b81a31bda493202bc10f0002015c369878d0f1e63cc5f6934304d231340d180cb8daa1b0c15e86cb0f02204c79596af1d6e2c4a02bc6cb0d861d5c6e18f2b1e22176c73a4001825a0004065810f0162376c02b40b18e9e395c23385a324e1015e77184030196000408787810f1a1e3c3c387790346063c05884670b4617145b580568b8b49c4396868b154201745ab89f72ac239040038035079e39d47668f2f321a0144849868c8163063c0d1840300021a2c3c783510b8a0e7c70480b10002100c345878f06a2001c1e78ecd2aaa3eb22e2c40300021a2c17e85188807000406584030b8a047e3618779023d171608780010196395c77184038196000408781a1321e19ac08e95151542017400383cf0c42188c72b990d2aaa100c6a840cb819604b60cc819503063b42065c0010196119cb7d878f025a17141a686230c421b0c3bc87fb2b66001c1e795830b96067c0c491d11cbe51147618e2700b6001c01a8e2b10824a5474945cb8002032c23396fb025a171431186210d861de43fd95b30b36168c0878e8d10220b242e083850f1e0d349758e8d07422ea431194231dc25d4c29892c917221ed45c694a92f5d171609687790196000423396fb0f1e09aca0545c1806e0692065c0cb025a043c77190b11d19084600383cf0f1e18841a68ec9314633c475d40cb821e00040968211033e062406542118c42189c10893fd2aa60692108c26b0f1e1de4a05413b8c42188cc4f412d8002043c00383cf0d961b4c36181a3042204ec23387f3073633b493082992a9e5a4c3a8812c8533001c1e78c5117526094266413b8002043c09d81a12a2a063c14c878f06a217046e282fd105d17063c783510d96) (q (ReplayFast.packedGroup 6 0x4fc49e693e119b90b4691891f70e2e308a15ecc4116423d2c5fb42a18f6e0d7c33b87c884bf1bec13f82fd04be0fc2143c79723c6267c49789a1127a1b8c9468eab216e5ba4bb580450496134c14342998e1e4c9c6eb4287828e0d22122c70d300508c63da87c8845f1ed49da4225894a12da10ac58f24910846435916080a3181402842098bea12b2103c81f2e8d05de052913e82d3034c87041498bf20b7a09dc7b527d504b6392828682431e5c4c0411f88e242d208ec2a1040d043e154833681f347ec927875d087a1da4b5a85768197010484b40c38f4a1a1a058c1fd044902be0a28b7880c3018435c40ad8062552a041c7df0711018635986b080bb1e949af40578b3e13b2028c431146500de1cb8d22800f104caa040058de21f92001c7a526250006000806b00ce01842b780048003000c00080cb00ae01840028001235a01440018157000e1e04365878d2be24e9c89b91e71dfa3c2401b8b411c9e20a443096e71bee3b446f74051800264247918003000e0f3c36986c300ae01440c8848f1baa578405884651e1101460008f230eee000c0ab8007079e1b2c36986211c2e57c49d3856f1d4e44dc2188efd2b163c240588e25099e134426180c31aea31a4695813f2a66481c2e68384800b000c0008007079e001474a9586800b000c00281930159001600080051e46001c78b8419006a385c041851f028202bc02e8dd508ca3c2402b874f1d66137402880dd007238cc07c9571155a4f8a07cc0030296099c1b640058002000c00280cb83263b6a002c66500023c5c00386210d86188c70b851f028201746ea8057096656cc7848eb308ca001466b823104a251acc5d8cde815b000476d406183e2000a02ece95000700040018e6e80b718b45734003800623340278b570096016c026803f0002001c01a8e331d3a3bf47918137049e0f04327960b106d01460008007079e570c7694003800239bc028805d0006001c1e786210c4657c49d398211e463bc40308081226e10c477e8f092a26011c1e085351c6604dc061958b0159030e023800700023c8c20d8035079e130c23284551baa23e441b825904aa23c47598ef91d1102b600380011e4639bc02883cf0d86189c05880ad1d4a5a0a056c0070836000401a83cf2b863a241ef825526a50186003800130423c8c20d80350266054c0ac814f1c2e3b1c71980fb04b6588a02ec007079e0004061845d0006188c31080cb1de2556c79280610c4e39bc78b8051028a1764790805d1dfa011c087851f1c2e33544c48f0b0aa603e409082330159043e00080071d4e38a43a782591d65030e00080030c4618840658ef12ab6018400387810f1a1b0c7378f170bb23c8402e810f023a119c08f851f1c2e030c2a8411f800e000400186230c423bc4aad8e6f1e2e1764790805d1dfa0f04023814500a23c9420d8035079e3a9c3a78eb304b2018c47b83e12b865514a9f411d8002000c311862101963bc47378f170bb2001c08e984107b6368c9cc91ad1aed047600380010006188c31080cb1de2556c7378f170bb23c8402e8efd0782011c0a280511e4a106c01a8ea70e9e3acc12c806311d623dc1f093e30cd20ff2087c0010006188c3108ef12ab639bc78b85d91e42017477e8047028a014400380350f021e340578cf30a3e61042a88e171e66474474483451db5032e03080011e450186000806109663c92030c0012ab63c1c00080031cde3c5c0a2805116f1000e0018a1b00061e043c680cb23c9000e0008779000651c495180610be6181400087810f1a1b0c041854f018751ac8e840618006018400094710be2001c1e7958b0c4618843bc92a30d361b0c4008f091e423c8c05884651baa09146fb92c90936389431086231a5234b43378d2a80c30004001877925461b0c4008001000e0f3cac586230c421a6c7848f23010602c4232819d1ba9000e03080030c0a015a058c6230c4233cc67a8da919f5000e00080610baa188c3128e6f1e1201440588f230196030c2138539081638cc249813703d604dc003841700a2188431188890006245c33984da8187000479086d31e46001c78484170baa1b2c3618efd096a0f0424a810f0e5a1d5426d93731222193c42b8e9d0596030c6fb410f80023c2424a8f23000e0f3cac585570baa18843118d99021e33ccabc83db1a5a4a34694410f800e0f043108c6926e619a469540cb800217c479240b1800218843119905086a3acc1a183b51d8d02be310862319b1018602b80b100c217cc273965080c300047378f17028a001c05885d5079e1b2c361958b1e12183c03080af08521d54065810f0a8a38ca087c0510002001cae88e4f030a3754232944f03d5032e00080071c2e147c01b811c815f188c31285b9081501860008e6f000e015c05885d5079e1b2c3618061019605240578755086e0c02057c0010c42188cad98eb3076a3b1c0578eda819700040288e332ba200dc7274061800e000477e83c11e120f3cac58f170832015c058872d0baa1b2c3618e170a3e043c3aa80cb023a14440308df725f2375208ec0011c2e39bc72782d1159237da087c0011e2e001c70b851f1dfa011c7848e6f028a106401a86210c4656cc75980cb021e14440308b731bee50bca9b950d1339043e0008e171cde01440d48e4f2a6e355c1288e888197000478b80070a3e) (ReplayFast.packedGroup 6 0x2d462e899b18ca1a4c4dc840927a21714b3f40b5887a5fa463296eb12d20c2405a8b2c820b31bc5c997cb050e300a061c0c31876168406198bf057a0d0c2ca8d8505e6167c1708105072e306421e8ee5078e377c62f410583fa0c842a9850706860f745268c19149231c46158b2f087a3b049d199150b4e26844cf89990c2a241c48f892f0982598c4c98eeb079e0f5c0538c5f262e1bd431d8c670cca4f0c150974b11be0ddc4218273020a223a170c5a1317e154c2cf82e12d325c041b385a1317e141c1a1859f07ba30646388c2b165e10f49d1951121ce43ec4d085a70342241cc438fc685c35c041b398bf068630649888c2b0dde48ac76089a1133e169c48388c50c2a1304b318b9529c20cb215ec0c30b2a3122061c2bd01860bcc2ca859f0b420b841b982870a52306a1b9c3730f6a0e849fa8a2502d60a346c2850707124e0c2d393f1133e24bc0ba8287247260ac0168f9106121f2474188df0cca308461186f52a550b86061816b057a16542cf85d506e61ed43cb96cd05c20e9c9339699050e4e2c0d18367295214a47a890e9207a1f245a58cc5014e108494e42e18f6a0b821b9cc1524420a1c61342e182d65eec35442bd8b3e165417980c3145e31143da83710b4236142ea816b057a0e8493e93f5276259341b3937f27e206840d189a1133e36dc2e588b3125e17fc3e48665185a0c243be845b0e3e1ed46058b21170e146c01d86bb0c7a30fa15ed6990f6a116c8f0899922ca47dc38b8c1d050f05acbc540c385e616542cf82bd075210a406183a124fe033c2a592210c45030e3cb80c318124b4c4cc9165050e1572061c7970f6a1bec9c1936d0d52169c18483e10616030c273871d04fe0bf4067924105c21d5468086d70cca0fcc8ea8635280e0f1c5c640c38a0e152c5c192d3322a0e5c4d0899f02ba241c48f80c306e630821f0c7b526da1e5c5f983e117e110a621483a124fe033c2f44429986e1e842f48c150dde1f8c2f843e18dde0f821d4c59f0b2a0bcc15e83a90aba30dc3cb85cd133245942148287a4620a1a1d4c2bd0bea18841d484298742006a1d4c4e70f4217344cc9165241a141c8b985a70f6a48c435491f70ede0c2435386b52df2057451e85c10752033c9208d010dae28e45c681fd0851170691885c08c430e24310862387462fca310c54b0dde0e243d085cd133e247c4cc91651342241c962850724622fcc58e97cb18462e0c3df81fd1c9a308473283db25ca5edc49d45f58f4217a427385bf019e490421c85cd133248348b296f902ba077c1d092310be328e463145e98a96488461345cda6524b4c58d42bd985a11bc62287b50b9a1c2c38b8713183a139c06782bd1a02475462042118a26090c10842bd94720af22e6d1f7130e26ac7b88c788abb30249108c1a88df0e8c5fb445b8de21bbc59f42f3a0b6080417985950b42311a179c5a1040231ac2e682010b42167c2ea8c7325321c3c4138c171872157421e86e50b4e16bc30a8c290982033c51c80531f2a47e44d78907127a11bc23587370e6647d40b4817705e63e647ba845b028a511a2e6c2010b2a1684623816b040216846398c390a0e0e9c0ba92392f160a3418485bd238a60ac8bb8c2918ca16bc90e8662840316541008c43040216542e68c4907a31c3c1e891e3133245945fb83a310da31122e6c5950b3e30b4605816b2456268449e83a72d325b7c60e98e3164108062d088270401171609791b6850f28e461942018b3e08041438c6d186a1e846098bff0dde0e8c91087e3184a28e463043e18fc61702143c2010baa0dc40b58c6d18d2499c9c5978b0342068c1b385291b6e27bc2e542018b2a16846c2859f0baa17342e282870402152c60a8a3907c108063d091e3133245949d9870f322a08040ae87b510da64441d096df17e50a1e38782872d9e261a2e2c6e3183230ec9cc922b0b4e268430a8907116624f42609663079e0f6c6028c5f0b8a0d9c9889701172a43ec28f92f68b8b07f49cd85c5165d17362ea837102d6499c9c5978b0342068c1b38db70b965c049d98f908b973f1c80a8f5324ae4112100c7a123c6268449e895f120e26644cf870f0dc6175407c99150b4e185426089932cc661bc39b83d707b60964b2994db10a223ec34486550401171617882750e720a6c33296e08b1f16c44708854850f294c64f8c770b1e0a1c2e0ca3917f9163e65193b3190d15960b7907487a31d743d08987192d0806387891f24b21bbc21e87a10a0e186c3dc964f130a64440478201020a058cc5e887f07a224ac2908527317205042b4455da48624e44d8984c8aa7139c96145519b1a3d322a5cc09182a0e2460345418dca1bac6a9453da2ce21b228cd4cd08d5000600090ea8677000419d44b9800212e2288c00118f50e060008380858b000416244ed80022f9a26ec00129790816000820489a70004957428f80020a3a268c0011d7912ce00091b2895b0004922409f8002027a253c0012945129600096b6812f000404b44718002129a233c0012bad0cd60008334886f00043a0442980021502085c0010215102e000853c880700048e143fd80021b721f1c0010f250f86bb38ca087bb1bc43778b48871316bc96343858b5e4bb21b5d1eb30990d8e1e083fc8693262c98143438f2e1e846b4433daed2136a19bc73b2dc50c7638f987a85bf))) (q (ReplayFast.packedGroup 6 0x433c2ed810d08ca1b2a11dd03901b6021c01782cd00a63dfc4df90cf09f6124cafd885b10b24c1442290d7034251647de90c501fa584a056c23b015a435a11dc07b1e9a1b7481c8041048e0b3440781d3219e3fbc23e9624815b1b7481c807b1e9a00bc0f9814300820d5c0298f7f015a1d74a558fee815b3dfc0299039260a06847de80ad092612a4a5291dd0996433a056c24700ee01fc16684fb219e02b420f90c521b6108c34891cc80f707cc36e90390f1e435a020c25d0f0e404411d90cb03e60d5c123807b00ee01fc0f287af1e9a01047bf873b219e1044b1287791fdd1cee03f806900ee01ec12381f3219608ec3c390110f5e3d3486b80411efe036c02382cd0a061d0486d82690d2e41c439d8413081e434ca9490c48e77036c017814303ca0d5c92a930510d2575439d474183e607941ab8247082a4c1486081a103a21d02020c0db005e050c0208793219d010620880408f27011c16684fb0926504442d88451dce1e4a3c7c1e50f1d1ebe86b81e503e61e3e1ab81a326091e1e86b8787219606343c7825c8f27103c86997bf21891e3e7a6879321b2073c3c747939fde1e3c0e58f7f093a57ec42d887328f606247de478f83ca1e360f9835721811e1e0f983570dba589a3c0d4ab21b100d60238035081e586a3bcc1d1218108ee86b823b04bb1b7481c423b84ba3d3422e90cb008e07cc123807b00fe0b340a180db0476433c23d90c5081e38a45759011031215bcc66423b81b600bc865804708222baca4b901110ae1de4b8295fb0bb608ec7bf4779a19653ec24a823a84bb1174865804703e6091c2408485219e431420b80350dba40e40a180e30ef220dc838889f04d2097484c95c504791de686583c1006a105c02381f3048e01ec03b807f0286038c5358837117a227cbc990db280a42640fc8247047107ce0f98777a1ae068c85e476f830a40421f2c2cd290a551c38e83e483e707cc859475d81b6091c03b807f059a20dcb128aeb10ae433c22e95fb092613ea3aac2cd274d1d067f7944b1f79099e0a284210bb2586a11dc1cd21b107ce36e90391e9a036c1339071006601dc03f807b1e0642640fc804504de436c12382cd03e63fbc09b8239113e229441b88770842106c09590d3218a296c7de41f3848e01dc03f807b1e0609bc1339071213207e436e90391e9a1d047bf81c520221d540a2813d21a63ef40f98851114608ec29c95c483e73d34ad481f30eaf068486b4755848e01dc03f807b1e0609bc1339071213207e401986dd20721d047bf81c52022074c86c80db21b60b343aa888710a207ac50f85d90bb6117486990cf019e62a23aac045108a51d421090cb0a72434a3a0c0db2132021442f80be8e7706847de43638ace19a41b146dda17a066c86b46d588de312235dc1070a7614bc19a42cda1ae0b340f890388acb096c02f42cd8b421b547f785d5059a071480885651f7a04f407e86bb03463d3406d80872aea54d40f5829106424b9a35dc6d51fde0b340e890408acb1b547f782cd03a20f9e0d09040859b079436a8fef00963dfc1f390110e760b3436e90ce859b067c7a686d51fde47440d0808b059a179c86c89bf0936050c0b486bb21650b362608f4d03ca1b547f7804b0baa434c1798145059a1d64086856503e51cee7bf83e7202203540f2859f0baa3ef46dd813d03d6220c42b94110e76433c24d94fb21b2581c2f398cc8e771b547f7804b0dbb17e405a43e78daa3fbc0c783e68daf04f48da46d583e2435c36a90cf0bf240e409b85d50dae3ef4a3d886f11065f947bf804901691b5e0c4819f0aa2404236ac6d503e240e407190d70baa57440c490108dab07c481c80e3026e1754369c6b31f791b2eb0390c48d87067482046bb868207ca35cc41d015d1ace7f381ea8d6355a444146a981c60354867922d1efd1a960ac85e72d25159622e8465284a431223ec41d0822434c29890ca87cf071c82043e588fa10acb838eb901e211f421584a509a61bd4b48417189ca367a02bc057072205aca4f416f9ece3d142ec8f6280af015c18f816f2681015e1c88d27247e1c1c3ef8057058a45c202bc0b907220a0ca1880571a4e48fc38387df02e200b4b9484a7058a0f9499c848b0efa0f9a02bc3911a4e47bc1418959247e099405c80570b3e07d4add81ab07ca159234fc6f11d811a3638f84f506021d5a345c6ef1fd64782065c4e730a10106042804101b600bc065961a8d1302d430842e589520b921fac3f50cea501a343c4312cb119ce05a860e8cd71bc49949365053518ee02592fe8c6b10f471f82712629152e230854a86a306841a846278f3e478a312d1d91dd5188637382f106e722cc49e83728beb16f476a45f18d1e4b34a9796368bd342f4b7198c71f1211dc7ab45cd8e1a480a2e5c81f2da517161788b1a8b830d747f845bb872a37d42aed8b12351152e38786e704ea4b7c17889651c920edc39b83bb04a6107c0a18aea89771e5c3da97d288b7141c214c5ab279d0f863da93e5280246821eec7190d1e62ca1ebc7a327f246021d4c71112cd0dde5ed8cb1196d0dce724820f0f5d0b8606c849715310af63cb9508854310d48d29206820b1c7425d40c384aa420205ac2f30b7616840618c730186168461c80c305e616542cf85a1188e305c63783891852139c2df8553020a0a1c63792991806) (q (ReplayFast.packedGroup 6 0x4b2c9ca83070092013c033804b00d61c5c2d796f703b60a741d0816b15962b1c4ea8a5710da28d41788275135e2af431082e28d97031c55c46c38b424cba25fc7171e7112d6377989b0fd90b563889872848716a48d5412d8f62453a064c0c91ac64f44b498513245e1efc391977d025a12d41218f1a825b144c3c493d1245e1efc391977d097e1d0c3a682d5176a04b478d42d585aa11c225fc78927a248bc39190fd269a112437f84bf05aa0ff2064d3d1086a48bc13187bf0e465df42b693f301920202354cf7d092e4332348d65b17350f8e0fe907b07c51946024804f10d64a14a8345b384ea47041bc45518e4e0eb48cc454b8ca225744bb80cf0a965ba413885b28a97186c386866f0ca2256c4ae836912ee10e44a044cb83e22f8a1a8c5fb01690d361a8834c897b1c4421d84c5094110b637787170b5a4b4c4d0840f920e243c8cd8d8b25f905fe825817f1eb10f9e2d1969e87cb141c21e935c859b235c4d79226851716ac49b89af1bc615da127c44909a108ee38786e705e209d440492df12e648520fbc2f30c1d07ce12b825b0e69025e04b828a82ef24dc4d7897882cf1c3c1d1854b242102662b9898480bf017c7c1806700d20db203dd4810235017e0258f6d00be01ecb4a8f6a80f7059c79b802f009e3e4c01181f302ee01ec20a840f1f423e3ca2d960d1eee18a404c407b809a012c7bc8f6d027201ec0818f6f030e3e220f9c1931f11059e0ce8f8880bf0084034832102ce3ddc116805f056a3e2202fc069064200840b38f77045a01340258f79049a3db409c804f1f26014c79b802f03e63dac09588751f120aa400580dd261a017c2078fa12cee3e3a0f9c3212e89059e1948f6b1f1206847ce4099809a3de40fc804b1eda3f7c7b5974506420884449889f282501ee1269622808b011499d4077a9425042005c2cd0dba40e403b8f7f0016434c3bb8f4d01b607cc86780992022073486b90d90bb201ec407847b218a1064057407b8016434c03b8f7f013240440e690d90dba40e42ec87771e9a036c166807b2195026603b8f7f03e6433c07686dd20721ddc7a680db005e026494a800b21a60f947f7813700860b340818a1f08ba203c86584132d52363443a85d924aa43640eb84af2cd24104c06842b21b643140b38a05049e3ef4838823b213107ce00590d3083a1b7481c85dd0eee3d3406d86a881330f947f786dd207221c404c812b29121dbc7de40998dba40e47a680db10e2221400590d307ca3fbc09b80771efe07ac2ec90d9039a5224808400b8dba40e41f28fef026e01dc7bf83e70016433c2ed90d9039a4044081809910e204a204cd0d70132067c04c929500ee3dfc1f386dd2072002c86785db21b207341668a5b1f75026643e8865252a0f947f780771efe0f9c36e90390016433c2ed90d9039a404408185571f7a0264a7b87a903e63d34043930b1c324cc40b241f38dba40e403b8f7f07ce002c86785db21b2075c86b81a32081002e36e80771efe002c916815302b242cc8608fbd00ee3dfc0e5901107ca3fbc36e9039001604acb4a887710e20c8419488a5252a42f483881f32a5e08b484c81f728250f9e1f28fef00ee3dfc00583e7219e48b40a98fbd02561b7481c886f110642f421680db0d223d32216c3e51fde1b74b55903887cf1b7481c83e51fde04dc07186d30dba40e407183e51fde04dc03b8f7f059a0f9c86c81cd03ae296c0f58885252a1b0c7dd43e780ee3dfc36e903907ce40440e584ca87cf054c36e903907ca3fbc2a883e51fde01dc7bf86dd2072002c073957f226e10b486590c52c7e12f4a4443e580ee3dfc36e81d107ca3ef486b83e720711aa616680ae87cb01dc7bf81d321b21b7481c82cd02261b2c07180db219e3d341f286a921a663342ec8c2e8d531b7481c800b029e1aa2365c6cb00ee3dfc36e9039027a074c86c81d1001607ac86085d90bb60534869922d219d1b2e36e9039027a044c03b8f7f03a643640e29011059a221444388651256026436590d3319a1764c2090d72052432cb03845d090a04347a646cb80ee3dfc0e290110dba40e4432809903a6436400582cd029e48b486785db27491a460d190d680ef01dc80889bb2179132e0c3904088fb03eca73425d86720f8a03bc6dd2072564442d887300ee52247f7423b868a54bc0f9c291056a56a47a6407780ee07cc36e90392b22216c4338fbd027a5dc4190823b2932430211dc6dd20723ef409e8aab059a075486c86d70bb2433ca3090d283e71b7481c959110b221f442d8867011602f400582dd075a01dc7de813d01fa5dc45558165064207cc7f781d512c2436485985ab2e0107ce7078fbc815b21cc095407b882602ba03bc7572179010602682dc801701043c680771f7a07cc3aa90d3028e002c80881b5038e073c0e590391fde43647bf85d901aa1aca03bc00b2022062486b4041801640440c090bc80171d54020845d03e60d5c12390d3028e01dc7f786dd207201ec7a6800b21ad01ee36e9039021a17643c0400b88ba1204242819f219e4314c668fbd01c6430c005407783e6434c0a3804108ba091c02186dd207201ec94a8a1f1e9a02b443a807721ad02b60f981031de501ee36e903910e24c3a03bc481090a433ca1590c4808301040f98357048e01dc03f82cd0dba40e40a1807b1e9a02b486c823b101e) (ReplayFast.packedGroup 6 0x5f9c162812d024a4b841f6940f07ee3ff489490a1224e3f44841912301b2104407d813503f209241e084b100c6210477f883311d6117c1ed8463011a0fecbec8aec87ef0db416286f7009e012457284ad30ea29441d18a9486db01240278305151d016e1b6805b148d0fd6024805f009e012c1fa436d823a00641b643f5b1ce40021b6c049009e45242de92cf0092017c027836d2292171c38f91ff15ca4e8412f84ad1c0209c41fa8ae3074629621fac3f515aa278c57b86f12f3e258a1fac3f50746295a1fad21f0de219044e3436da252125c89342c58dee04b4034806b0e421a8438d411d80320474024804f0b4e12dc8a482c5151e0db453d863b31fa169c024804b0b3e16542fe8a6114fa64740ed436d8b4e1aa2162c04f0092169c8a484b700be019c00f804b00d61bdcbf38a7b024a2a2c162856f308240148a691432a363f62162c5a125964a8a112c04900be013c02690a5092e429a08ec04f0032012408e8139075a2a548a4805f0096070c0e79059199616f4112849720064084c279488844b019c027804b00d640048a0901f283a15bc8a141398b9e21aa08ec019023a0e84435923b0092013c112866530ea114c09c82c4869b2b2c53791fb24d6202c3d99332858b0b1457f8aaf15964e6453742c5a7ca1ed430489ad135624bc90d87c7058a0d3453191fb152d0d362dc9840858b29c45689243156104e6024804f044a3744026806900d604b491786a0823b0e8400c811d0dee5f9c02d8a8b14f627d49f289ab243604e43ff83952f96294209cc5a30b3629849218a7c80b7006437b97e7025a4b84035802307da007c03381250092017c027804d007e012c02d80d9092e53b480090a52266421c09a80fb082e0924258851f228634348a3405b8e76016a096d7e70042008c8d493510f560e742d196f080b7008c03583ed25c244d4844804f2282012402f804d00d201ac35091550946016a08ec019074204744a489af13560b14096834d148e20e41d0806900d604e41b6873b0d410db641c804f009a60c497a8ae682731e5c4af80190092017c027804d007e012c034806b0c8a0fd499286a117a604e41fb89b706da128c8a080d92a92210c42d889b24da0064024805f009e0134852875900420a4410f92a127fa55347af44a3892e193c853436d86da501a1fbc66912de0db624b9154869b0d3457f412d8092017c033804f00d20db409642c5948e0064a748a37058a0d361d08949135620e400c91ff13b64fbc55742c58dea0e844a489ab107226b449789af12be00643cb834d0e2e3ee433282c4869b006499283a107ea1ee437a94e90c52012402f804b058a1994a038dab0946125c1fb81472006639411090892c1e44d41a688ef150e48ac1ef434d90de227ca4342218442512474c42c5809e01343ac8ea3234a0b12096d0f7092e43d208ec3a115162a3c9f289ab10724e8c8ff89c880331b7400c87e11052174409640198dba04b437f80190ba220a200cc6dd025a1d0400c811c860b2b94c3a411d823a097e02680490e3e0b9a08ec06700d615bc6f0881d04be2f8c2d3804f009a00840118049009601a436886db1c0261d409d85c7023a0e6c3f9839d13d208b416e874b2c5a161c1a686d706090d36034806706da5b5c5278fc508de13fc4f7411d80ce01ac2b78de1103a1b44700813b0092013c36d987500d20db45f186f7009a007c0108023270a484c1f482dd0e9645bc08e834d024a1d0c3aa879d2dae156c5278fc90fa6322c237425f872a378490993b1009e012c3c29454803304b436e8741103a169c1d08019072a097c3a1c06b009e013401186d7157227e47d687b5101626b449798e51bc219949c2983107d22a8c98f884b15391b5e52787b5101626b449786d72659097e1ca86f700ce01a4a35831706da0d3c0c4938a80331b740968741103a00643ae86f728d6166cb2d8be300ce01ac2b785a700d21d5c0cf825f06da0d36027804b298651541a6425f804601ac1f483a1004201a438f825f1c025a0c3328743060b2ae45318aa314aa273c1828a968ebb1d0409686dd0032007c03381250eaf0194026801d00921c7c0e181cf035206942d1987f0175006640e806700ca007c034806b07361fcc1ce81250386073c0d380192476169c2e383a117c61c7c700813b0eaa1d5c9f28a4e8eaf26b44d9892f107a639433298d305d263a23aaca0f13f227d4a0c89fe8e870f8452746ff8dfe1d0609686dd2ccd1bfe57f86ff15e21cee38c8e008dff207458186dd18a21ee437f8a8b155e13fc8c88aca8dff207458187130f721b74628804f009248ecc3a8a6f08a62b2cc6c8aae8dbb16f409646d786ba279a369c80912e600f2304c7970f362ac2171cb0715aa373455c412da0b61aa41718609009e012431d85fb02591b0e024804b03e2492a304c049009e12dc54786c314fe182414e8a7c8c13012402784b7152a0124025863b0c12076c0ae816b12f62942361c5d50d510b8e17186a9809e012c033806b05f715bc2a642e38092013c25b806500d21684411881f0d86155c30492cb272a0c1c36582fb0e2e0b8c6a286a907660ed436b82f113b61b4c4e746d798d22aa4369c79b29711aa602780490d52431a17dc04f009a2a2c5428a7b13921ed43cd82f10dce53c454186612dee19941d082fa85c7208c03280690b42)))) (q (q (ReplayFast.packedGroup 6 0x25ec547403f80ca00fc3fc93df00a1008600c804f009649d200ec01d0042010436540218082007400c802115ee20b4022c04f009a1d24c18402180822c0c571801d003201340248829105a1d3c39f8749306e2ae4010802300d201ac4f1804515da47cc98f822d2cb60fa2022c7b70cd20a5ca5d8a772cb6283a020c01d0032012402580410be6182cac0404180820064032806b0a02194439388110089010600c874f075a0124020401d803a5b4c5274045809a012403482dd05ce09fcb7a403f8bde4b2a01cc6eb07c9007600e801900ca01ac96087db0a01007600e803900ce00fcb499156807f2b8c55c855b160500e6027804d0cc21ab457b401d95c600e45838019098200fc0228af7003a2bf43718ab91d0e2c0a00ec01d007200645818ad515c6130455c85a5308213847c08a94808b013c02680450d1e60c2022c01900ca0134035922f0a0100fe571801d15aa00e458380190982019c027804d009201a457686e925ea26844cc893d241a558c53b8ab923162a5491d8afd2e6e2bdc39180790cbd00e600e8ad500321304032804f009a008c03580390b4613ec53b950707d22ae421e86f72fce04b457693db07b617dc85191330c9e48bc57b4039804201a4b4f8af326a2278c1168a0f15da086c847401d803a170c00e84530032019403593af2326140a00ec01900ca01ac8c984fa8033013c0248019007e007409c8a952292171c00c8039007e013c024801d02722a548a485a701f22b8c51d84c907ea0c14148805f15aa362c7b080b914ee1b944c891510a0e067ca268fd6803b03e400c80391476013c0248109003a37a4022805b011a29f453f86412d322942046c01d003200e451d8109008a016c05c804908ba0b8c02f405b8dc601940348307058a002c178921f13a9011600e80f9003200e451d806500d2011405c830700160bc44ee8de125010116024804f003a37a422e801900be01ac08e836c803b03e400c801d008a04e450e808d14e21c14538839d00b50116084803914761b8c1128a1d10d61cac02285a707423f041a64225821200e451d93b3011a299208ec5a32bb1042600c8039009e012451d8109023a171c8a4411d809e012408e8e0514c104769cb82c48213013c024808d1c0a2872046c45d003a0a4400c803914761b94024805f009e4524112843b098a169c787808d0212491a046c70f0fa625d44b9836922ca02340ff984d24d608fc1d188a31119042600c8039009e01248a485a71476131411283f508ba007414886e500be013417482f505ba0e840e1984d20b226bc6c58137127a092c888894b056a02ee3389088803b006401c8a3b0092017c032804f009a007403483070176002c17892931392362c12540f9803200e401f8a3b00ca013c026804900d2042412480f9060e0c1400582f10b8a4a4c4e4922107ee275207cc019007200fc084824901f20fac0278049023a2a542db914881f3006401c803f021228ec12480f903e25a643098a130b4e0e8c14c43f78b6e1b0a07cc59501f20fae027804914ee2ae456a93990b4e12dc8a48a9481f3165407c83eb0f7e55f207cc70f0b2a1ee44c380f92d32295a07cc6e3243e0fdc07c938314c50fde02780490b4e12dc52881f1074e5bda1f5c04f0092299c56080f92442169c25b8a82849309242d08a4684930924b4f8a46849328ec032801d004601a403583070176002c17885c513ba16849a883eb2a05042600c803914760194011806900d6167c08483f7060e002c17882492eae27721fbc0190b3e042422e804900be5a7ca1080b906db2a3c171c4770495042600c8039007e28ec024804f0fc204246f48a952292169c182939705c50c160328069060e278c178800a858b0194027804900d20c1c00582f11bd22722125c04f009253bc7b0424980ca01a424485872e2202e46c34109ad66013c00c80391476012402f85d508ba167c1248dfd14fa00640844249a2a2451c9d9841101b2135c488885713b104762da886a8213013c02485bd2291016e6f087fa808b013c0248ae52cf100fe00c976e8073006408e805b00724b3c0278049060a2a5457293a1095a0e8c528403980320474967805b023a013c0248039060a2a5201cc05b023a1cb400c804f00460124035805f2252449c20880391fa20fdc22e836d07d2448a01cc0390642047400c9129009e449c208804900be036402690a100963ff4162805b0e5a00fc0189521026a0044897886310d2215c48b94b324aa504426c91310496406c22e86ef001644b47e0873d0b0a0d3201cc11d003244a402791270822012402f80d9009a42840258ffd058a016c396803f004201a401c94e92e8a3f440188135008a136477f89130496092494a800b210658c411682ab1eb50116027912700963ff4208804900be0364a90912f0e5a011442d89152822136c80d8ec5225a161456094bf13fd0116377804b1ffa04d4018804d214200fc4338845008a0044a31824d0f4604243f18af087ef036426c89111226215c94a94112c62406c0c28f5a8073008c03592e1210600e41f691228073013485082490066013c893804900be012c7fe803f078200e4ba28fd086db1194896819f1eb500e620880d9026a00e40318eff0f4223ac8c383fa858b016c08e872d0032019c027804d007e007c0118049009601ac02f836d0dee) (q (ReplayFast.packedGroup 6 0x4c46ba8317905a46a2098c5d5063236041b2839d0636168c6738c2d069a1c1418b813106a2346a098c7d302610d961d083a324fa329a1a8c3190b46339c616839d0b9e20b49eb91a90eea35d496e92b0869b31b42d585d5063216b468d839d0636168c6738d4318d220b49eb91a90ef635d49ee91ed18c10c6e2ea8d928633166c6c9431784e21adc35e880d262a26ba183c35d2bd50c1641692ba8217042c09240a198120284183872d100620b4381965b0b465d8c9a8830504762e6c7258c9a860b1cb440180a1105a30242d1969f2ec6596c1838b33161e0e8c18243078e5a200c416830707ce2d72183c7032ec6327c181c5a304750286604859d01420c0c1838319062e51b45cd83a304fe1c0cb50839d30bd0c662ce870304761a4218bd65b161d0c1e3818b91193e51b411d8b5c860730242ce870f0e060c0c64f823b16ba0c8413f83071aba1ee46aa815d004f167405c96a1073a50c40d581ad004e07d409243078fb2129c68a859d293646e421c8c2d0b5e101c0f880b9073a61a2181cc0906061674182c35d1c5e30245fa870304762c7cb508c308607200cb6b40a186060c1461b859d0e060e3c0508bc1072a4e14a5a877d063502863ce835d0f6a1c3c050960529e619e4618430585e2028458f430390061cb42dd405183fa0c5c02891c686031c3c36942fb851e20b217cc7990f6a0e8c185835d251e32c4b5e94f5058a0514471898b04320edcc7280e10cfe22ea179c43d099e5372171c2750cd50b760968c32858b0c2c1d188d525c502860508056856b16e406442418e321a5412093aa819310240644299898245949dc860c851f17ac2ff86030bf607da140c2f105a9003600683e284bf00341a841f7801a07da125c00d0ce50926006868880af003402b4245801a1a32100c00d040108fe00682f2816b003405a4239801a2d62116c00d207d08ae0068696842b003410a4225801a38d2110c00d30390826006838083ff003418041f3801a0c0a0f7c00d05f105fe006953082f300340bc417d801a4fca041c00d010504e6006828e8037003400d412d801a28e2091c00d1c4104760068a448213003477a40f9801a479a058c00d03dd00de006803681430034091408d801a12ca042c00d27910206006918880f30034058406b801a0c62034c00d09e9019e006828080cb0034050405f801a160202dc00d20b901460068fc2809f0034798404d801a25aa025c00d0a2d01260068f1a807f003478c402d801a00b2011c00d010100868028fe50bba400a00fc7970dc647844cf892f134224f44af861b0e1a19bc755928d0f6e5ba4bb5801f03e61ccc0a384392d1224fc44f81ff0471007e386866f048a5404399401d8e1e52c200cc5150bbd003600e85bd0092006400e800d009e012c2a6860703b5007601f801d00320194035801f0b46166c27d804d1456288c50b8a2722b20e8c51f8a12803f00fc033801f004601ac01081251446014450983951bea0fb42b78d7e80a300844f3801d2f96290a020d19d100d00fe523801d007e01041d189e714861e8c18580458f6a0a12020c00d00320124025804507420764a918a1305120102022c03f13ce007402488031052017c0348067007e0dbc006804b0f461f9c4cc89a522ca20f4521835d27ca40547fa92ad07710106026804900d60b9c12f8208807f00fc38f801900ca01ac3958500807f010400e880300320194027804d00d24a948198051060e1d34c18803f008a291a01fc03f14250146024805f00320194035829105fa362c281850101723774253404184fe291c01f801d0082284c022c9c31e9628da020c6d11c0100fe006938a80430064579965b28d61d14a83400d801a16f40b5816d001a169c0ae801d004200fc0208a5711a62b42020ca130746178c49c85cf008100fe55d8a5912f62b7a010c00d039e06dc00c806700ca01ac2e78de1004213ec3439280804300640338065009e012c034806b2cfe378428084fb2cb64a042d183650e9e343a006c00d03ca05f40c18021036a013c024804b02fe3f3c8958ffb224a3e2c04280d301f604d424e94290181008600e816b0746284a006c16b14265bdc0b6815d00ce013c025806b001a00842d082fa8043007400c804f0096289c03c85f90a990036b7b83a1003a003493b89b3004200fc03c8abb15a248c4469805b158100fe0109277134a236449c801d0032013c024803f25d213c40208ad127c22992020c7ad008100fe2ea802124ee269400e8803007e209c028403f95a2375c56340218032013c025802124ea00fc3084021a4ee26cc00e801900422aec9188ac100b661348ae8045158d016e02685ad245e29f2010d2771366236449c804d0f5a00842d58a7f245e48c456c4021a4ee26cc46c89390af10036b7b83a1003a0064032804d0092012c034806b00b6008403c87d9011a03e485490071f36418c09b800d21aa1d3c2818501094e0c1a07cc01d0b5e16ac53f93df266a51ac500408d803a0064579969f26a24b8404685ab266a2802046c04f009a012402580692152401c7cd914520c6423409b80d5006607e400695d321aa456c3a696f480f30e844bd8adf25de2ac202dc01d009a4cd44b289ff13aa51b41cb8ad1246a427455f8221045500862ea802100a30074024804b00be41948ae900901aa16bc09b8f008083) (ReplayFast.packedGroup 6 0x610c41192d104da4d4406582b52abd03166259847187d01c63d292d50a41009e0628705004e51ac2d097e70eb601c2062c7bd2b320eb436794e4804f5a6482d81af004e0e7406285a12d3e3984c7d8d46818b06bc01380710e5a364c2cd82bf018a35ea15fc0710e5a364c2cd8c2d1ae2168c67593bd1b0506be16081af0baa009c038872d057e416c6c985a318310afe15f81af0baa009c038872d073a416c41682cd179235641ae867911410b369de8c5e857f0afc01382c120b63692160d05b01890afe0d7802700e20e7438287d90c521b845e282bf0582083c1aa8631123225dcc4982cd00ba4cf468a922f1ab90b3603886e10fb21c141ce8027035e0afc5e282c1041e18c448c8977312618a416685751a12154466742cd80e2624c1aa872d073a1c143ec82e92d1e1cd439c870b0e1a130416685a3270a129c24684890eea34bc217865c859b333c9178cfc858309fc038839d0e0a256416082bb014a0ba4166905b1a110b3621e84cf0a324da215fcbc50dc218a45c8827f0cca0afc10782c105760b3405282e9087a133c23589051216242448f883d12fa491c18d8d692af234543dd840926c50c6e2678cbf0072341c2ec8878857f199c33286e10c520afc02e82cd06aa5cf46798575094e0ba46978317a31656d416a42cd84fe256460a42bf8cca35a4abc87290f7619741b38fad06aa41ca0d7c02700e21cb41ce8be30b425a7c4da881f018e509c6ac8d690cf20d74ae741319352178a009c013125102862d585af199101869e084450aed009e0508c0101422e4409880710e1e0e74382830b004e2f8c0d785ab059a10f437284cf0516241c49e82f308d661c45ee80a505d20afc1388fb50eda1d9c03042cd80e2200c3968d930b4630520d7cc2d00e22f8c401872d073a03146c9882d1aee168c60a84cf07b64fda013c0a1026231142d089b500e21cb41ce80270b5e06bc68a812d2af21a6c1b38fad21c906be5c880270b5e06bca108c26835f16841ce89b500e21c1460a83a3059a235c490933502ba316c0d78d06859b18d462d402787462e441ce85a11cc21e544da85d5061601c43878705309a474c16689ad135626cc0ae893d123e23148be883d26d609c43578027062e06be08981ae862f0cb4197835906b6083c01982bb05d21cd439b83bb083e038cb0d8ae914da341c556417798fa5f2c5d540a1814204c62cd93070ef601c4401872d2e9a364a050c0710e1e0e743828131185a05dc30c86e10cf21e640508317135e4b1449e8fb50c625dfc037431790065b5c43641778262200c0628c30826305dcbe58705073a01c40988803018a2fea0bbc705073a01c40988803018a2e2a098c13116fe0e8c13f93d2826319e4370879b0f6a1c3c1ae827f1c7652bca7940c580e21cb41ce855d136901c60388083018a31a42d0946d136a5a7c1038131011e2e3cbe58bfe82630e0c062c07117c5023e5528aa71786354c17c8c9c81070e746a68be280e3023c1ce80c5232201c40bb8083172a596c4818c49183230ec0988c2b062e0c1c7458da4860f0c1c62f4317862e317c18cd0af052d0c5e6d286eb00ba083c2e793d1322e1d2ca3741318baa24c42c998411b49020e0628c3b062e0314190970106ce05dc1ce8c490106369409897e31a1104c61ce8e8a810703142ea984118be020c60c8297126219949e88c2a810703140988082862f03140bb8c3b18920c5c098808318e10c5e6388c5f18320c1e8f68c6682ef031438287d90f5605dc18b83c7172a3124b4c8306862f1eac38c9317278a0bf408f9748860f0c8498885070faa31c409d8c670c36260a0bbc0c51875020e3cd85d530820e74b2d85a30172020c1838bbc81073e04877863e80e3023c0bb808f2322020c18b8071018a0c6445f8c452fba309a18cc3a327ca26c441d83e10cca1754c2085df09821c7c17e98d2862f16ac2d68c1d02ef0e7438e827f278a0bf409690f13089020e8c880830b5605da041d191010605deb4c8bf68107023c8c88071073a1c140bb927d295a13cc04183a122b230541c489ef2a6505de047919100e20e7460085070fa617543da98410f360e24a998d3108b60064645835706ba246c4c583b10612148c292915902264c0c1a789ea80e301c4b4c8bf480e330b42d583a30bc624e448497d1181210f4c23800f0ec21da44d789ab22fa30dc1d185d5018a0e743828177170a4dac1ae82c504e21adca57807082ef4b141ce87d90e3e4f1417e83f1078e51bc052820f18621bacc29846b0cca1304c69408382d60a0c04141318b4646fa062c39d075a2542047d05b0baa0e7418d85a3069a04c418c8c091aca03142f18939308e1db404783170a8103161d083a324fa3272047c43d1aca2a9c55287d50522611c2bd85050ed2142c286815d06a2155c0bb8d130b9e618c630926b0e2626bc49f808f24ca033c64e82791f0e20cc42c80c482ef1c5c207817686a335941a88d1309861c5c020435186a204b46ad43518b9e05746b2926b0e2626c4020883b098217840f280cf147a12dc29c9114863304c41a6831b0b46175418c850706a2490c1b6435186a204c41a6831b0b4624e41b78d0506ca178a1b7c5d51f7e6104634435182620e741a8436d8aee366c66d436587420e8c93e8c7e86a31754634882d279646a45ed8eef1b4104c62ea8319073a))) (q (ReplayFast.packedGroup 6 0x29c9f680ab8d160152053c7eb004e342a001cc190f66002431486190faa10f437589670c8e029c02a83db00ba4fb42e998ef00062554210890908d2037c39784990679015602a8d6a814f1bac3ea8619087a259c38580f3241a0c2c00486650f4e18a4345857d109e26844cf815f02c24b1446293ed0c660cbc1958ab71ac20f4c09f811b0cba218c11b8203106100ee00480f30f4e18a430c87d5035a2864283803b14ea29cc5a48c850dda086c1858275014e08749809377053e096408a80630156045c428832f1cc6228c46388c102be4b14454863307aa085e41a821710910876185821b0a0e1e9c45888c51f56081e19587c31a11045613a830b04361bb428387a7108a20dc428889f03ee0454103829f116222b448c8fab233e0dfc0b082170c66187c1ea8830842f193411e420780c602aa0fbc2750616086c37687a71cc649ec0b080aa814f19fc6844063810e111c166403b8c5206b450c8507001203cc3d386190faa10f437583db042e1754597821b007635242e998ef000625344aa802f014e169c2ab8909124611a41b684c1045a07dc03184c114be081c13a872f12cd07de33e820680c735244aa89231a0e04543d3836d0dd610f41ed890908d2141c10d80030842174c0538ea9010e00bc4a698ef0c32525c031887b11da07dc26d8731043a4b6a116ccc3160a0c2c3e28952842f199410b8b710b262d4c9e88b74842f1bac10d805d05e632d20d6cc19187600240798217035a1864b8e8ea9232e24d448f822d1a0d06b610b80f30012277c4f0823516fa0e54375862902ba527c11981ad00ba4d6c83f41ad87b6141c375843d0f4e18640d6846d120a247c6838521045b0c9c56987c116f506b60ae89df13c208d45be839507b61bac21e87a70c5218640528273007211a42ab89051202247c9068d072486044c19385a7034a06b456985a10f662dc411692dd0b2606e40b48f8484e7021c10c83710f4e107c06f80a910a22134422887b06b6045c1b6892511960cb41878162846b0f6c375843d0f4e4784c8a89a1133e4b14483891f27da11b4b31836d0432021c20f80df2551085e37580f30076086c6a4805d1d52174c4aa815d014a248c683811318e60e540d685a11a9d039601391e11a15002660c80f3001203947568cb30f4e10f42fb80df099e45d44a6920d2e3a131410b858f2b4d085e07280f30012392c2838cb31ae61e9c21e85f7099e10748ba895512460db426285692ea2249a072c00901e618a402a80e51ac235acb2f8d68810716e404140e58c5201546b586e10f4e47844d0893d129604b468c4083856a4d62004c0f30f4e002460486eb010635ac6f391e113424b1490c862f041e084c10c83d3181247844cc919f241a267c46289a1120e35945b086fb15662adc17e8217194609fcb6482bb014a065c0d189932dae0c2c9b5837b04f6057c00b883310d222dc11a903701ca0bda11ad4e714d60cb210bc3912d89020e004862900ab49a40138a188013306428380f30f4e18643ea843d07b61bac7568cb322ea35cc2fb894d12aa10742eb920d12465c74683836d010e045402a8ae1042e24b4004405581e645d44aa89231a0e0454756894d241a5c7404383db0a0e1e9c1b68919133e32cc6b9843d0bee175c260841d0aae169c06f802f0dd618643ea8055010646041038b05042e4af444081f6840f081c9ab4083a2ea25544918ead129a4834b8e85070f4e0db46598d73087a17dc2eb841d01be00bcad38851108a2bec4f08083062a2c1202ac0f322ea25544918d07022a3ab44a6920d2e3a021c1ed8507196635cc21e87a70bee175c20e80df005e1bac30c87d500aa085c44082352b4e214442a88ed09b6126424a816312ce0f0c13c8834846b1f5430c8507087a0f6c3758ead196603cc3d385f722ea25344aa8d73083a175c491920d2e3a021c683811500aa085c44080df03ee175c20e833c843b09d40b141f7a41a5c7421e87d503ed085e06f802f122e214c26d80a9093212544b383c304e6005a079c6290c321f545d78a0d14162f2421e83db0dd64f6c28383510baa0d942d3821d1d5a45d46b985f701be25344aa8557083a130490689232e3a341c1b6808701fa5dc4431886910f6245c42992550152091c1488217046a03cc26d81f78932058c13a896681e70a44123872d05da07dc079906f29aa41b210ecbaf06a22f2410e862927b62684375922b069a2fba10ec66517921bac1ed843d258a241c9f6846927ce095406f841f06de02242c5945d04390dbe5e483db0dd6241c9f3843d08d2037c26083650baa18a49ed8a0b141a18647da8e3f0e1612645f492bd06aa2fbc1b6891f133e47821b6c50707b6341c0a0852086cb1bac5e483db087a282c5068619248632cc7df98ef126e24d449c866504aa1084483891f134611a49f38d070982037c0a08841112a08747da8e3f0e162fa41aa92f517dd0d5610386f70ea108760fd858b04390d465e48351175e2f5c2c98bbd0a0e18a46b9866527a22f921a8cbc930822e421a6cbc907b610f42d0942703e20c6c2d392431f7e24dc2ab89072ebe185a18dc6110c26155c260803885e709d418583db1a924b6c4a9894d075e5fba166c50704ea0c2c1bf88d9127215f2145c70f087a0bcc14542c1804e2d9215fc79b0f3a1e645e041af8f2e53fc99440cb8dee) (q (ReplayFast.packedGroup 6 0x2fba012c629002630ec01d86f900c6167c01294c51e0a031c27886f9089261d438e89a724a212e416582ff085e1dfc6c84025822a004c031803b1876045c05580c70c5213c42cf86f9090e5c440128dc7234a09b408881471a6a06446bf41478b3e1be4b87856d048904461cf818b1029009622586f90b3e0094278872d1046534c90283551b8e1dec3be8197033a062c13694d70c2e5c3caaf81ff041a053c088802c815718a4031803b002630ec08a8117016e0f3c78291cb015602945ca86f9165e1f648bc8957116a4f54138871f07f902ae2cf84f1018e02ac5f78bbd162e1a7c8a88495228d02ae06385070c524f6c05585210aae07c469a41178026018c2cf803b187618a40638e84822b004c01d862900c630ec01398bf19c902ae490891f258a267c8bc92f516f9018e009803b12da30ec009862927b6117403185a31a9e039408a8b950436141c3ea8147048624dc49a81171166496c1ae8b01198202ac6c4414795262a4469e80571929045e10d8619126e24d496288c522f20cc419592e30a3e1dac1928cc0822b0e54b80836721c503960138b2e80c730ec03192f518e5018e0318c2a814f0bf413f96c880c72664906918b18a9015e10d86ed00c65d0202ac7d5073100ee01d805500261c0c61d83950b465d8c0638fa280ab00ec5ca8055197a009c59c8e4b198100ee5ca80551876004c02b8cbd0dc2029c0728cc301722714220803a81cb330c3708b391bce2714332866708822ff49e88c94814f330c65e86e10c524f6c0538b391bce19e466040a782ba330c65e8707017251cc4cf8999123e4834053803b992a5084415803a814f2a0465a80c70b3e07c4bd280a680af004c02b8b95187631cc31493db0dd247844d092c518da2cbc94d8c7080e31f5422083a880ab015461d801301ca01c4079c2f1165d01c65ca8055165e0c2c0098c3b00aa03941b885070c524f6c10d8ebf1162246448f88c522f20cbc28f80710b3e031cc78407188ba18a40798071060a20aa079c39f0b4603bc86891db2115039631493db08ba2fa45bb946515f62be437680632e8231a2031ca1504ea0c2c28386190faa0bac17780ab12a6165c1ec83d5118e230408a88b3233e22a408b93d506fe07dc031815f10a2228c10b40ab85de0bac50a86ed075e0d6ca65811511ae0f64b2440718c52002c2f491db04da09ac840912121ce19e4316852706522e4202ac013187618a49ed80710dd201540558a811a9d02ae314801300e230ec9ed86e900aa009c41580b9007630aa02ad1e11332467c906899f123e02e438381f10b3e508406380a70226069c0ae80552a4a0c2c5de40a78a0e14942938557079e184424785a7087245a2038c02718e500ee148849300750156b9989c48077129c0678ddd02d237fa00bc16b1029004e0018c3a801307c4124400381e61e9c60c850707b6002401d80030026148429383910506009c21e80550cf21f0400b92c5262a4fb437d83271d0636ca02ac03b004e36d407987a71832002401d800300264a0c1488b010469005e31489a10d1631ca009c3910506009c1ed86eb087a1994490891b123e4b144839315241a267c9f693e70d821becb8e820f014a057415c934122e21e14164865d0026199c6364013a45636ba001cc1901e600ec01380031986002452e829114be08d2001c03b001203cc3d380030c56004c4cc80e50026266448d89010012000c31680f3043218ac019830b00760a443d38629087a1a2c02a850727ce0db4290846901be108400b8841252a569c054808924f1005e0138b0480270024001862d01e6084c315803300760a44314920d002610f400b8ab700e201543458dd3245226840af81610a16029a038c017156e03cc004803b0006004c8cf862d042618ac019830b05221e9c31486190faa01c4454850b0a1a15cc02a843d06161a2c1bf89a104f6029e483883508d211b442880df015101c655b843d241a1da402a868b0afa26840af8161120e11a4236841f01be029cad34017802e03cc004803b0006004c906971d02c2057c18587a70c321f5428388a9248610f431682130c5600cc148862900e200e4290841f1242247c483899f27ce1a2c06f95a7160a029e42888e9106a187424a864b07fd01c607980090616000c315862d0076004c90692430f4e18643ea85071152005c21e86290f8201c4234890713421a2c6da4071801210840798003043200cc18587a700e2045c1b68147124a232c19640718bae15a449388ab0b62131c580963c802f009c01d4013804e1e9c30c8ce10a0e18b43158d0b23c2267c48f852106161f5428388a90f823422001c0f3061600ec00487a70c321f5400186af014e004c67085071152009c68591e1133e23141034013814e4834001827904f61af435780f3061600ec14880090f4e18a40098ab71566015434589a1133e4b144628633065e0cac1e9813f002e040407e857c802f005cad640138c321f5428383db00ba3aa49f685d3115201c44aa87c11212248c234836d01be004c86e40038c52000c2838c09035a266405541ad8006141c60486eb087a2acc55b850d0a1603cc18580090f4e18a430c87d5233e259c02a91e106fe267c0b088c51d620cbc12d813f0236218c44f88311092192411e400381e60c2c3d386190faa029c00188a8814f00ec314894d1332) (ReplayFast.packedGroup 6 0x547fc81892032040c0278531221a155c2d38137291221c443a819f252a21f447e8f57010e287cad4944302c61174379857104ea16948d49529221211548a58e191cda251a027d049223e013c00a8ff92092011cae89019017f062488e4065a092011e07180d722210056032911f002a412402391170bb202fa023c14f008e00548248065223e02fc2ed851d222102fe5f18047802a41240238fcd027a019408f86150a72443488885d5082202fc00a904900ca447c0d692bf1106117447c962b2bfe442406cc3bf2e61011e08f911100ca005430a8539221a1044023852f0a76412407186130baa3b94083833523a2067c873833b1eae0364840802f0431047e00a8065049217e488e40d9802a41247728143027a439c35d8fcc817f019488f80bf01b2047c0a485390bf2443424e8f89038a04fa0a4c01501b20194124413f802a06a208fc01501b2019488f91110c2a12540a640d9817e124c00a904900ca447c5f185db0bb2444488e91170862537c0a893b71f11035e77280e101b6035485e8f571f12087c01a40c181c61ae205fc0bf002a0194060824917c5030600a8065223e3b9429c910d093a3e240e886bb237902fe00a904900ca447c027c5db0bb2444488e8149222d005610981f1002a013c03280bf222e3f34888841d223e175c07e93a52555013e00a911700ca03d40f881b1203244740dc81951f9a02ec0a080fd185e046c43381c300ca447c0dc804f1f1102fe0d8901881775f1408f842b08f6399c27d96071769013e045885b10fe57ec2d48164802b036421890bf0362406429d85390296019488f81b91f12054400a82131f9900567c4808b01ea10c48868113009e002c06b80bf002a216c20a8867224208e413490e72baa4202027d10d04d6048c1a59031009e54b4890909f25e2414a00ac0311f12022c1238047018202ec42d8015108a04fc873826f04c24484453909e81b306c480c8539221a019488f9111082206e47c480d92bc6218405d885922120efc94a911d03323d5cb109730838706647ab415180ca447c24e814d8a724432032c1bd00c905161da800a815f439c12981e7210101960a8814d040e3f3429a91170a8a44342098047209205140fc81c903aa16f480c9105015e03f41d99309217a070c03291092f8a448403d8d570d02159a103c5470a7e3b94083833502a107e606a81d31f1105460ea91bc826710642108413040e17648849121221a447c23d842309520b94842941b09f1013601a8f57095644340218103025221d402690e7092612ac8868103025221d447e8455221206fc8828133210a448420a83f9077e085a099c3af0015013611c804d2242002c12c960281cf08fc30840358266033ca1186fb153e44340fc800b01260adc840825101ce4a7c27e84f9006a4422099d42304fe07e400580e71dca0aec238822d221204cc89091cf04b22a7c27e84f9221a00d688b85d503e241240708145006904ce0fc800b01ce10cc134980d016255fc2ea9049026603841da81eb21ce22140ac8151029a21947e697c508fa3fe2116c42b253e473c25286372bd907e6a1182910126039c7729095054a0acc8408471055a0bf41659121253e2a7c84f9109221a07e4b4094492939087e23a848308cd079e8738ee5049a095c12d909f217a079c890421da68a17bc88884110a62443210cc2532c35085e21583e88427065488e420d830640620d9c1b31f11047608e9085094e2822103c413083244341e29108840b1cb49a6420384d218dcb35945a809f099402741fb8da20a9c26941f7858e10da0f3d45b005208120e1c26b085603dc4f241ad81c63d0205dc49d00ed022617e84f90522009cb4c8be320b620ac04480bb035a32f46478cbb085a1e8464e41ad804e0bf414881e71b6634dc38b85ad09860e8c8a99129101a0b2416781c3039e26ac8538f97035a417c810917d055656440fb908910b64dac44b93fe83cf0bf461293e11342241c3778291098636c48cd80a5035a0b2c85391110552066c0c7908920be408474c94532b5102ee0138d031a0a333463f83a30e2e16b440689ab10724f346044089ad32009c1748089017626844cc89a5127a45948cf883d03ce31d464186e305a9079e0f386e305aa334c38783a327025e9c39b41e78406342c66883a3104102ee0449699004e0bf414882e9040e07ec1018d0b19a20e8c2d693bb225220348a982c9059e070c4d790a7035a417c49e82ab03ce07a405d8738840f320c0fdd91918110226b4c8027041a25d44b98839121a084c1038089192648ac64340899072133c7878f130dca5a64013843b06d2133c148911105520abc84481ad1ec207ec05e82cb011212f4853827d0b5a224c6618627043d081e013820d12ea20e410984cf1e1e3c4c3728291040e44a410b843b06d20dd48889021055e063c0c081ad039a4e4210bc6e507461fa469f42138dca1fa4101420d85d2491cc38870f1855081e2678291059e06b4157911084071c3c3888d3e83ef0a441ba911122520abc16781adabd23d820c8c6252fb905a63da879d06ba0c2c94797cb1aaa355c19641618ff24d443828b2482bf10ec38886e5120e243c49e893f08d64bf414a82d480b705ec02d41478e1a53ca08bc103256504563ce83a306ba38c2088c3a304ea4efa055d8e5268e45b201dcbdf26a2))))) (q (q (q (ReplayFast.packedGroup 6 0x13fcc2095330f3634c422d8019076204d2062cc5b20b6317c0a68c3f0f6a03141d38bfb18620e14c888c210e26052a062d05b18be1ed40a68c3f029231640628c4b003630849b68c30829b053428780c52e9a312a0a4c149029b416c62f414982a2009c5928149029a2fec2308c0f0e060c0a0a8c149171631740ab9472829330c40a48c5d02a22664c8c4149acb60524607414d90061cb40a68c4b018a31741ca8155905a001a0a6c14d135620e45c5947318ba0e542d0836718b60d74871414d9716055462e814d074249f4592918102af05444cc41558baa1c3c5168a31004e316c592960502a20d743da879d05e2238c4b9898b0f961f2439b83bd083a1a146af978682a345940a683a107462fec0a88081187d05468b2920d02a225e46104151a2ca05341d18bfb025a28fc8f8820b23ad0536c26923118ae053461f8cef025a30820a6d80b184216b414e8c4a8293009c592846124d22fea062c0c517f605240a68c3f02e6460a0a6c5ab029a0e844a18c30829b03145fd85ab029249f49fa8b25171646044cc916524d6052e0968c56829303145fd8c21029230fc910921f2766303c0f0973b18b1052661080c517f605240a59193181d052e2d692d3133245944a4813f87420202062c13f181e0524062413fa326190461f40c5a5a626648b2920d027230842ea813f187e03142d5850524d6173c0568c5682931e84618413f82da04e48c18c208273263c2164135a2b20d22099c1f32db104a63da8507312a611a03ac72d00e9045e79e83291e91041e6c080251b4103ee383848c8093012426840f58df2122a076c4650a4103ae0bb8cf68027004c67c40e98b7a1852064c409019259fa06fc1f10b7a039a06bc5f90c0208fa068c39f000d030e3c58208818313747a1409f8d9207ea04bc09f012d02fe0f8828680bb1bac02e40bb8c06097a057c2bf17b902b6064935880ff07f42964065a79a2cf2026c9190645011e3fa9056807f1f546454035807e04e2011d29918e500562d7846e80231dfc3c4854e800f001c032800701a2004400a8ff9009e3f3409a944d223a5f140c1819920323d5c06f80d322223e24300842b0099001e0089117002a3fe40278fcd01f6001c0118f89006a4444984911d0306066480c8f572d5221c443a929510ba4c2c26195fa806b008c00385d50022445c00a8ff9009e3f3403f8047000e175401a84c10022445c0278fcd2f8a147c2159485223a11ec27d93f701ea46a4aca81a4808f008c7c480151ff2013c7e68493008e02b470a910c815b008c00385d50022445c00a8ff9009e3f34254807fa23e1764824911d01ea02eca264047800e004488b804f1f9a005403f8ff88047004488b8007008e447c2eb911101da176482480151ff2013c7e680fb026a00c402196a910e221d443280ad24aa008cbe2811a804710ac01140ad8022445c00a8ff9009e3f3407d81350ab2046a03fc5592899011e003801100fe011a011c247015e0554011407f81da12bc2ea8011009e3f3400a8ff9223a5134be2847b29c5011e0e09308800f004488b80151ff2013c7e6800710e6519a003c04f1f9a00547fc8135110e245400381eb2091001e0089117008e4434209804f1f9a00d488e80151ff203ec00391110c02524a003d11d041a004488b911d002a3fe400385ed0a11001e0089117008e4434209804f006a5f1400a8ff91f9a03ec09a80310086447c05f8495022e3e2426d96a9000e21d43379255224203a405740478022445c0278fcd006a4474be280151ff2581c22e84851eae011c03f9019015a214406b40ad802a3fe402780ad1f9901fe07d960125225aa2023c04f002200d4be29117223a581c23d91112092167c0604011802201fc82480470baa00547fc804f1f9a04d4359407f83e2004201ac04f1f9a0054a268ff8802300d400a8ff9009e3f34061807d00fe109c21a910d223a04ac8909111002a3fe40278fcd026a00c4438887510ca03ac2b290e712e20042075c0e301be070c82440c3858644740619019006a444482480e3020e03ac70981cf2209047e20882e081d700d488880151ff2013c7e680fb026a00c402181590d4a08742989121221a04a443a925505c2091c12c8f8901d642f2083c035222200547fc804f1f9a04d488f86b10359030e824804f1f9a00d488880e3002a3fe407d8135006204a4b4a95d110ea0c842ed911f0a62443404d8359189d00d600a8ff9009e10c40619019020e047c0f281a529be120424980352b823e2208fc43105864122083c0c3009e59940d440c38186060c88e40d7ac6206ca061d0490186041c06b8f56820f117400a8ff9009e3f3407d8135025221c494a8ee52c623e2488e847308fe072c23390408187030c88e816d0b49035e0c6911c81874aec00a8ff9009e3f3407d8135086215bc0ab812910de5a540ac90e7209257c48d484c10062010c772959b27ee1ffc0c68f5701b64c141ac811d106e106c890404d88f6013427d40bfa22e00547fc8103223e126cafb96a8809f084c00a8ff9209202fc80c804f0baa011cae8404fa092013c05f9019223a00547fc9117026e010c0cf8f57005e036c0438be3261204cca44944310e221d42b8929524aa287cad4824708ba0a4417585a5217a46a4b7a9085120644848ed80c2809f013c06b85e72239035e5f1911d2092) (q (ReplayFast.packedGroup 6 0x4c8c5c040398746302401c96bd02222ec201cc9cd13960be4587401d8b42087c04880c7002a00e400e8c3b011e02bc119401d843e005406380910b4200e426f8571003a041c634803b17fd0076048821f002a031c2d0803909be1304b028057015e30043da804d164a323417885af003901363da85070faa19e4c37897712ea013490d97dd173102be06387030b4213041d1823b164a529c5954057804a317a01dc3a32f9651045dc8bdb162a11043768275287500e6b848039007644e201cc4c1045a004c07580572c0a00e411b860719022e5c0bb8b3080af31a463f97cb175900ee260822d07b60312001c5a1043e00542ea87fd000647440c38193033a41947b290091b1a409201cc0af002603ac11b8218800700542d087fd072a031c0488571043e168495180150ff21c1498e84c10fc208b401c8025020e05cc001803b05e20d74005926321fd00e60638091043e130400a931d0b424a8c3fc8705045a5c247e982270c0e17bc2ab80af007231a41bb831b168629a463f8057175900e60638091043e130400a931d0b424a8c3fc8705045a089c30385ef0aae02bc11a8237007211840b04237874603aca538b912d762d1211ac0150ff21c1436f931d043e024406380c5063608665cb8b3104323202116cc091876023c11682339736327c64d8e4b166508b61d18461164a529c5ae4227802a168495180de84132e7c0888bb6811f023c6344091802a4c6c6248091002a16841ca816b26a9024600a931b043e024438b870f018e08241168235179a35d45628ac305f1082600a8c2d0b4207c4c2c8d1d19125f2c5d94091802a621411983a3018e024411a87b523ee26b44d5892f22fa089c013820917962f345888679060108263da98e51a72082211ac0c7002a4c6c1d18027172231a46bb96bb16c9024611980c7002a02441138c2d004e2d945c88d77142a0bcc33298a519d1024600a931b07461ed48fb89ab22fa031c00a8c2d2f96009c5e58b1113fa27ec2d081f104ea1bb44b2985906f250ec5d9831106260244b564233818e005410f8227173a329401385a1166a08b437b92a319521dd43da835d297652dc3328bfd0e3e1d4c32e82c908de4e32116c227045a2e746528ca71c96009c59a422d9952089e00a931a843f0054c4240c7b13a005600a80c70333416c61d41478cde051a0b4d8e32a0a25d200ac199002a05a4600421385e21c3c4d789b3127a20f4beb9783007906661ca821282d3208c147801518d2084c0cc816907461fc438782751012118411d8621287a22b44b98a6d11ae059a0ccc3a304261fc4411801518d21c3c147821f033209d496f83011012118411d943d005e22b45368cf707760edc980867b0cfa050c06d88ce843f009c00a821f104631a4178829d16c9087e0138823002a31a410f82f11655087e00a882318d2084c01396050fe20a3c2ea8b2b07461c3c13a92df06022024230823b287a5344017897314da33dc1dd83b708825f5c33d867d01b64bca10bc30110121184a1e94d112e60eec1db84412ec25f5a109c823051e0054634819924ce239c1098b912cb630042308c14842703141138c00833300540b4c027165500560138823002a2ca4411828f02d2239c00a8213004e0e8c4368b252c0a1ed40cc8e9706125fdc58f419983322c92109c169002a499c10941698736009c10b80151046087c0b48b08843f2d6c58a4217872a0054109c027163105a61d1886d135a2314387835d022a5f2c29e86850d06288417a8168833352d42e08e2e802b00541ca9267002b005410f882317fd005611683a1300e066411686e70e1e087c411828f002a2dfc72580c511ce18841194015833208b437382f10e1e087c411828f03fa084c3648801002a26bc49e82170e6a19e40624213845a087c3738213046726bc00a4199845a0e84373821f04e2084c4d796ef002b60042d383a10f6a1f4c14e801503322fca109c22d07421b9c178870f043e0a44411828f127a1cd4b7486650cf2031437e91f304262ff4119946b2a5d08ce39290f9092108b6178821f10460a3c82d886d296a26cc062883d0dfa0edc1ae85bb28d62dfa10fc823051e0e8c13a821f0e1e0bc443694b5135e031410b88e6843f0e8ca1c82750f6a208c147821f23ee26bc4d5917d1a722e3ca35965b0dbe304c0888fb5184a4614621421f90461c4c38b8c61025a309210ec3a311b508663da870f0cf24a6cbfd8919258a169c4bb8804842f1b9c1b9421390460a3c6fa420d804e2c92104cb6326562d920e7c5ed039d081e82d882683f710f4c0a991483f309d422087d32996541493b89ab0ec9079e21e85070f4227148f0815d1342267c483891f08d6348429241cf8bce08fa0e1c7171fd106ce3cb87d70d56468caed409381260b6c16b84ec835b07f412e41a9b082060a0ccc12d0e56152c5fe418d85aa42b4c4941838f361ed42d5803f0a0e54cc1848d3106ae0d3c48d975482ef19e4387879d2536086c4a682990d7d05ce592802516d1055e0128da482a319545774003800636920a6c21b00b9052e61e9559029331242d48c2a812f1cac04b40cba5161642062c14918b2031462e80cb156a317a065c0c518ba464461f814918b2052c62585a118b6032c61887b5070a30820a5cc5b018a31748c88c3f029228b45188c31026b1ed42d585d50a0e) (ReplayFast.packedGroup 6 0x30ec639869f1891000e82d800317c600740138b1f007600ac01f83a30bc624e42d5801d004e000c2839159001e15dc4d586bd22fa4dac02a8b91161a1c0c2d1801880ab000cb2d839b045900fe01d802b003a009c0019269166e018c585839b03522cca01dc01d004e4644590403986b65cd2015c0e5003b00740cc801d00562e140318c3680570074b2d8c0923220074934802b185a2fd413a83a300da003c3b89434805700740018c2e8053402c2018020803b416c014965b00562e4400e8003007231c432287a9274a141c2d58219043a49ac187830d135e26b44d5895f24b6486c0a8806080730074014965b00562e4400193a50b4600e40ab802700761ecc7ca82d318025d8c1ca882d007e41fc10d8c5a807f54bca6b92cc8077596c2d1803902ae318cb2d8b910f52141c01385ab007e0e14698830b129a00ec02b8c26807732448578ba080732e4401380031bea4d44416803901221ea46d68bfd061600fa01cc0270f6600e47ca8dac805700a4b2d85a3003a000c9d2870300c60064031965b044d00663cd98410a0e54cc1c487b50b5600fc2148d310032050c48d898b0982038c075976d0a4a46841e7841701fe046412d925d10d227cc92a401d805246442d1965b20b600740318b86803b009c8c880031722360c00e8df526a232a4416821d012235f2014c003274a00a4015803b23222fdc02a839b2352416c001882d08f201748c88c490e26310202ec27500aa0e6c8d4905b000620b423c805d0dfa07f48c88c4908de31047ca88092462246c4c589ab0abe45f43b8837880bb46446224055a0b6464402a8ca918f232946568de523da0a5c4a78c8880ab4644624846f187e302c0888c1d188a266c14b90af188100ee014972b005700ac8c88b86805746440318c448053416c057972b00521ecc09a86f3011e02bc01d80030252141c015820f2362017462f822918e26104c458931116224d461592292e3a169c0ae80cf180a09d414d82e9308a469c2008549016228f2015c1fd00060e6c909878529860d4cb91948d033e568c1108f55308231c2014c135011e02bc01d812900520c1c6384029826a023c057803b025201e463386fd0fb23014379827500aa30ac2e780cf012e0214014802b080a05e2042c00d0a260212094c135011e02bc01d905b073631c40019841126230ac18c93d118be5a8c8d4403b8a0e000c8ac9847127226c409494d9073606a4a6493fb025a0e8ca06803a8253141cc238939136216ac145812924d631a423c8c62815f023c09a8507004e087c2d59847127226c41198063029a0314935828b18d202bc6314233811e087c09a8b910b56000cc208fbf02522e2a113d05b1729087e82d8b9500c631c203cc6fd00f104d6934821f026a000c266839b044e08b60d48c14844f416c60c4135800613345c889ed13e22e5cc20813520b62eba09ac5070b560e8c3da81352a66006422d92ef25be0d7c1b084d515d5087e0318c14843316ac331420d804a2f7a104d3a9190907e6043902e831b1324250849f031a58ca0c8c0fd3046046a0bbd12f20ce05ce1d9800a82d31f5c388827502d102be3d586fd015d05865d28b99172e37945cd415584ea1f5c38884c905e25f5c373897512fe45f44579505107a25941bc96ed087610fc22183bb06260c44bcb8a1e80b7016cbef414786ce43fc911915c822b064c0034107874241949bd83b12e1643fa080d047076a438a070c72d02a9031e2678be280ab186c38a8054815f0f7432b97b881231efc1ee4063a0b61e7403187b5004e0d74048830b2f964a3c65883a3058a53d43b9820f1182238c4c5832d076e639408080e104b21994a7395cd23e621a42ec88b919560bdc7178b24812349a4001835d00c646445fb8bf92a662fd2031c0630f560d7401383210006024461d93a530824cb43e687b30f6e19948f9931f041e54bc1e780af0b7617c409d40af800661048c8879d015e32b45fe863f2bce3252057d1910f3a000ca4188c91892248c0754091812230ec4c688c3018e0f3c48e879d000602bc075d8413181031e031835d0f3a5c9ca9340afa3223122048c35d00061dac18580af265a0c2c04880afa4d2328a048c98d123a1dc403187ab004e1e741908003308214841e78f3b262205ac9bc4063a3220c8400e800300c60312047c00317c5015e381824e809b1edc0a3403980061eac9a885f11059007600e926917ed0076622801d00722854332883f04361bb47259741251e0ba46248543188500e600e80031ada35dc01c8a1120b635ec65885d9195500e61d1905b1af5007610682c120b6009c5b489d313a20be433c81148007172c00140158b8a002a001c5a1000600540f885bd0c25000e9348027043e02440638057003a139c27884c10122031c01c803b0006326c63e8b6d1919000e06380910982000c00e84f109ce00e401d92b5043e1684b848775002a2fc40269323190d01362d787170322483c5cd8b33135e0d749c9890f296e199424f8bfd07e64d8a01dcc81197232440c88c9e8073007427384f10982087c04880c7074600e45c8803b009a2d1466786ed0e2e07e2026c04d16ba06445a7404d85e6044468a403b99ee2c940888d2c8073087c00e84e709e21cb40638039164a00ec60481111a2100eebe5820901d500e606397090b42087c00a80392f96))) (q (ReplayFast.packedGroup 6 0x5ee3ac805682e34e8c10e40398f5200e2092c55b0305046e82d9656821b416ca1340eba0b64d3a02ac17100a9027e36c809e80ff45fc03f40c382fa001a056c5cf0159015e61a810d01d6030c3d0805720b6046c6c083a30fce26648b2985b2462049468d411b8186416c08680eb0c8231b202bc0c300ae043463680eb01861e843f3899922ca0e8cc2d980b1849015e2ea8056821b416c07587a10fce266408680c3023631b42d58c42824b04b4630411ba2ca4834636926b18c204b40618c430a0e090c612410d844a2ffa061cbe320b60a74621810d01d62ffc63683a30a524f346128999025a4594061410d81d6310c6368529017e3092061d23118c1027638387cf282e123a046c23702fa598203dc1410a3e046c43188f900f610641b14017819206aa009c01324ce5a64b95801702d648e41d3828d013a0d9c10a808d0baa07c406180bb0342068c05a9015208a57e47a995290bf237ac08640c3874e02340b592390f0a5a643ef8791002e05d40f885bd02f6077ca118124811b004cb95821506ce08940b592390f0a005c04890ff2076067a009c16b074e0a340468013044a499cb4c972b002e05ac91c83a7051a027418480c3018a2e1c3cf92f5003e267c10d88c526fe0caa061c0c5003e030c5c192211701030e97a899f118a165c1ae8f9124423052009d69924ce5cac00b816b24720e9c146809d044a1e1438f80130b4e0eac624820d2d32004c38f816b24721e142d383ab074e0a34b9580170612499c04e801f0186267c46297010b2e317a061d69924ce5cac00b816b24720e9c146809d03c2030caed8c70811b0a240ba87df011a47c406785cf0e8e4dd2009c22524ce5a64b95801702d648e41d3828d013a1e1400940c382d648e43c2903a8027004c81d8c3a802740ec6249399002502763c2877d074e1c7c14494fd0be21bd4912926f095a030c04e82e684a31c7427282a10d3105ee09781dc805b05ec01642018b5e483a0e7d3a3003d03b62d582390c8226ac92f40d798da0d0c8f1899f123e05f400390ff039e05f488083430342068c0c7819b1f8e3d4c80a90452bf2035c5f180ef28f1035e82280db0baa165406b8201021a028c62490f70aae141c076424fa0b62cba126c6ef0c85091e1b59918848b07c401541fb8b4e1bbc3d0850703f507be2b6856b03dd08fe0488d8b1ec908ee70889ab244e49cc8bd421da3022e42028c12d0f7e1cb4028870f0e2234f49b3821c80a324f40288c510dce0a0461340518dce24f40f885bd04761efc3968c0102d6014414483a703be05f41b394c70596430211dd765134a20f44cc919f127a22cc11d8a8902ce34f211dc275053a5d943738c7122ca31140388767320108e690d88390d4504960d381ab035a049211bc78502d64fa20d8c93d11660bc435e86b50882111cb7697d7252e4842039c5ab00e5051e3d085ad00e504560cf8006820f4024027c11522ae041c89681bb038e07449c49065204a3e7462880d53082028c7ed8147083a1084209915122be451c8b1800b076a43fc47f804e828f4a748324107822a04bc2658106822b17548ab8239037a06c40dd81b9103240948968f9d011604547ed81410476156c11e82370642051a11ec3a318e108ee0dd81bd10325b540c84239825e3c540ea8107225908de07e98232ee1000e0019436846b000c4ca423380062efa116c0030c7108a6001913c844f000c1994221800656fa10fc0031fc5087600185888433000cc6242158006369a108c0031a49081e00192988353000c546419f800620a20bec003040d05e60018ace82c3000c5664157800631920a8c003180505360018c468273000c5dd4135800634ea094c00315b904860018ada8233000c6294111800630a2082c00318e503fe0018c6e81d7000c63540e580062df2068c0031a3d0326001839e815f000c5c9409780062f3a048c0030b49023e0018c16810b000c5a3408380062d9a03cc00316a101b60018b6e80c7000c3844061800635e202ec0031871012e0018b5e805b012c14682150716115c22c831f0059015e001931880ab13940824027844e2e140018b91004e2e8c3da812100aa4e9414e85bd03e22e1c9b68b9900562ff402b9717172d015e377991529d61f8a02ac003004e2e8c5c887b51006636c5c3850f232663840b0402780062e445c987b50242009c5c3936d31b62e0c9d285f503e200ac99b8b8c8057032415a922f27a204bc125826302f9009e0018b93053a143c8c9816d171250cc5c081391705007e001802716462cb482d8b2f00562ca4387801f00aa2c7427484e3025a2c9c3dc8987163247c451f869d206101560018b2d20b62cbc0158b29004e2c8c9d9829d1641007e0018b2d20b62cbc0158b290dc6009c59187d1137a270414e8b21243e2c74395803b0b722c9c00f8b2a8057416c5978027164600ac3898717164e2c7401fc4e70077020c91784090b720842015c00320b62cbc0138b23165a0a745908b2b0f2e1ed40158b1b24424b4c58e899922ca47dc1d0801a8057000c82d8b2f004e2c8c59587b5165a0a7459086f9130e2c6412785291639009e82d8003165e00ac590980b163a2cb401387a1163d00ae58f8003165e16ac59693830f6a2caa013c003165a10b48c98b1a8047000c011401d827a2aaa00cc00301a1003e0018b2f1856) (q (ReplayFast.packedGroup 6 0x4fd2037d397145210ac05c844d0b321f740b6829d1b2a63b43bd87830792027403a80670215018e00a84cf0baa041c8a881272c3259fc2e782c31e29012682d8104808b58648a84015a0b630640228013008a005409f81e2802b005404786e30e1e591460a4015808a05ac00a806f0142039c1d09171051a018c0ba804880df01bc02240e7842e3022037c1f10baa169c0b5969902fa039c1d3972b017e077c0ee9423055e08541b385391ea643dcafa90f4802b023c0228c090dc6005414e80bf1816088c603401583c60e84022927d002a01140f1816b074249f491c87850efa023c9fa8c090f42478c4cf892f134224f414686e305d25a3403786652e064d8c5f182151f2a082c0a3932d147e333a0f1c1e318110056401875b0029078e0f182178b4e011410b805b1815085e2d3808f0f4216ac2d78beb181a30441228c0683c7091c04740a18142338c2d68cc6808b078c5f88b81011e011460a41e39006085c08a808f17e20a746058c150f6a3024c88936d0e26078a10bc397003e023c5f88f4b097e078e608812d180d05a62de809082af4fc49e68d148083055c08287b902221c5c2d680408197416c06580eb83360452065c16d021e416c0cf80eb098257c428791df230605a40d280ef01960afcc07919482d3477c5f1859909823d1c15f84cf0992301a087d05b01e7068c08a40eb8b06477a072c19f0305028e1ed846881331dc40f192b917e20c2c5c04017a846005a040c261306d01ce0648fb080e3067c8974051800a0062026c16d012100d67968e770bb23c7a019c29105e2002c131926100560064038816b2472043c83c90151d9600d401583a1006603fc0578e81009a0312019c70f00660a4400c816b24720c2401582f10016098c93090151d963b3c3738171144a542c4cf8255010201445c88b870f6a0264b2240518e1e594c17889a5107a0ef4071950b083e267c4d086e707ae04f40518051148231147ca80732c35028e071870f0f6a5914a7c851b0bae028a01ac16b24720c243be83a1051a05d4015808d05e20dc41d28b9518e2041446e821b02e217341eb887d018a268463380fd0e4a04b40b18035185609dc60c87111cf501c614882f10016098c9308019074e00ac876404d8522001c178800b00321b9c387816b24721df43c2810f005603fc3ce87b529e6013433281572e064d8a029cbf500a624cc1738b5c80a75b5c5b082f1000a33fc47283bb03ca014c00580070b6644b418485bd031e068416681de80a70b6c1788cff11ca0eec0f282750dc605a4616875f0fd226648cf807112ca60b4075400580a600141d683a1074e301425d8c0080ff033c39584b70a6e01fa029c005074e0542002c3ad07420014079875b042e002c16780e5020a13040298085043e5d6c11280911f3a0b26230847725bd08963878d170b4e20344d789ab136622cc49e917d107a059a042c4c100da13242678079010a173c68b40e5820a007c38786e70e6e20244b9404b81ca01b4025808322b2021210bc2f1003d03ce00f82f1000a0eb4082801f0baa00141d080f3029a1c3c13a86e7042d03ce38782750dce16dc2ca816d0b1a10e4a1d4005875a0e8411280f30e1e0012112c3ad05d62cbc1d682eb074233fc13a88e505da002c00382c9059e258c2d989990ec60c448cf82e306fa083c1dd83b7044a41ac0d090ab23fa3e720b4c16d2d6616dcc41858d1812346421c816885db000c61d42eb8e1e0e84002c005003d0b9e1d184ba8217042c0d3404586161e8c1d1804481870e5c06142518ee20c243b592b6844b269441e8999233e0de41db8309267d08565c0835d182900ae82d821506ba009c112802a842b00ac7d6816d23060854b808f91053a3144a2f93cd133245948cf894927020e840408c0080574dfcb808fad042a14a47c8825100563144c6d82e5825a3e52015c2152e024dfc2948f910b9e00aa128c35d0f6a009cc6d80bf070d00ae9bf97011f5a00ac5c88027071202fc4f7402ba6fe07c4b80821506ba14a47c8802b18c63e543899911017e3002046c72d0119030e39680c2813b1cb404e40d78e5a035a02bc25100ad00fe01f80568027004c02b42e1863a015a104c72d041107de0fb805681cf1cb407342db8e5a0bea07ac0f500ad032e0658056826704cc02b40df8e5a037a001c72d000509061208056814f029c02b405580aa015a169c55300ad0b363968336859747fc02b42c7a916015a162d47700ad0b0e39684248583590c02b42bfa34a015a15cd7d500ad08ae11580568003000402b42b78e5a3fb215ac51100ad0ace2bf805683ff07fc02b41f383e6015a157c72d09f90ab62b080568037006c02b42ab8e02015a154c69300ad03e607c8056854f473c02b42a5a4a2015a01bc03700ad086610c8056854334d402b429fb0b2015a14dd4c100ad0a668d78056852f5c9402b4295b096015a147d82f00ad0a2ebed80568513393402b42878c7a015a141d72d00ad01a60348056850310dc02b427da4fe015a13dc68f00ad05f6396817c84f31d3402b42738e92015a138c74500ad09be38f805684db1c7402b42698df6015a132c6f900ad098e396869c84c30bf402b425d8e9e015a12dc4f100ad095e27580568487139402b423789c2015a10ec4e700ad083627b805683c313bc02b40638e5a018a0c1c75100ad) (ReplayFast.packedGroup 6 0x2f4037948f00062f8c07e80811bba3d6c7b190b90766002c08e8f690a8a04bc7af807b03fe10ac7ae4081a0b603f4045813d033e000c0408571287e41a4148832100260062040c16908ba11da03bd05b022a044c037819f00062f8c0ea8fe51fc201d40d38f3f00ee401401080790b8e05a203cc45d08f60fbc28f8ffe80ef03540ea85c70a62400403b9003086201e203bc49708222184a5280771ffe117406c40799c6e02449a28473000205147fa407583464022037d05b01d6416c0e0819f00de3e7482d819f037a402482d819f036e40940458103022a065c03a91572d5221c494a887d02c60dc47ed8f652d2a034c0548035864200d203ac1bd038207b4298851d1add01be82d8193022901ae8c78195033601ac44e406da0b65a4cc5480e480cf2fcc9078c0080cb028c062406384de0202030d05b033e3e3202dc8d122d9014e37782bc80a3000c15c404b83e20a7a01ec6c50d9a060a01cc02b310100d61488018806709b4a119855058d00b60018012803b114c2e18d9680070074001803302fa002c0f780de800b00d40a84003805a00ccb4c800302a200e40018005015d00d6be580fe800b0014be58034803b00740018118807300cc1cb82e93012031401e800300660e5c17485750092081c00a80052fd600d600180fe806705f4001802d00660e8c01a886d01fd00d61d1801d000600d40908129042601b201ac9af06e201441d18ee90e1e007414e8035003e11840d89860806b0e8c00e800302c205e410980828067000c0a8803d0066499a016c00300910076001804900ca17540028003074601d400e8211309a26ac90d917d009600d48c5802d0d5e1b94370936b002a01840338096805b001403283a30baa01d4001801d042261344d5921b20b61d6c4d7804b006a462c8be89ad118a24f4487870f0fae0b54174802d0aea01ba016c2d505ea05841cb802d012e0c2c01c818d266900d62ea82110746034402d803502720e5c092813480970e8c2ea8211309a26cc41e89ab22fa486c4d7893d1166012c17886e702ce014c0d4404b80f2462c041401d80ea01941d1837120b617543ad8003003a01440678f8d0592012c0428d8b225a44a42408f5a803b007403a905b0baa1d6c00a8091099e4544102851d00c501d60b691830006044403283a30fae416c2ea875b0b5a25244d785ad232601be26485d5002a5864787815e80cb000c0a8905b0baa1d6c01e92672d3200ca02dc5070b5604c2029c31702c205e40aa8082808b09fca9e8346806b1ad435e830b074623d41bc402d8d7a11049b58096803b0a44067905b2e2e1d6c037400580ba000e371802d000a000c00e921f1859007600280030dc6088c0be8003006a00f40168007072e2fdc499801e800700d400e91e3134224f4002871120b600b43718c490332000c5408ec1000e169c1cb824f2ca6638c2608015274a07c49434035a0b600d40168c49000a1b8c0298a81008a3152029d05b006a30ea022d70106ce035a01ac02d000a14a41e8969900890076002905b0dc61d843d087a3003a533c01a805b00a62e6c5e48933161d014e0298c2e80b700d400286e30ec20074a67879f0f421c4482d8a25072e30bc003805b002a13149108a071ab20ba4c04405b8f3e5b44033815d0236070c8dd4035807a289200ec7a1005a30b2002c02d000a28bc016905b000a3124032801d20b6016c070875b005a0014624803508dd0076096801c80cb00b40028c1c80b700b40028c1d000a02fc016905b189204b436a8a2f003b1b8c3f18c40800b007402d806500ea030c0024089b1724a72002d717002a02fc0f8905b000a646c0294075a0b602fc9888b95025a416c37187e9133e1f443d18c3b18ce141c46f8c7080cb416c615805b80b6007437180650fd226648b28075011205744bd8bf4811307c4b6f83a124620b7203ac6e32e2e005438781f10f4264540ae96df07420b94953406597e60b9c613405bad325cac022d26702fa00ca01ec4f300e9007682d80e10eb6007401ad699071a00ce019801e803b2f8c00e803501da04b45f94035a0b61d6c01a801901c200cc3718be30fd22684483801d192a033c03780150412264c6c580ef0b9e3e640328f9f0bb23dd201acbe3003a416c0708397006a416c60240358dc61fa44d0893d01da6354332803d003d007682d80e10eb600b41b8804500b600cc00c8035019e01bc04481a30316065c0ce8f9d204a419400e8fda811308fc0488f9c806b016c01a804480df02e4aa884a6806b416c1b8875b0032038401680ef0b9e033c0328f15006a129c0484065832e066c9cf806280b71b8c82d804501c20e5c5f187e91342257c3208005025a173c633865318e1011682d8c2b0c82307a016d05b2fe60a743ad802d01c20e5c002832102da15c42cc819b03460684022805b2dba586202dd02120be3d840fc8fd6808b166400a829d018d00b614e802d00de0054063829d20b603843ad802d00de0a440b6857100b60bd402281a303420194810947f1ec1019614e82b723bd017e8489022808b0a740b695bd0089016e00582a30562281c037829d0fba1c2c1fe8453011100b6016817d003100b614e816d0ae202343ad80e10066016c1d385c900be00b46ca819b0346068400a80652c322cec4d08f6120be3f5c8108907127a3bb4a3e4075800a)))) (q (q (ReplayFast.packedGroup 6 0x3d2c6204083872e007c1c6808180d62fdc25f8c1c80fb1e5c117916c80f7000c00980ec80f34cb4c208041215e1f3203bd22b133248344cf891f1342241c0fd924280c709a413f905100c501d62e7800080e3000c1704025804a0312037c1f1019e0002036c21d17c63c540d082570866042413c930480d7416c6244061a0b608f2007d05b001d008e82d8022804b416c012405fa0b60d0a026d05b0469010682d813a807b416c10c4035a0b6067a014d05b18cd008682d8a4c8003416c0cf8021006a457482d8029033e00d40108001009a409c043809120b6067c813857100620c840359067205e01847ee4001806a00a401080410002416c0cf80a5000600f402f81ed025e054c833900b1fba04ac0038871031e020c813405fad265efc03a403da0b6067c5f180eb0d31000682d804108ba00d40148021033e000c0f0847308f60004036819500be402c0dc803c80db416c0cf847b0006078422e806d201604bc03781ff02ed01be0e8803c80db416c0cf806100bf3f7489d944c8003416c0cf8f2d000658549a2906722020ec4038800125f5010682d8021033e00d48ae403d88ee3e7a018c367006100d682d803d17c6052482d803d005200840cf800317c615c4b4d816d2fe600540208013020a30ac61d84b5022a0f3c0cd81a13196017c06d85d9010e3f64817803528f901060b692090d9e1b1cb4d95f1058a01b40f6806e807b416c010819f000600f4af880412d3605b4bf99209058a08cc36386cf057e01b4091806f825e4652020d55917c500f682d8be3008216b408a85ab005200840cf806f007a610460d406f97c616b4613403d8f6a00f2020c5ad022100f60ab9157133e066c0d0818f125e418402f8fd922d607e2014d05b0042067c5f18029007a01048338f4527223c5407898a92d36052a020d05b007a067c0204043a0125a547ed40419eca416c0cb8114807b416c01480f3005f416c0cf80eb1e8900a682d8021033e2f8c0f28029005e043c7b38f3f02de176c0a7851d1ec100c60159100805f416c0108be303ca067c78a9391086254648044029a0b6067c0148115031e062c7b24029a0b6049c0f28021033e000c5f181db022a00a401781a31ece3cf40b78ddd0bb65a547b083212be24e7423981f70cb2567a017d05b0042076c0ee819f17c64e4478a81a71dee02e41d3822101260c849444029834206747b24021a0b600a4030905b005e00a4010806f033e2f8c01885c70122117408a818f034600f479e8bd91f5100f6a26812b10e2010423d803d0a3e408c0418f62808342e404190c8807b40740418f5c8063416c0178029004201bc0cf8faf17c6171ca26812b0122632c438845d08f6121494a90b920be58c49858f75039a403a017d05b004201bc0cf802f1f5e5a54190865900564112017d05b0052171c29585330a6200840cf800301224e9c0178031008201ec03b8079008608b40bd803d0182045203dc0b3034612141e6817f005501e6001804300ee0b2c1014077824e57f47d98077000e063c03c8fd51fae3ea47db841104a6589203cd69502560ca41ac88752112026c84340779e7a045cb4a4043800609941e6848b0aaa113c006802a8083416c0cf80290b8e14cc9d3802f006214c42ab8be3008228240a240418982169c00182c120b6177c4a28839008208e451787e6805f000c352815901f200ba018d05b0052171c048845d0042049c0cf95fd0a6201bc0018fc721ea04ac4389295006201f402190f729be3d4c0419631202a07347c14043825621d4438811f1f0607340eb901521da020c70981a31ea500c6095887511fa21c445e8031274e5efc2b7969301f243cc206910321ee0f048a5809b0cda0f7a014d05b005200840cf8fdb2d2a0c8401c402980de00a482d819f20c900be001970b02f500a682d8029033a0452014d05b033e01dc03781ab11fe00a47ce81d7108d00a682d819f00525cac01c4029a0b6067c01080771eca01bc0d5905b01aa067c014802f026e010c0fe8345067e0ce47939025211e43fc201840b0206094c8ab914708264c8203bd05b030e0452014cdc90031008682d819f004200a40e48fa703124022014d05b0042067c0148fa700c2402203ac2bf01e900a682d806f033e074c0ea8081009e416c014819f03aa011c0d08fd10766002c097970b07623f1a023d05b022900a682d8029033e01bc7d7804700c3068408a4047a0b6067c0378e770356151c29f81ad007100a603781d303aa0204087905b033e013a010c0770042416c0cf81d300de3dd40ea8061025e0ecc1d8800b2e163e0a010c5c720b6067c01080750229008682d819f00ee3db40eb8ffd022601bc7f2807b1fc22f8c0d38f3f034a0ec47fa802910a2219ca7b83210cb202448028079004100a682d8077033e3db40378fe501b6075c03d8fe11c6e169c0018be32b525804148845d0026011c1138029291a59a2041c08701fa4a54432887d2b5253dc0b1829106420dc400c407b839207347b64077a0b6067c03b81c92012063c08a4077a0b602f4037819f022a01dc0ec807b0346013c040c53503b101ee05e806f2c72416c037819f0b4e000c03d900f209a3d1483080fd0282171c00980230daa553423b885b27323fca03dd05b022601bc0d380bd03b2067c03d901b0766002c097970b0762405203dd05b033e) (q (ReplayFast.packedGroup 6 0xf2c15a40178016009401081d1064200ac1b38017202a41147fa8d8d1ea5005e0008003004a069c089829d04b60054190802b000a00b43d186ef23c2005c4cf80a7118a4f62012c1f10001008600081f100060094010832104ba0d9c68740218002000c0ef825b001a0c841538020804b16f40004021a84606ac00980c8801b00846b3802101fe00b40008021053a3114010800d011e0e8c11d85af184d00860068665004201249c7898b22ca00b401180490f6a47dc38b811080430004001835d0cca0c8401087b5271e01f44c6898b002a20e48b2859f04b6073caed941f01721a9c36791f704c20e8415580448043000414e806b00420104001827b06420092010c66531ca02044c6401d853a0002006c00100060c84006801d002a620c002821d04da16e41b3802b26de07c444880e9002610d4099803301923d3c86f401d80060004c4180050b3e012a006c0010006003400a82650b3e00eca6280b70b720acc0f897ab2c1a15b4115400d8002000c37787a30cca003401f802d1ace318c60080610fc500360008003015600fc020400b8baa000601a800130160034005803117c60004622812d00f500366b3800b8006004c0018001008e124c2e7800b0326065c0cd806f00aa463405893a7009d002e00080310b9e4fc44cf892f008e002c1b38039005603240c781a1034641147a98fc7202a01e414895f926c256a2005c0030062002c0238397049e1bc45f1807700d60004006915d20ca4e442ed85d9046e00540f38198801b000c5f180010062002c03b93f1133e24bc023826d0f2e063c0d081a3147a00742ab852f0a72053c29d82ad019a5efc22880ad00420054017800d008200a40298d5f03d2377472a8e1f0cea19dc114401d800601d45f1400b8002124c5f1804700b616ac0058193032e06040cd8fdb1eca409404380fd02ca21fc440887310ba04acafd900903723e72005c00300621e5c5f1800100160a9400a92d31342241c377805b0b4e011c3da801d20ca4e4479385db04ae010c7b2846b013e10e435a828102e64a9a021c00300621e5c5f1800100160a9400a92d3133e24bc02d801d20ca176414985a71e2a1ed402b95a320ca02940d3916b0762010c0e3912c803b000c023800100160a9400e8090805f00c43cb8be3002a4b4c4d1883b0bca418406580908017000c5f1805b0b56169c02387b5000200c43328051002a014c2ab85d90bae61042b1808500163c54036818f034600bc7d7900f010e515c07e96408017000c0188be3008e016c2d3800100a200543da866500a617642eb808504f2002c03e85ab0926066c1d78058810b41f40cd915080b71ed4018805b0d4e201c4d5808190724fc202dc003008e0004249803117c6016c0f28193032e06040cd937105060054126915d1fb63d94812856328ae218c42b95fb03823e7202dc05b006200043cb91e1133245949f283a10b9e1fba02dc04700b600042498193032e066c8ae81c1037a463202dcbe300621e5c8f0899f125e0d5c14985630aae020433287b5265a26648b293e5008e00041d18003054a00541d08085001605ec26083b300b502160018e7f04d6021407b824313ca404c0c79200810b39fc9be818f0346432485c808703225142040c79704623ee44c686a7270d01d604882370d3100c603a808100ee2f8c02480310b560532041c0030026008a040c0012e5601dc5f185cf0046000c024814d0b56178c49c82b9002a0176921805c80b344b40da81bb037e40948048f9d311e01648164077b0160002032c005006e05c44cc916500ca08045c18003000a00dc3da81f1043a16fc015824b0aae06ba032c037170d001601b802d015e0124002805c806f00dc0a68003006e004c0468023006e00f6024805d323e044201dc0030b3e0a0a01bc03d00d628bc016846f185a00ec01b8557188a1f9c4cf892f123e1ed4128828517ed00de001803d145e1f9c4cc9165005a01ac237803b03e2097c6168037003e31149f280810b4e08743074037800609bc0f88269006e098414d827f21760a2c15d8101068235fa01ec04d000607c401d803d003e00dc16f8529002a26844cc843d120e4834032808322d201dc2d385fb0495020e0018529006e005416f89a1120e01940f885d5010617ec2f5824a8107000c00a83211dba443c82380e3132e3f2c04491130106136c476888b03d6050c09b90e30d763fda041c4170822441cb03910a80cb000c91981f109820874139825d0bfe17cc3028993223642ec03b9119208e444c06e825914f2099a01ec0030026000c0f8803b0b7a00f40328083043a0212032c5bd03e202341d18cff13560a440e7899f123e2684483865b0f6a06cc3cb898d1e721ad425f86f103fa306c168806504a2155c125403d94064ca44cc9165180202341008bf280770134001803d072e007c01d838d0116020e041808f8a523242041c4bf184d00f60018397003e1bc401d838d03fa1e5c3da93a31342267c4cc92c5120e22cc48f892f22ca467c10081f1011a09bc03385a71836141c5f982751e723d2c61186b50552019412580830aae15b406287c70f9607fc3328e65007a0052032c0030982096c1388273002a605c0324067a702019a046c003011707c410e85bf010b01fc1254083800609ec143403b871a2fdc0018083043a00ec1cb801f00d6) (ReplayFast.packedGroup 4 0x26648b280212462004401f8c40804300b42374011988a004438b8c1c803b4d2c5259534802f000414e80030002007402481f5002e009401b972b049203a41508023029a169c10e8015022225244d5921b00b900760008025002e07d4007c00100420004001800f2e56092407482a10b4e087416f899922ca467c033400f8006000400e8037049203a400385a7043a0e5c0074025801a00b40134021853a00da00bc56d000100463778392801b000c0098003002e0044190802b06ce003417080c921c5005e001801300020c8405d8011001a01c400c40118002004430085f90169004600080030022096c006832106ce009400b809504d206140c5802903960714153829504fe181482880208053000c000832106ce00440068025002e062c12d8095030a00a40e3827c8053000400182a700c61814010c15b00d1005e190802b06ce43fc0008003053a00143d1801102ba0c8412d816b01320054377820d005647844cf88c5065a0cac089820f014e01ca008c00100060044012820d04b60c8400680170b7a076c8e8802d054e01ca00bc0010006004401285f303b60a6412080010006008412d8015053a001437787a3074208748f08999009a45947ca82d080230004001802104b600340eb81d1002e508c16b82a705b218149e38011052e))) (q (ReplayFast.packedGroup 3 0x5402f806b0c26001c0d1800a801b003c0cc400b8002003400580e90aae4b4c4cf891f322a141c2908525079e0072008c001001a00dc086400f801a000400185bd03e2005c00780150b3e096c147860f006e15ac5c88065003e02e40f982ab01f5003e00d800f0f421e5c517921d1a29003e001800d0026009c00080030dde1fa44cc91650036004429480212462267c497891f13424b1422e81f103fa003c60d8c230aae141c3df8289184e0a4c73280c4804300b4311401b8002000c01083a1003500860008003001a00fc37787e9133245949188b8d0006000410e85bd03e200dc03f82d28023000c00086ef0fd2) (q (ReplayFast.packedGroup 2 0xc0008007000a08740044005800600040f88007000a00b400580e90ad6005c1368133003200040f8800501d216f403f400b800e05340038009810600f2003c00f00d600440068007000600042de81f1051e005437784c10012155c2fc81e6801300042de8008800f000c000800d001e00442de81f1051e) (ReplayFast.packedGroup 0 0x414e8007029a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39416 : (runProg 6 (evenMask 217) (s39416,get4 s39416 0) p39416).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39416 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3209,(R Z7277 u64 64),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),Z4288,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1796 107),(R (R (R Z5428 u27 27) u91 91) u124 124),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2495,Z6106,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z174 68),Z3446,(R (R Z7530 u30 30) u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4531,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1965,(R Z5529 u124 124),Z1965,Z1965⟩,⟨Z2681,Z6370,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z396 1),Z3671,(R Z7731 u64 64),(R u1 Z396 1)⟩,⟨(R u87 Z1218 87),(R Z4727 u124 124),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2081,(R Z5702 u124 124),Z2081,Z2081⟩,⟨(R u117 Z2786 117),Z6646,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z681 78),Z3833,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1478,(R (R Z5315 u27 27) u91 91),Z1478,Z1478⟩,⟨Z2322,Z5834,Z2322,Z2322⟩,⟨(R u121 Z2936 121),(R Z6988 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3298,(R Z7387 u64 64),(R u65 Z26 65)⟩,⟨Z888,(R (R (R Z4331 u27 27) u91 91) u106 106),Z888,Z888⟩,⟨(R u4 Z1838 4),(R (R Z5458 u27 27) u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6170,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z219 65),Z3500,(R Z7604 u64 64),(R u65 Z219 65)⟩,⟨Z1103,(R Z4571 u106 106),Z1103,Z1103⟩,⟨Z2001,(R Z5549 u106 106),Z2001,Z2001⟩,⟨(R Z2716 u124 124),(R Z6446 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u78 Z472 78),Z3712,(R (R Z7768 u30 30) u64 64),(R u78 Z472 78)⟩,⟨Z1288,(R (R Z5094 u27 27) u91 91),Z1288,Z1288⟩,⟨(R Z2157 u46 46),Z5731,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 Z2843 117),(R Z6690 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3877,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,(R Z5337 u124 124),Z1553,Z1553⟩,⟨(R u78 Z2390 78),Z5859,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 Z2952 57),(R Z7036 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,(R Z7440 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z950 87),(R (R (R Z4359 u27 27) u91 91) u124 124),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 Z1885 53),(R (R Z5483 u27 27) u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2610,Z6250,Z2610,Z2610⟩⟩,⟨⟨(R Z303 u15 15),Z3563,(R Z7659 u64 64),(R Z303 u15 15)⟩,⟨Z1127,Z4632,Z1127,Z1127⟩,⟨Z2030,(R Z5585 u124 124),Z2030,Z2030⟩,⟨(R u117 Z2737 117),Z6510,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3757,(R Z7822 u64 64),(R u4 Z561 4)⟩,⟨Z1328,Z5131,Z1328,Z1328⟩,⟨(R u107 Z2230 107),(R Z5761 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2895,Z6781,Z2895,Z2895⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z4131 u27 27) u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u1 Z1663 1),(R Z5376 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u79 Z2437 79),Z5974,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3060,Z7119,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3390,(R Z7482 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z4472,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1928,(R (R Z5499 u27 27) u91 91),Z1928,Z1928⟩,⟨Z2663,Z6317,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3613,(R Z7692 u30 30),(R u4 Z351 4)⟩,⟨(R u87 Z1178 87),Z4671,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2059,(R Z5671 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2754 53),(R Z6562 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z619,Z3795,(R Z7852 u64 64),Z619⟩,⟨(R u32 Z1413 32),(R Z5156 u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2258,(R Z5782 u106 106),Z2258,Z2258⟩,⟨(R u57 Z2917 57),(R Z6873 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u79 Z756 79),Z4187,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1736,Z5408,Z1736,Z1736⟩,⟨(R (R Z2477 u46 46) u64 64),Z6038,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3158,(R Z7187 u64 64),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3233 u64 64),(R (R Z7289 u46 46) u64 64),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R Z4303 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2499,Z6122,Z2499,Z2499⟩⟩,⟨⟨(R u1 Z181 1),Z3472,(R Z7556 u64 64),(R u1 Z181 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4543 u124 124),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1972,Z5534,Z1972,Z1972⟩,⟨Z2690,(R Z6386 u46 46),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z418 65),Z3677,(R (R Z7747 u30 30) u64 64),(R u65 Z418 65)⟩,⟨Z1235,(R (R Z5073 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u57 Z2093 57),(R Z5706 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2805,(R Z6658 u46 46),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z685 78),Z3854,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1498,(R (R Z5320 u27 27) u91 91),Z1498,Z1498⟩,⟨Z2342,Z5839,Z2342,Z2342⟩,⟨(R u121 Z2940 121),(R (R Z7000 u30 30) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3313 u96 96) u124 124),(R Z7397 u64 64),(R u65 Z32 65)⟩,⟨Z905,(R (R Z4342 u27 27) u91 91),Z905,Z905⟩,⟨(R u68 Z1854 68),(R (R Z5462 u27 27) u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z6186,Z2560,Z2560⟩⟩,⟨⟨(R Z249 u14 14),Z3517,(R Z7627 u46 46),(R Z249 u14 14)⟩,⟨Z1113,(R Z4576 u106 106),Z1113,Z1113⟩,⟨Z2008,(R Z5563 u124 124),Z2008,Z2008⟩,⟨(R u53 Z2722 53),Z6458,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3726,(R Z7786 u64 64),(R (R Z514 u15 15) u27 27)⟩,⟨Z1302,(R (R Z5098 u27 27) u91 91),Z1302,Z1302⟩,⟨(R Z2162 u46 46),Z5738,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6702,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z701 78),Z3881,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u87 Z1594 87),Z5356,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2403,Z5865,Z2403,Z2403⟩,⟨(R u57 Z2956 57),(R Z7067 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,(R (R Z7452 u30 30) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4365 u27 27) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R (R Z5487 u27 27) u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2620,Z6266,Z2620,Z2620⟩⟩,⟨⟨(R u79 Z316 79),Z3569,Z7671,(R u79 Z316 79)⟩,⟨(R u87 Z1160 87),(R Z4638 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2038,Z5656,Z2038,Z2038⟩,⟨(R u117 Z2741 117),Z6526,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3762,(R Z7831 u64 64),(R u68 Z574 68)⟩,⟨Z1334,Z5137,Z1334,Z1334⟩,⟨(R u107 Z2235 107),(R Z5768 u106 106),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2902,(R Z6805 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z744 79),Z4148,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1694 65),(R Z5381 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u79 Z2442 79),(R Z5990 u30 30),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R Z3074 u64 64),(R Z7132 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3417,(R Z7488 u64 64),(R u68 Z162 68)⟩,⟨(R u68 Z1012 68),Z4499,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R (R (R Z5503 u27 27) u91 91) u124 124),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2668,Z6326,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z365 68),Z3620,Z7700,(R u68 Z365 68)⟩,⟨Z1182,(R Z4683 u124 124),Z1182,Z1182⟩,⟨Z2065,(R Z5684 u124 124),Z2065,Z2065⟩,⟨(R u53 Z2758 53),(R Z6597 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z3803,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5171,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2267 u43 43),(R (R Z5787 u106 106) u124 124),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u57 Z2921 57),(R Z6883 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4258,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R Z1760 u106 106),Z5414,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2482,Z6054,Z2482,Z2482⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7220,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3247,(R Z7342 u64 64),(R u1 Z14 1)⟩,⟨Z869,(R (R Z4314 u27 27) u91 91),Z869,Z869⟩,⟨(R u4 Z1825 4),(R (R Z5449 u27 27) u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2503,Z6142,Z2503,Z2503⟩⟩,⟨⟨(R u1 Z193 1),Z3483,(R Z7565 u64 64),(R u1 Z193 1)⟩,⟨Z1076,Z4549,Z1076,Z1076⟩,⟨Z1976,(R Z5539 u124 124),Z1976,Z1976⟩,⟨Z2696,Z6406,Z2696,Z2696⟩⟩,⟨⟨Z436,Z3689,(R (R Z7758 u30 30) u64 64),Z436⟩,⟨(R u57 Z1253 57),Z5080,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5711 u106 106),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u53 Z2809 53),(R Z6670 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z689 78),Z3861,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1534 78),(R (R (R Z5324 u27 27) u91 91) u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2347,(R Z5847 u124 124),Z2347,Z2347⟩,⟨(R u121 Z2944 121),(R Z7018 u46 46),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3317,Z7421,(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R (R Z4347 u27 27) u91 91),Z914,Z914⟩,⟨(R u68 Z1862 68),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z6214,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z262 78),Z3530,Z7641,(R u78 Z262 78)⟩,⟨Z1117,(R Z4584 u106 106),Z1117,Z1117⟩,⟨Z2013,(R Z5569 u124 124),Z2013,Z2013⟩,⟨(R u53 Z2726 53),Z6474,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),Z3733,(R Z7796 u64 64),(R u107 (R u79 Z532 79) 107)⟩,⟨(R Z1314 u30 30),Z5103,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u107 Z2220 107),Z5745,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2878,(R Z6712 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z732 79),Z3885,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1612 32),(R Z5363 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z5869 u124 124),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7085 u30 30),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,Z7466,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),Z4380,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),(R (R (R Z5491 u27 27) u91 91) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2634,Z6286,Z2634,Z2634⟩⟩,⟨⟨Z334,Z3589,(R Z7678 u46 46),Z334⟩,⟨(R u87 Z1164 87),Z4644,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2045,Z5661,Z2045,Z2045⟩,⟨(R u117 Z2745 117),(R Z6534 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3778,(R (R Z7839 u46 46) u64 64),(R u68 Z586 68)⟩,⟨Z1338,Z5146,Z1338,Z1338⟩,⟨(R u107 Z2239 107),(R Z5774 u106 106),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2906,Z6830,Z2906,Z2906⟩⟩,⟨⟨(R u79 Z748 79),Z4157,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1717,Z5397,Z1717,Z1717⟩,⟨(R u107 (R u79 Z2446 79) 107),Z6006,(R u107 (R u79 Z2446 79) 107),(R u107 (R u79 Z2446 79) 107)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3424,(R Z7511 u64 64),(R u68 Z166 68)⟩,⟨Z1023,Z4508,Z1023,Z1023⟩,⟨Z1951,(R (R (R Z5507 u27 27) u91 91) u124 124),Z1951,Z1951⟩,⟨Z2672,Z6338,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z373 68),Z3633,Z7710,(R u68 Z373 68)⟩,⟨(R u32 Z1197 32),(R Z4700 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2070,Z5692,Z2070,Z2070⟩,⟨(R u53 Z2762 53),(R Z6614 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3823,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨(R u57 Z2928 57),Z6940,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4267,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1764 u106 106),(R (R Z5419 u27 27) u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2486,Z6074,Z2486,Z2486⟩,⟨Z3199,Z7242,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3261,(R (R Z7361 u30 30) u64 64),(R u65 Z20 65)⟩,⟨Z879,(R (R Z4326 u27 27) u91 91),Z879,Z879⟩,⟨(R u4 Z1833 4),(R (R Z5453 u27 27) u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6158,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),Z3493,(R Z7577 u64 64),(R u65 Z208 65)⟩,⟨Z1088,(R Z4562 u106 106),Z1088,Z1088⟩,⟨Z1985,(R Z5544 u106 106),Z1985,Z1985⟩,⟨Z2705,Z6426,Z2705,Z2705⟩⟩,⟨⟨(R Z461 u14 14),Z3696,(R (R Z7763 u30 30) u46 46),(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5088 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,(R Z5716 u106 106),Z2138,Z2138⟩,⟨(R u117 Z2833 117),Z6678,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z693 78),Z3873,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1544,Z5329,Z1544,Z1544⟩,⟨(R u78 Z2383 78),Z5855,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z2948 57),(R Z7030 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3331,(R Z7433 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z4354 u27 27) u91 91),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1871,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1871,Z1871⟩,⟨Z2606,Z6234,Z2606,Z2606⟩⟩,⟨⟨(R u78 Z274 78),Z3548,(R Z7647 u30 30),(R u78 Z274 78)⟩,⟨Z1123,(R Z4588 u106 106),Z1123,Z1123⟩,⟨Z2026,(R Z5574 u124 124),Z2026,Z2026⟩,⟨(R u53 Z2731 53),(R Z6492 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3739,(R (R Z7814 u46 46) u64 64),(R u4 Z554 4)⟩,⟨Z1320,Z5114,Z1320,Z1320⟩,⟨(R u107 Z2224 107),Z5749,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z2884 u64 64),Z6734,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z3963 u124 124),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5369,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u107 Z2432 107),Z5958,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨(R u57 Z3010 57),Z7107,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3384,(R Z7473 u64 64),(R u4 Z152 4)⟩,⟨(R u4 Z989 4),Z4396,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R (R Z5495 u27 27) u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2649,Z6298,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z341 4),Z3595,(R Z7686 u64 64),(R u4 Z341 4)⟩,⟨(R u87 Z1172 87),Z4656,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2053,(R Z5667 u106 106),Z2053,Z2053⟩,⟨(R u117 Z2750 117),(R Z6550 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3784,(R Z7847 u64 64),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R Z5152 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2253,(R Z5778 u106 106),Z2253,Z2253⟩,⟨Z2910,(R Z6852 u46 46),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z752 79),(R Z4178 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1726,Z5403,Z1726,Z1726⟩,⟨Z2461,Z6022,Z2461,Z2461⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7166 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3430,(R Z7521 u64 64),(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R Z4515 u106 106),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,Z5524,Z1957,Z1957⟩,⟨Z2677,Z6350,Z2677,Z2677⟩⟩,⟨⟨Z387,Z3642,(R Z7723 u46 46),Z387⟩,⟨(R u87 Z1209 87),Z4717,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2077,Z5697,Z2077,Z2077⟩,⟨(R u117 Z2782 117),Z6630,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3829,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1469 u30 30),(R Z5190 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2318 u46 46),Z5826,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u121 Z2932 121),(R Z6970 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4276 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R (R Z5424 u27 27) u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2491,Z6090,Z2491,Z2491⟩,⟨Z3205,(R (R Z7256 u30 30) u64 64),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R Z7282 u64 64),(R u1 Z5 1)⟩,⟨Z833,Z4290,Z833,Z833⟩,⟨(R u107 Z1799 107),(R (R Z5429 u27 27) u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2496,Z6110,Z2496,Z2496⟩⟩,⟨⟨Z175,Z3469,(R Z7538 u64 64),Z175⟩,⟨(R u117 Z1058 117),Z4536,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,Z5530,Z1966,Z1966⟩,⟨Z2683,Z6374,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z398 1),Z3672,(R Z7732 u64 64),(R u1 Z398 1)⟩,⟨Z1221,(R Z4728 u124 124),Z1221,Z1221⟩,⟨Z2082,Z5703,Z2082,Z2082⟩,⟨(R u117 Z2787 117),(R Z6650 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z682 78),Z3835,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1495,(R (R Z5316 u27 27) u91 91),Z1495,Z1495⟩,⟨Z2323,(R Z5836 u124 124),Z2323,Z2323⟩,⟨(R u121 Z2937 121),(R Z6991 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3304,(R Z7391 u64 64),(R u65 Z27 65)⟩,⟨Z895,(R (R (R Z4332 u27 27) u91 91) u106 106),Z895,Z895⟩,⟨(R u68 Z1848 68),(R (R Z5459 u27 27) u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z225,Z3501,(R Z7611 u64 64),Z225⟩,⟨Z1104,(R Z4572 u106 106),Z1104,Z1104⟩,⟨Z2004,(R Z5550 u106 106),Z2004,Z2004⟩,⟨(R Z2717 u124 124),(R Z6448 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u78 Z478 78),Z3713,(R Z7775 u64 64),(R u78 Z478 78)⟩,⟨Z1290,(R (R Z5095 u27 27) u91 91),Z1290,Z1290⟩,⟨(R Z2158 u46 46),(R Z5735 u124 124),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u117 Z2844 117),(R Z6694 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3878,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1557 32),Z5338,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u78 Z2394 78),(R Z5860 u124 124),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,Z7442,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z956 87),(R (R (R Z4360 u27 27) u91 91) u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1887 53),(R (R Z5484 u27 27) u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2611,(R Z6254 u30 30),Z2611,Z2611⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3564,Z7662,(R (R Z306 u15 15) u23 23)⟩,⟨Z1128,Z4633,Z1128,Z1128⟩,⟨Z2032,Z5586,Z2032,Z2032⟩,⟨(R u117 Z2738 117),Z6514,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3758,(R Z7826 u64 64),(R u4 Z563 4)⟩,⟨Z1330,Z5134,Z1330,Z1330⟩,⟨(R u107 Z2232 107),(R Z5764 u106 106),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2897,Z6787,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z4132 u27 27) u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1680,(R Z5378 u106 106),Z1680,Z1680⟩,⟨(R u107 Z2438 107),Z5978,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3061,Z7123,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3412,(R Z7483 u46 46),(R u4 Z158 4)⟩,⟨(R u68 Z1006 68),(R Z4476 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1936,(R (R (R Z5500 u27 27) u91 91) u124 124),Z1936,Z1936⟩,⟨Z2665,Z6318,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3614,(R (R Z7693 u30 30) u46 46),(R u4 Z352 4)⟩,⟨(R u87 Z1179 87),Z4672,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,Z5680,Z2061,Z2061⟩,⟨(R u53 Z2755 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3799,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1418 u27 27),Z5168,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2261,(R (R Z5783 u106 106) u124 124),Z2261,Z2261⟩,⟨(R u57 Z2918 57),(R Z6877 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z757 79),Z4188,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1738,(R Z5409 u124 124),Z1738,Z1738⟩,⟨(R (R Z2478 u46 46) u64 64),Z6042,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7191,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3234 u64 64),(R Z7291 u64 64),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),Z4309,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5446 u27 27) u91 91),Z1814,Z1814⟩,⟨Z2500,Z6126,Z2500,Z2500⟩⟩,⟨⟨(R u1 Z186 1),Z3475,(R Z7557 u46 46),(R u1 Z186 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4544 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1973,Z5535,Z1973,Z1973⟩,⟨Z2691,Z6394,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z421 65),Z3679,(R (R Z7750 u30 30) u46 46),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5074,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),Z5707,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2806,Z6662,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z686 78),Z3858,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,(R (R Z5321 u27 27) u91 91),Z1499,Z1499⟩,⟨Z2344,Z5842,Z2344,Z2344⟩,⟨(R u121 Z2941 121),(R Z7005 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3314 u96 96),(R Z7410 u64 64),(R u65 Z33 65)⟩,⟨Z908,(R (R Z4344 u27 27) u91 91),Z908,Z908⟩,⟨(R u68 Z1857 68),(R (R Z5463 u27 27) u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2573,Z6190,Z2573,Z2573⟩⟩,⟨⟨(R Z250 u14 14),Z3521,(R (R Z7629 u46 46) u64 64),(R Z250 u14 14)⟩,⟨Z1114,(R (R Z4578 u106 106) u124 124),Z1114,Z1114⟩,⟨Z2010,Z5564,Z2010,Z2010⟩,⟨(R u53 Z2723 53),Z6462,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z3727,(R Z7791 u46 46),(R (R Z515 u15 15) u43 43)⟩,⟨(R Z1310 u30 30),(R (R (R Z5099 u27 27) u91 91) u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u107 Z2216 107),Z5739,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6706 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z702 78),Z3882,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u79 Z1595 79),Z5357,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2404,(R Z5866 u124 124),Z2404,Z2404⟩,⟨(R u121 Z2977 121),Z7071,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,(R Z7457 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z4366 u27 27) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R (R Z5488 u27 27) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2621,Z6270,Z2621,Z2621⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3570,(R Z7672 u64 64),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1161 87),(R Z4640 u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2041,Z5657,Z2041,Z2041⟩,⟨(R u117 Z2742 117),(R Z6529 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3763,(R Z7832 u64 64),(R u68 Z577 68)⟩,⟨Z1335,(R Z5138 u106 106),Z1335,Z1335⟩,⟨(R u107 Z2236 107),(R Z5769 u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2903,Z6823,Z2903,Z2903⟩⟩,⟨⟨(R u79 Z745 79),(R Z4149 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1698 65),Z5391,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2443 79),Z5994,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3075 u64 64),(R (R Z7133 u30 30) u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3418,(R Z7500 u64 64),(R u68 Z163 68)⟩,⟨(R u68 Z1013 68),(R Z4502 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1948 u46 46),(R (R Z5504 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2669,Z6330,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z366 68),Z3621,(R Z7701 u46 46),(R u68 Z366 68)⟩,⟨(R u32 Z1193 32),Z4691,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2066,Z5686,Z2066,Z2066⟩,⟨(R u53 Z2759 53),Z6602,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z3806,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5172,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u107 Z2273 107),(R Z5788 u106 106),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u57 Z2922 57),(R Z6900 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4259,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1761,(R Z5415 u124 124),Z1761,Z1761⟩,⟨Z2483,Z6058,Z2483,Z2483⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7226 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3258,(R Z7349 u46 46),(R u1 Z15 1)⟩,⟨Z873,(R (R Z4316 u27 27) u91 91),Z873,Z873⟩,⟨(R u4 Z1827 4),(R (R Z5450 u27 27) u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2504,Z6146,Z2504,Z2504⟩⟩,⟨⟨(R u65 Z202 65),Z3488,(R Z7566 u64 64),(R u65 Z202 65)⟩,⟨Z1077,Z4551,Z1077,Z1077⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨Z2698,(R Z6410 u30 30),Z2698,Z2698⟩⟩,⟨⟨Z440,Z3690,(R (R Z7759 u30 30) u46 46),Z440⟩,⟨(R u57 Z1254 57),Z5081,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5713 u106 106),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u53 Z2817 53),(R Z6671 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z690 78),Z3862,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1535,(R (R Z5325 u27 27) u91 91),Z1535,Z1535⟩,⟨Z2376,Z5849,Z2376,Z2376⟩,⟨(R u121 Z2945 121),(R Z7021 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3319,Z7428,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,(R (R Z4350 u27 27) u91 91),Z915,Z915⟩,⟨(R u68 Z1863 68),(R (R (R Z5468 u27 27) u91 91) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,(R Z6218 u46 46),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z263 78),Z3531,(R Z7642 u64 64),(R u78 Z263 78)⟩,⟨Z1118,(R Z4585 u106 106),Z1118,Z1118⟩,⟨Z2021,Z5570,Z2021,Z2021⟩,⟨(R u53 Z2727 53),(R Z6478 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z546,Z3735,(R Z7802 u64 64),Z546⟩,⟨Z1315,(R Z5105 u106 106),Z1315,Z1315⟩,⟨(R u107 Z2221 107),Z5746,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z2880 u64 64),Z6716,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z3886,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1614 32),Z5365,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u107 Z2428 107),Z5871,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,(R Z7467 u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z984 4),(R Z4381 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R (R Z5492 u27 27) u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2635,(R Z6290 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3591,(R Z7681 u64 64),(R u4 Z335 4)⟩,⟨(R u87 Z1165 87),Z4647,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2046,Z5662,Z2046,Z2046⟩,⟨(R u117 Z2747 117),(R Z6538 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3780,(R Z7841 u64 64),(R u68 Z587 68)⟩,⟨Z1339,Z5147,Z1339,Z1339⟩,⟨(R u107 Z2240 107),(R Z5775 u106 106),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2907,(R Z6838 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u79 Z749 79),Z4159,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1718,Z5399,Z1718,Z1718⟩,⟨(R u79 Z2447 79),Z6010,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7151 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3425,(R Z7512 u30 30),(R u68 Z167 68)⟩,⟨(R u53 Z1030 53),Z4509,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1952,(R (R Z5508 u27 27) u91 91),Z1952,Z1952⟩,⟨Z2673,Z6342,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z377 68),Z3635,(R Z7711 u64 64),(R u68 Z377 68)⟩,⟨(R u32 Z1200 32),Z4705,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2071,Z5693,Z2071,Z2071⟩,⟨(R u53 Z2763 53),Z6618,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3826,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1459,Z5182,Z1459,Z1459⟩,⟨Z2308,Z5823,Z2308,Z2308⟩,⟨(R u57 Z2929 57),Z6943,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4271,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1765,(R (R Z5420 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2488,Z6078,Z2488,Z2488⟩,⟨Z3200,Z7246,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3263,(R Z7369 u64 64),(R u65 Z22 65)⟩,⟨Z882,(R (R Z4327 u27 27) u91 91),Z882,Z882⟩,⟨(R u4 Z1834 4),(R (R (R Z5454 u27 27) u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6162,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),Z3495,Z7586,(R u65 Z212 65)⟩,⟨(R Z1098 u30 30),(R Z4563 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1986,(R Z5545 u106 106),Z1986,Z1986⟩,⟨(R Z2713 u124 124),Z6430,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R Z462 u14 14),Z3707,(R (R Z7764 u30 30) u46 46),(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z5090 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,Z5728,Z2140,Z2140⟩,⟨(R u117 Z2834 117),Z6682,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z694 78),Z3874,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),(R Z5330 u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u78 Z2384 78),Z5856,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z2949 57),(R Z7031 u46 46),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3337,(R Z7434 u30 30),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z4356 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1874 53),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2607,Z6238,Z2607,Z2607⟩⟩,⟨⟨Z277,Z3550,(R (R Z7648 u30 30) u46 46),Z277⟩,⟨Z1124,Z4624,Z1124,Z1124⟩,⟨Z2027,Z5582,Z2027,Z2027⟩,⟨(R u53 Z2732 53),(R Z6494 u30 30),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3741,(R Z7816 u64 64),(R u4 Z555 4)⟩,⟨Z1322,Z5127,Z1322,Z1322⟩,⟨(R u107 Z2225 107),(R Z5750 u124 124),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z2885 u64 64),Z6740,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z737 79),Z4126,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5371,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u107 Z2433 107),Z5962,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨(R u121 Z3036 121),Z7109,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3385,(R Z7475 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z990 4),(R Z4410 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R (R (R Z5496 u27 27) u91 91) u124 124),Z1919,Z1919⟩,⟨Z2660,Z6302,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3596,(R Z7687 u64 64),(R u4 Z345 4)⟩,⟨(R u87 Z1175 87),Z4665,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2055,(R Z5668 u106 106),Z2055,Z2055⟩,⟨(R u117 Z2751 117),(R (R Z6554 u30 30) u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z595,Z3786,(R Z7849 u46 46),Z595⟩,⟨(R u32 Z1406 32),(R Z5153 u106 106),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2254,(R Z5779 u106 106),Z2254,Z2254⟩,⟨Z2911,(R Z6855 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u79 Z753 79),(R Z4180 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1729,Z5404,Z1729,Z1729⟩,⟨Z2463,(R Z6026 u64 64),Z2463,Z2463⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7169 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3441,(R Z7523 u30 30),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R Z4516 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1961,Z5525,Z1961,Z1961⟩,⟨Z2678,Z6354,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z389 1),Z3645,(R Z7726 u64 64),(R u1 Z389 1)⟩,⟨(R u87 Z1211 87),Z4719,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2078,Z5698,Z2078,Z2078⟩,⟨(R u117 Z2783 117),Z6634,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3830,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1470 u30 30),(R Z5191 u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2319 u46 46),Z5827,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u121 Z2933 121),(R Z6972 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4281,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R Z5425 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2492,Z6094,Z2492,Z2492⟩,⟨Z3206,(R Z7261 u46 46),Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3231,(R Z7286 u64 64),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z4298,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1802 107),(R (R Z5430 u27 27) u91 91),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2497,Z6114,Z2497,Z2497⟩⟩,⟨⟨(R u1 Z176 1),Z3470,(R Z7545 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),Z4540,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1968,Z5531,Z1968,Z1968⟩,⟨Z2684,Z6378,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z404 1),Z3674,(R (R Z7740 u30 30) u64 64),(R u1 Z404 1)⟩,⟨Z1224,Z4731,Z1224,Z1224⟩,⟨Z2083,Z5704,Z2083,Z2083⟩,⟨(R u117 Z2788 117),(R Z6652 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z683 78),Z3837,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1496,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1496,Z1496⟩,⟨Z2325,Z5837,Z2325,Z2325⟩,⟨(R u121 Z2938 121),(R Z6993 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3311 u124 124),(R (R Z7394 u46 46) u64 64),(R u65 Z30 65)⟩,⟨Z899,(R (R Z4338 u27 27) u91 91),Z899,Z899⟩,⟨(R u68 Z1851 68),(R (R Z5460 u27 27) u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6178,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z228,Z3505,(R Z7617 u64 64),Z228⟩,⟨Z1105,(R Z4573 u106 106),Z1105,Z1105⟩,⟨Z2005,Z5560,Z2005,Z2005⟩,⟨(R Z2718 u124 124),Z6450,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R Z490 u106 106),Z3715,(R Z7778 u46 46),(R Z490 u106 106)⟩,⟨Z1291,(R (R Z5096 u27 27) u91 91),Z1291,Z1291⟩,⟨(R Z2159 u46 46),Z5736,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6698 u46 46) u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z699 78),Z3879,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z5339,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,⟨(R Z2395 u106 106),(R Z5861 u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 Z2954 57),Z7042,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R Z7443 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4362 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1888 53),(R (R (R Z5485 u27 27) u91 91) u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2613,Z6258,Z2613,Z2613⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3566,(R Z7666 u64 64),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1157 87),Z4635,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2033,(R Z5653 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2739 117),(R Z6517 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3759,(R Z7827 u46 46),(R u4 Z564 4)⟩,⟨Z1331,(R Z5135 u124 124),Z1331,Z1331⟩,⟨(R u107 Z2233 107),(R (R Z5765 u106 106) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2899,(R Z6792 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z742 79),Z4134,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1689 65),(R (R Z5379 u106 106) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2439 107),Z5982,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3072,(R Z7124 u46 46),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3413,(R (R Z7485 u46 46) u64 64),(R u68 Z160 68)⟩,⟨(R u68 Z1008 68),Z4484,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,(R (R Z5501 u27 27) u91 91),Z1937,Z1937⟩,⟨Z2666,Z6321,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3615,(R Z7695 u30 30),(R u4 Z353 4)⟩,⟨(R u87 Z1180 87),Z4674,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2062,Z5681,Z2062,Z2062⟩,⟨(R u53 Z2756 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3800,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5169 u124 124),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2264 u43 43),(R Z5785 u106 106),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z2919 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z758,(R (R Z4254 u27 27) u91 91),Z758,Z758⟩,⟨Z1744,Z5411,Z1744,Z1744⟩,⟨(R (R Z2480 u46 46) u64 64),Z6046,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7201 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3235 u64 64),(R Z7292 u64 64),(R u1 Z12 1)⟩,⟨Z859,Z4311,Z859,Z859⟩,⟨Z1818,(R (R Z5447 u27 27) u91 91),Z1818,Z1818⟩,⟨Z2501,(R Z6130 u30 30),Z2501,Z2501⟩⟩,⟨⟨(R u1 Z187 1),Z3477,(R Z7561 u46 46),(R u1 Z187 1)⟩,⟨(R u117 Z1067 117),Z4547,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z5536,Z1974,Z1974⟩,⟨Z2692,(R Z6398 u64 64),Z2692,Z2692⟩⟩,⟨⟨(R u65 Z422 65),Z3680,(R (R Z7753 u30 30) u64 64),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5076,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2102 57),(R Z5709 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),Z6666,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3859,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1532 78),(R (R Z5322 u27 27) u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2345,Z5843,Z2345,Z2345⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3315 u96 96) u124 124),Z7412,(R u65 Z34 65)⟩,⟨Z911,(R (R Z4345 u27 27) u91 91),Z911,Z911⟩,⟨(R u68 Z1859 68),(R (R (R Z5465 u27 27) u91 91) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z6202,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3527,Z7638,Z251⟩,⟨Z1115,(R (R Z4579 u106 106) u124 124),Z1115,Z1115⟩,⟨Z2011,Z5565,Z2011,Z2011⟩,⟨(R u53 Z2724 53),Z6466,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),Z3729,(R (R Z7793 u46 46) u64 64),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R Z1311 u30 30),(R (R Z5100 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u107 Z2217 107),(R Z5740 u124 124),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2859,(R Z6708 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z703 78),Z3883,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5359,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2409,(R Z5867 u124 124),Z2409,Z2409⟩,⟨(R u121 Z2979 121),Z7077,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,(R Z7460 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4367 u27 27) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),(R (R Z5489 u27 27) u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2622,Z6274,Z2622,Z2622⟩⟩,⟨⟨(R u79 Z322 79),Z3581,Z7675,(R u79 Z322 79)⟩,⟨(R u87 Z1162 87),Z4641,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2042,Z5659,Z2042,Z2042⟩,⟨(R u117 Z2743 117),(R Z6530 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3775,(R Z7836 u64 64),(R u68 Z580 68)⟩,⟨Z1336,Z5141,Z1336,Z1336⟩,⟨(R u107 Z2237 107),(R Z5770 u106 106),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2904,(R Z6828 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u79 Z746 79),(R Z4151 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1706,Z5393,Z1706,Z1706⟩,⟨(R u107 Z2444 107),Z5998,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R Z3077 u64 64),(R (R Z7136 u30 30) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3420,Z7504,(R u68 Z164 68)⟩,⟨(R u68 Z1015 68),(R Z4503 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1949 u46 46),(R (R Z5505 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2670,(R Z6333 u46 46),Z2670,Z2670⟩⟩,⟨⟨(R u68 Z367 68),Z3629,(R Z7704 u64 64),(R u68 Z367 68)⟩,⟨Z1195,Z4692,Z1195,Z1195⟩,⟨Z2067,Z5689,Z2067,Z2067⟩,⟨(R u53 Z2760 53),Z6606,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z3808,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5174,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u107 Z2275 107),Z5817,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u57 Z2926 57),(R Z6916 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4265,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1762 u106 106),(R Z5416 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2484,(R Z6062 u30 30),Z2484,Z2484⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z7227,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3259,(R Z7352 u64 64),(R u1 Z17 1)⟩,⟨Z875,(R (R Z4322 u27 27) u91 91),Z875,Z875⟩,⟨(R u4 Z1828 4),(R (R (R Z5451 u27 27) u91 91) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2505,Z6150,Z2505,Z2505⟩⟩,⟨⟨(R u65 Z206 65),Z3489,Z7567,(R u65 Z206 65)⟩,⟨Z1079,Z4552,Z1079,Z1079⟩,⟨Z1982,Z5541,Z1982,Z1982⟩,⟨Z2699,Z6418,Z2699,Z2699⟩⟩,⟨⟨Z450,Z3691,(R Z7760 u30 30),Z450⟩,⟨(R Z1256 u27 27),Z5084,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u121 Z2126 121),(R (R Z5714 u106 106) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2818 53),(R Z6672 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z691 78),Z3866,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1536 78),(R (R Z5326 u27 27) u91 91),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2378 78),(R Z5850 u124 124),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z2946,(R Z7023 u46 46),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3321,Z7429,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,(R (R Z4351 u27 27) u91 91),Z916,Z916⟩,⟨(R u68 Z1864 68),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2600,Z6226,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z268 78),Z3534,(R Z7645 u30 30),(R u78 Z268 78)⟩,⟨Z1119,(R Z4586 u106 106),Z1119,Z1119⟩,⟨Z2024,Z5571,Z2024,Z2024⟩,⟨(R u53 Z2728 53),Z6486,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3737,(R Z7807 u64 64),(R u4 Z548 4)⟩,⟨Z1317,Z5107,Z1317,Z1317⟩,⟨(R u107 Z2222 107),(R Z5747 u124 124),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z2881 u64 64),Z6725,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z734 79),(R Z3935 u106 106),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1623 32),Z5366,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2429,(R Z5872 u124 124),Z2429,Z2429⟩,⟨(R u57 Z3000 57),(R Z7091 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3380,Z7471,(R u4 Z146 4)⟩,⟨(R u4 Z986 4),(R Z4384 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),(R (R Z5493 u27 27) u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2639,(R Z6292 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3593,(R Z7682 u46 46),(R u4 Z339 4)⟩,⟨(R u87 Z1167 87),Z4648,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2047,(R Z5665 u106 106),Z2047,Z2047⟩,⟨(R u117 Z2748 117),(R Z6542 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3782,(R Z7842 u64 64),(R u68 Z589 68)⟩,⟨Z1340,(R Z5150 u106 106),Z1340,Z1340⟩,⟨(R u107 Z2241 107),(R (R Z5776 u106 106) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2908,(R Z6843 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u79 Z750 79),Z4160,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1720,Z5401,Z1720,Z1720⟩,⟨Z2454,(R Z6014 u46 46),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3427,Z7514,(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),Z4511,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5521,Z1954,Z1954⟩,⟨Z2674,(R Z6346 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z378 68),Z3637,(R Z7717 u64 64),(R u68 Z378 68)⟩,⟨(R u32 Z1202 32),Z4707,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨(R u117 Z2780 117),Z6622,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3827,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1461,Z5186,Z1461,Z1461⟩,⟨Z2310,Z5824,Z2310,Z2310⟩,⟨(R u121 Z2930 121),(R Z6945 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z797 78),Z4272,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1771,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1771,Z1771⟩,⟨Z2489,Z6082,Z2489,Z2489⟩,⟨Z3203,(R Z7247 u64 64),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3292,(R Z7376 u64 64),(R u65 Z24 65)⟩,⟨Z885,(R (R Z4328 u27 27) u91 91),Z885,Z885⟩,⟨(R u4 Z1836 4),(R (R Z5456 u27 27) u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3496,(R (R Z7593 u30 30) u46 46),(R u65 Z214 65)⟩,⟨(R Z1100 u30 30),(R Z4568 u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1995,(R Z5547 u106 106),Z1995,Z1995⟩,⟨(R Z2714 u124 124),(R Z6434 u46 46),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z464,Z3708,(R (R (R Z7765 u30 30) u46 46) u64 64),Z464⟩,⟨(R u121 Z1279 121),(R (R Z5091 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,(R Z5729 u124 124),Z2145,Z2145⟩,⟨(R u117 Z2835 117),(R Z6686 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z695 78),Z3875,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1546 78),Z5332,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2388,(R Z5857 u124 124),Z2388,Z2388⟩,⟨(R u57 Z2950 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3339,Z7435,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R (R Z4357 u27 27) u91 91) u124 124),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u53 Z1879 53),(R (R Z5481 u27 27) u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2608,Z6242,Z2608,Z2608⟩⟩,⟨⟨Z281,Z3553,(R (R Z7651 u30 30) u64 64),Z281⟩,⟨Z1125,Z4626,Z1125,Z1125⟩,⟨Z2028,Z5583,Z2028,Z2028⟩,⟨(R u53 Z2735 53),Z6502,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3750,(R Z7817 u64 64),(R u4 Z557 4)⟩,⟨Z1325,(R Z5128 u106 106),Z1325,Z1325⟩,⟨(R u107 Z2226 107),(R Z5751 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2892,(R Z6747 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4129 u27 27) u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5372,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z5966,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨(R u121 (R u107 Z3037 107) 121),(R Z7117 u64 64),(R u121 (R u107 Z3037 107) 121),(R u121 (R u107 Z3037 107) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3386,Z7476,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),Z4417,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R (R Z5497 u27 27) u91 91),Z1924,Z1924⟩,⟨Z2661,Z6306,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3608,(R Z7689 u30 30),(R u4 Z346 4)⟩,⟨(R u87 Z1176 87),Z4667,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2056,(R (R Z5669 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u117 Z2752 117),(R (R Z6556 u30 30) u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z599,Z3787,(R (R Z7850 u46 46) u64 64),Z599⟩,⟨(R u32 Z1407 32),(R (R Z5154 u106 106) u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2255,(R (R Z5780 u106 106) u124 124),Z2255,Z2255⟩,⟨(R u57 Z2914 57),(R Z6862 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z754 79),Z4184,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1734,(R Z5405 u124 124),Z1734,Z1734⟩,⟨Z2472,(R Z6028 u64 64),Z2472,Z2472⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3443,(R Z7526 u30 30),(R u68 Z172 68)⟩,⟨(R Z1044 u23 23),Z4524,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1963,Z5526,Z1963,Z1963⟩,⟨Z2679,Z6358,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),Z3647,(R Z7727 u46 46),(R u1 Z392 1)⟩,⟨(R u87 Z1212 87),Z4720,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2079,(R Z5699 u124 124),Z2079,Z2079⟩,⟨(R u117 Z2784 117),(R Z6638 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z679 78),Z3831,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1471 u30 30),Z5192,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2320 u46 46),(R Z5829 u124 124),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 Z2934 121),Z6979,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4283,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1789 u43 43),(R (R Z5426 u27 27) u91 91),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2493,(R Z6098 u64 64),Z2493,Z2493⟩,⟨Z3207,(R Z7264 u64 64),Z3207,Z3207⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3232 u64 64),(R Z7287 u46 46),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z4302 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R (R Z5443 u27 27) u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2498,Z6118,Z2498,Z2498⟩⟩,⟨⟨(R u1 Z180 1),Z3471,(R Z7551 u64 64),(R u1 Z180 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z4542 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1971,(R Z5532 u106 106),Z1971,Z1971⟩,⟨Z2689,Z6382,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z415 65),Z3675,(R (R Z7744 u30 30) u46 46),(R u65 Z415 65)⟩,⟨(R Z1234 u96 96),Z4732,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2089 57),(R Z5705 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2789 117),Z6654,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z684 78),Z3841,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1497,(R (R Z5319 u27 27) u91 91),Z1497,Z1497⟩,⟨Z2334,Z5838,Z2334,Z2334⟩,⟨(R u121 Z2939 121),(R Z6998 u30 30),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3312 u96 96) u124 124),(R Z7396 u64 64),(R u65 Z31 65)⟩,⟨Z901,(R (R Z4340 u27 27) u91 91),Z901,Z901⟩,⟨(R u68 Z1853 68),(R (R (R Z5461 u27 27) u91 91) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6182,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z244,Z3506,(R Z7622 u64 64),Z244⟩,⟨Z1110,(R Z4575 u106 106),Z1110,Z1110⟩,⟨Z2007,Z5562,Z2007,Z2007⟩,⟨(R u53 Z2721 53),(R Z6454 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z493,Z3725,(R Z7781 u64 64),Z493⟩,⟨Z1296,(R (R Z5097 u27 27) u91 91),Z1296,Z1296⟩,⟨(R Z2161 u46 46),Z5737,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u117 Z2846 117),(R (R Z6700 u46 46) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z700 78),Z3880,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5353 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2401,Z5864,Z2401,Z2401⟩,⟨(R u57 Z2955 57),(R Z7052 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,(R (R Z7449 u30 30) u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z4364 u27 27) u91 91),Z970,Z970⟩,⟨(R u53 Z1891 53),(R (R Z5486 u27 27) u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2618,Z6262,Z2618,Z2618⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3568,Z7670,(R u87 (R u79 Z315 79) 87)⟩,⟨(R u87 Z1158 87),Z4636,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2034,Z5655,Z2034,Z2034⟩,⟨(R u117 Z2740 117),(R Z6518 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3761,(R (R Z7829 u46 46) u64 64),(R u4 Z566 4)⟩,⟨Z1333,Z5136,Z1333,Z1333⟩,⟨(R u107 Z2234 107),(R Z5767 u106 106),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2901,Z6798,Z2901,Z2901⟩⟩,⟨⟨(R u79 Z743 79),Z4136,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1692 65),(R Z5380 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 (R u79 Z2440 79) 107),Z5986,(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨(R Z3073 u64 64),(R Z7127 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3415,(R Z7487 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1010 68),Z4496,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1943,(R (R Z5502 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2667,Z6322,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z361 68),Z3619,(R (R Z7696 u30 30) u64 64),(R u68 Z361 68)⟩,⟨(R u87 Z1181 87),Z4676,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2064,Z5683,Z2064,Z2064⟩,⟨(R u53 Z2757 53),Z6570,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z3801,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5170,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2266 u43 43),(R (R Z5786 u106 106) u124 124),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u57 Z2920 57),(R Z6882 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4256 u27 27) u91 91),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1750,(R Z5412 u124 124),Z1750,Z1750⟩,⟨Z2481,Z6050,Z2481,Z2481⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7214 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3237,(R Z7306 u64 64),(R u1 Z13 1)⟩,⟨Z864,Z4312,Z864,Z864⟩,⟨(R u4 Z1822 4),(R (R Z5448 u27 27) u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2502,Z6138,Z2502,Z2502⟩⟩,⟨⟨(R u1 Z192 1),Z3481,(R (R Z7563 u46 46) u64 64),(R u1 Z192 1)⟩,⟨(R u117 Z1069 117),Z4548,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z5538,Z1975,Z1975⟩,⟨Z2693,Z6402,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z424 65),Z3684,(R (R Z7755 u30 30) u46 46),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R Z5078 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5710 u106 106),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u53 Z2808 53),(R Z6669 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3860,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1533,(R (R Z5323 u27 27) u91 91),Z1533,Z1533⟩,⟨Z2346,Z5846,Z2346,Z2346⟩,⟨(R u121 Z2943 121),(R Z7015 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3316 u96 96) u124 124),Z7416,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R (R Z4346 u27 27) u91 91),Z913,Z913⟩,⟨(R u68 Z1860 68),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,Z6206,Z2581,Z2581⟩⟩,⟨⟨(R Z254 u14 14),Z3528,(R Z7639 u46 46),(R Z254 u14 14)⟩,⟨Z1116,(R (R Z4580 u106 106) u124 124),Z1116,Z1116⟩,⟨Z2012,Z5568,Z2012,Z2012⟩,⟨(R u53 Z2725 53),Z6470,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z3732,(R Z7795 u64 64),(R u107 (R u79 Z526 79) 107)⟩,⟨(R Z1313 u30 30),(R (R Z5101 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u107 Z2219 107),(R Z5744 u124 124),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2865,(R Z6710 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R u78 Z704 78),Z3884,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1611 32),Z5362,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2415,Z5868,Z2415,Z2415⟩,⟨(R u121 Z2981 121),(R Z7081 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7461,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4368 u27 27) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),(R (R Z5490 u27 27) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2623,(R Z6278 u46 46),Z2623,Z2623⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z3585,(R Z7677 u64 64),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u87 Z1163 87),Z4643,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2044,(R Z5660 u124 124),Z2044,Z2044⟩,⟨(R u117 Z2744 117),(R Z6531 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3776,(R Z7837 u46 46),(R u68 Z581 68)⟩,⟨Z1337,(R Z5145 u124 124),Z1337,Z1337⟩,⟨(R u107 Z2238 107),(R Z5773 u106 106),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2905,(R Z6829 u30 30),Z2905,Z2905⟩⟩,⟨⟨(R u79 Z747 79),(R Z4152 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6002,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,⟨(R Z3078 u64 64),(R Z7141 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3422,Z7510,(R u68 Z165 68)⟩,⟨(R u68 Z1016 68),(R Z4504 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1950 u46 46),(R (R (R Z5506 u27 27) u91 91) u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2671,(R Z6334 u46 46),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z372 68),Z3632,(R Z7708 u46 46),(R u68 Z372 68)⟩,⟨(R u32 Z1196 32),(R Z4699 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2068,(R Z5690 u124 124),Z2068,Z2068⟩,⟨(R u53 Z2761 53),Z6610,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3809,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5176,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2294 u106 106) u124 124),Z5821,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 Z2927 57),(R Z6931 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4266,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1763 u106 106),Z5417,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2485,Z6070,Z2485,Z2485⟩,⟨Z3197,(R Z7237 u64 64),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3260,(R (R Z7358 u30 30) u46 46),(R u1 Z18 1)⟩,⟨Z877,(R (R Z4324 u27 27) u91 91),Z877,Z877⟩,⟨(R u4 Z1831 4),(R (R Z5452 u27 27) u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2506,(R Z6154 u46 46),Z2506,Z2506⟩⟩,⟨⟨(R u65 Z207 65),Z3491,Z7576,(R u65 Z207 65)⟩,⟨Z1082,(R Z4560 u106 106),Z1082,Z1082⟩,⟨Z1984,(R Z5543 u106 106),Z1984,Z1984⟩,⟨Z2704,Z6422,Z2704,Z2704⟩⟩,⟨⟨Z456,Z3692,(R (R Z7762 u30 30) u64 64),Z456⟩,⟨(R u121 Z1268 121),Z5087,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z5715 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2820 53),(R Z6674 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z692 78),Z3868,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),Z5328,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2382,(R Z5854 u124 124),Z2382,Z2382⟩,⟨(R u57 Z2947 57),(R Z7026 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3323,(R Z7430 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R (R Z4352 u27 27) u91 91),Z917,Z917⟩,⟨Z1865,(R (R (R (R Z5470 u27 27) u91 91) u106 106) u124 124),Z1865,Z1865⟩,⟨Z2602,(R Z6232 u64 64),Z2602,Z2602⟩⟩,⟨⟨(R u78 Z269 78),Z3546,(R Z7646 u30 30),(R u78 Z269 78)⟩,⟨Z1121,(R Z4587 u106 106),Z1121,Z1121⟩,⟨Z2025,Z5573,Z2025,Z2025⟩,⟨(R u53 Z2729 53),(R Z6490 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3738,(R Z7811 u64 64),(R u4 Z551 4)⟩,⟨Z1319,(R Z5112 u124 124),Z1319,Z1319⟩,⟨(R u107 Z2223 107),Z5748,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z2883 u64 64),(R Z6730 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),Z3950,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5367,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u79 Z2431 79),Z5954,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R u57 Z3001 57),(R Z7094 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3382,Z7472,(R u4 Z147 4)⟩,⟨(R u4 Z987 4),Z4392,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R (R Z5494 u27 27) u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2648,Z6294,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z340 4),Z3594,(R (R Z7684 u46 46) u64 64),(R u4 Z340 4)⟩,⟨(R u87 Z1169 87),Z4651,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2052,(R Z5666 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2749 117),(R Z6546 u30 30),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3783,(R (R Z7845 u46 46) u64 64),(R u68 Z590 68)⟩,⟨Z1394,(R Z5151 u106 106),Z1394,Z1394⟩,⟨Z2242,(R Z5777 u106 106),Z2242,Z2242⟩,⟨Z2909,(R (R Z6847 u30 30) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u79 Z751 79),Z4175,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1723,Z5402,Z1723,Z1723⟩,⟨Z2459,Z6018,Z2459,Z2459⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7162 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3428,(R Z7518 u46 46),(R u68 Z169 68)⟩,⟨(R u53 Z1033 53),Z4512,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1955,(R Z5522 u106 106),Z1955,Z1955⟩,⟨Z2675,(R Z6348 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z379 68),Z3641,(R Z7722 u64 64),(R u68 Z379 68)⟩,⟨(R Z1205 u23 23),Z4708,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2076,(R Z5695 u124 124),Z2076,Z2076⟩,⟨(R u117 Z2781 117),(R Z6626 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3828,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1464,Z5189,Z1464,Z1464⟩,⟨(R Z2316 u46 46),(R Z5825 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u121 Z2931 121),(R Z6958 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z811,(R Z4275 u106 106),Z811,Z811⟩,⟨Z1777,(R (R Z5423 u27 27) u91 91),Z1777,Z1777⟩,⟨Z2490,(R Z6086 u46 46),Z2490,Z2490⟩,⟨Z3204,(R (R Z7253 u30 30) u46 46),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3293,(R Z7382 u64 64),(R u65 Z25 65)⟩,⟨Z887,(R (R (R Z4330 u27 27) u91 91) u106 106),Z887,Z887⟩,⟨(R u4 Z1837 4),(R (R Z5457 u27 27) u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6168 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3498,(R (R Z7596 u30 30) u64 64),(R u65 Z218 65)⟩,⟨(R Z1101 u30 30),(R Z4569 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1998,(R (R Z5548 u106 106) u124 124),Z1998,Z1998⟩,⟨Z2715,Z6442,Z2715,Z2715⟩⟩,⟨⟨(R Z466 u14 14),Z3710,(R (R Z7767 u30 30) u64 64),(R Z466 u14 14)⟩,⟨(R u121 Z1280 121),(R (R (R Z5092 u27 27) u91 91) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2151,Z5730,Z2151,Z2151⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6688 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z696 78),Z3876,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1548 u96 96),Z5334,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u78 Z2389 78),Z5858,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z2951 57),(R Z7035 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7439,Z88⟩,⟨(R (R Z943 u23 23) u27 27),(R (R (R Z4358 u27 27) u91 91) u124 124),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u53 Z1883 53),(R (R Z5482 u27 27) u91 91),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2609,Z6246,Z2609,Z2609⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3560,(R Z7656 u46 46),(R (R Z302 u15 15) u23 23)⟩,⟨Z1126,Z4628,Z1126,Z1126⟩,⟨Z2029,(R Z5584 u124 124),Z2029,Z2029⟩,⟨(R u53 Z2736 53),Z6506,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3756,(R Z7819 u46 46),(R u4 Z560 4)⟩,⟨Z1326,Z5130,Z1326,Z1326⟩,⟨(R u107 Z2228 107),Z5752,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2893,(R Z6763 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4130 u27 27) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1659,(R Z5375 u106 106),Z1659,Z1659⟩,⟨(R u79 Z2436 79),Z5970,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R Z7118 u30 30),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3388,(R Z7478 u64 64),(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),Z4419,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1925,(R (R Z5498 u27 27) u91 91),Z1925,Z1925⟩,⟨Z2662,(R Z6310 u30 30),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z347 4),Z3609,(R Z7691 u30 30),(R u4 Z347 4)⟩,⟨(R u87 Z1177 87),Z4668,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2058,(R Z5670 u106 106),Z2058,Z2058⟩,⟨Z2753,(R Z6558 u30 30),Z2753,Z2753⟩⟩,⟨⟨Z618,Z3789,(R (R Z7851 u46 46) u64 64),Z618⟩,⟨(R u32 Z1412 32),(R Z5155 u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2256,(R Z5781 u106 106),Z2256,Z2256⟩,⟨(R u57 Z2916 57),(R Z6868 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z755 79),Z4185,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1735,Z5407,Z1735,Z1735⟩,⟨(R (R Z2475 u46 46) u64 64),Z6030,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3445,(R (R Z7527 u30 30) u46 46),(R u68 Z173 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4528,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1964,Z5528,Z1964,Z1964⟩,⟨Z2680,(R Z6362 u30 30),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z395 1),Z3651,(R (R Z7729 u46 46) u64 64),(R u1 Z395 1)⟩,⟨(R u87 Z1215 87),(R Z4724 u124 124),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2080,Z5701,Z2080,Z2080⟩,⟨(R u117 Z2785 117),Z6642,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z680 78),Z3832,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1472 u30 30),(R (R Z5313 u27 27) u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2321,Z5831,Z2321,Z2321⟩,⟨(R u121 Z2935 121),(R Z6981 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4284,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R (R Z5427 u27 27) u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2494,(R Z6100 u64 64),Z2494,Z2494⟩,⟨Z3208,(R Z7271 u64 64),Z3208,Z3208⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39416 ok39416)
