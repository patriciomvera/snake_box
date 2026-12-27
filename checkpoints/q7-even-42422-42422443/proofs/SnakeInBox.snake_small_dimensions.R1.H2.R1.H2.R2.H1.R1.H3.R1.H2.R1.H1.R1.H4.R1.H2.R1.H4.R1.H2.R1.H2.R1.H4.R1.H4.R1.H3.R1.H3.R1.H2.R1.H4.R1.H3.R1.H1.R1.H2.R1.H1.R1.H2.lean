import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25657 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 12550758563) (lf 9372026947921477763116) (lf 12550758563) (lf 12550758563)) (node (lf 12396644407632368042000) (lf 127558583386172) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9445818464107210014896) (lf 1044957166320730172) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7379454317793767374980) (lf 1135002772669693998) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879686289) (lf 8855446081551400173658) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 8191237151226128269324) (lf 14564384969) (lf 14564384969)) (lf 68727329366109)) (node (node (lf 14161240211) (lf 1135026961791287386) (lf 14161240211) (lf 14161240211)) (node (lf 139650796044462) (lf 124807857881108) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690018337) (lf 8191210135125922136086) (lf 53332690018337) (lf 53332690018337)) (lf 3293461)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 1022421580024102948) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1153025969217847332) (lf 614443) (lf 614443)) (lf 3408215))) (node (node (node (lf 1335431) (lf 14362402902) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 9298167915131978907694) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761491) (lf 140752723673156) (lf 1761491) (lf 1761491)) (node (lf 2023603) (lf 8191345275000580702288) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 918836587625283642) (lf 1155085) (lf 1155085)) (node (lf 3422855189) (lf 9372081023002843512934) (lf 3422855189) (lf 3422855189)) (node (lf 122610379350227) (lf 990869989521588238) (lf 122610379350227) (lf 122610379350227)) (lf 115457101795695841518534718)) (node (node (lf 5972893719) (lf 138547525812324) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 124804636573718) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441489) (lf 8191183115727181119514) (lf 141302345441489) (lf 141302345441489)) (lf 3162407)) (node (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132458688525) (lf 1022435873809694758) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224444023323630321834) (lf 1153040263003439142) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3318163))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 1035947767908483126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14765719748) (lf 140754334384208) (lf 14765719748) (lf 14765719748)) (lf 7986667575)) (node (node (lf 783705509597364358) (lf 981896877879017548) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655849) (lf 1022435872064864268) (lf 3825655849) (lf 3825655849)) (node (lf 14832853197) (lf 140748628738068) (lf 14832853197) (lf 14832853197)) (lf 17249050865)) (node (node (lf 1270064574753816586) (lf 112161729380396) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12027664485213765386246) (lf 1022438072027676698) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 107598678076773038304280644) (lf 8560172043696106668064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565)) (node (node (lf 3288670247) (lf 16912449636) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301325) (lf 1022439173015715888) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 1153040263674527792) (lf 15906480301) (lf 15906480301)) (lf 3309929))) (node (node (node (lf 79791760605869320014184452) (lf 1080958477495304236) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8781505959233624260750) (lf 8855446063959214129210) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068439) (lf 140746883760140) (lf 135804653068439) (lf 135804653068439)) (lf 15638143161)) (node (node (lf 10805715085) (lf 117656670470230) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998013082) (lf 1022435872199081998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 69825498701911) (lf 140751984590868) (lf 69825498701911) (lf 69825498701911)) (lf 3293449)) (node (node (lf 14765211788) (lf 131953073193006) (lf 14765211788) (lf 14765211788)) (node (lf 5436416069) (lf 1022425977802244128) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 747687702123823140) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3547567)) (node (node (lf 12416589993) (lf 8855274919476792344620) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 124807320944700) (lf 14966988943) (lf 14966988943)) (node (lf 2089199) (lf 8191345261806441168952) (lf 2089199) (lf 2089199)) (lf 3473779)))) (node (node (node (node (lf 155655) (lf 8925921287) (lf 155655) (lf 155655)) (node (lf 33538393350181) (lf 95664222945326) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206733) (lf 1022431477373730878) (lf 15101206733) (lf 15101206733)) (node (lf 9445818463007429755056) (lf 1153035866567475262) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1812062219) (lf 112159112134710) (lf 1812062219) (lf 1812062219)) (node (lf 8855234388183685070992) (lf 9298239996915272777818) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777865) (lf 140747017977870) (lf 1777865) (lf 1777865)) (lf 14020088513050138345532)) (node (node (lf 47832447000599) (lf 123154228609120) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243169) (lf 124809334456340) (lf 12819243169) (lf 12819243169)) (node (lf 53332555735073) (lf 8117504223624242528278) (lf 53332555735073) (lf 53332555735073)) (lf 3227927)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 1022439172210409508) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 8560081975002093977638) (lf 2056429) (lf 2056429)) (lf 3227993))) (node (node (node (lf 1597579) (lf 15033475168) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907620) (lf 9298194936729743179822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698602707) (lf 1022438074980466758) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1153042465382170712) (lf 1859795) (lf 1859795))) (node (node (lf 11610988683) (lf 1008908580038639674) (lf 11610988683) (lf 11610988683)) (node (lf 4093943829) (lf 124803965157388) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029675162) (lf 1153035863346249742) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099734106302)) (node (node (lf 3825475609) (lf 1135033558995271782) (lf 3825475609) (lf 3825475609)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 8302034753247350751392) (lf 1153035864151556122) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3326247)) (node (node (lf 88859811120682653817520134) (lf 14630551642) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 1044959919260631078) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194637) (lf 8191183127821809025072) (lf 7584194637) (lf 7584194637)) (lf 3490145))) (node (node (node (lf 319495) (lf 17046683655) (lf 319495) (lf 319495)) (node (lf 105015240155303) (lf 139646433263670) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232775720983) (lf 140752723837016) (lf 52232775720983) (lf 52232775720983)) (lf 17114783975)) (node (node (lf 3288473615) (lf 112159112331340) (lf 3288473615) (lf 3288473615)) (node (lf 1515673) (lf 140752723214348) (lf 1515673) (lf 1515673)) (node (lf 14832853197) (lf 936849882931986452) (lf 14832853197) (lf 14832853197)) (lf 2105569)) (node (node (lf 14698111123) (lf 11543543852) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504384708614) (lf 1022407286104293408) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 108203214782563847118798918) (lf 1153030366995988512) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473719)) (node (node (lf 3825541157) (lf 139653412798566) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 140754334122032) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523751535) (lf 936849882932019256) (lf 8523751535) (lf 8523751535)) (lf 3441003))) (node (node (node (lf 1384583) (lf 95666437537838) (lf 1384583) (lf 1384583)) (node (lf 11215841098488869093392) (lf 9298239979323086733370) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 8191093036038052151308) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 135255501242552)) (node (node (lf 14027071633) (lf 1135024762768031830) (lf 14027071633) (lf 14027071633)) (node (lf 8389107771) (lf 140752723230734) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862875) (lf 140752387293204) (lf 140202833862875) (lf 140202833862875)) (lf 3244301)) (node (node (lf 1297089471455625232) (lf 13690830902) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047094345) (lf 1130522264463933472) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 8117360116132747804708) (lf 15638257833) (lf 15638257833)) (lf 3260741)) (node (node (lf 1400875) (lf 8265105209906579554348) (lf 1400875) (lf 1400875)) (node (lf 16040845511) (lf 108858295500860) (lf 16040845511) (lf 16040845511)) (node (lf 62129722499121) (lf 1153049060304551992) (lf 62129722499121) (lf 62129722499121)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 11678048302) (lf 286739) (lf 286739)) (node (lf 33538124849165) (lf 9371864819434403758126) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079633) (lf 1130524465500487742) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 1153035867104346182) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 8926298166) (lf 11476770955) (lf 11476770955)) (node (lf 417811) (lf 9298194964217533874272) (lf 417811) (lf 417811)) (node (lf 52233044189211) (lf 1153009475066789902) (lf 52233044189211) (lf 52233044189211)) (lf 140754468946140)) (node (node (lf 118207768879251) (lf 1135030259721961477) (lf 118207768879251) (lf 118207768879251)) (node (lf 17248493745) (lf 17181728788) (lf 17248493745) (lf 17248493745)) (node (lf 12986944728738600452128) (lf 1153042460952985622) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162395)) (node (node (lf 6778331173) (lf 123158993305676) (lf 6778331173) (lf 6778331173)) (node (lf 1663115) (lf 1022413883576811558) (lf 1663115) (lf 1663115)) (node (lf 2056431) (lf 882796790993616934) (lf 2056431) (lf 2056431)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1106020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693858444) (lf 1144016568389681206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 140754334302278) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 1153049062854688862) (lf 8389566565) (lf 8389566565))) (node (node (lf 13758505101) (lf 1035930177937129530) (lf 13758505101) (lf 13758505101)) (node (lf 34638441930775) (lf 1022407284762116108) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810525) (lf 999881586956746772) (lf 1810525) (lf 1810525)) (lf 141304359002353)) (node (node (lf 12416393367) (lf 1135039056553410672) (lf 12416393367) (lf 12416393367)) (node (lf 11953832472922519257092) (lf 140754333909014) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 7674638256163890004000) (lf 827491) (lf 827491)) (lf 3408175)) (node (node (lf 127005338443943) (lf 139652607492186) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114947084) (lf 1022418282294476848) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 999895880608219184) (lf 7315693613) (lf 7315693613)) (lf 3539301))) (node (node (node (lf 1368199) (lf 837764097616855084) (lf 1368199) (lf 1368199)) (node (lf 131403519221903) (lf 1144046255204073526) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151174) (lf 140754334482524) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249001689)) (node (node (lf 5435957261) (lf 1080976069681348684) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665770) (lf 1022405085873045518) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 122052099407892) (lf 15101305037) (lf 15101305037)) (lf 3416479)) (node (node (lf 981886983751221386) (lf 11677384750) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 127008023044291) (lf 1022418281220735008) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108608413863) (lf 1153035864554209312) (lf 128108608413863) (lf 128108608413863)) (lf 3309881)) (node (node (lf 7046897705) (lf 783720896786710572) (lf 7046897705) (lf 7046897705)) (node (lf 8707854107422429315212) (lf 1022425979412856888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735087) (lf 1153025970560024632) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 1384581) (lf 963865986695086126) (lf 1384581) (lf 1384581)) (node (lf 11879702701) (lf 8265123241897275113548) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 8117360102938608271372) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 1543675923) (lf 1008926172358901850) (lf 1543675923) (lf 1543675923)) (node (lf 34638576148527) (lf 137999446966292) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114587355) (lf 738672806287671318) (lf 17114587355) (lf 17114587355)) (lf 3244303)) (node (node (lf 1297089471455625232) (lf 819254) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270279) (lf 1044959918857977888) (lf 14564270279) (lf 14564270279)) (node (lf 909421) (lf 7674674287159932289060) (lf 909421) (lf 909421)) (lf 3260743)) (node (node (lf 3154468875) (lf 9298140892434703007788) (lf 3154468875) (lf 3154468875)) (node (lf 999913480043151502) (lf 138002668585020) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577312605488510795824) (lf 140750776483900) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12483354682) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 9371909855430677545006) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 140754334236734) (lf 132506252353681) (lf 132506252353681)) (node (lf 111830139851395718072385586) (lf 1153049061244076102) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13624270987) (lf 138547391594550) (lf 13624270987) (lf 13624270987)) (node (lf 102266595197074) (lf 1144040757645852772) (lf 102266595197074) (lf 102266595197074)) (node (lf 104576584825608357357961242) (lf 7674638246268285353998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 14093884496544902529118)) (node (node (lf 117657878806662) (lf 126452763508836) (lf 117657878806662) (lf 117657878806662)) (node (lf 140750240546992) (lf 1022408384944848918) (lf 140750240546992) (lf 140750240546992)) (node (lf 123710025179297) (lf 1153009475872096282) (lf 123710025179297) (lf 123710025179297)) (lf 3211553)) (node (node (lf 94569074278532) (lf 139651667968076) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1022421580158320678) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 1153025969352065062) (lf 1859755) (lf 1859755)) (lf 3490139))) (node (node (node (lf 303109) (lf 16107217008) (lf 303109) (lf 303109)) (node (lf 26941189316623) (lf 1080981565829988406) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776290500) (lf 1022439175163199568) (lf 120960776290500) (lf 120960776290500)) (lf 8523800663)) (node (node (lf 1215980696489771014) (lf 1144016568860000314) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 93696104730989123407855654) (lf 76972458213388) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 140748226035732) (lf 68725987057741) (lf 68725987057741)) (lf 2105599)) (node (node (lf 14564139161) (lf 1144052852877934716) (lf 14564139161) (lf 14564139161)) (node (lf 13758931139) (lf 1022431474957811738) (lf 13758931139) (lf 13758931139)) (node (lf 1892579) (lf 972865486348320800) (lf 1892579) (lf 1892579)) (lf 3211569)) (node (node (lf 1035923583082487942) (lf 138553498501216) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713566560397) (lf 1022431476434206768) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 1153029268558086192) (lf 16175177933) (lf 16175177933)) (lf 3539303))) (node (node (node (lf 335889) (lf 1008900883457245228) (lf 335889) (lf 335889)) (node (lf 8781505959783715651750) (lf 8855401027962940342330) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311441649815) (lf 140753059471464) (lf 119311441649815) (lf 119311441649815)) (lf 16577667257)) (node (node (lf 9731956877) (lf 981902375437156438) (lf 9731956877) (lf 9731956877)) (node (lf 105015911276699) (lf 1022418280012775438) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980353229) (lf 999906875724562452) (lf 16980353229) (lf 16980353229)) (lf 3178761)) (node (node (lf 14832377997) (lf 119858445107246) (lf 14832377997) (lf 14832377997)) (node (lf 4899528773) (lf 137999447195680) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 8191345248612301635616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 15637749927) (lf 1144008871808253996) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 1130525564609478712) (lf 14966988999) (lf 14966988999)) (node (lf 16175194287) (lf 8117504242315940200504) (lf 16175194287) (lf 16175194287)) (lf 3482023))) (node (node (node (lf 1646737) (lf 1035923580733145134) (lf 1646737) (lf 1646737)) (node (lf 11879702673) (lf 9298140915524447191126) (lf 11879702673) (lf 11879702673)) (node (lf 1549291054346862616) (lf 1153022669072302092) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 2089211)) (node (node (lf 10403111059) (lf 1035947770123173978) (lf 10403111059) (lf 10403111059)) (node (lf 1432179320012849198) (lf 124806918242324) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 53332690051161) (lf 8191183113528157863958) (lf 53332690051161) (lf 53332690051161)) (lf 3178773)) (node (node (lf 15100813457) (lf 17046683702) (lf 15100813457) (lf 15100813457)) (node (lf 15638012101) (lf 1022408385884373028) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 936838887815741476) (lf 909387) (lf 909387)) (lf 3457357)) (node (node (lf 12550774955) (lf 9371954890327439704108) (lf 12550774955) (lf 12550774955)) (node (lf 1071978770662473870) (lf 120952923586620) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 141303419314385) (lf 999917870841004092) (lf 141303419314385) (lf 141303419314385)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 12550758539) (lf 9372080991117006307372) (lf 12550758539) (lf 12550758539)) (node (lf 12396716465226405969936) (lf 17180680252) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8892402629997261095088) (lf 140752387293244) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1138699) (lf 1144009971790233646) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 9298167939321234718810) (lf 16174686381) (lf 16174686381)) (node (lf 14564384921) (lf 1153029266142167052) (lf 14564384921) (lf 14564384921)) (lf 14020088513050675347548)) (node (node (lf 945853788618670227) (lf 1135026961187028999) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819308721) (lf 124808529051668) (lf 12819308721) (lf 12819308721)) (node (lf 53332689952801) (lf 1153025968278323222) (lf 53332689952801) (lf 53332689952801)) (lf 3326229)) (node (node (lf 11208532131) (lf 12483067962) (lf 11208532131) (lf 11208532131)) (node (lf 6107537483) (lf 1022424878559035428) (lf 6107537483) (lf 6107537483)) (node (lf 109412288176133264657432618) (lf 8191237164420267802660) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599))) (node (node (node (lf 1597575) (lf 14630821978) (lf 1597575) (lf 1597575)) (node (lf 130304007577741) (lf 9371954891426951331886) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 140754334285892) (lf 1794259) (lf 1794259)) (node (lf 2056419) (lf 1153042464845299792) (lf 2056419) (lf 2056419))) (node (node (lf 9887652990688889487364) (lf 963872583764852794) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094107685) (lf 9372081028500401651824) (lf 4094107685) (lf 4094107685)) (node (lf 122610379350171) (lf 140747018305550) (lf 122610379350171) (lf 122610379350171)) (lf 141304358756543)) (node (node (lf 2214797333) (lf 139646903238756) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 1022425977131155478) (lf 5033746499) (lf 5033746499)) (node (lf 123709622460577) (lf 1153022670011826202) (lf 123709622460577) (lf 123709622460577)) (lf 3227943)) (node (node (lf 56628540203047) (lf 138552827412566) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 1022438072832983078) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 8191345251910836518950) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 1105927) (lf 16912449543) (lf 1105927) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 1135026961187029046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1022439175700070488) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 1187857) (lf 981896878013235276) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 1022438071088152588) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 999895880608120852) (lf 16980353243) (lf 16980353243)) (lf 17249050849)) (node (node (lf 1270064576834265106) (lf 117659287601196) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12027736542807803314182) (lf 1022439171539320858) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678076773038304280612) (lf 7674737335355692335136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717)) (node (node (lf 3825541159) (lf 17046683748) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 1130525564072607792) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 1153042462697816112) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3342697))) (node (node (node (lf 1106053) (lf 1135001673023848492) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 9298167921729048674362) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 1153003977374351372) (lf 135804116066455) (lf 135804116066455)) (lf 140753999036632)) (node (node (lf 11879456909) (lf 1035945570965700694) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 1022438071222370318) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364451415) (lf 999920069864292372) (lf 69825364451415) (lf 69825364451415)) (lf 3326217)) (node (node (lf 14765260940) (lf 138550143057966) (lf 14765260940) (lf 14765260940)) (node (lf 5973286981) (lf 1022431475360464928) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 1153012775078117412) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3178821)) (node (node (lf 15637815465) (lf 9371783753541599313964) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 138001460478012) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 1153042463234687032) (lf 17114718383) (lf 17114718383)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 11543814188) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1135002771930923054) (lf 26941055082509) (lf 26941055082509)) (node (lf 16174948557) (lf 1130517868430622782) (lf 16174948557) (lf 16174948557)) (node (lf 974965) (lf 1153043563148984382) (lf 974965) (lf 974965))) (node (node (lf 5033287691) (lf 117656670355510) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 9372081016405773746266) (lf 1466419) (lf 1466419)) (node (lf 1777817) (lf 1153003977508569102) (lf 1777817) (lf 1777817)) (lf 114852565098911132447113276)) (node (node (lf 10256632912558071889926) (lf 123154362826848) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17248542897) (lf 124809468690452) (lf 17248542897) (lf 17248542897)) (node (lf 53332287299617) (lf 1153035863883120662) (lf 53332287299617) (lf 53332287299617)) (lf 3277079)) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (node (lf 13758980235) (lf 1044959919126413348) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 1153018272770555942) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 1335443) (lf 15033171975) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 9371981913024715604014) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 1022439174492110918) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1153043564893814872) (lf 1859763) (lf 1859763))) (node (node (lf 13758472331) (lf 102263507681338) (lf 13758472331) (lf 13758472331)) (node (lf 11363716799950966112292) (lf 1022399588180606988) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9224371956933029609626) (lf 8191345238716696985614) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445881521099733975230)) (node (node (lf 5972959257) (lf 1144040758115811430) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1022438071759241238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191840) (lf 1153040262198132762) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375405)) (node (node (lf 88859811120685952419553286) (lf 126458467762266) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 140748629237798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194605) (lf 8560118009296671146032) (lf 7584194605) (lf 7584194605)) (lf 3375461))) (node (node (node (lf 581639) (lf 17046757502) (lf 581639) (lf 581639)) (node (lf 97318524477583) (lf 1135033558256894006) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 140754334449752) (lf 48934106488855) (lf 48934106488855)) (lf 17114783959)) (node (node (lf 5435957263) (lf 112159246549068) (lf 5435957263) (lf 5435957263)) (node (lf 1531963) (lf 140754333827084) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 999900278654697492) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 12550627467) (lf 131952938975276) (lf 12550627467) (lf 12550627467)) (node (lf 14430052551) (lf 1022408385615937568) (lf 14430052551) (lf 14430052551)) (node (lf 108203214782563847118798886) (lf 7969930276531855818784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178809)) (node (node (lf 7046766629) (lf 138554572243056) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 101161714024504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584210991) (lf 999900278654730296) (lf 7584210991) (lf 7584210991)) (lf 3457387))) (node (node (node (lf 1646727) (lf 95666571755566) (lf 1646727) (lf 1646727)) (node (lf 11216124826914795094032) (lf 9372026955618059157562) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 1153011673955860492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140753059381432)) (node (node (lf 14027202705) (lf 1135024762902249558) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 140754333843470) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321431) (lf 140753058463764) (lf 15101321431) (lf 15101321431)) (lf 3260685)) (node (node (lf 158336117121048) (lf 14362001462) (lf 158336117121048) (lf 158336117121048)) (node (lf 7047159881) (lf 1130524463487221792) (lf 7047159881) (lf 7047159881)) (node (lf 16175145161) (lf 8191147092427720228900) (lf 16175145161) (lf 16175145161)) (lf 3342661)) (node (node (lf 3154485291) (lf 9371909854331165917228) (lf 3154485291) (lf 3154485291)) (node (lf 14966907023) (lf 124807857881148) (lf 14966907023) (lf 14966907023)) (node (lf 62129454063665) (lf 999903577189630012) (lf 62129454063665) (lf 62129454063665)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 1089590) (lf 548883) (lf 548883)) (node (lf 90673421238059478307651620) (lf 8043744282121173909550) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101206673) (lf 1130525565012131902) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 1153040265150922822) (lf 974899) (lf 974899))) (node (node (lf 13624254603) (lf 126452763508790) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 9371981940512506298464) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 8191093037137563779086) (lf 51133398278171) (lf 51133398278171)) (lf 139105000063196)) (node (node (lf 83573018345606) (lf 1135030260326170720) (lf 83573018345606) (lf 83573018345606)) (node (lf 17248493729) (lf 17181925396) (lf 17248493729) (lf 17248493729)) (node (lf 12986944728738332016672) (lf 8560289131788860375062) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195163)) (node (node (lf 6778363941) (lf 13691027532) (lf 6778363941) (lf 6778363941)) (node (lf 14698504387) (lf 1022418281623388198) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 990883183661121574) (lf 1958091) (lf 1958091)) (lf 3391835))) (node (node (node (lf 1089541) (lf 15436128358) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 963882476215304246) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 1022435876628267088) (lf 14832836819) (lf 14832836819)) (lf 1024117)) (node (node (lf 13758734477) (lf 1080966174076698682) (lf 13758734477) (lf 13758734477)) (node (lf 31339772698647) (lf 1022408384273760268) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332555817037) (lf 140747554865172) (lf 53332555817037) (lf 53332555817037)) (lf 17249067261)) (node (node (lf 14563877015) (lf 1144046255673950320) (lf 14563877015) (lf 14563877015)) (node (lf 11953940559313576148996) (lf 1022413882771505178) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843875) (lf 1153018272367902752) (lf 843875) (lf 843875)) (lf 3457327)) (node (node (lf 783718705347707014) (lf 15033204832) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100344827939109294114897932) (lf 96763667513392) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389501005) (lf 140749300006960) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 1630343) (lf 918828890909671468) (lf 1630343) (lf 1630343)) (node (lf 105015105904783) (lf 1144052852273938486) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038389123694614) (lf 1044959923018727518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001657)) (node (node (lf 3288604689) (lf 1135019265209892940) (lf 3288604689) (lf 3288604689)) (node (lf 94905178124558541550665754) (lf 1022407284896333838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 17180360724) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 10805797005) (lf 102266258800686) (lf 10805797005) (lf 10805797005)) (node (lf 15503909063) (lf 1130504672277626912) (lf 15503909063) (lf 15503909063)) (node (lf 135805189808295) (lf 8117540257918819696672) (lf 135805189808295) (lf 135805189808295)) (lf 3359035)) (node (node (lf 11342766245) (lf 8043564137036567134252) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898083468) (lf 1022431476971077688) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194343) (lf 8191237175415384080440) (lf 16175194343) (lf 16175194343)) (lf 3375473))) (node (node (node (lf 1646725) (lf 963865986829303854) (lf 1646725) (lf 1646725)) (node (lf 97318524526737) (lf 981896875664425036) (lf 97318524526737) (lf 97318524526737)) (node (lf 53332287348809) (lf 8191147079233580695564) (lf 53332287348809) (lf 53332287348809)) (lf 1007707)) (node (node (lf 1812111379) (lf 119855693725786) (lf 1812111379) (lf 1812111379)) (node (lf 69823216705591) (lf 124805575901204) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587351) (lf 8191093041535610290198) (lf 17114587351) (lf 17114587351)) (lf 3260687)) (node (node (lf 1319065) (lf 15435874358) (lf 1319065) (lf 1319065)) (node (lf 15638012103) (lf 1130531060557086752) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 8560118002699601379364) (lf 893003) (lf 893003)) (lf 3293511)) (node (node (lf 3959775243) (lf 9371927868729675431980) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074081079438) (lf 118753900298300) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192074449) (lf 972891874627551292) (lf 132507192074449) (lf 132507192074449)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 13691297868) (lf 1335429) (lf 1335429)) (node (lf 97318390292621) (lf 8265123225404600696878) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609772716176) (lf 1022425980218163268) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056439) (lf 8117540284307098763344) (lf 2056439) (lf 2056439))) (node (node (lf 11476885643) (lf 139646903238710) (lf 11476885643) (lf 11476885643)) (node (lf 3825623077) (lf 1144046255204073572) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608357357895706) (lf 1153018271159943182) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 14093884496544902529086)) (node (node (lf 1677910037) (lf 126452897726564) (lf 1677910037) (lf 1677910037)) (node (lf 140750240546976) (lf 1022413882503069718) (lf 140750240546976) (lf 140750240546976)) (node (lf 123710025113761) (lf 738675005310926874) (lf 123710025113761) (lf 123710025113761)) (lf 3244321)) (node (node (lf 94569275629700) (lf 119861129461846) (lf 94569275629700) (lf 94569275629700)) (node (lf 44535388921869) (lf 1022424878693253158) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 1153030367398641702) (lf 2056395) (lf 2056395)) (lf 3539291))) (node (node (node (lf 565253) (lf 16107044871) (lf 565253) (lf 565253)) (node (lf 34637904994319) (lf 1135024762163740726) (lf 34637904994319) (lf 34637904994319)) (node (lf 14765719762) (lf 1130525566220091472) (lf 14765719762) (lf 14765719762)) (lf 8523800631)) (node (node (lf 9961448974183116652550) (lf 1144016568389681159) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407855638) (lf 1022425976460066828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927564) (lf 936838887815544852) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 17249067249)) (node (node (lf 972878685320454294) (lf 95669054717996) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13758963909) (lf 1130517866014703642) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 999887084515196960) (lf 1859779) (lf 1859779)) (lf 3260721)) (node (node (lf 1035923583015338118) (lf 139653010145376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1130517867491098672) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 1153030368069730352) (lf 16175177901) (lf 16175177901)) (lf 3178857))) (node (node (node (lf 598033) (lf 94566926286892) (lf 598033) (lf 598033)) (node (lf 8781442908838841073806) (lf 8265123232001670463546) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415255) (lf 140754334580840) (lf 135804250415255) (lf 135804250415255)) (lf 17248887001)) (node (node (lf 10805715087) (lf 981902375571374166) (lf 10805715087) (lf 10805715087)) (node (lf 105015911211163) (lf 78071969841166) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826911) (lf 140750642249748) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 10738679948) (lf 123156980039726) (lf 10738679948) (lf 10738679948)) (node (lf 5436416071) (lf 1022421579755667488) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1153042461624074272) (lf 1908841) (lf 1908841)) (lf 3522875)) (node (node (lf 11879653541) (lf 8043618180232095678508) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 1044959920468590648) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 8191291218610912624696) (lf 17114718439) (lf 17114718439)) (lf 3359091))) (node (node (node (lf 1384601) (lf 1035923580867362862) (lf 1384601) (lf 1384601)) (node (lf 16174686383) (lf 9298167937122211463254) (lf 16174686383) (lf 16174686383)) (node (lf 15101272279) (lf 999876089398919180) (lf 15101272279) (lf 15101272279)) (lf 2056411)) (node (node (lf 12013723795) (lf 1080983766262743130) (lf 12013723795) (lf 12013723795)) (node (lf 12819325103) (lf 6644269076) (lf 12819325103) (lf 12819325103)) (node (lf 53332690051153) (lf 1153022669743390742) (lf 53332690051153) (lf 53332690051153)) (lf 3195157)) (node (node (lf 1843361) (lf 112162668904506) (lf 1843361) (lf 1843361)) (node (lf 14564335817) (lf 1022418281489170468) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 990882084149493796) (lf 909355) (lf 909355)) (lf 3211601)) (node (node (lf 11745452195) (lf 1144008871808630828) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 122052435230780) (lf 1712209) (lf 1712209)) (node (lf 132506789224625) (lf 140751984590908) (lf 132506789224625) (lf 132506789224625)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 963865983540707374) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716473473078722576) (lf 17181728828) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107209818288) (lf 140753058463804) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1006739467) (lf 1144009971924451374) (lf 1006739467) (lf 1006739467)) (node (lf 16174686377) (lf 1135026961187111002) (lf 16174686377) (lf 16174686377)) (node (lf 1843417) (lf 1153042460281896972) (lf 1843417) (lf 1843417)) (lf 14020088513050675347516)) (node (node (lf 1243006692703223812) (lf 1135026961925505114) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12819308705) (lf 138002668584980) (lf 12819308705) (lf 12819308705)) (node (lf 53332555800657) (lf 8191237156723686408214) (lf 53332555800657) (lf 53332555800657)) (lf 3162391)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (node (lf 1679563) (lf 1022425978070679588) (lf 1679563) (lf 1679563)) (node (lf 1958125) (lf 8191345250811324891172) (lf 1958125) (lf 1958125)) (lf 3178841))) (node (node (node (lf 1204363) (lf 14630469639) (lf 1204363) (lf 1204363)) (node (lf 130303739076749) (lf 1135002771931299886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1022431477910601798) (lf 1728707) (lf 1728707)) (node (lf 2056403) (lf 1153043564356943952) (lf 2056403) (lf 2056403))) (node (node (lf 9887797105876965343236) (lf 981886982274367546) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4094107669) (lf 16845135932) (lf 4094107669) (lf 4094107669)) (node (lf 122610245066907) (lf 1153030365788028942) (lf 122610245066907) (lf 122610245066907)) (lf 140203773386943)) (node (node (lf 3825410069) (lf 139647037456484) (lf 3825410069) (lf 3825410069)) (node (lf 13356277955) (lf 1022431474689376278) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 140747823611930) (lf 141302345375905) (lf 141302345375905)) (lf 3260711)) (node (node (lf 88858040197222780681601030) (lf 139652339056726) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 1022439172344627238) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 1153042462026727462) (lf 7584194661) (lf 7584194661)) (lf 3408225))) (node (node (node (lf 122887) (lf 16912539772) (lf 122887) (lf 122887)) (node (lf 97318524510375) (lf 1144034160575987766) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106587207) (lf 1130525566756962392) (lf 48934106587207) (lf 48934106587207)) (lf 2023655)) (node (node (lf 1140973581) (lf 1008918475643289676) (lf 1140973581) (lf 1140973581)) (node (lf 1405154423445192728) (lf 1022439170599796748) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1810651) (lf 140749299908628) (lf 1810651) (lf 1810651)) (lf 17248952545)) (node (node (lf 1270064576834265098) (lf 119858310889516) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 98531217821732469624815622) (lf 1130525562596212762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 107598678076771388835266596) (lf 7969885240535582031904) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408183)) (node (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (node (lf 121509793800333) (lf 1044959919931719728) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1153043562209460272) (lf 1957999) (lf 1957999)) (lf 3359083))) (node (node (node (lf 1187975) (lf 1144008872278605868) (lf 1187975) (lf 1187975)) (node (lf 26941189365777) (lf 9371954898024021098554) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571270) (lf 1153006176397639692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753999036600)) (node (node (lf 14026940557) (lf 1035945571099918422) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 1022439170734014478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145255452762) (lf 140752253059092) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3178765)) (node (node (lf 1318945) (lf 139649654702126) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 1130517866417356832) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 6789194542823244169252) (lf 16175145191) (lf 16175145191)) (lf 3195205)) (node (node (lf 15637881001) (lf 9298077842039919706156) (lf 15637881001) (lf 15637881001)) (node (lf 14966939847) (lf 107758783856700) (lf 14966939847) (lf 14966939847)) (node (lf 1958063) (lf 8560289150480558047288) (lf 1958063) (lf 1958063)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 1144009971319881774) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101206729) (lf 1022435875420307518) (lf 15101206729) (lf 15101206729)) (node (lf 958547) (lf 1153049060707205182) (lf 958547) (lf 958547))) (node (node (lf 9597722763) (lf 119855693643830) (lf 9597722763) (lf 9597722763)) (node (lf 450611) (lf 1144037459110953056) (lf 450611) (lf 450611)) (node (lf 15101272265) (lf 6493974567954688507918) (lf 15101272265) (lf 15101272265)) (lf 1153060609606910172)) (node (node (lf 10256777027746147745798) (lf 1035951068523839584) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17248542881) (lf 138003608223764) (lf 17248542881) (lf 17248542881)) (node (lf 12986944728738600517712) (lf 1153040261929697302) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293463)) (node (node (lf 8338730055520019054755) (lf 117661435084876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 140752723410980) (lf 1663171) (lf 1663171)) (node (lf 1941675) (lf 8560118003799113007142) (lf 1941675) (lf 1941675)) (lf 3293529))) (node (node (node (lf 1597587) (lf 15033491552) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 9372026949020989390894) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14430134419) (lf 1044959921408114758) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 1153049062452035672) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835723) (lf 102263641899066) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950563344404) (lf 1022401787203895308) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 9224362949183415074970) (lf 1153042460416114702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445881521099197104318)) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 1022439171270885398) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1153049058291286042) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3457325)) (node (node (lf 96218610196643) (lf 131956025983066) (lf 96218610196643) (lf 96218610196643)) (node (lf 100344237589254090412032012) (lf 140752723427366) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389501029) (lf 1153022671488221232) (lf 8389501029) (lf 8389501029)) (lf 3424613))) (node (node (node (lf 1171591) (lf 783720902088310828) (lf 1171591) (lf 1171591)) (node (lf 131403519221927) (lf 1144040757645852726) (lf 131403519221927) (lf 131403519221927)) (node (lf 47834326425623) (lf 1130525567025397852) (lf 47834326425623) (lf 47834326425623)) (lf 16577781975)) (node (node (lf 2214731789) (lf 1035940073407561804) (lf 2214731789) (lf 2214731789)) (node (lf 34638710399003) (lf 124804099375118) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980386013) (lf 140749836845076) (lf 16980386013) (lf 16980386013)) (lf 3195139)) (node (node (lf 14698111115) (lf 138550008840236) (lf 14698111115) (lf 14698111115)) (node (lf 14430036163) (lf 1022413883174158368) (lf 14430036163) (lf 14430036163)) (node (lf 108203214782563297027211302) (lf 8117504229121800667168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211577)) (node (node (lf 3825606697) (lf 139654083887216) (lf 3825606697) (lf 3825606697)) (node (lf 8707800064226900869260) (lf 124806918275128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 140749836877880) (lf 8523735143) (lf 8523735143)) (lf 3506539))) (node (node (node (lf 1187973) (lf 837765197128482862) (lf 1187973) (lf 1187973)) (node (lf 11216124826914660876304) (lf 9372080998813587701818) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061472918) (lf 747674507984289804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 1144031962022789206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107757) (lf 124804636262420) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 1153006177068728342) (lf 17114603743) (lf 17114603743)) (lf 3162383)) (node (node (lf 158336117121040) (lf 14630469686) (lf 158336117121040) (lf 158336117121040)) (node (lf 13490512069) (lf 1022439171941974048) (lf 13490512069) (lf 13490512069)) (node (lf 16175145129) (lf 8560081973902582349860) (lf 16175145129) (lf 16175145129)) (lf 3162439)) (node (node (lf 3959791659) (lf 8265123224305089069100) (lf 3959791659) (lf 3959791659)) (node (lf 16040845455) (lf 114355853721660) (lf 16040845455) (lf 16040845455)) (node (lf 13577312605488510992464) (lf 140750239547452) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105974) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 8265105211006091182126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16174948497) (lf 1044959920871243838) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 1153042464174211142) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 126452897726518) (lf 10403045515) (lf 10403045515)) (node (lf 12550824099) (lf 9298240000213807661152) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905995) (lf 1153011674090078222) (lf 52232909905995) (lf 52232909905995)) (lf 2089087)) (node (node (lf 963853893275631750) (lf 1135030260460388448) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 17248428193) (lf 1022405086409916438) (lf 17248428193) (lf 17248428193)) (node (lf 123710025212121) (lf 1153043560464629782) (lf 123710025212121) (lf 123710025212121)) (lf 3244315)) (node (node (lf 774711505958748292) (lf 126457528238156) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504331) (lf 91266109374502) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 140748628918310) (lf 1958059) (lf 1958059)) (lf 3440987))) (node (node (node (lf 106501) (lf 15436144742) (lf 106501) (lf 106501)) (node (lf 26941189349391) (lf 981902372551442486) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352197) (lf 1130522267685158992) (lf 14564352197) (lf 14564352197)) (lf 958565)) (node (node (lf 7527046280383705464964) (lf 1135009369605242938) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638307680295) (lf 1022413881831981068) (lf 34638307680295) (lf 34638307680295)) (node (lf 68725987057755) (lf 999883785980035092) (lf 68725987057755) (lf 68725987057755)) (lf 17249067249)) (node (node (lf 12416458905) (lf 1144046255204073479) (lf 12416458905) (lf 12416458905)) (node (lf 11953940561512599404548) (lf 84669039607834) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 811075) (lf 1153022670414479392) (lf 811075) (lf 811075)) (lf 3522863)) (node (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 124806381404208) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389500973) (lf 8191210149419573297200) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 139271) (lf 963864887183458348) (lf 139271) (lf 139271)) (node (lf 105015105872015) (lf 8043744288718243676218) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610110881991) (lf 1130531064717836382) (lf 122610110881991) (lf 122610110881991)) (lf 16577798361)) (node (node (lf 5436088337) (lf 1135019265344110668) (lf 5436088337) (lf 5436088337)) (node (lf 94905178115550791936065562) (lf 1022408384407977998) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810637) (lf 999903577189629972) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 14832378011) (lf 112161863598126) (lf 14832378011) (lf 14832378011)) (node (lf 8486466154191170060422) (lf 87967574491168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 8191327234213792120864) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391803)) (node (node (lf 11879653543) (lf 8264925065921484406828) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 1130517868027969592) (lf 14966989003) (lf 14966989003)) (node (lf 17114734831) (lf 1153029269094957112) (lf 17114734831) (lf 17114734831)) (lf 3408241))) (node (node (node (lf 1253521) (lf 981880385204600878) (lf 1253521) (lf 1253521)) (node (lf 132503030849709) (lf 9298167931624653324364) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691792317210438467608) (lf 1153018271025725452) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1007675)) (node (node (lf 1812127763) (lf 119855827943514) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705583) (lf 124805710135316) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144037465621479638) (lf 1153012774138593302) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3293455)) (node (node (lf 15100813465) (lf 16107044918) (lf 15100813465) (lf 15100813465)) (node (lf 14027399365) (lf 140752723378208) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 1153022670682914852) (lf 892971) (lf 892971)) (lf 3342663)) (node (node (lf 11745468587) (lf 8855446056262632734764) (lf 11745468587) (lf 11745468587)) (node (lf 1071978771065159822) (lf 124809065988156) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 141303419347177) (lf 999913472794427452) (lf 141303419347177) (lf 141303419347177)) (lf 3506557)))) (node (node (node (node (lf 1138823) (lf 13691314252) (lf 1138823) (lf 1138823)) (node (lf 95119232770189) (lf 9298140893534214635566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1022431477776384068) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 8191327260602071187536) (lf 2023651) (lf 2023651))) (node (node (lf 13624369291) (lf 139647037456438) (lf 13624369291) (lf 13624369291)) (node (lf 4094058533) (lf 1144052852273938532) (lf 4094058533) (lf 4094058533)) (node (lf 104576584816600607743361050) (lf 8191183109130111352846) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 14093884496544902398014)) (node (node (lf 2214797335) (lf 131950321729636) (lf 2214797335) (lf 2214797335)) (node (lf 140750240481440) (lf 1022418280549646358) (lf 140750240481440) (lf 140750240481440)) (node (lf 123709890961617) (lf 1153012774407028762) (lf 123709890961617) (lf 123709890961617)) (lf 3277089)) (node (node (lf 1368103) (lf 123159664394326) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 1022425978204897318) (lf 51132458688581) (lf 51132458688581)) (node (lf 2056363) (lf 8117504232420335550502) (lf 2056363) (lf 2056363)) (lf 3342685))) (node (node (node (lf 1155205) (lf 16107233392) (lf 1155205) (lf 1155205)) (node (lf 34637770711055) (lf 1008926169741606966) (lf 34637770711055) (lf 34637770711055)) (node (lf 14497235140) (lf 1044959922079203408) (lf 14497235140) (lf 14497235140)) (lf 7986798679)) (node (node (lf 1215997189231337478) (lf 1144016568994218042) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 93696104730988573316399126) (lf 1022431474018287628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 999889283538255892) (lf 15101305051) (lf 15101305051)) (lf 17249067233)) (node (node (lf 1269787) (lf 11543167020) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 1022435873004388378) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859747) (lf 140748226265120) (lf 1859747) (lf 1859747)) (lf 3309873)) (node (node (lf 1384489) (lf 15435874404) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 1022435874480783408) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8117504237917893689392) (lf 16980484301) (lf 16980484301)) (lf 3211625))) (node (node (node (lf 335897) (lf 1035922481221517356) (lf 335897) (lf 335897)) (node (lf 8781505959783715651726) (lf 8855419042361449857082) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118211661586583) (lf 1152999579327774732) (lf 118211661586583) (lf 118211661586583)) (lf 17248886969)) (node (node (lf 11879456911) (lf 1008923973201428566) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078634) (lf 1022425976594284558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332690034775) (lf 999913472794427412) (lf 53332690034775) (lf 53332690034775)) (lf 3227913)) (node (node (lf 120957017735308) (lf 11677761582) (lf 120957017735308) (lf 120957017735308)) (node (lf 5973286983) (lf 1022424878290599968) (lf 5973286983) (lf 5973286983)) (node (lf 62129454243941) (lf 1153043561135718432) (lf 62129454243941) (lf 62129454243941)) (lf 3309887)) (node (node (lf 12416524453) (lf 8264979109117012951084) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 140752723574840) (lf 14027382927) (lf 14027382927)) (node (lf 1958119) (lf 1153035866164822072) (lf 1958119) (lf 1958119)) (lf 3391859))) (node (node (node (lf 1646745) (lf 1080959577006932014) (lf 1646745) (lf 1646745)) (node (lf 132503030849681) (lf 1035945568885309526) (lf 132503030849681) (lf 132503030849681)) (node (lf 1777879) (lf 140746884087820) (lf 1777879) (lf 1777879)) (lf 2056379)) (node (node (lf 14161207443) (lf 1080983766396960858) (lf 14161207443) (lf 14161207443)) (node (lf 17114325179) (lf 15234203668) (lf 17114325179) (lf 17114325179)) (node (lf 53332690051105) (lf 999881586957058070) (lf 53332690051105) (lf 53332690051105)) (lf 3227925)) (node (node (lf 15100813465) (lf 117660227125306) (lf 15100813465) (lf 15100813465)) (node (lf 15638077641) (lf 90166597746724) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 999889283538452516) (lf 811083) (lf 811083)) (lf 3244369)) (node (node (lf 12550791339) (lf 9371981911925203976236) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 138003608223804) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419117745) (lf 999920069864292412) (lf 141303419117745) (lf 141303419117745)) (lf 3408255))))) (node (node (node (node (node (lf 90119) (lf 95666437472263) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 1008901980485500974) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 17181925436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464106941382832) (lf 1153030369009254462) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1812045835) (lf 102263507337270) (lf 1812045835) (lf 1812045835)) (node (lf 16174686353) (lf 9298194960918998990938) (lf 16174686353) (lf 16174686353)) (node (lf 15101272217) (lf 999877188910219278) (lf 15101272217) (lf 15101272217)) (lf 14020088513050675216444)) (node (node (lf 1237015) (lf 1144034161046044762) (lf 1237015) (lf 1237015)) (node (lf 17248542905) (lf 124809065988116) (lf 17248542905) (lf 17248542905)) (node (lf 53332555800609) (lf 1153030366324899862) (lf 53332555800609) (lf 53332555800609)) (lf 3211543)) (node (node (lf 12013838499) (lf 131953878499386) (lf 12013838499) (lf 12013838499)) (node (lf 13758980291) (lf 1022431475628900388) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 6789194543922755797030) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 1335435) (lf 14630838362) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 1144009971320258606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728659) (lf 1022435875957178438) (lf 1728659) (lf 1728659)) (node (lf 2056371) (lf 8191345279398627213400) (lf 2056371) (lf 2056371))) (node (node (lf 9887797121270329483268) (lf 1008908577555300357) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825508373) (lf 1022395190134030348) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675210) (lf 8117504219226196017166) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445881521099734106334)) (node (node (lf 5972893717) (lf 1135033558861054054) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 1130517865746268182) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191888) (lf 8191210137324945391642) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 123159932829786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 1130525563401519142) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389533805) (lf 1153043561538371622) (lf 8389533805) (lf 8389533805)) (lf 3473761))) (node (node (node (lf 188423) (lf 17046741118) (lf 188423) (lf 188423)) (node (lf 97318524510351) (lf 1144037459110920246) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721031) (lf 1044959922616074328) (lf 52232775721031) (lf 52232775721031)) (lf 2023639)) (node (node (lf 2214731791) (lf 1008918475777507404) (lf 2214731791) (lf 2214731791)) (node (lf 1515689) (lf 1044959917515800588) (lf 1515689) (lf 1515689)) (node (lf 139103053766861) (lf 101159096746004) (lf 139103053766861) (lf 139103053766861)) (lf 2105585)) (node (node (lf 12550627475) (lf 123156845821996) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504451858438) (lf 1044959918455324698) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731273252903) (lf 8560181050895361425440) (lf 57731273252903) (lf 57731273252903)) (lf 3424567)) (node (node (lf 3288670245) (lf 138553901154406) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 140752723509296) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 1153049059767681072) (lf 7584211047) (lf 7584211047)) (lf 3391851))) (node (node (node (lf 1253511) (lf 1144008872412823596) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 1144016568390025274) (lf 62125695688749) (lf 62125695688749)) (node (lf 8191327264458147414166) (lf 1153009474932572172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140753998905528)) (node (node (lf 11879587985) (lf 1080981567239487574) (lf 11879587985) (lf 11879587985)) (node (lf 4094124077) (lf 1044959917650018318) (lf 4094124077) (lf 4094124077)) (node (lf 15101321435) (lf 1044957166320730132) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 158331889188880) (lf 12482723894) (lf 158331889188880) (lf 158331889188880)) (node (lf 5973352521) (lf 1022435873407041568) (lf 5973352521) (lf 5973352521)) (node (lf 15638257865) (lf 792723698397610020) (lf 15638257865) (lf 15638257865)) (lf 3227973)) (node (node (lf 8560118009301034123428) (lf 8043744281021662281772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966939791) (lf 124807723647036) (lf 14966939791) (lf 14966939791)) (node (lf 1974385) (lf 1153043562746331192) (lf 1974385) (lf 1974385)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 11678031918) (lf 548875) (lf 548875)) (node (lf 59927477755949) (lf 9371783754641110941742) (lf 59927477755949) (lf 59927477755949)) (node (lf 16174948553) (lf 1130522266477199422) (lf 16174948553) (lf 16174948553)) (node (lf 958515) (lf 1153043563551637572) (lf 958515) (lf 958515))) (node (node (lf 10403029131) (lf 123154228576310) (lf 10403029131) (lf 10403029131)) (node (lf 483379) (lf 8855473106447699329120) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 7674566188674247294990) (lf 1794139) (lf 1794139)) (lf 140754468946156)) (node (node (lf 84023517546404981246148614) (lf 1080987064797626464) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416589985) (lf 127558583386132) (lf 12416589985) (lf 12416589985)) (node (lf 12986944728738600517664) (lf 8191345243114743496726) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326231)) (node (node (lf 1351717) (lf 119860458373196) (lf 1351717) (lf 1351717)) (node (lf 1794251) (lf 140754334023716) (lf 1794251) (lf 1794251)) (node (lf 1958115) (lf 1153022670817132582) (lf 1958115) (lf 1958115)) (lf 3342681))) (node (node (node (lf 1597603) (lf 1089636) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 9372080992216517935150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698569923) (lf 140752723689542) (lf 14698569923) (lf 14698569923)) (node (lf 1126035161941164210) (lf 1153043565162250332) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 11611021453) (lf 1035930177802911802) (lf 11611021453) (lf 11611021453)) (node (lf 34638441930791) (lf 1022405085738827788) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956382669815962) (lf 82467398795284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9408965512754617893054)) (node (node (lf 10805780631) (lf 1135039056419192944) (lf 10805780631) (lf 10805780631)) (node (lf 55530505183301) (lf 1044959918186889238) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746396616225063072) (lf 1153012774809681952) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522861)) (node (node (lf 127004935774371) (lf 138553095848026) (lf 127004935774371) (lf 127004935774371)) (node (lf 100344827885064449117683724) (lf 140754334040102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315693645) (lf 990888681219260464) (lf 7315693645) (lf 7315693645)) (lf 3457381))) (node (node (node (lf 1237127) (lf 94566925910060) (lf 1237127) (lf 1237127)) (node (lf 105015240155279) (lf 1135039055815114806) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232641372183) (lf 1044959922884509788) (lf 52232641372183) (lf 52232641372183)) (lf 17249001705)) (node (node (lf 3288473613) (lf 1035940073541779532) (lf 3288473613) (lf 3288473613)) (node (lf 33539064487979) (lf 1022399588314824718) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843421) (lf 114354578489364) (lf 1843421) (lf 1843421)) (lf 3260675)) (node (node (lf 14698373275) (lf 139649520484396) (lf 14698373275) (lf 14698373275)) (node (lf 15503777987) (lf 1130500274231050272) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 8191291205416773091360) (lf 131407277777063) (lf 131407277777063)) (lf 3277113)) (node (node (lf 7046832169) (lf 139654889193596) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132620) (lf 1022424879901212728) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 8191210153817619808312) (lf 7449927727) (lf 7449927727)) (lf 3539307))) (node (node (node (lf 1253509) (lf 918829990421299246) (lf 1253509) (lf 1253509)) (node (lf 97318524526761) (lf 8855401037858544992332) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 1153012773467504652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123)) (node (node (lf 1204243) (lf 1008926172224684122) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 124805307432980) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 1153009475603660822) (lf 14967070935) (lf 14967070935)) (lf 3211535)) (node (node (lf 1297089471455625232) (lf 15033172022) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14027399367) (lf 1130525562998865952) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110232232) (lf 1153018272636338212) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3211591)) (node (node (lf 3959808043) (lf 8855419034664868462636) (lf 3959808043) (lf 3959808043)) (node (lf 1071978771065159878) (lf 124808529051708) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577312605488510992432) (lf 140750642249788) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 12483338298) (lf 1138821) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 9298122879135705120814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 140752723623998) (lf 132506252353737) (lf 132506252353737)) (node (lf 679987) (lf 1153043563685855302) (lf 679987) (lf 679987))) (node (node (lf 11476787339) (lf 131950321729590) (lf 11476787339) (lf 11476787339)) (node (lf 12550824083) (lf 9372081019704308629600) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 1153012773601722382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 69826438225983)) (node (node (lf 117657945956486) (lf 1144037459580928096) (lf 117657945956486) (lf 117657945956486)) (node (lf 104465954111648) (lf 1130491477466808342) (lf 104465954111648) (lf 104465954111648)) (node (lf 123710025179345) (lf 1153049058022850582) (lf 123710025179345) (lf 123710025179345)) (lf 3178785)) (node (node (lf 92370051022980) (lf 138552156323916) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 124805710315558) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 8191210143922015158310) (lf 1859787) (lf 1859787)) (lf 3473755))) (node (node (node (lf 172037) (lf 16107044869) (lf 172037) (lf 172037)) (node (lf 34637904994343) (lf 1035945568885194806) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832836805) (lf 1130524466708447312) (lf 14832836805) (lf 14832836805)) (lf 8523800679)) (node (node (lf 1171471) (lf 1144016568389681157) (lf 1171471) (lf 1171471)) (node (lf 34638307581975) (lf 1022418279878557708) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725718605901) (lf 999887084514967572) (lf 68725718605901) (lf 68725718605901)) (lf 17249067233)) (node (node (lf 14563942553) (lf 1144052852743716988) (lf 14563942553) (lf 14563942553)) (node (lf 11953940561512800755716) (lf 1022425977399590938) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811043) (lf 936836688792485920) (lf 811043) (lf 811043)) (lf 3178801)) (node (node (lf 1035920284480454790) (lf 131956428636256) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 1022425978875985968) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 1153025970023153712) (lf 16980517101) (lf 16980517101)) (lf 3457383))) (node (node (node (lf 204817) (lf 981879285692973100) (lf 204817) (lf 204817)) (node (lf 131404458746023) (lf 8265105217603160948794) (lf 131404458746023) (lf 131404458746023)) (node (lf 122610110881943) (lf 140754334498910) (lf 122610110881943) (lf 122610110881943)) (lf 16577798329)) (node (node (lf 5436219409) (lf 1144026464464650316) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124557991190806554) (lf 1022413881966198798) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2072797) (lf 140750239547412) (lf 2072797) (lf 2072797)) (lf 3383707)) (node (node (lf 14832328845) (lf 117659421818926) (lf 14832328845) (lf 14832328845)) (node (lf 1646665) (lf 124805307662368) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 1153040262600785952) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440955)) (node (node (lf 12416524455) (lf 9371729710346070769708) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 1022438074040942648) (lf 14027415695) (lf 14027415695)) (node (lf 1974511) (lf 1153030368606601272) (lf 1974511) (lf 1974511)) (lf 3457393))) (node (node (node (lf 1384593) (lf 95666437914670) (lf 1384593) (lf 1384593)) (node (lf 11879702697) (lf 8855419057754612645974) (lf 11879702697) (lf 11879702697)) (node (lf 1549287205854838808) (lf 8191183108030599725068) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 2072827)) (node (node (lf 5570224147) (lf 1035947769988956250) (lf 5570224147) (lf 5570224147)) (node (lf 69823216672815) (lf 124806381305876) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 1153018271696814102) (lf 1843297) (lf 1843297)) (lf 3326223)) (node (node (lf 1319057) (lf 16912449590) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 140754333990944) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 855774093315112996) (lf 909411) (lf 909411)) (lf 3375437)) (node (node (lf 11611234467) (lf 9298167914032467279916) (lf 11611234467) (lf 11611234467)) (node (lf 1071978771065127054) (lf 138003205521468) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057856721) (lf 140751447654460) (lf 132507057856721) (lf 132507057856721)) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 14362386518) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 9371927869829187059758) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 1044959921273897028) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 1153040265822011472) (lf 2023635) (lf 2023635))) (node (node (lf 7453250302387237781643) (lf 918836587491065914) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094058517) (lf 9372026979807314968678) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825607806998102042) (lf 1153022669206519822) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 14093884496544365527102)) (node (node (lf 3825410071) (lf 138547391594596) (lf 3825410071) (lf 3825410071)) (node (lf 140749837828256) (lf 82470016352278) (lf 140749837828256) (lf 140749837828256)) (node (lf 141302345474257) (lf 1153018271965249562) (lf 141302345474257) (lf 141302345474257)) (lf 3326241)) (node (node (lf 30239724216359) (lf 14362116182) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 1022431475763118118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 1153035864956862502) (lf 1663147) (lf 1663147)) (lf 3162463))) (node (node (node (lf 1351813) (lf 16912449541) (lf 1351813) (lf 1351813)) (node (lf 91277957943850287122169894) (lf 119853479051318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14765670596) (lf 140752723771472) (lf 14765670596) (lf 14765670596)) (lf 7986798647)) (node (node (lf 11745239183) (lf 963882479369502796) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 1130517865075179532) (lf 1515577) (lf 1515577)) (node (lf 15101305051) (lf 140748494503956) (lf 15101305051) (lf 15101305051)) (lf 2105597)) (node (node (lf 1270046982567772170) (lf 102266124582956) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1630279) (lf 1130522264061280282) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 7305793446681575456800) (lf 57731139018789) (lf 57731139018789)) (lf 3375413)) (node (node (lf 2751782949) (lf 16107044964) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 1022438073504071728) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980484269) (lf 1153035865627951152) (lf 16980484269) (lf 16980484269)) (lf 3260777))) (node (node (node (lf 598057) (lf 1035922481355735084) (lf 598057) (lf 598057)) (node (lf 8781505959783715618958) (lf 9298140900131284402234) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 999876089398591500) (lf 122609976533143) (lf 122609976533143)) (lf 17248755897)) (node (node (lf 14026940559) (lf 1008923973335646294) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078618) (lf 1022431474152505358) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701915) (lf 140751447654420) (lf 69825498701915) (lf 69825498701915)) (lf 3260681)) (node (node (lf 14765260954) (lf 126455514972206) (lf 14765260954) (lf 14765260954)) (node (lf 7047028807) (lf 1130511269347491872) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 1153049058693939232) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935)) (node (node (lf 15637749925) (lf 837764095402262572) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 140754334187576) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 1153040264211398712) (lf 16040911023) (lf 16040911023)) (lf 3424627))) (node (node (node (lf 1646761) (lf 1135002772535476270) (lf 1646761) (lf 1646761)) (node (lf 11879686313) (lf 9298194958719975735382) (lf 11879686313) (lf 11879686313)) (node (lf 15101272279) (lf 8191210129628363997196) (lf 15101272279) (lf 15101272279)) (lf 2072701)) (node (node (lf 12013756563) (lf 1135026961187028997) (lf 12013756563) (lf 12013756563)) (node (lf 17114325167) (lf 124807723646996) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 140747555176470) (lf 53332690018385) (lf 53332690018385)) (lf 3277077)) (node (node (lf 15100813457) (lf 119859250413626) (lf 15100813457) (lf 15100813457)) (node (lf 15638143177) (lf 124805576097828) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 140748494700580) (lf 811051) (lf 811051)) (lf 3342673)) (node (node (lf 11745452171) (lf 9298239971626505338924) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 127550328954940) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445818464107210014928) (lf 140752253059132) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p25657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ce6258bc90c4a186c2ce8591009e0134028805316622bac5d7825b186211ac11c844b10e53a063c386fb8fd21bea373c6e71d0209b24eec2e913b9278e17489e29e8f3c8436d4f458f121f8c7a1c71b02e121ae20a86610bf615b4245886b01013d0625b84b5118d21ae2c8804d0b3a014412d804f17be2f245988aeb175e0acc11c886a9e7f03c40864f3d8266044a79dca8309c629ea79cc167028b051437347478fca1d1a79bc6351e6b1f943ef86189e671f8c3c44f318e2e3cbe3f386ec9e5b1f8c38d4f2b8c6e1734235846909b60cfc3508eab0a913c9e75287589e47166c2c888b09e431fa43734f1f826e316e07380809163013444ac05307e5217e45689df0c46186c2c886010bfe199478f81e101d6217c44a80811d0a014c2ab8f231251217e42f8895807e010462d8b8f0a7e308a42fc0eb0c3619940f08f1f0cf2188c2c8867d01023a1401080530aae0a0c1818f211e4622c4496889510be064c17482f31aed3c8e62d8baf0a8e30c2790c1e105060652456c9df0b223c8445681e10ada18024efc61b0b2215ac2ff837b0cc522b67908f2313be3c9c33e8c07050e22b24efcf211e4616742c8867d0c0a3cac60388ad01ca08b417489de915b22b473682e9115522b617488ac9e57247c490841501013ca607480809e4f247c4908f129e4b059418f4f2197be3c846034f23980e0b245ef8f21854a2c4a78fc61b0cc604e433249df85da277a78ec6e70fd21c1a78dc48b0ccd23d647a88f301011d163aa87448dbf1b7c08287d10dfd153e030854f0f153c663c487e30ef92496491892501013c5e06f80809e2b04e40404f13850e0a140404f118bb209723adc75b0ec21e6a787c6790c92176c3544f0d8cea0bcc3d44e4d8cee3932774cee90d511e0e3f287829e1703ac0404f098ec21d6a783c7491d4b1f643db47f98cea0bcc752469b86a61552309c7f90ea619c434d861305a13c1673187ea9e07107c26e84969e03053c1704eff829e390a77ec6370b9a1a6277dc5970c5212b2761c38f0b411e4e3c98ec29df30a5421c833900613bde2f285a08d1f16dc360868e9deb102c1f94e3786f202021c5c3890846130425642e38cfa38d41718e37052a0a5c1c547118fce1c42779c71d1de3153c0304e358cfa167c10082031c691d463d087509ddf11ec2954eed8b7217fa775c5c90f213ba631082dc9dcf172434c4ee58bb218123e5c7cb0b051fb62ea86a68da31b443f64eb58ce60e0c2d98eb48daf1b5c3f5868485c319f40fe82fb05c13b8e0fe85a08f2319cc3c987911d853b86316843a9dbb170476e4edf83f23b76059822c8f231e4434c86d70c161fac3414edb8ff61e42761c673093612642bc8ec28d3f19c434f4e8d8bae3a323d4c63b0d391e4e33787f90ffa1b5c36887eb0f263b6a369c6d30f513b6e24d84990ae618343414ed981f2046276bc5c90c761a62765c5b51d961a6276ac425084e00c2236c67d05c5119e236861f08cd3b4e2e886710c760bdc34d43918cfa0b821c6c391071a00c2768c7351d9f19c431b85cd0d351536299854c9d9b14e42ee83530c9a1562765c7350d113b2629c853d03693a8672086988eef0ec475087770c2a1f1636b87c50b053b1e2c187eb0ff61f123ccc6d30f313b163f7879287170e541c98030870f0e2c1c380309cbb39743c94eab9d561ffa761c6110d313b0629d853d00613afe3f987798fb21de275ec5ef1d771fb43f787d49d7338e43e94eb78b823a3275ac7fd0da21e4c3fc86d70fd612dc341860d092d3ace2e48eb18ce21a6a757c1fd04b93ab605b83f28e6b3a743fc46d58daa1cd2755c7e50f693aa60f58267047d38fe71f85829d331a8474c823e9d4f02cc1174ea585260b42751c1ef05260b5a34cc6710d313a8624b83b10f221fec3bb4e9f8f223a763fd87ea9d371f643994e998e661f644004e978366177c0db4e95858a01843a7854f8fa21b7a126c0510a9e09340da4e93807e074c0c18196849301440ea824903653a4637d81458fd21c620a1c1450016050a747c0cd02cd3516310862d08c9350e6a18d4506b6352a6a1c35d06ce350a6a3c55106e639fa6a0c1d503a608a269fcd3f1a8e0d646a04d3f86be0d9469f4e8d8cfa07e42d04e8b8bba0e142d04e89801e00041984e87807a08941e180b49cff014473f4e8580a2075c0404e8383ea17041c485a09d031fa439c4e7f836e00bc1aa4e7d80a60dcc0404d5f9abe17ac6a84e7b860e0c0c6994cb799721a8c65b4e79860a0c3c1898db69ceb014473a4e7783a601440c181b69ceb06dc00d80809ce701440ea81b88edb1f9c3b64e718cf2190c737c5e305fe1aa2736c2c705920202735c37d010139a6242852a9ccf108c72bc4bd0cf6139c72b4e658bca0fe2731c7fb0ea5398633882930c760b5c728869a9cbf1e8c2864e5d8da21ff2719ce33095d390e33e8e429c9314c431a85b11c91396e26b86908f4738e43d14e598cf610a42778e57871e129a72ac67b085213bc1c784ae9ca718cc2da82ed0d0939463fe87558fde1d52727c28f05a1393626b868c9c9719dc26b86929c93064c2a24e478cfa0b72722c6710f221e4c36b86d10fd61ff434185710d31390e0fc82e09c83160c3fe8e3f8fde1f1a71ec29305a938ee14a81b69c731fec3fc4e37895a18b41714e35895a38ce21784310061) (q (ReplayFast.packedGroup 6 0x1447644e3d8d7239c2635c20d041231aa365c6cb002902663218664812f030404b80990b4138ee1aa853b065218ba625cd3d1bee142c6fd409f8b32165c04f8ec09863058c0af808f0169308e2e6854a975f18743314a8b809a014412d4a298b62064c10948af9372137c4d748798ce619c4545469b8c8e175c29c85650d35217e29e8599032e08aa40bc6470ccd204e323847d0ccd20262e885cd14511f7e09981310ccd1d4e2eb838507e91cae211862e804301a4010819685bb175c205860484cb12243314063848201c4031884104ca19b42b282dd0e561d4a36bc66f0dad1d4e120807100c60994336856505ba39c442087df0b6a1d4c45588911232248c0f6863305e6204a3a9c06d00e201bc336856500e639d4031827b0bb20b742ad8e7110be09640f4859f102e21e431885310b6a19bc0c9828f1012150c7ac82f30f5a1fec44987e50ea61f6c31b87f105aa1864345813d0926107425884ad111921e631885310b6a19bc44d892b051a18fc0c985431eb21eb43fd87e50ea61f6c3f88e3d0c321a2c09e8493083a12c4256890690bf18c42da85d90cde0bbc4048816902717342a2480983da064c147885f1eb11f7e120807100c60994336856505ba39c4625884110ba21444328633109e0bcc7688f5f10b50b7613d85d903fa0bec12c8e3b05b91ede427884d05e2214239fc5330b9e18fc404473390ba213c42688510a66173c31f81a303de308a309c1ef0c25099612082651eb62104409872b0c661cfc2da873310ee22ac49181eb0c270bd4309473390820904409872b04ca1cfc7ad81930e661edc436888305e63d923dbc7b70fbd1cce120884110261cac132873f10d209047ad87df0e66221a3efc03f0326360239fc73f175e216a39fc6331eb6204c01e8063003600fc03885ad0e7e06cc3e487df109a21b44418879050608ac17985cd03d215123efc8131ed61ede17882f711711cfe01e803f1ee63d6c4098f6b0e7e1cce17a889a84cb018c038801b1082204c395826503661f24177866f1eda1f7c43b88ab123207ac7278533034618fc2e787590fb21ccc3db85d7047e3d5c2a547df9082204c39582651eda16d4146863300c601c400d81b30f920bbc33780410a6222bc436887903da0b4431f87530eae1fec3f287eb0fbe3da2457c84110261cac1328f6d0326006c2da863300c601c40d982ef0cde07ac4578e4f0ea61fec2eb8f58915f064c3e4803f186222ba7b9cd63109920260d1854a8e7f00f401f8d6310a11cae01e803f1ac60ba4176885084cb204c1328f6c8c2717442a2c66f0c2509962da82ef0cde00cc31988871122202443481ef051e393c29881930ea61fec3d5872b0e7e150c2a2821305560ab40e7836504ca3dc60928e949edf01047a94f6d85de3dae409803d007e358c319866f109a214442d8e4f0b5a1b5a7b4c68b0c3212c420e843e9ec7064c7b14f65807e3602409c03f007a3d744098f6505da202a7b2c82f00e2006c031803f007a3d740d987c91016064c7b24f678a621eac39f85430556156c15f86649ecb00fc40788331ec7068c6b04f618c623d7e2d686858cde1a123e4c5390f913d7614181f904553d6e321886a9eb314c43d5872b0a86084c7abc55b04c618023a1c7430e5b1f643964f559afe334c1538dcc9ea7121422046878cde1a1a727c1ef1c9d1f262b286450f913d46131823e9e9f064c6bf4f4d8bae10443024e9d8aca174c30046138d0a3a743094f4789c61a6236bc6d70ea53c9e14c862e9e4719d40f782f105a1358e14182308f5f0aac3d787d90e85312e01e803f04ea07d41154c318346358a5d7c283175d308e2a58f2705a12ebe01f803d04612e3e2ca860496633a6c3ac4b1383262dfa565c1bf175122b60308f47014d21ae2ea86a890bf1fec3a982d08f93174c2ab47c78846131421f466d8bb209ec300424190d600f401f885f115a167412085fb0456102c2fd85650cf619e4336867d0f8e1f24420485588fa11923e4c0410cf619e433686250c6210fc21e87b5096211f43e4886510ae216442e88550706137c31b8e451e051f2601e803f0f911fbe3ec87ae8f932f245c7820b15951f1e46b88cd113e234c42988c10c6e1734175873108222312398c4b50f8d0906435803d0082217c2b2855b115a19ec33c866d0c4a166c2c8867d0c0a0f341208283087e1ed4258873111ae233444f88531182231431b85cd05d21f1e26f8eca8e6300f402087308f6b121421e47319882308c1d28aca8483098c2988901126e22d449388d30c6e1734141827b0b5e0e0c431887f03da0bd42c187c90f8e1f943f787b50e62277c120833f1d591bb602287e70dda02e24efc5cd0a9110164ef84048dbb1f8c36e806093bf1dfc0b4875f0e3d21ae30d89df10be15b42c8886b0c0a3c8c7a485650c4e188c2ce85e718822ddc06a8c4b0cc20a1c040848302662c4c01b8baf18620d6c141827b03362cc4739818c97bf1eb43f287f0975f2c4c01b80d506aa00bc1928c2306c209ec598cb31008e2f7c09481b5175e0acc0e18e949897310430d8f4916ee035462583670256142c202877d8efa1e263f1878908f13d2e09880809e933c7c439866698b71e14382c7e70e0921ce09a8c5a8fbb1fbc3ee861890d7217c4ef84150c3621ac33385fb10e639b236fc6df00c13cb60b48f2d0e11) (ReplayFast.packedGroup 6 0x3c843775029810a02ea813c0b90dde3c8405250259d62394672882d0a047076c0cb4e37808238da810c08d0169407e21484689be7137c5094d399bf237cc2818d38a03b2ff427f8bf09a6303240638d30a037022405c4c8d81aa032c64650198e12042a80bc3671879405626484f48fc318dc7678eab0fc139ee1b68e7aa027087c0ca501189aa10ea807c7a30a2140360978116a0171744350500983963bc2803c2fd05be0e4431085950d51401637586fea0033bc48005003827a11b2800c78b08ed3ffe31c869c9ffb03e408a4ffb8c2215e424b4ff98d3e1a742b88ff78c161a0a611c5d118453fd62ee864d06a615527f9c1930c6a150a7f8c2e90fc93fbe0fa822c9fdb07d42d04feb819a029a7f4c19305553f9e1fd83f29fcb0e342d04fe38c663d7a7f0c6830e6a1a727d2c5dd1f4915f62be84969fbb18cc7ee4fdf8d721aae32186aa9f6b023401845e38bc63ed27eec5b50d053f6e35c8e989fb319142ac4f798b663de27ebc6331c8b39143c94f078c7e068c39f8f0705713f56299863f1e693f4e10183909fa318cc3434fcf816617040fa827104593f3608c8ec901f60b7a7e5c6e30fd53bce77981669f93190c7e3c5e10d513f162cf822c9f8704cc08b4fc180f20cf27dfc5770d313ef62118fb89f7717843574fb9871e129a7dbc12f02253ed617f86ae9f670e247d04fad829e3eb27d8c5bf0d253ebe0fc8e469f5b0e2426484ac9f5716b431886829f5308041018ed49f4f15a43324fa586a60fba7d1c2fb1eed3e862e080b3079d3e7e72284970ae615e434187350d313e762bc86989f37108c21c4f998e6a1a12171c14f05c50b4e3428f0505a53e5e21084389f2b07640d94f939d8a125a7c8c37106e6198a7c7c09707e51306211833b098210e27c6cd571a92112c67742658c8e1204210826506f210f27c5c7dd0ff93e2614e85429f0f02540604f858912199a7c1c0f91f0304c40894f7f83ca15ba12fc25d04be07ec0db4f7d838a1b727bdcf7909351cf636d873d04d53de674f868a9eef07f47234f75871e108c26284a69ee71b34377410f821e3db638286ce9ed71214335427784f209dc0404f6989660e0c3e84f678982108c2534f6589663cf2356c2ff0bc61ab27afc4b91ebb16cc3414f5b8c9639ba7acc5b3096e3cfc7abce9f0d0513662de84d90d193cfe20f84b71e7b0e0c24b4f2b8bc213b43534f038c9613cc7304efb83b6066a77cc1e30add3ba6140827f01013b2e07c81129d530e0c24d426d8db61cf41364ea788ce119421681129d4716b43454e998c8639821f8c59307e136866d085471c2539ee19283549cc317843534e4f8d961b3a3dbc6351ecd1cce3db87329c6719c47954d63852e3be23bbc6730eed22b601a88ac984719c474c49df8cde3b2a04bc04d012d1cc6337873090e719ec71947fb8cf23ba23f4c2f31cc11f9e2998c228e5719ec39547e58cea393a3f1c0471e7d1f8629989de8fb716ec6b147d98b763d723ebc1e110e51f463398f028f9f172c75447cd8b823a9a3e5c2f11d451ea633887a88f7f0c1473d45418a6215022a4c5330a910cd601d8334866300ec198433380760cca051c0350145029601a80a4814f00d4053410f808e043a086c0470219042e023810a8177011405d40b9808a02e205ec0450179069e02481a6835301240d441a58092069219bc03b066d06ae02481aa820b00dc082434380960d0a1a2c04b06890d0602583408693012c1a4434780960d1a34ec6710d39152e299854a8dc71fec37140158fa200523b4c7d10ed11c963e887248dd71f4437547718fa21efa39dc7d10e751bce3e886f28ecf1f443b847618fc61d9a391c7e30e451c263f187088dfb1f8c37e472f8ec21cba3e1c7d90f951eb63ec87d68e831f943a0479d8fca1eb23afc75f0f391dae3af876a8f831d7c3e1478f8ebe1e3a3bfc75f0efd1dd63af87748f431e843e0475d8f421d7239ec7a10e791c9e3d087268d9b1fa436647658fd21d92389c7e90e251b2e3f386ca8f3f1f9c3cf47218fce1c8230cc7e10c311b8e3ed86188b071f3c2c146e18f9a160a030c6e300c11b6e37080608db31b6c03046cf8db2018200ac6cf00291b36366801485a319d416842d78cea0b5a169c67505a50b5633a82d48d0719bc341468b8cde1a2a344c66f0d111a8633886a0893719cc24d449f8ce6127a24bc673092d12663398498893b19cc24e45438a62150a76fc04f1e793b6633c8f5a90d719e4435475388161d4a16ec5b905b93b462e08ede848319dc120468f8cee1a3a3f6c6790fd909360ea824c9d2f014474b4e5b8cee396a764c04f1db1351e0ec8d469d0f03947434e6f8cf239ba0d9c051036506d602881b4836f01440db41bb80a206ea1aac05306a91aae33c86aa8d5319e435446ad8cf21ab2353c6790d4d1abe33c86ae837301440dc44ab8cf612aa254c67b09510b9633e82e4895f19ec25744a78cf6129a256c67b09591a4633b8690831b14f40c6432b8a760caa2acc5390ab1045602781148233013c08c4117809e045a060c04d018102d601e80b48227013c08945578a72155a2aac5390aa9065601f8194833700fc0cd4197807e065a0ccc03f03310cf6020833c85bf19f416f4e538cde394a349c6770d251a3633b868c90f319bc43c438b8cf60e2a010c03f004139d633d8efa9ce3))) (q (ReplayFast.packedGroup 6 0x2e4005810a9f773eec1868e60a2c33b9c3d1c7a30a253c4613d8f10a2bf169c83d47e983de1fa260fc0f1183d457608d903aa2b7117c08a515981aa424a8abc3bf016945561038198a2a703bc082502da05a1dba394c0c104661ca281ec48706a90406080903ca2a30e9c8a7c085018a02928a6c03b06c23bc28a5c169208f411c38b514986e202028a3c77500c1451607c815aa28700b419e423186fe4402113c2270b1a08c28a0c04b0dbd44fe1998763227b1db41a043f787ee0d1289dc70b0ece0d02880c137220144e60ab8102a26f15440db513586420d02899c37306a9417e82f8166a263110c08b512f810e029288cc123223144b632584f31f7544ae1ad8340a25307940405127898a40be21184ac8ea3047c0e8810b058a1d443864c1f823640bc60f5125818a409a891c085018a02e2890c1050df61c640b3511f82723a1288ec13302293b6635a8ed8a2371c640b8511981e243c288bc3a3066144560ef8e7ca227108c25448479096211c04051118de2406a887c04b2089007e00c801f010100760c38298802f005c00e8080864f0c9c19e510d8c8e19141aa50579cf6121e2ee8556843b077c02080e5077e0cf40118029064e020405a8487043a415a049c1232065024604880930b41442e22b9102801300dc0b887190e361bec36e8009020942c60e990b08dbf00dc36f5109806e049c1b386dea20f0c842a38342a20b1334348510382663ff2880c03d01c202021f1c3d707c6168287fc37b0a42106a826c3f1070a0fbc82682518bca438a123c24704a2168287ec5071e893cb608e80f51e5a042a87dc0f31d03049c0828e8108e943e607c8edea1ef009c06050f5884211f421e50f3823640c2002c7671de200141a050f182d23a440824e6b81d639aa606c089017509b62f5826c981330342858c08a1df02547604b3d967a142c59c50eb8b3243aa876d0d916f62f341548af895bf031c56f50eb845e436c11650d58bd62d8a2dfc5bf1c95307e078810a983b307460f836118792b2e86a8acb171543a60958123160d439e37f8104a1cb0364871c08d0181438601f803d045d437e06690dd810e028a86dc53d2045436686c8afd05462bca86cc2a5054e2dfa86bcb97054a2bd228fc51f20a543560e581c516f1434e01d8039170530761b483651839310e06680d5157911561b884549873310c61985011871310e285850318854346583850b1605433e2fd8f7e98b7043462d8474a19b3cbc05d4145828a05a282fd05f0e2d432e29e906c96bb14fc5ae50c9823a0432863c04b008e2c8a136c0d304d9431629e90c383be065a24cc4dd083e1262860c06d00ee0394075885ea17f1e8436d44558a7214ec22a83549893312461f850b16e942f61dd90bb86ea0cf219bc0610ed60cda85cc37501ca0efc20d50b78a7201ac034856ea0a7039482950b59d2609627c8c61d1f2141b60ee81969cff048c0e2905a994b09d43004aeb8a7201f403d856e829b05340a4803094af138c26f8a5694ab29542708a5a88bb011c22e8c8a8a9f153c23a45538b0a163412e445d95d62ba40258049194a325c22e85510aa6198c332845920d9118e0c4829888bb012464b804b194a2bac5748463036e00ac0c4845d1cfe0452231c049192e39dc64a8049192e075c64f82a71911117622e84630c5d39fe03e807b1cfd42ce0eb81b6a163060c0ca50af852a08047234f958ab23e542aa4d778b8208ba678cd771ac20adc678509d8c86427263dcc7b1afa082c6d850ad81c603ac1e650ab8ca618ba854c0db1f0d429e20f849ea14b181c187866aa14739b4040856d0cd542861418600a13f18ec7584f798c72107c71a4f3f9e7e12dc7bc4e9f9f321a6271ac4b51f3d182678986078c12161430344a18c5a12842528e3505c9127674f849ca13b0bf484dc6b90d51426609881169fbf0bf47ef50978852119284ac3530c9a11927a3c6391e8d424e36e8f42a123156c2f6508f8d7e1362402cf09100a3ac239cc0cf04d2028c7908738a11b3ac42bd82d0a117077c0cd508986f20cf2843c7990fea1a22842c5c90b52420e1fe85eca10307b4168507f830606ca83ec61f0cd141ee31982e90d0941e675c8698a0ef053c1c5507587fa12e428650738ada018c04050718836037c1fc40fd81f603f432ac6550c5d41be06381669d173a2c1aa506d82621964835c11520d303f407d862e9fdb0e142f28fec8def1dd437b43d39fb215ba1e5c3d30b160f2a833c295040211b2832c7510e01418e1ac8321020a412c19850618a8e069a394c547034e0d1c3ba8728a0bf1c14085505d806a0344367505b819a00d402380f10dbd41662c6859f079d415e1be841b0be717dc2f985a080bb017c02e80591e8b3d1423a43f78eea1c3a1f8c3f107ed41562858e2a9c5b03ac20d4da19b4238b2829c3c108350ede1db841a8023042c00881a4a0a3412c0824fb389923eca7b3c3891ecd413e30f843aa09b16142c983ce9fdb17047f6504b8ed61c0a824c5eb1c61411e04486eca08b0d7c36e50438b16167c11443b7876e0f0c2d050418c8a18ba81fc4350c5d408606c9020a07b03fc317503b81e20412818c0f1206140e60c381968dcb028c37686e4a06f01dc20a856ea06b4014082503381e60412818c7e3205f1c1c816c6fb020906a615981810351409e0429026a057) (q (ReplayFast.packedGroup 6 0x41c2939c37d1efd49c609581cf1de549be210847d08d149b627a83ee80231c243918010a4d7045c089864720d149a61bb8041009a037478a5267852e0b92932c38524c7102c1e452079fba0bb40c992070fe13bb620585d71dd93bde0fe8ef68af315e42f651db8f32476a218c43117be3eaa848c7ad2121498607886dea4bf0e0c3e14ee38cfa3b8a7bcc4df1ef147ae31b91eaa39f16e48e74ff38b623fca92ec18720d91ca60e28728a45709c4915525b870612cc1d847af8b623fcc0c987aea4b3048c36f457d852615f4791525785e2259292ac13d02b5494e1738a029f7313c47dc525185e22582927c7a50a1949362e385ec9e470a4c791524b83de0b42924c325067932962dd85d91949491e2eb83f2a48b18547b2524387fa16a42f852418b9217b24f2c5a913c948fe043820d0e713a0e33d85390bbe3a0a1efc3df0b4148f61c283d0a2e345c40b34fe58bae3f9291dc13d02c148e609e9237871e12ba889c4c522253b0e33d8ec298b7048462d523586be424a256c67b071e3b0c25681491d8148ce0c190c2a4630cf421f522f827a05ec267815ea20b19d40f685ab0f851b0e36191049ddf133c777522d865a10fa915c1f5045148a62cf825aa44f137c7b252198b6e1b0433647f985260bcc8c086850ff24862912c1f504b50f9e1f385a0a447162c2c98600a443086411085a0a43f04f43f4c5d10fd148767ca895ea4373fd44c244ab829e12aa25fc4bf1cb148668c08f988ff31fac2bd8e630ff1485e0f7920ca42b07bc2d6920ca3c3177483391e0a427175c12351e18c9a47828d3c4f1071e469c8e8521181f60462907c5bb0c0148361688f050d15482e35d8f02a30b17248c2520983ee430a903c741055548162d38682a40701d41444fcb8a623f2c7d55201869a0caa2bec1a30eae1d1c15c416d8fe21fac79a8edb0af905ae0b5805702d947fe8348118a39713248e551fd85da3e628fdc42909de39543268353212a47e687c846e9cbb39747a351f785060b72263c5bd098d3b9613d8ee4a04b0bd42e881ef204947d620e8fb8a3e716dc360868ca3e3398c3d5416f8e2e05ba8f7c595045947b62dd822ca3d717342a651e989c626721c4c4c907111f9617487e4a3cf0a3c7e5907aa3cb16943e151e382be058c04781509f2b0d4c32685dd1f2947861a98f949c83173472051df8ba23e628eec6210d5d476e3fa8f5ca3b3068c2a644c7898e1a4a8ebcf2f0179460e2e88eb08fcb460c3f24ee38bb23b8a8cac5d9232947561b98466848f091c16e51d38b72010401e91cea3a313c473051cf88160e141e651cd83ea3b728e5c40b070a3e827b6cf6d02190d461a88f94a39305940ae51c78f5a1e9a8e2c16502b5470e2ad8ff487571de41d551c1a042056a8dfc5970c5d12ae25f84aaa03f191c80f51bd8ab60afc33449fb93f615744fe51bb8c8a15528dcc6210cd11c9602880530ab106960d287250e1515e62bc83b089cf14cc8dc44ab871e139c2554f27805a00bc7934ec38bca3b0a3aec5e507dd1c363ae870ca37318f479a51b7820e11ba8dac03f007a089a8d9c39b0be146c60168150a35f04040a851ad81c602d28d5c0b302c546a60fe8390a34f187c25751a5938e25dc0d189628aaf19142ab435180a60d4401851a38aba2a828d0c5e504b13e3e2ca85990b3e3e3a6a2cd451dbe11ba7c9cf47083e138c7c987fca33f0a0c3a4c5bb0c09129e0f7829303460ae411f8e9b0e9110c62d686310a850e561c9814d095212ac218839500610e4e2178393094d0e261c480b3233b17041e8519b8b7607e4114519983d628a28cbc5d903ea09d42dd82591d2608a28cac1f50b761682746c5bb071e3a328c9c5c11aee408c1164f7b870612dc7bd519185da07ac1338e5314521cbc3fb4f999f323ac28c7d07b1e0a3fc28c6c55d0e7d420614782e7210100260918008a1471b1c85143b781ca0eda839c56b20e5410629c90409c6714cc7194d638c5a358a3bbc3830eed39063388e40813b166c04e51858b4e461210ec37b043943f609590fc800b012c00250f1824643c271dc0531c75201631d8804a2f30dac8bc5027818a409a52bc4fd2231295652b8a54a0b7047482d506f825241ba42fc58710bd46261499188a30f176c8c3509f8b92427a794c04f1e51462e065901aa26f032c05c510786ca441a875c123020941860e29060a19b076489b50c18b0e4302814c58721d5404e06290289a63076c8094c8d819634c23f3c0d719191f8e31b87e68f97046c3f147378cea1f2a135c0c904d6433439b425181b2094283fc1d320fd1176022845c84831624120480585e620143fc518983da0bcc16851878c923e52720c5331c823b3a04ec101013a05428c2cf99213d3fbe13a8feea3073c243fb86868d6b190c35a51818ae215d48124f1583c23c528bfc1db032945f62f283f2a2f703cc0938104a2f3074409686dca2ef03747c3502b847202148a7902b017545d627e816921e21bb638b800b0dd9409e1d49026a2e716142ca8228a2e31cec38e516f826e03a471b515781ca455a735c1e31cd5026e04e809b0b4145b607581e30bf60a228b5c0e9083545a62d98383096e0eaa794c12f1e511d1614982bd0e8a0b4235ac6b50fd9459e0a581471d81091e2dc83850ea6091c06e80969d773aec2f851658c3e199a8b1cf2f0e0a) (ReplayFast.packedGroup 6 0x2ed2551c7af154528ae13389fa944f14e45158a2d0aba289a610c191175d306e3158fa2982f2db45858ac520b62cb2549ca9316c12e865d0836b06d230ca5d0d017188d2e7e29d90bc953b30f42a38b9e95272d2c2a38b70926b24d462c4a8d8a7214f48594a8b983614fc5c24935975a151c61747af8a72468a222cc59184214fc5c641918322431429c8a8b1efe42dc32e85990b0e3934114844525c918f69638a9a888b01cc0d0c5990c564b420c8ca8b216e4b2c0f28aeb1c6e4314869865d0a723dfc7c8837d06ae1ebc27b86610a7a06dc15f85990c56161c181830f1c8e393449a81a117422e7c5ce8b7917322d2c5cb804b0256035431e8271056a064451782f114d906461748a670322424a15aca5305d228c20d0c5871c9a18ac2cc8e470a7201240d08a49149a294c51885a50c620a3c1748b7f17d606fc22241a18b0e393429c8a8d15322a740d085a70c660ad2546c6350b4a14bc25885871c9a2a340d082b4951b18ac2cc8e470a722a844c2828d240e0ba44fe8be104e20bc451542b58092161c726862b0b32391c27b81a314060ad46128c2716c204ac8ac4a03945e29b41388a02856b068c31585991c8e0ad44f1827105d2283a15ac04917c20ad422249358b0e393429c8a9f126a2a6c528828d154629ac31a82e90b5a2e5c5f581a108892a2e32e85871516305c45882c9050e4baa458c58f0b2e22c2545c7af0cba161c7a647af8f5e0bbc5458a8d1526156c2cc858706060bec8628a65045247c44fc47af8b1e2a4c2cc85390a7a07940db82591516291c546865d0ab60afc315858704e2393472389f9051a18d454b89e30f5d305e29c8c1695172a2c5494c1786fa433a545c65d0cc214e429e81e5036e163c2cc85870592305c18183051516096c7268c4901be0df48398f7e982f14e429e81e5036e163c2cc825925ce09ec9394a938cba198429c853d03ca06dc96282c9218a2a4c973837d1efe4ba486092ed182d4306513888321822e32976c53906fa3dfc2fd865d046e2f1a975ce4d20e54ba629c865d0a7a07940db8bac952718ac29c8a93151a288c52381a317322de4178819314ca3ebc4fc52c58cba156c15f85990b0e0c0c8628e4d04524b149748a8d148e2a5c4fc828d0c6a0bb43d752e9a18a0c14164865d0cc214e429e81e5036e4ba46248bad171a0df40d18f7f144e220c86052e9949219742cc8587060643141148b8d03262762962c53915324b144fe52e7a18a197433085990c56161c624830f1c9a391c11492e5980a18f45c650c1910a064c85190c113ad4b8e267852ea5c31cbc10b51f19fe647c484048bd8e8622f296fc53d22fd18f631e89e385da278a8b3c883110a459a0dac1d903694b3e96f8a6d0c7a4b3a96fce5305da1fac5bf8e630326420453352dd97b62e2c1518c00a5b70efc19e52d98a7214ec22c835497372de429f8b9aa5af14e44e452d58c5210f2969c2ed16254b468b3846c96bb2d745a451a3a3462a72501c63d14064b3e1738b7e8c7b2a740c98a028a9718f42a54e7583be44541bf83d297eb14f429d8e7489cf04ac849444597de2fd433784f70a5e2d5c25880d502561a2c2a787f1088a139a155c28f05d20aaa966cb8d178e082c5644bdd971a2f741538b10a59714e403c80770add39d60a68e7493f714e44fd52c98bd62f1a86acb7121aa2d32963c19314014b160c98b8c8e870a3c31a81ed032628a43a182aaa5870ddc21d52c1801643aa95fc66706fe3be2877c0f921dd4af61bf856ea06f14e481b52bb8b1a165430052b9819a47ae09181669e2f0dec78b4eab9dfa3aac8f54e239ab638a42858e22a56f14242838e1ea54f11f4331456d8ad615b4040524f871e4a9a77ac4b5249e3b143688f650c1a4aaa392c5d700a601341c28ef48c9315744c245db8bb6192439252b58bae162c1ea85fea56715948dd5115807e4452958c04f00a611ba6a2c6211a893dce7b980b8857b18dc0d18ed305ee20043ff8ea50e8e0af48f5514980a64522900c38506724802957c1311ff94ab626a81629663173c59845458ba21512955c4b71eb94aa61768e9e9fa703047c38fd2a54f17841fc52a59d9e3aac3f152a386de0d528dfc4c508463ee2257c67b237e12ba8f2c6370d4146de30f84a50d4d15f631f857c9d8f14c48f24eb18a6216b47638f609ca31fac34446d78dae0b521d9c4b102c50eb61d985730759183e8db87ea8a8b1514758860f1ca13ac6758860b0a891a162d38684a11b18ec8464b3185e23c8c0d18b31047d4a862d3918ea53f077c0ca529d852a0804172529b82da3f7294cc4db1d3d3e7e27186391f3d1fee2ea82fd0d761fea94bc08f00614a567fa896aa5270bf489641b99a8206e2782cf051ec13fbe2dd8feea14316ec85051b79c723b4a6d7c217019e084a202c12b01aa10126c9c30106391cee39d82688ff30bac3fc4ca19b5e328411c8d92857b0af419f91b6a20b14c417591050fe63d82948c5c90d3d49362ae924ca51f18ec3fc50bf92c6099c4a64563a17e158a946c3ef25170dc41aa52898c8e19a2943c33907114a1614191ec9eaf16cc25986110c163d5c7b251af8d7e396a04dc09b235d4a0e04a8150a2530df489452818b923e4a358c5b70d62393293fc4e124fb18e477346b38d66136293dc4850a5d49e625a8faaa4ef16dc726527586ea)))) (q (q (ReplayFast.packedGroup 6 0xcf422a9010813f1d0c54c8a9f1542027c2cb833f0b1e3ab204fc53b06ea0cf41cb912514a20114563835f15fe2ad406481cf013e2bac589c12f1d952bae5288aab15521bd608d9260813f03241ba8a5100822ab404f8aab20361bc437e8aea813f2ab404481cf01920d7c0748045016e013c794812f013e03bc55486df024a2adc74281dd15662ac411c81810176418439386f495ff294418a8ac895d745745544aa1867e02dc31485990b0e14f45508aa3173e294421d822d0cc24a7c8764aa38b1e165c1f94aa186f2163c2cb83f3153714e454d4a9f8a762d8c1ba8a51067a2abc1cb9124953717ec77c4a99867e02dc2c785971fcd29b629d837909aa0cf2533c6290a764b0c19e4a5398b24b2461f4a518a760dd496d4a4d825e3ff2513c04f01f2289a372c0850dc929262cb858f07e91d0e3a18afe948f01347da4a45823a03d482f47b38e0a1eca518c5fd1c5909ae11d826a945b165c2c39262945714e429d92a2944f14f429d803d252d283e0ea824b1ce1280e04380cf01451d0e3a18bcf054a2f9a4f1d0db21d927660e7910e9257093c7c3489d81de43aa433c159087d1d0e8658be705522e0a35fc0d502d118f602481c50db1129e094826981a645c413442b5818e034c56b4191894e0ad43a189c305de064429c89c91316495c35f8867129e064c31e855d13c61b1c4e64867894e0bbc15a87431316495c35f85990b0e09c41144743894e0bbc2cc862b1c8d1b562c78599009a014413046bf8b1e166429c8e7721b6096231ecb7b17160abc4958b78856b1afc15a85bf13b24b7c501863d0daa0b9c51842b59406294c35f863d14620ad4528828313b24b7c17586d4856b1afc31e8539149a1d0c50685cf1492294c2d682630aba17bc3ea86d1056a3d823a1c6bf04e209ec4ec92df0e8618f415a86d48e871afc0c88a008dab2c4c52446bf944e219c35f8a530a722934524855d0e861b545e284a705de163c2cc8259175208dc50647438a7239dc50746bf8d7e289a36aca27145a1afc52944a78a72129c526889b113a292451586d514a61b243638a4714a215745338743031e10c425884b517ea2912533c4a714561b1c3648a470daa294c44d889d0cb62bac516830b062a39ac6048b5a945b4314507ca490b32161c5074a2b894e280e5018a278c3a0644332866706fe227452485990b0e14e4726831f14a604dc5158a270add28ae2c785870c0a03a48394a2783be283e11492d313b1280e0c8861d0a7a199450081e3050606548764a018c3a14e495f866493fb14e429e81d5036d27ee043873893c7064430e855b0cc924e60f6920c925714e429e81d9036d129e96b84a7125524b606387b9017524ae0c8853912562e5c73b90ec925706445e682b3164206445e6861d0a7a43648628197180201fc2a38beb25b219a245ec0c7181a1ee679787b38e2e059a253c191094e008487644a7894e163c2cc85870a7214f429d86d50f72438481487b304e208a473b819704b601fc03d808d006218a4315853b01660cf445e810321ea045a45ec629110b055c21f47b38b3218ac51782e90f66283a3dcc5990c561ebc7d187b3a2ce11b23d7c9e324a629b23a1c19125b91b562c38e4a894f14e429e82330376129c0d1819121ae2e4a253c4a70a7224b449581a1130918f62cc862b0616391a253c4a70c7a1ebc2df87428c7b18f425381ef052614e429e8233037606442e781a30e7e2e4c5cc87b30f720c2c18687550daa2e445a582d70486034c823906e8f5f0a4c29c8a9915420ba4782924a8e8714e454c91f113f918f62c385390c7a068c72688bd1809192618083188c7b14e429e823303762eb2253c61d0322156c33282330a721afc3638aa30c7a068c2538a988c7b14e429e81bb05d22e5a253c5ad231d064654684a7060e22140c8864905e218f45cc4191832218ac2538599060e391c29c8a67130a15743638a6a8c7b221431584a70b320c1c723858f06222a3412c85390c921d0c5f08649110a068c29c858f094e0c442cc8a8d060e09643158e470c7a064449c8a9f0d7e0ba43d74939894e0c1c29c858f0622166454682590c56391c3248885034618f434788bd85d22a82442c191094e14e45248a4d0aba219e3638a508e870bc431e46498322163c25383110b322a3418382590d8e289a31ec9850346283a0c8c62b094e16641838e470b1e0c44546825903222ea46008bc5182a08dc5078a0d059a0adc5a38f83165d129e0c88c59151a06442c785990b0e14e43248743094e180454f8a510346432c5bc82290c79129e3a18649057e1664315853904c60c0c7238867153e2944535863f0b9e0bc4253486783c2308409c862b0b320c0c72382630b0e39340c882bf0b1e17fc141828700c60dec78989251272219c17688bc8e8719244fd862b0b320c0c72382630b0e393415f90db1406221454d8a2d14d609c41748743140122162c38e4d184206442c785ff0cda0a1c031837b110a39b24fdc6490b0e39340c8858f0b3214f43008aa3145a0b1c60d819714d608a4174863d16fd19262c38e4d151a163c2cc853d0bce0b1c0cb8649144e306c515825904520bbc96789fa9457161c72687af04e22ed2324c53d058e065c2c38e4d0f5e1664315853914560c0c7238c0505d219245334bb593c63012515c5990b0e08a44fd8a2b05da) (q (ReplayFast.packedGroup 6 0x299c2cb877d079e2a6c1cb80411652453c0528083000e002c36f8ae514ae2c1c02792d91d8203e459b4b0796460f745674ae5800a2c1c56e845515c92c1e1ee83e118552b8e4888743000a0ddc2c3843714ce165c3be83cf15360e5c04f8041158e2ca48a78b4715ce01341f090ef1543314c52b8b2e94db012c04f81230b0e1d0c002843714ce165c3be83cf01d60e5c1bb804106be24ac37a86df0016029455590db009e2ac478a82a7156d24ae2c38743000a10dc53385970efa0f3c0758377008207440e581c512562adc88f8ab292571d0c00283770b0e10dc53385970efa0f3c54d8397013e453c7f5820725be2b2c5078ad292231d0c00283770b0e10dc53385970efa0f3c54d8397013e2c245618c4f14da048c0668c2900960d7c488914f014a3fac571800b040e283c36f92df159524463a18005086e1df404f8ac3019a2c240a2c123028a18f63be8743000a10dc5338397013e24444958ac3019a29b4614863d160e2d02536c743000a10dc3be8ac30b0e299c2cb83cf072e0f748928ae28c7b027c3a18005086e1df44958ac3019a0ddc2c38a670b2e0f3c54d8c4f1222048c01b839706be29b4571914f0dd23c84887863d03a22e8c5468bd694db1d0c002843706ee161c53385970efa0f3c54d892b189e2b0c488809f0082013450790ef174639fc595492b8e8600141bb8587086e299c2cb877d079e2a6c04f8165008213f4495804d07ba283c86d8acb14da0f848778c5318560d7c60b4a6d8e8600141bb8587086e299c2cb877d079e2a6c4958a0f21b62b2c1ee809f09fa244409183e118a62d0c5628c2b019a0d7c5bd492b94da24ac5504b29819a2c1e0498ac1a00a44ba550c743000a10dc3be91c9013d29b604f84fd12221d0c002843714ce165c3be839706ee163c5728ac5229e1ba41fc86fd25b24574596492b92221d0c00283770b0e10dc53385970efa0f3c54d80eb013e010422a910b12562a9c5738add159e0d7c82d81d1038a2b6488f8ad4925724443a1800506ee161c21b8a670b2e1df41e78a9b072e027c0639125218e2b1c55d8aab06be1bd40e289fd156524462c38743000a10dc53385970efa0f3c1cb809f16122aa427e8b0b07c2229e8928acc912b03cc878477d81c61d0c528800506ee01042c785970efa49a444a8f148efb14f469890ec8db30d6c77844ad86be3bc21e2c6fb0e3205aa002caff0e8629b40028b8321960f1223bc0dd12550f165468aca800b00145508c27078a027c3a18aff173e30cc06a8c4721d22c1c01b910f17310f16002874315fe2e7c5d0809f0a7230e41e28ac108ee39ec22f8b2920b6434223bcb83078a1df40028ac1013e1d0c57f8b9f186603545d08401184e11dc1cb874315fe2e7c04f90e921a21b6479080a500161b7a23bc09f0e862bfc5cf8c3301aa14ec19e807d21d24344030905b172e1dd436f8b29167a004c7fe844322550f1604f874315fe2e7c0028c3301aa2e0c5d0853b078a43a4868833d06da10045cb8157167900165c1874315fe2e7c04f8165000a3124285847701a60c445dc4477813e00142858b830e862bfc5cf8ba11542100409584ad006e01843c78b9d08ed139e96080a4895b027c002874315fe2e7c868400595fe1d0c5cf8ba1154200141cb84ad0a760cf40358b83013e010426784d70342002457e84e712220ba445344e78802139a256c743173e027c06a80d3095a310c5dc90e504e24082002caff0e862e7c5d08b83154200125ccc71b02e2027a3bec037006a2aa2200ca8d0ac5001604f812b0e862e7c0028b99173a1df42004b9d8886027c0958743173e3094025844b164a04c47fe8b39172e2c0a5ccc743173e2d9e04f853d01aa034c6218bb91a622a765818b8705522fba002c12b08ea1e143b6800501aa034c2568c2517720d1c5078a9c800b11d43c58b67000a3092550caa10e852e5e07986de970718743344b7b81e645025bcc1e51c6d2dd6225847496cf0d9c2008f1908e92b7e06980cd1569158e0258049173912b606a8ade813f1d0c256809f0ac62d9a550c36d15412d9e2cc853d14ce0c541898edd033243b2591cb2f06be2c8a5adc08d012a05822b1c09f095a1d0c21b853d154201fc189819721d9027e256809f0e862b442b1865d0e86027c5688aef16a2158c15390c51691158e2b18b4915de2c861548b568ac72dc402685970b0e2c848658b5103a22d6c57790db14ce00dc09283cf01b22dd45b3837716c62d3406b90d516e20da4020853908fa122c73d808116c2074c0258a930ac52dd630e84710cd12d6e865861d086e19a2590d0cb0a7a45545a881d107ba2d841af804b0a760dd419e839714a22abc57790db024a2d3406788ac95ff18a421d44ad813e12b45ba4aeba5923162256c74300822bac1bb84ad15fe03a430e86651cda01345744aff895a161c21b8a670b2e0f3c0708377008218742c7853908fa199473d83f3009a39b2256c43714ce01042c785970c5216642c3853915fe0f3c242847d01c239ec1f9804d011a03042568e3d24d92bfe330843714ce0ddc29c840b0ade077c5ee4aeb8e862ebc1bc8aa18c5214ec808833c9533070410682390e71027e04f87430a762a641ba8a51067a0e5c550912515752a865cf85391cf618a454fc47d08752a663a180b70b1e165c1f9858f0b2e18a429d836d07ea) (ReplayFast.packedGroup 6 0x2aec2a38181155600141ee8abb06420f845548ac5089e06461fb87ca830303340888007188602dc56380c7154e283c55983dd1576151c0c8804d21de06020c8c0050a7200fc48c853f156106068e2811181aa14f40038d3102222a7202cc05b00b21e842b04111800a031c088818115ba0c8400380b715ce14f46988ad30a7e00f402d80c30322013c0d2837b0266020419981d50ec62b543b69106834b001419692d48323031c56e8005000e02dc573853f0c3a18a4567819106f62b84235844b133d06460638acf000a0c8400380b715ce14fc02d819115c2112c89f4191818e2b3c002853f000e0164061853913fa2b5488385470ee6246c3938f1503522b62052c05700b602920c0c005000e02dc063811115ce14f46988ad30a7e030c30e862914560dbc1ec8181032211a428e90530bfa2ba20c8c00506de0cb431492d9087906060298005065a18a40c092d90871060601e861d0c522b3c2348f1515b227f456a82b312e104460888157028b00141968629087d044600380b702222c3c29e8d3117160aa460041118a7a001c69880b7011a013401e8ec107c20f740a2862b0c3a18a42578a0f00b2030c002832d0b1e166429c8181034a1abc1728191018208cc0888b9b0a7e2a2c8838b810a8e1dcc4c2872705e606aa088c3dd07c2013401e808d1d82187431489a909c6137c4cf89b308ca04442048f1704de40820d2c24f01810606314862b020505160038a0f000a14e45d28b891856314c29f8547137902de1be8a9a814b44ec086409f834a042a003c0d301aa030c314862b056a2b7c5dc804d011a00f47608007020e027c89c8bbe813f034c56f82b501aa2ee40618007009a00f40468ec101de027c1f08bc0813f13f40b587170e0a4324221844f14562eda003caf71636289c5998007078a024a003cb1b07c22f045138b33009a00f40468ec115ee00142cc85870a0213f45de8bbf178e0dec09992d90782196c00f8bb720422f146a08b910126441c3b386fe800b1d0c04f8007000a2b7c5288b66800b027c05b812302ce1c643a18005016e027c37d8093014a10dc5338397080e45740a28a510302289c5928509165506060528743000a10dc04f8b390a122d020a2c0a50e86001421b809f15862ab455584fd22162b12052c09f016e048c01b80070e86001421b8a67072e05145288adf0c7a02940c087190e36101c55a89d91575060604f8743028a29440038adf030102963a180050a72029231ec09f0e860514528800715be02dc09186fd0c7a446c04f8743000a10dc0038adf016e299c1cb8407156e0a9c8628ab08c7b027c3a18005086e0514528800715be02dc0918a67072e18f237ec09f0e86001421b814514a2001c56f80b70246299c1cb86610c7b2b1c273d11b080f3c8437d84e6828b001c3a18005086e299c2cb8587079e2d9c31e86fd028a30f45e2871f039a2f6a0a2c6fd000e051439181d1039e2ec20a2c36906be101c612871b00a60512391cb67016e002404f471f8e3e012c1ad809f016e048c5cb86f5168e289c597471f816e1d0c002843706ee027c6278c2d08aa4b6455046fd800a197c61f85390e86001423e8e7b0b0e10dc32f84850272163c003863d0c06299c2cb83cf06ee01045758a8f01623a1449a463d800a19845b38743000a0ddc29c86fd0ade11f40de81df1cf61c7c04f80b700120d6c31e471f816e2f4c1538b868dfb001c002858f0b0e196c302463d816e2e141538bd0880f2d9c04f8181816e048c0b8415d81a605c20a2c6fd0b0e1d0c002843714ce165c1e7809f016e048c020858f08aa0fd404691531d8102de3a180050a7202943a18005086e299c1cb809f000e2bdc0698b01016e2c0c1ad8b090a120514203877f0e3e05aa0a2c007000a2bdc2f58b110cb62c3a05bc09f000e1d0c0028af701a610dc53383970a7a294455480b7161e198457c8129028a05c438c8f21014e081c105929f15e505163a18005013e10dc5288aa90cc22be40948145159a2c2427e83e11615051604f80070e86001457b80d3086e299c1cb8f39229d02de3a1800514a22aa404f8437000e2bdc0698a67072e051457c8a8d016e2bd406f902b159905161af80070e86001457b81cf14a22aa401a809f086e012c0698b0914ce0e5c094910f21261ba427e914f16160f8456640b786be001c3a1800515ee073c5288aa9013e10dc02580d314ce0e5c0b28041027202dc566804d1e2e0774579820b115a057408e90ef15d902de3a1800506ee04e40208e8515ea151c5548437000e2bdc53383970b1e166429c80b7229e08e412d86e910f61c8c040906103ba060457940078e86001421b8a6706ee01042cb85870efa0f3c0758a9b000e2c3c31e8b01028a07440e28af9223e2bd231ec77d0e8600140038aa90b0e10dc5338597079e0e5c1ee88a6828b027c0038743000a051457c81290efa2aa4066803506ee161c21b8a670b2e0f3c54d8b0f0c7a012c91a4145813e1df43a18005000e2aa4066803506ee161c21b8a670b2e0f3c54d8b0f01d60e5c02092691e2a2b34027804300a6453c5768b010dd2047482240078e8600143be809f000e03340638aa724d2436c55b82a71561001e0038145013d001e3a180050efa14e45718a6d000e2aec052c47d1cf5001e5718a6d1256027c09189110e8600141bb8587086e))) (q (ReplayFast.packedGroup 6 0x13140a78160897b207c31987d90c26216c40387fd0da24aac34b8857097a2162403ced3109d184e3098e530fd638e476988908c270bb40f585d10fb219c47b08eb10fe61fbc309839f1c91184e7b087f30e5a1f640f585b30326085a019c7d90b6600cc3098851100e22aa309c2e90c25201e29885d10b6619c40f58e530fe61fbc39687c305da064c724866d873e085a019c7d90b6600640198807109a21dc43682ed1ca6064c0f6866d051e1fcc3f887ef0e5a1d047248ff31b5e0aac156832f03a23dc2414d0f510e1207e01e803f0fb5206e31c84e11d3d1f6600c803d007e206c40f91d310de214c41482f50fb120a646485ad003221bc01e803f231e1f663ec889e8ba7174c959481f9036234443085c1123a16b440f801910fa0bdc44b481f803221f48c788b303f243822a2c1ef0a89206e2da8019103618ec40f887d05ee174431991fc903f01c400c801b036619fc01f87c90d8e018c2dc886f119223341768f629037225c8e9881a8ff3138434c47c78f9224623dac28d0efd1e0677386f58e6a4812336c63b0ff116f62e485ee89a73f745ef8e48899b18c479f44c3923a49f44704019803220ba0d5c0470de9006600c81ab0b7a010487a8f6f0f6a12f425884cb099a187c7d5890111d2234c1c18f930b92173449789270aca241a0d5c0190b7a010487a81ab1116223c31c84e10986110421f8471083a108c446866d112e23b43fe8ec51eca222426988990c6238d2336c5bd1116138431c803d0082176433692b311263bf43fe8ec51eca473c444466d911600f4020833f08a2473c3c088891d8a3d92261c1ab09623eac26b88988357010487a85bd0356237433684b11f56244c26984c3118a23bc1c18f930b92173448787c7121919b602090f5035623742de863b088210fc238841d0846244433687810ffa11444198699067e177c95985c9121d19b6020843f083a16f431d85310ce219b448986310aa519b67628041087e108c47785bd21ea244420e803d09a623141c188a6835716f431d867103561ff433687dda35e2102336c531008218c47d584b1087e10742a9c28d0fb906ae2de804121ea154c0d588328aa7138440f41ab8bbe16f431d87a91dce0bbc0d591af10524acc2b2827b0d8e19b430383dd0aa520a6729892e8f8f159490c46978c623d7a00cc69704de0afc3f58e390fe61eb42de804121ea21744198645003219942ad85650f8e136c4888f67105220e445f88dd0b92169484147c78b7a18ec3f58e390d32172441c40198fd638e442e85bd0c76006426d86990b921b1c41c40198fd638e402090f510ba20cc2de806f0032045449585bd0c7601043f58e39007e1ea434c82b10b9220e46828cf30aca14fc689469784de16f442e863b008243d43f58e3910661a5c41c85c90d321f1c48848338b7a20cc495c829103d244648888dd09be2362419c5bd1dfa20ca34bc85d035619142b2869708e2246e36386628d2f16f431d87eb1c72246c34b869910531384414491b808243d440f48238c62481a34bc5d925660cfc3e4819d0c8a14e42de863b0fe21e0c34b891108a2107c411491189c2138c47746978b7a18ec3f887830e8e010421184c30e5610fc14584b105721a5c228860d240e210242ec04121ea1fac71c8edb0b7a00f444588ed112e473c444885d0b9a224c3228565120e223c7b487c71119241e24286c50cc5217631c86991e8e138442e48ed8b9249fc7a3885d911e12f4446480b90c21f2442e41ab8356202a456c5c90b4e3a7a25ec041084612f421f48a989c63cfa453d23b093d226e1c184b71f25043e023810e910b064c218487b8c223b9a433cd7119920aa46e444c38846010426145bd80821f1c2de44d3807a010426945bd9c7a241c44d886710f6235a269c4d30b7a48f243dce3d1246423c49b863104de245c25a804121ea23b432084dd083e19cc7e78865051a4a6a433ce3d120e09bc48b804121ea23b42598f690f321fd40d588651fba46bc49b477f8a623cda3bec20d1ad5130e261843e8e8701043e347238b4e1a2238fc3fd1de91bf62d98f7a8d5f18b421f463d8082188e30f843e8b2718b421e44af9e5622a21fbc4f102a10b960bd8162856b16d449c426f899e3dba0d5c2712369060626d8f748223133c020847b0881040e028804d0b3e164c13040c386da4922052c5eb06d21cf202bc057000a0cb4314888500ae001c314862b0a7a040c05280c315de2b440648b4d1a622c845a440c38c52015c002832d10cd029601e853d0a76291a02bc005065a18a421e805701a2029461f80d1000e2d8c06783151771029600280a500ae033c0628ad707ba2edc1908b1b00b60f845e0844f06821dbc37d915d15ed029605280c3061e02dc30e8665000a0cb42cb85870bfa43fc26a83d0814b015c06780c5000e2b445a683e107ba001c05b8a0f15262dc45b08b15000a0cb430e86290a722db4237844f14fa436c5ae4057814a2aec55580570222110c8188aa882230014196861d0c5218ac31185391c760dc421e40a595562aa40788111089e001419080a48223044455e80d7156a001c557830f13c50446562811107c22a9a088caa9000a0c84555805b0196032455e8ab5016e2b1c088853f21b62ac2088c00506661dac381915c800f016c06680c7000e04446218aa7016e283c5638ab307ba) (q (ReplayFast.packedGroup 6 0x189c14b829503f23f922a9c5310c6a154a314c6290c3e18948ff481f80320dec785480f823e042a202c367080915d60258574880f0334203439d8cde0e72019c28f006520363168d448fbb18c43ee47d98b3a1f62086c04b0219202e33e8ef68afb0bc42be480786b244d23fcc079206d10ae21592008fcb13c492747df8506466a394c35f0e511f763378fca82db19cc0b647d98b1a3e3a3e9c6330fc902762cb809c843b294410e46d989be38d2307c01906fe078c78f457581aa1b62168c6d10eaa0a3c83d857505a1131e3078f5c8793013402983f110961edc27a8053009a0e3c1f985dd0bae17148be87b1105a2084408883d106a49fc40087fd0fde1eb436887d3103a0f2419687d9098e21123ecc5a71062157431885408fa70ff42d485f104ce20342df8fe310891f1e2108a9e8f8b013402987b11c951ede029804f0c8e11f4210846a8f6316142c583f28f5703c408d90628ea714146a743ed9dda0b7420585b9070a175c29d85390c3a0014899832d07de0fcc8e790ad145a438c127886b09a24052123c0191dda0b740f1840b0bae0e143a983ef048e037473e86290c3a120c3ef846887cf0fb41f3474388ae3f0a399c98112f612e44c444618262044c08b846120d11c361068a028de700647364341803244a2086c35f0219003e37987670172003c1a0463d86420d6419944bd806a034436d44af8642445a17cc10b0e1a0be21ccc4210c8e2152183c37b14610aae32392a684270b9c0f6828f032618d42d887f30fe21fac3f7872d0e82398c72482131b5e0aac15682d506ca0734172c125172d09be4dd896f05e62602086c039201102f6090810c80e707f412c4071844e08b40c2819680df0c1c7d7406d8032020478a81e30cc9010600c804f1e9500f606580bc806718cc17492168037099c8cc4019803646bc01984af126e24cc13788b922be00cc257801b12660064441803d10ca099c13788b903de46bc49b82e90fe61cb45148922807b00f413191b4807b00cc257826f1172006c4998033235e24dc2d382e90c7a245c02091af006624dc319803d05ca1a2a020c0330c7a245c25e88d70032220c0f787f30f5a46bc01989370b4e19bc00c88830b9601bc036803d008201c403985f1124a3b1c1cd83990d92320a25ec03d0082102425e463da35e00cc49b85a70032220c2e5803d008241ec3f987ad0be20fec1fe88d7097b0e1431e426f8066006c2578933235e24dc2d386330032220c2e5873304de245c3a18865097a235c7af83fd1d751d0e8d78033126e0064441919112451cce01980191106098c13391b510c91a9e178918e895f006c41c87dd0c261ccc2d382ef231e190c319866f0bc21ae417e8f030d4e474425788871146136c452828d0c8212d420f816d0d051cce00c880e8c271784321909a80c7190c35b8f2a807f42040c98e630f6d006e8d786c700c6161401e803f0fb600cc00d8613126e218c84e82e71169184e01982e905da214484e8864803746bc36380630b7200f401f87db0032006c03881b30f92184c44c8869109e224444488930cde07ac2e7839c8c2701c400c801b03661f2401e803f0fb646bc309887f10c6247c7b189268c270a340388019003606cc3e491af0d8e018c2c28041007a00fc3ed85e7006619bc3098865109a202c42d909d03461ccc6b0853f1b21184e0388019003606cc8d786c700c61614019806f00da00f401f80730c2624943e38877213a068c4558c6d1ac2082c3974613807e184a397c1ef16611c7e31a8fe8806746bc019466d9ade31d41088db28c7b17041e646138d8e3d3a2a2c2a5197d00ce0198840897b00f401f81f91aed044617a85448067006408880330fd638e425e886f1da6222225ec4d5097900ce25e84b10066160e31992048223160c01985c90c2649fc00c804121ea0442309c3fd0b4e006440087fd0f5a1b442f8869704c646d443b826710b5160e13780330b92010487a88dd11361d0c47744bd897a0104220847104de00cc87a843f084624442c1927d11ba1c7c46c458390063ad4369907511dd12f61378041097a231487a843f117e108c46084c38c663de225ec26f008212f426d8f6721ea244225ec041007a0f2c1fd826f0066169c21f90f50846130c920855b0979130e01985e70faa1f4c3688e3924fa130c46e927911b112f6020843f084609bc87a8033007a0f2c1c283d10b82161401f863d088212f42c186310aba184c2aa83d907ba31a46c28d83204e324a2c1c06d0bce00640388289007e2424479887710b612d41338d68897b01b401985e7003201c4144803d097a160c48488f310ee216c25a826718e1160e019803d008218c42ae853f0c2632041ec8554897b00cc02084bd0c62157429f86130aaa0f642c18cd88c2724344718f7911ed160e0208e0f0cbe0a9c6e944bd8066172448488e111e6216c31c82110e610b9625882e4874318cc955411190e23b4c4454033806618cc3ec8111121e3d7c3f58e3907410ea631c87f88743006443e8ed3112d044601983a10222239a1d0c019006621f42e887d91136399c47d439d85da16cc2988193074239241ce8fdd0fe61cb433687c2873b0e741d492e10b050e8617685b30f561ec43ce87c50e5e1fc410b83a11fb900ce319881f0fb200640208033097a2134176861310ea22a44144613807a) (ReplayFast.packedGroup 6 0x1f5476292451c7d0066026801891d3011c8b180b900021b3a193c12b1e8909360c1824d00a20de48589221070e0c9a473c66f23cd238e03d92028317062c2d048e18bca49b245ac027116906de0c481b691bb26044a391f113651a0671d868106a9236668a82b71b4d22a634a88d3115227b246bca1509c6286a469c8d309be13844f348d393e613744f548d1a2ca10f2466c63b0c6e18e451b48c98a1634a2462c36708f123062858cde917f037404048b98c2613d2108c89b042226ea102c32d21120014793418b8316081445ac0250531205e02881d901011df63be88169167397c94848ab851e00fe173803e9153138c4f4489788261034040477d8c8e119c44b866306a63dfa108d1e9134d082663d877d04120844639477d8efa31a2453d0551c492296108853f1291228e323926e913f347c69485eb1a59226e44d89b109ba269244dc4e109be266a44bc647112d226628185011c3d225e8ea8662912726ec4e683fd133122364498863111a218c4b3489392a622444e88193141122461798964911b0bdc4c5486385ea0bc44bc423785de359c6b08cf1046e254215cc63b05711a06016802f0531094e12983d70b4118361c184b309350fb62b9860d0d02125a123c24707da484a404c3fd201d16de2db8799244d1fd609e8795898a1e0e1c7902e8deb0ba4319928e891b05fc0be86f50ada123429186088deb05fc0be885d0ada105c85246d9827a444a2e2c13d205d154e2ae8ff289af173c8ec44538366075c0ec866488a31044297427d882a09f405f84318f621812150c6311eb10a4614884d70542273a1d0c5b3210e3da2150c43105420a4426284d5136226647b487990fea0e82218c291099e26ea17cc36306650a86210829113490a6e178803284e702fc13992248523154c3ca84c509ae21e4210841d09aa0a4414d863b0c7228d426f8f5714650a6e31986d9053613845398f5f0fe21fac71c86990aee3cd41468a3e853f1bd493f429b8c660a7a148c5530c661e54210841d098a12c47d587eb1c720a4493f829b053f1b644cd429b8f2a154c2588fab0fd638e4148927f1db6108420e84d5098a18ec51a922714650a462a984b10f2a3eac3f58edb098a135c43c84330842187c20e84d5052218ec31b8639053e0a6c2b28a36853f29dc9138a6e8537198c3638a38852312c47d587eb1c721fc43c185ad0c661b643ee828d051e0a4414d899b09c23f8477e86990b8a17445208555067e114c228812105f10a7614f829d0542334214fccbd053e35f214dc4b10fba3eac3f987ef0fe216b4319855b08622024150829b19a6197466347958aa61314210862d083a1354267879490133e243bf4795896226743198f9f14e2218c50d87951f46296a3cac63305d24a3c51e4553883a131426b8421099e135444687950aa6265a3cac4e109be29e22a9c4c509ae133c26a841d0842223425885530f2a3d943cc880313963b5c93f8a3a8f2b29e447f8903151218e42d483fd0b923b9c40088030f5a1b4c2f892410a22143406981cf06d604ac7794553898a135c26784d5083a108443c888d10121e649138a790f2a1ff426b84c5150a108453c8639083a154c52148098866108430f84d7100620243cac6391f3a1e52404c8031dfa202453f47959dfa10cc30f84d7098a1e5454388098aca246a3cac6390d3a0bbc34c8efd0c5a107426b84b10fa21e543c186c7112220247bb89851e1a292a446c4b114f62a0c53a863911260e0c44687950f321e0c4018f931dfa17245488a950d8e2242449c4e109c62a0a447c11d02cd22365418f3d14e9218e2638a3c90a707840ee82268f5304841ae8b748d3f16a43d691b30f850b4623690670c560a5c43140bb85d20b42052c4df0b6e1a7434f87991ff5027e01b812301a61b3a008c1cf014900360e080110de202ec005800d013d1b0617a900a820f18ec323847d1026108415582bf0ab60aec0838e3284bb07f417d825c8b6f137c40185b70d391a3617d86450cca0c6c18c85690ace214a2dbc4df10064a4434685b70c7625d2346c8030fea137c25a8ff88b6f1a342db880309be1a743d4863911191a362db84df1006222c3d48a4a8b6f1b042db868d09ae12c426f880325221fd44478893112e1a7434f860b0ae21a0c4468a4e912f137c4018ffe9127137c40187a8912319142e98565067e198c2388450911f137c40187a909be200c34f84b110061fd426f8571111e3fdc34e488f89be200c4458a4a911b1a6c51d488b8b9a479224ec383255612dc24e4091812202d2444c37d083517b68e385ec910f19cc92f48838566291243fc2fd1db121f60bb81730ad91ade24286b710ef190c3334875852e0e32439d22922f921c6268852c90df198418f486d898a0b8a435c0f5027d006600c8f16834300640d0486980322fd22b6c0190ad9219600c91488c130064304486380323f921a8c01906a10e5600c839490c3006479442e380320b8a0a6c0190299217e00c8e6a90bb006485144a18032128242dc0191f5109de00c827690b3006442f4857803230c242ac0191dd1214e00c8f4890a3006478f47d780321f5a427c0191e25213600c8d62871b00641c6438780320e1a425c0191da9210600c8872907300647424833803239f2018c0190061020600c8080841731f41058d7e905f18c475148298032))))) (q (q (q (ReplayFast.packedGroup 6 0x1994034805307a51f9e48785150d72122448f815b1c7a43942f39053063e198451887e7113d28c66a88d2919be1ee44f2491f8912190c48784c50a2a12c435c8e5b0bce05648038e3d1172192418486650c060bbc0ef820b044e24fc49d87d31299180e301856e921f13c40af8a3f090a1ae43218fc70916122426d85e7061238f4324874302ee199449a8817121e43940b0490f921e329c6de80c9123d243e5188ca1121e0a946724a3f890a1ae472d892e947b28ec46a84b3120928ee4638915096e23c2036c0e300d928ce278892e913f227c51989e5198a33ac2f58cde947307347794a37a24a326a49ac37b083524be49a892f132e12d44c740dd81ba01b251ac569010128ce6af8d329463256c1fe8954879b0f2c2198437079a18ba1d0c4b50741247e6848dd91b3a329c006c11f001902d604780b487a3161c2cb83d0879705141e5400d8566003248dc91b123e35940e58daa945b34fc5a8866d15dd28560f1889288ab11545514a0f870a4672117c5870b3208ba1c9c42307263d9c9184a098b0e1664116458b8b163f122c2c58523dd0f2e81f83ca93e70ddc19e49ed871a0fca21ac435124a0cf24f5c93f05d225324f4c1231de5279e018884b065527968f58e910125219e4f28867199e0a9c6bc49e590ce0a941518cba93b3169c2d589e493a3048c5cb46858c661a120a8c02702a1075e13f8316836f075c0db491b923e246a4dec101250500a601491b092bb040445a4939870a0fca49bc949138225744b889830b561a9a49ac991126a269a0a8c02b02a124d625b89b89267109c21191e2925f12cc25c89ae9257410c1fa492781121252492c53b1e4d248e0c4803082f3034c0bc45b98b7205e23d9c7b3219116e606b85b8923f073c0e381cd121a35ca48ece8f1e62448a48dc91b121b3a4c486491b839207446b648b5916a054219bc0390a7e0d9419b491980a2075404048a79ffa347a44cc899114d244e06880d518cd2316081917c917f021489b47b981aa1ee245dc361066522de6d98dad054a3312449c04d117d223680d8c9a802f005c05a47e1856e307a3eec891141912ee24884ba8f73031c6544179991a1f9c64c417582ea05e404046778a1236fa324c3051f8d189608f8cb28c07180c2ed86488c070c7c09b80ba8b730324647459d877e42222cdd05707e102462e180908b23014c1b680808b13142c46240a7841a029a256d1d70e2d0ca6194843e892b1ee405c446f809612b21ffc44921e50f3e072841a846f117c08c40958b72499200fc095003e08dc2818b04846f2c3400fc095003e246c11b83cf1876142c32f8c44879f1404281865f186908de04a823717b2140c5ea4237812a08dc28182a517e108de1528bfc812b244c00f891b09ee2d945b7891909f62dac04a80d7169e0c445788b59054a2d4a04acb6f0cf619e404a8b1708b2084204ac09516ca08dc1b0843716bd08de0d58af0812b196c32f8b7303a22d4a00fc2370626007c04a8bfc803f007c33d8679113508de00f867b0cf213dc1088c56817705dc040409597b20a94586401f812a0bbc2cd859107de0cfc7d2801f0b120c341848605046e02ec33d8c571792137c4d589ad0bd61f8211bc4fb18ad02ee33c859d0b1219f433b8c51180e056430140958b3616441fa80db07de0d2c7d286250c364ac400f80bb079e13ec27f83ff012a11a409b8081046e22341ff84fb0cf619e433b84f708de0a4c4318891139e26c44e48893139a18fc7e785c7129e270c88284950fb9223633c859d0b1219f433b8c1918220c540ac8be30c0708b43d7423781b619e42ce85910b1219f433b82850c06445440b825904521ebc5f185890b3a08a433c867d111a08da237c67912f10ffe33c867d13150f3e05d859b0b220fd406d83ef0696007c60983cf18ae0c4c5ec8c57062a2f0c0e680d70cf219f445d88b70c4a186c3638a6b07fe17ac62a865b188a11a4096812f1d2a205c1578ba6879f304c33d86790cee273c4d884b5189a2ff41668155168902ee2cd859107de0cfc7d280bb18260f3c17a82f318ae11bc0ce8eab12e511be2ce859112a20c5412c43cf982619f44c28c571d560c4c5ec82af12cd02ee33d867d0cee13dc26f88af135625fc1e78ecf01761ff21e7c67b0cfa25fc179896c812b11646078b13167e0b345fb401f987619ec33c86250c36166c2c8889b003e11bc2348b2706e20fd433d86250b36162433e891d167605540a98095079e05448a1843e923b310433e830d0626302c5ea8bf1059a0ac44b3401f8c4a186c61d867b0cf2226c958859b0b2204bc089802501f22cec48e80db018208cc1f78459069630d400f827709f206f45dd8c3702b2407491f8abe923b166c2c883f4923731045bb850318ad0f362c38597079924665b784ff16d1245e7979122922716442cd83ee9223087c8d6490f9bc21a8c6f1490d921a243c0e781c11b19243e4868d87038a36aa486c1c303a207346c449099b1e07046d6424983060922483d04b0c79240e09988649203187c21e48ff849623ee0ea81b290eb36a46ed85eb1bc9203614b880c90170bec7d1880b215e21d2006c239001919b609286de841719b4635820a91ef0dd420d4387870e3ada479c52b0a4e23be09a80e9068123b67318e3905260bcc84642138fe61fbc1098ff28fab19cc1fe83830be2) (q (ReplayFast.packedGroup 6 0x195e06781cd0cad09ae044826a90af33a4701870d854a379a32bc20d0dce1c322fdc379102d148613d917689f303ac2fd88888847195c31744059aba13fc6a843399222087c013917e85c70ac4407416b93d60b9c176898881632bfc0588fb1211e215c21d40b182d602c417182108163057c0b5842309f202c419c43f383f24a1219ccd5902c6338c713812b1bfa3b847d190e51956031c0b882a50e32378437d92af22ba343a100c2fb04e23e8c18b925d044d02c60b583f302c6052c0a3867d084611048ab840501620cec1e3833900620804745904c880b0b8c49743f382c605ac17180b3125d05ae0af8a4313ee04f427c89dd02d6243c1f9828f03da0b5478487f7080a394c54b44059ca63cea0b5c4f9148627742118d3b02d61c6c7998df9148a10142118d3b1bf214844ae8df4880b179c20584051be9291627c8a4313ee108c10889dd1489290e4fb8211084613e48d58a43148b24bc6fe49f788463ef21efc37d079d0ef61de83de93bb27dc17689dc93ef27dc1738a629487260417489b891d3488477d46f1843e3bea001d16311d21b3c37880032031187e0008ef28bf338a4688844b1c29108e21184f489f3108c27c85f912b910e630f84388bf3108c2fc84f989ea13e2520c2830b761f6c116885303ee065a51fca311399193e327862e946325d4179898693f307dc943814c892b031c24a47dd8fba254a4ecc0e5016926f61e78162919b233434e495d82c642e4220485983fa0bec788432b86ea0dbc19545f9882a103c36385f88ea716d442c45f98de619ac2fc85fb063d108e211843a893f172472e849e89f313e43a94933818649d242bc42508823f0442b491f923e388a48dc91b126524de30f86628ea71d4c49b85010a06386a3a9cd531ab213fc6a644f989f21d4a49bce210a16389a499cd5b1c52140471744a9884612942544927839e3bc248fd2b71aae14146a84753924e1d4c6aa491b9236247a27cc4f909fa13ec6a549278a0e142470e4923818e249a48fcd5d0a0e38aa48dc4f909fa355a487ca5514c924369168e4891bb17543a448d39a0e345c2a38cf4916b385c71885471b4d1b5e2da81ed0dad22ae645823919e922a61bf837b0c0d21a6002836506b230b2264c4c910d11a26026805307e10fb634483ed0d0d224633886371f163bf242cc5ad129120a62d888aa8ff3137c4d640dd809a03723f0c34d00611c8e2d38ebd0e451ec62d38eea85e30bc417b89528f07037c49a470b86420d641a246bf8a0605a2354c38d0eb919563b683448c4f448c64d400f8f96003c38540b98dee02e20c5c627031516e631588288b13031c0b444058a161012290c12b0b110bc61788890891b1b1c246427d8bb209f20d4c1bf0351115622a8a48860f148418345798b5215e2008c0d700210d46326835083cf16e4704401d803a079a0c4c90d1235061e0c4818703cd188e28486be8c07034456045bd9c4a41246e244a58f0613d21fbd10d064a188a1f9c8a911a627e21e9ceb31d7216f21e6c53b0a72165c2c7928c8797330c67385eb19b90ede6d88e010bd637d21a7c14f09e90b6e0298487069e248a102c0e921fd066e83c85f0820316942d5894881ff037c7c340ed8196035c64d409784a6025a05dc123023a32ca04dc12302523332014cfdb09da00a2036c2b31b4900a632183d30d7219e42f3802906f601b41e783c10bc213c43548145079e0f0c1db82db0135027606380cd18b901b627885e707a6190c01486b901763f1c35282fd00da38f48b68679013a03b40a2809b0b46422c17e91af1c7a247a076c43309aa19543fc8888817701b432186b90cca38f48d782c70c260c1418182fd255a27640cd891e811f36dc67b8d8b0fc23312036c02906f6190c1e986b90cf2179c036808f1c5a02dc2e085e109e2427404d408f8cc238f41bd85e706320bf411381df0c0501b632183d30d7219e433282c71f8e0c1418182fd10b2089c080801d0c5e10cc499402987a600a42458153011e19841bf86430d72179c18f81e300da176c2b740298c860f4c33c861305fa00a41e684f1013b03fc45a40298c260bf4014808f0c860f4c35c86790bce0dfc04e84a5094610d421f409d8cc20dfc0b18433063e3be4500895d208100a6309864307a619e40aa8145020200a41e584f105b222d2014c48b011e0dfc01485db0ad202ea014ce3d0c86023c1e986790c2605540a286a52152027484e802901364a2c3d8409d8c8619e40a284a50e5610fc16c8204811f1ae43218665013a0f4c04786791f920bf41818a5302020fda04ec8dd09e21ae43218665058e0f4c33c8fc70bc20bf4181809d14a626f4076409d8cca027409c886507e611dc9418a530201237630985ed8d72190c2e3c3050cc90f4e27683d28ab334d467782b31a5d144e08d812519f50f4e1e9890f01620e142f084db0d7219e432184890916401c71e90e514620fcc33c86b90162190c244848b200e28c426a847102be0fec71e90070c863f1c17780b1016613640b286490cca156c40b855911ba171c49b85130b4a17b22e3c5c70b96257a518c05310ca1a043798fa6921f243c1e9491f841624f449d894d0d4e24fa487c4d502c1227e2e0822c8fcf04740948cfa8b7317ac706417982f216e21e9c6b90bce190c244848b123e056c7e385e10fce038c181891900da) (ReplayFast.packedGroup 6 0x27e41c5461d824240c212dc55104b5182e18d8477063d180617e86aa8bff1f74431898a8bfb16cc2d68a728be70bec1708fa3215e051c0a587e1101916e61a6880c8b4314cc2e786e08b33132418040738bca01ca16dc2ab1026079416d4005800a17ca2c6c0050b19108e0028422877b00141de4597800a193a2c7c0052155161e00288e8831700140c54097800a025a2b1c00520d5024600280908a7b00144054387800a0e1a129c00504a50936002824c88c3001423043e7800a0f9a29dc005244114e6002926a8a3f00147714517800a3fb2289c0051d8513260029194894f001474643e3800a0f8a24fc00520d103f600280fc88ff001481f4455800a1caa222c0050b4110d6002862e8803001433e8813114604c493543d186420d120b6c16d0d150c1e1838ee6879f0e3c3ae41958b7607e40ca43cd9346138c4d743998fbe0a0c0fc8a67063d0cde4af82f513090c1e39a858285b70e6440942d189c6127a15aca4507e109b678d8a42845f1a24354422d857e144a115c0eb0bf908a606286e483bb16ec2dc41b18bbe06c20e2c4b71d6a3b9c30583830c22476c24b41a986ee10d201fc5b1007d06961898648834316a43ea41958cfa0b420a2c1cd094d037631082da816f1954367405789aa1b6a00bca3b147a3d0425c88c2800b00140a2400785d60ad2002c1a50b3218ac002815508da001c4f1830f0009001e00281590b32161c29e822d002e06640038019a35e05aa00bc5990b0e08b432f8661032a08aa003cafd16fe0a9c5e640058032001c0d280170cb602dc02880dd00a6013c53b90db000a21a406e8a7716a206a45a4400580a621a4002803b0086013c02b8ef281bb03740e881c5172503765ed81c3175102de003801921b6005c05b858701ba1a4c0af8599034a0c1c3e681a10cb60e5c002832d07a2289c02b8a7713fa2b2c439816b000a2dfc19b8c0081bb005c00c81a5016e135418340b7828a13540d28017000a0cb400c8a830b1e165c29c853b21ea1224245928b0d72215422a83ef204229fc0ad4017803218740038665016e22c40d2848b003218740038665034a0dfc4278a00800f051400c90db03c206943308139000a00ec19685970b0e001c8568865080221a400b80dd06f60f04546804112922b2c02b826c81bb069400c81e10272001419685970b0e42b443286610cbe18742c785ff051239bc18186d5079a132424088e0802f006400390db016608ba003c01921b607840d286610272197c002803b065a187429c853b03ba43d4244928b01ba10044348017129208a400380eb151a0104565826d950a3bca115c005180a316456488a5171908a622a81a4802f038c00b41dd8032069433081390cbe18742c790a10312122406e845483130dec28e8e2c8033051426a8145034a00640c4837b0a7a07740cc8a090d8e147a0c4c1a50032196c002832d183a29ec32f803b0a7214f429d818921ea4a2c0ee8199032e00840e982071412158c054803101de28b492c844515ee2c3c1368b0283bb069400c865f21d900662c381a50b1e2a1c1bd886f0c0208ac4de822b034a187443786650272161c54385970b3211fc28b815f02c627641148a2b03ba0062115c86f034a18743328a8706f6161c2c786010b3214741e7822a950f21bc30e86650b0e1664543822b845a06541154a87834a21bc30e86652196161c2cc822920421152437c86f03492a16091811d15d92a0e24281a4888b048c2224a7f894613d2222c12915f108ae2cc8587045600141968444879b069423f8515079925261178949000929f622f8116832b14f40ca4a7b800e2d8c06b8b4c94f3077c95e494996922d5c55788a516e121ce024804716311c9e2f288728db701ac032841a888b1114966894883532d2c58a8057000a00ec86386db0e4e2a4c0d44a7794ee2d4408f8b1494ef04740948b1c94eb047c0948cee94cb25d4928898693d7212c21d490993d62422302c197044d16362eb85a107aa1812087c58d14ca043a464c8c91a5508ee11d89608c4b3e343124a719bfe37ec2828df68afb25844e2857d130d29be113920904590e6645182ab07320dcc02046259a8632e46488cef001e3522289c5130c4929b601b803b19b529966e8895d856e363a04ec09d12ba319a2c6c11f14d915462c68b8e801b34446d28de31b86003465641b58aa206d2231c12508c5298e69c8a6514c5118e08f8cae803b118c00e4a6d8562043a495d173125529ae51a85568903120c2408080946b159c51a4a67a4ba11b2532c50109fe34da038c5c100e1085e0c985b1042d2026270880924fd298e6fa850b1a75296e3cc88031dad295620f84dd02d9294e36391f6893f107c24f4a518c821ed210ac5ab04ce07ac10a48918a662242243c6450ad206bc24341b1836215a42ab4a4f8bba155a525c6210ccd292605091ce91cf37ec67f84491c051d2631988e684eb176413a8748873b07b41ce4a479b9e34041598d96801b03240064a2b8b1e28ac1fc49e78c4219921c6c38d13cd291695a924683cf079c6db4329a51639ec1944a439f0a205c33249f7810a2a624f5c1c3039a362a4aec09d018a3242488c9af05d225fa336c1cd019219b2487c325211106560ee81948bfb17f447b4889a3523f4a202c405111123264648d18913307d485a440591321012444c8991aad))) (q (ReplayFast.packedGroup 6 0x37041d9844b1b760e9c6e2815502b2347c6d98c75010e03b437787130d560e8a076c3eb01d90e8e1288d331b66331415283a2874f33140478dc104a234cc3df83fe874739e46d6410b84a234cc3df86d4811f22dc33082511a66023c6e1815918ea055468f80871b661efc67b8cc5023604dc0bb8e79058e1aac43287150e12042c15486b11b15023e66282511a6622dc09b808f1cf21efc67b80e906f620e46c582b71b6620541e2408f9b6622dc1d182511a6604dc3df8cf710c60e9c63a80e102a6347c6628e79060a0b3408d8105011e1be441c871106ee0dc40a18db91b7612cc3d543b384a234cc3df8cf721e633121d3cdbf074e09446998db3074613ec6e287bf19ee0ecc51b804d07d636ec66283c50f560ddc6dc43b3874e094469980db146d0e8e28d882d07460ecc6df43c58de623ca1d9c2511a6603a41bd880d0de636b21d1c8b707f6146c41682511a660ecc4c883a7074631d46dc80e106ee1bca1d9cdb30962146c1d984d9137205840598360876736cc28d84b104a234cc0a9905909b2227c4dc836185da251a128c16504a20ecc6e1860b1b82189c68f8cc5078a36fc1288c75019a202c28d84371b720d841d284e7080e140c3bd8dc50946187427a802908050f16662825118ea033440583c519360f841ee8dc51b7619dc67b80f1089e1eca33bc6271a3e182c87c8dc0878b094463a880b123909463138d1f0c1637043ea8157198a370c1288e59220633dc33b83e11b8a13f41e246778c1637043138d1f02ae094472c910319ee370c6628dbf0cee0f0e06a911884a3189c68f81571b8633143058dc104a236fc33b80d521e203c487c8cf684a3189c68f8bc90faa055c6e180d904a2146c4378691012e0f0c49747d58faa33146e18c9b018e202c3ee91751b891f763138d1f198a182c6e0910b19ee326c063886a8fab1f54313c13d0c1637040b2851b1792229c06a80cd018e36fc63a8c9b06f6057c1e087dd20a518763058dc10886115c458460b998a187468f80f30c16213c878850b1b7e187468f8cc50c16213c313461d8c3a1f847928cc50c16213c28391191f0633da30ecf250c3a22346df461d8c16142c7c1861d19ed22363058cc5111a3e0c458d0f319ed223622192af0dab33dc1ec844b1b75189e30580930df23cbc1f0888c8c171b542218dc5089233dc28081650c1631d44748d1f255e0c7a305cdc50a02202c36a84471b76189c0b487190df6331423888c102ae182a313c0d5018e189c6df46d59b8a140440586d5116233dc66288ed1a3e36cc7c188f3854a36b2476ccc501e623b402d8e8091db225466248e9998a03cc06690f08dab1c3c382878f0da923060498d1e91631f2c66240ed99360f6480d80ed1b7d229e4f28cc4914b012c01d83592125218e3df8cf701e23312406c86319891efe4068cc502ca1efc458480d863236cc09781130056331483682a91add1bb611385851131146e3768cf70a3637049178d1f026611ec7fe451b998a11c42678dc30dda33dc27b88b10262146c699852b0a5e213c40690f121fa03cc452451b9162133c23886ed19ee013c27b851b11e6371c1b588a7088643ec7c18d1e914f1bb484c8cf68a371bb467b88b1026213dc28d8dbf06ce229c68f913121f522c64318dac914f1bb467b84eb14991e263c4871a914b110c453487383a211ba437c16506391bb60bd86ec8fab055c68f47a9a06a4542376cd3309ee33141e2c11d078a40ea313c3dd19350c9e22183268c3b04ac63a80cd02d21c6c79987a91b761c5c79783eb0c4d182e6e08dc50c1633dc224861d1989182e66286ed0c16326a376cdc11b863714283812b018e1f5437690f087ff0ffc67b486ba3d61c64434c6fb22b91ac63588d6e8c17059407c8f810c15218e1528db2909f03540638dbf07c2326a406c35d07b236ea405c12319891f860ab8dc28fbf031c80d47dda1ca0f5c264902083cb079441947d589fa16223e6c8c119c11d763ae90af1da20c2405992ac8ebb07e405991928e6b3a4c912472b88fa4a2236ac71708ea1ade02d81688d6339dc0c18e9723751aae166886a821703d415b810a82db325c1598c8a800f1ac40b686d506060c2c1778f030526190c8d786b71e363e1435591d110ee215401489cb129626dc4d684b5000e18c44df46e18bc2469c8db8fb88d6305b417f82ef0d6246fc370895112da12d43e946e186160c2439586e112dd1cae358816d05fe0bbc4ba85a70e56463c503472b92ea0c2c18486e4893f127c76f46b18e561ac44bb472b86060c2c4ba86430e691b9678184ed0dc905b617e816d12cd1b9601486da8dc3133c20884ed0a5905b6181830b05fa1b84372875d00c63c0c74c84f109b61cac4f08a6114b20a3452e82ed0b6a1904319841f096a05b2395c6430e551d7637091af0c860c0c18582fd14d21cd6781872a8dcb1b54181830b0c861b92395c0290ccd1b96332866706fe3c6c42a46e18daa0c2c18186430d551b6e267852a8dab0bf440c86d5235e0ba442246d585fe098c40a88110bb61cbc41a46ab9e363e1442745c790fa171a354c6a905da0ba44ed46a994be0b9c4f8469386360c7c1778f508d17178484e46559e0600a2294c4cf0a51180617e86b911721802327c2f70c76477a324d18111da3942317c647084210d2265c6c902f61024265927a8c57) (q (ReplayFast.packedGroup 6 0x3bd44c640038006005e2ed800100ca01a403580171e0600f420d86b3125224c447580290042248201ec01723e62112011c25f1101005e00b801a804315bc2ae8400802f3c0c410800100a6013400b87e5009e34440298e15089e0fec225850d0f4a1b447d58067004200fc032806900d620f420588f51dea207200bc67f096a008c01f8e9909e2005c39288fc8047013c01e8d0d0a0e008c677403d896a19fc01e844f089638ac2ed805300a201a403584f1002e23e4392856f1b4100f6029804f1c26141c7c680238c86069443b402180a6013c2fc400380ae0006010883d07920134027810b00460004001804319de342c3dc803d1e5e1c5c05d81668087008c000800307920134085804300a60144026804f10221c9c18185591029010e3dc84ad111d000e0298051009a0c2439388108003008c1e481bf0d12136c026810b00ce0194029805100d201ac20180011b36367c42380cb06b62eac2e582ef0ce24a4440087fd1d363a94001808f046a17ac2f487e31c7e0c8c04580b90685000e1778263061208fc69781f107fd000620183c9009a042c0298051009e08e40478309060600046a48d510ab234d41ad81c3023e000a000c3c9009a042c02980430f7204740b384950e2e00048b1819f05663bcc6eb835b1bb9100e1e4804d0216014c0288043009e342c67a8d071156032c1ad808f06120c0c6778cfb0fce070c30f84948047008c0df83c480470f24011881500a2014c17b8d99034620d42ee8fd88047008c40843ff823a12520dfc0210792014c02683f1107a06fc27980290036014c02785e107fe208440e83fd1c22342c2258e1e8803014c028804f1c32368422588d2837f13b4344410384ce023a011c053009a2312010c02300423b64033806500a60134034806b248e040c423881105ee2052010c023079238240298e0706b6013408580cb00a236640278d03004236040df81ab19ad0e06267927a8047014c026802309b60fc2011c0230792014c02685d70862001c1e242cf87ae208441382a11061008e39280530ba61a54177806700ca008c026806900d6491c1c0859f071e0cf48d787b7059e100c3fe8ec50da2101c20080171d6a116e7d588f4880f133c7a944039dfa1a7431c88e4859f235446788c31196263431b85cd1dfa18c42d6841f0ffa3e644488e411d8a0a2c16790a720062282200c40111a90ffe029804d12710f2635c83c50d92100c3638689107a0ffc26a83c887ff0ffc26d85c90f6e101c3fe927d0d32237c4c68f5711b5101e33f80170da2160a201c7c5108910063db88eb122a3da448283ff898a0f221ebc83d0e4a20721e2c06700ca01a40358846877b3b3427a427b8c664aa212fc5d50bb60134034827b05fe097a1d9c2fb061242a42c2858b07e90e9e0a791128747413c22080c308c90e7631f84d6871342fc4e541f78b8207dc22243618166283a197c641096a2952173ca6905ce27fa172d0390b2d0b4626285c484bb0e3c7ba867b07123ecc31583bc84a73b9428f83d710b1094626f8797100221ec24b42478bca09720ccc3c913d9044624f845b1f8500fe23e8028803746bc00d8981033226ec01f895b13720ba41288110807f26e416889910332091c13d89b30bb226ec00d86c7048200fc4da85cd04f626cc2ec801b13020e744a385bb232e467c26482530e6a410a01fc6c7130219142b2896f04de483c149803f128d0b464d98199137626e400d89810c623f3c4a382eb251e25ba0ccc96f237e26e4123801b13020664128c5ad136506664dc82e90c66066435d89a704f61ab47ad84db133a3cfc16e8990848f26e4319801b1372260417489b712de091c13791851375091e4dc89b70b4e38f40ccc6a712b5006e00d814b105a051c12385bf033226dc1b090af00623ebc0a789a70eba26441c189b90c6624bc09e849d2556107c3f5899d1db6126c26d85b88333091c2df89b90c66006c0a7882d0eba07e42dd87fb0a7a06644b74247928e25bc146801b029e46bc4dc863305da16d412389b706c20b4412886b91e1e0aac1328f7f10250946319882d1376094431d85c905ee3a7c4ad84db0be50b464d38673133a180410884f5083e19044dd927d17f63e2a123d1af137218cc00d814f134e052c09e867d105a1b1c43f82c10dfa264426a82470cfa18bc23e884c8583136c2008210855b0e0c168419993760e8c4ad401b803646bc4dc401b874e19fc319801b03f21d747218991125e0d844db896f05c21fec4ad84c71375006e4a382ed0c6619fc1d389a70ce60b84833896f12b60a340f589b3033214c40c98d1b055a12c449784930036186432087c71339006e0f587ef0e5a392400d8217065a29244db42ad83260a3417685b50c6620ac7ee84d3104635ec3f987f1058213543968741132236bc156832f05c90e9e416886c848f13d41234361937218cc177882d05f60bf4436895b137625bc1d182510eba0d821d1c9b9132224bc2634251a30a25ba001c0470196000a085c10b1945048648381048217042c0108c9482170aa464440ed80923df2047c2511a661efc67b808f1b8204844318cc5074e37141d9844b1b760e8c6e180ed1a3e054c1f58c750216326c3d48dbe81db094469987bf19ee023c6e0812110c6331408286f91e5e0ecc2258dbb074e03b46e243a384a234cc3df8cf7011e) (ReplayFast.packedGroup 6 0x10621b8bf880130dd401c8bb3024a018c5aa80d30082016457d807b02622f2c0e68045077e01845f483d917f61404004836b121e2ffa030c1cd01a6012c1ae809f1de2110c37f889d0231011601c8bb306ea018c020805900f604c45e581cd16aa034c092804515b601845f4804b013e111c1f08bfa80c30184022cab900722ecc1ba80630082016403d8131179607345aa80d3024a01140b781190886027c5f483d917f6140400d84cf02c5027e29a853306ba02da03dc03f1d9603940ad4059806e2bea020c1bd00f601dc0318b5506ea00e45d985370a6a3b2c0898117166a0094077844315f6010401b8bcb03ba20e45ff8b9506d6012402c809f15b60224365406386ea00e45d981250a6e14d40978861162603a40de8b35201a3edc221802501de2bec01b80411796077441c8bff172a0dac024805915b603240448e4e80b314dc1ee872917d1010657d804117fe077c0cd404195f62cd422d87bd0df645ea01cc05906ea01045e5803916aa03ac430403980b201045e58afb00722fcc12e81db033500e602c8041179600e40cf824d0f42116c5ff806303c1093657d870122f608ae7648b3480c72bec0318bca83c3049429a853308f21e14799876d0e360d0c2c48be900c30f7456d403980b201045e5803917e601840cfc4f70a0e2fe460183bb045500e6099825d00d606f40ed8bff00722df2020c1e100810186221806103c60dac0cf8bfe83c7049423a419f95f60164031caa506ba2fa4031819b854e2df2031c32507b642241da858680c311c422181250f1a1e1479987a10eda1c6c22d8bff0d6e059402c85350a66066c1a280cd17d22ae4192859c80b3018402c806308862d545f68bf30a160d9c06a819b97e62d540928f4480c701845aa8bed00b22fcc28580d5024a14dc29a8afb006e066c56d8045033e03bc07c8b350112018a0cfc19b15b6011457d803700c22d545f6805917e6142c1b380d5033e2f2c0928f43024a2a948bc86dd17fe07240e18b7d049a2e520cdcafb00c22d545f6805917e60d9c06a819f1796046401b802b11fe2e5402481c313d105be050914480c71b2c0b7405980c22d540cf8bcb17da049429b853502660ddc02c8bff03c628540318adb01c6011455c8035010a066c08a80ef002a2bea0cdc535088611645f488bf0dee44aa02cc13301aa049429b853503a20da402c8b7d03b600fc44980e315b62ae4022803520ba02141ab86cb01de0452030c19f179601845f9837700a203ae0ed8b7d00b30a9c57d4039807214cc298819b06ae01643b9406181ce04bc0cf8bcb17da049429b853306ce03ac48c803f172a06f40f181db00922ffc5be845b00721eec3e087a100c21c8425e80cb034e2ae456d823321c503ae1b3812f0a6a14cc1bc836d17fe2fa422d87bb0eda44c41a2404186ea03ac020448183c6018a232cbf305f314d429882f888b714cc29881d106d61582218c5350a620cca208c0d50d7d0d5e22c8be9009604940cd835f228d067e1888c02833714d4299844308b22fa41af8344830b0ddc0cd90c32116077c0178185033e227c8444335826614d42988333066a22ec1ab8365072e2fb45ff852301d204748b54125824a2d540918afa824b04941898c02824b2f2c0928afa84df19f4137440ba4e2144200ac01521cd000e26f83fd00050f2e13e87f915010ede1db83cb054a21d20a5c20302960e4213ec4df0035096e08e8415017e09f46a3825a880f3f0c08c8117088200b403e833c87db12d41f644038d92133c73442738bca09ca0ebcfaf1c8640e492e815503ad072e0e589d08803184424b4081869a020204bc0df012d0ffe27886b487af15441c692ba87ab0a1c08e425d82660692000c00104b90f2600085c6878b00044364395800217ca0cac00103290e3600088ee870f00044f54341800229aa191c00114690b3e0008480854300041c640b1800202c213bc0010a7905d6000817484bf00041c3423f8002225a11ac001091908c6000887c83e3000434641dd80022de20dfc00103b90696000881e833f0004880419b8002183a0a6c00106810476000856c8217000430440bb80020e5205cc00122dd022e0008230810300040a6406b8002217a034c00110b9019e00084a080cb000442d4063800238da02bc00104ed014e000885480a30004428404f80021f5a026c0011095010e000884080630004018403f80020202011c0010de500160028d0c80431f3465b400599de142c68540038b92066a000c021007e001400084090822008c001883d038a207201fc8450d860012011c7b70006008427188208043209c73380058f6e2084001801b000a46bc41384c31089001600d800300420e3c01184e1000a20d477e87fd0da2449c0a78819007e179c1eb8697106100fe8af883c807b169492640238f6e2082010c84500020194035868f211e106a00bce5f0d3100162ee805300a23f62001c3c50d72000c03183c480070f140018001002e49dc2058053009a1f9478184b10cf20fec3218e9909b60f5401084710cc600140f48821009a014c78187e50bb6179c01e88270ce600fc494892111aa16bc7b483830f321684011403f80a601343f282ce8043019c032806900d6008401e850d0f4a3b14368803f1ed2116c482403f91aa3eac465403d922a23c446382a11215008647588df11b6)))) (q (q (ReplayFast.packedGroup 6 0x37ec27c8e0503a24002092c0131b9a334c01b84571bf6117c6f8835d009634f40958061024a13dc625850707c237fc65183c102ae349451c8db309f238148bc9110824b37ec1ae83271a79004e66984571bf6117c6f8835d1a7a04ac221812508ea3a043c2801322790496092813119a6115c6fd845f1be20d740258d3d00c2312c28380e51bfe05341e081571c0a34940798143011e073c92c4143826203940a68e0519a60ce40e58d7e827301ac70241259f06056a090c367022f0f646fb40eb994634f46e680850142023c09480d302ce24b438c823304723c846ca80a320fe082a06cc35d0a0237c41ec8e028173373463e8035011e033c0e688731de238141ac835d1bde37ec05c81df1ea9023604680d9018202dc047902101b203ac2dd83dd1be20f84701811711ee42ec267802d1bfe048469e8eef0a56034c88e8cd314ae33fa090c4f702a6148c6698d251bf60d7422390fa822f03ac81085bb01b237bc08b8d3d02b211042918934822f03ac05b808f011a3a1c6bf81c7204216ec1f08e0307ba37c408b801b0f0614046fd4117811e034c27b88a50227048c66940eba04207d460383e2816f408460380b6813f301c06a80d3018e37dc6d98ca3013e408405bc21b04460f8a04fc0c7194603546fb83c11bfe13f41f08e02810737340e181d11b2a48cc702407b809611741f58df080c70344062805880c3035406380599bee0f84651405184424a7a024c18320450116301903280830c841ac83308073076c028401588420e8a004c01517e601040048b1f15f603c405e870700122c7c4348afa802b005401c8adb00922fa40048b1f15f614d429983e117f6113c1a487750e1e1f2a01cc0391572002458f8afb01e201640238044809300e455c8009163e2bec0788059002a011c1ee8adb008b0314042809e8073002458f8afb01e200e45f28015024a0efc08280450df22ffc3b6804901862fa2024c35f0091011600a803917ca039457d8aa5043a2df41538bcb02720532020c01500122c7c224844b17f60f645f4401580b22fb400a8b5501aa002458f804117f6140c88c8afa8083018400a804517e6010428a8162808300545aa804517e62fb401c8be500361424020406197da00545aa806102ae2fe42848afb00120f0c58f406197da002458f8b3501ea018c56d808900c1018e00a8b5500122c7c59a8bed01aa04942bb857f00c61c4c03d85090c463cb438b879f01062fa41f58bfb09221394402814281072fb400a8b55024a188c38b876d0a6a14cc1ad834280f700e45f2804500822fca031c719002a2d540048b1f17da0354447401580122c7c02381250a6e14d40318b3501ea005455c8035010e1b2c37c903315f5005657d803917ca01145f9815917f2002458f8063166a03d45f68047024a14dc29a8037020a0054381808301121d7c56d807b088602dc5fd84fb089e12ec5f48397018502de0ac80e10a32129471e80c080f700248798b1e80c7018c0228bf300722f9421b8bf900122c7c57d80f1026e0ddc5f68047024a14dc29980d10f52041456d86f901b642a4390803f046606f40d386df172a0da42fd8bfe80c7054c55c404580c62d545f6804515f501860658009163e011c04f404580122c7c023803701e201ec5fd804500c22b6c065809f010a022455c81531669027e29b85351ee5011603d8bfb00122c7c078803706ce011c29b85350a661f2c0c887070e1e2fa4366878f03c614145fc815915720214022407b80122c7c0788367089213fc62d406397da03542858afb0012446458f406180122c7c22583eb17d100e601c846500c22f2c32f8c0280c32bec01c8009163e14d429883330c7a307c879836517d20acc2218bff1a8e2e52024c5350a660d0a022c3eb15b500e63b5870300122c7c8ae8afa80132bec01c8b13166a03cc0048be5024a14cc8068443008a1dbc3858be908b22fcc82882f8808b00e40048be50eca0be419a8bf280732d540048be5024a14cc01c804517e643e47e1874308b2110c5fd8be906b20f4400d876d02be1c5c28e841117d9011601c8afb00122f94092836308621d943b587870e0611d40498443045500e657d800917ca14cc01c8bf306c614042188bfb0ec61dac3b68703012643ac59a80ef1d9208dc22183d117d100e657d800917ca04942988edf1f861164077812117d100260048bed008a00e45aa850b0a062fcc3a18bfa807340347db80fb007201845ff4039a01a110c097804515f600dc01c8bb300122fb406b85350a6614c40e783690bd60d5c2af8bf30f7613fc3b68bfb068a29f45f4404580122fb401c8bb30a6614c4022900d1f6e03ec024877100c22ffc0e783690bd6157a030c02b15f62a940304049808a3edc07d802b201a2bec552804917fe01860308bcb2186066a030c42d084501263c58045201a110c57d803700722ecc0048bed01ae04940e7836906ae11d45f9404580722ecc0928b55008a1c740ae404580122fb429a8767008a3f0c221845922562fa2022c00917da2fcc1b38771008a2a9402484430c52484484c8bcb08b6300c2cb8bfe80932fcc57d90fb1669011657d803700722ecc0048bed01ae04945898f8321f23b245aa8bcb17e6110c28581cd06ce078c3c6878b0f4215d477882a708b62fa40248b7d17fe2e540c190cc80132a94004811117e5) (q (ReplayFast.packedGroup 6 0x1046fd801319fe020c473844b1be203ac0208dfb002633fc041844b1be2239c02a801319fe334c078811b020a01046fd801319fe020c2258df100b2003c6fb84ff1c060d9c669811b006e011c60386ff1de201146e682a7038607340e88d7f1b2a36cc7028183036a0fa402883e5048a1112022c01319fe011c6698037023601046fd800f1bee0d9c37f8ef10106112c6f8844300b2312c187808f039e070402d8e04801f011400980411bf633fc0278df10896328c669804b001d013e020801319fe334c1ec88e721e5012e02c80411bf6334c0098cff08e643ca022c059008237ec0228e0309fe37dc025835d00f5012e0208dfb00b2011470184ff1bee037c2808d3d0026239c67f8cd301e2046c01b804707ba37c402788071bde012c36787050179013e0098cff19a603c408d902c80970dd40304045808237ec025805900820fac6f883e11bee312c538815501b601046fd801319fe112c669811b006e011c692815918fa0114031807f06f2017c70280c1004e013c367876d036603bc1a3404f809e0172031ccd3002633fc0d58061837a017409a803e80bf08cc0098cff19a603c408d8037008e0de470280111b660c3c127824b00ba043c6f64045802633fc669811b1bde0e940224059810601046fd801319fe334c078804711ce112c6f880592212045a02cc01319fe334c078811b020a1c0c3c780411bf6017c23c404f839e0362020c039008234f405b84f7002633fc88c8cd2808305ec01cc01319fe334c078811b020a01646fb80411c06004c67f801b0a0634f466986f90dfe1c143e5844f1be20dc40278038808301646fb801319fe334c078811b010e018c03090a902a6328c63e87a90081018e02c8df719a634940318d3d01aa2792031c08700b237dc238801319fe334c078811b020a1be47978d2509b6006c031816121ca462c651408780c204dc11980591bee004c67f8cd301e2046c02381050df21bfc7978769010e054c63e815501a2404c6ff8ca301b60fac6f8835b095e1b7c6f781bd06ee00fa043c01319fe334c879844300c2136c02c8df708e2349400d80631c7a1292031c01319fe334c078811b020a1be438890f302ca12c40ac850f18fa1e9402280871d8a0e6c3e8814080c301646fb801319fe334c69e80d510d5013e0098cff19a6046c01b8047009e19840478e0501ae0da44934039802633fc669811b006e011c6e68f550072023c06b81cd1de245341b48def030a381202cc01319fe334c08d80611a4a018c02c816502b60f0404689231945016602c8d3c80c701840af805986f603a40118dcd06f603a409b803f002633fc66980f100b236541598f550ea2077c70240599b9a00fc66981d300b101860308443010501861bd801319fe334c078811b006e011c0498061026e03a40a98155007e31f404f8023037a04140318df10dfe11bc09c80b880c3004c67f8cd301e2046c69e80612241024e049815718fa380c0098cff19a603c408d8155019637c408283dd0df2245c65140cb9a7a004c67f8cd301e2113c86487050e2e4ae2049ce03002633fc0498df1089e020a049c093013f0dec09b80e9007e0fdc19483db090e0d040d88452812737fc669801319fe34f427e9119018e032a041ccd3002643cc67f405b9a8e3652025c3670095004e0418d3d0026334c02d88951a4a034c764405b80b6020c69e80d5019a031c6fb8c7d194602341df83c10881004e0418d3d0026380c27e8dff0a0237ec2818df706f6034c0998cd3024610dc536809f180e440c08a85631a4a00b407e8659012644347028dcd0dfe21cc6f840b781aa02dc6fb40d38026034c70180831a7a11f46fd85010035027e066809f18f903be2a38d9481a7020c0098eee816f034c06680c71b6631f46518409016d020e02d8083002640340778b131a4903be6fd8cd3088637dc1b38e0309fe43ea065c3dd1945020e00980e905b6403203dc3dd1be1016e6038110808305546ff40138e86004c020806318f901560658116808301046e680830026349466980f300aa36cc3788059854e35fa02accd300aa016c33680d700b1012e1f08df6802737ec03d8c7d0106349466980f30082373409680131be2012c1ae86df039a07246d986f11afd004e0418d2501e6004c07080411b9a04b409783eb0242117436f81bd03a220cc702407b808237346fd812d002604bc0898df10242456c0778cd300f6017436f4113808237346fd812d06ba00d402581131de21bfc0418d252066334a089c04100b903661878db281072c4c0094041980e1182009c0132132020c6928dcd1a7a010427b8743189637ec2838dff01b204ac0308cd302b600dc1f083c108ba28e46d984f91c0a07444e8408380263b22020c0131a7a01840418df100824abc69283eb1946044c8a54041810637c40928dfb02420102092cd3d1b9a04a40418df100c2442c69281690e2e3cbc1f5901b194503ae1f58ca28107020c8858d2519a603cc69e806121e1020e6fd835d008334f403080411bf501766e681c90105010669e812b0f1205c2009cd3d00c2110c22b845f1bf637c4095804b06ba334c01b8013024a31f4020805d0a9d020e0418d7e808337ec1ae804b1a7a04ac27b8c4b0a0e37fc07583e10286328c1cb83bb229e37bc3748761008103ae62583e101d5050e6e68cd3006e) (ReplayFast.packedGroup 6 0x258a0a0d1af12ed04e68d789ae826b46bc4e74131a35e282a097d1af131104b68d789c6825346bc5104127a35e272a092d1af145d04868d78996823b46bc4a64119a35e27fa08bd1af0b8504568d789c0822746bc5124031852e00c2088c3130cbe1b2435c867b059214e40778110808b46bc0224111898a02c2087c67b085e2492046cfef194a023413a40c5810a031437380a2820b14ac0d2852c81ff0bb44a740fda35e469207dc6bd0dc902668d789af136225fc04c896c81ef04c429c40f19fe625c2077c4ef203d03262e781ef04660b2c337897514ca20dc41d8293034618fc31982e91fe21d142be872f0eb21d5c08f81cd1d363a947ea82430e7e0e7407b80c9089a0d7c7b640338b6612e401940ed83d61cb434f821481d74194162407b8b5201ea074c6711c723efc37140e78f3a2432025c3911112165402540df8426270a06ec0dd0aa903660bd887081af02cc0b040d181a20582069c37f06fa14a2065c0f505c5030e35e817b0dc902de05b84e11be502f608e860681170bbc031407b870612cc1fe83ab04a101e6857860480ef01dc03781f902a60564770846c80ef01bc0fc807702a611b203bc06f00ee0c140a98e4280ef05ec037862103f2054c170839121ca0c341e486650eba022c1ef81df125501be0fc82270b0a47b405e806f1d2601dc03c813701b205540bb81d708da0d04186862114f2199203cc22700f201ec92e831705b2056a03dc67d052210d203bc07702c501e63288659063d01de0fc889f00de47b403b82050b161614113867d061a018472190a907e901de0fc822701b201bc09b8e9323da161403b81771ce901de031806f00ee05dc0fc91ed113e24d44f383b308d901de242806f83f2089c03b925d01a607e4113807724ba11b403c80bd23da227c2c2806f1f064974749814f0a5219f445182c101620a4421e84230186155c2de88b5138901de03c80e701be0b6403d80d700ee3b2432380ca81af01e406f807b01ce02f4113831f01ae01dc14880d081bf089c85780df1f5d039e11381f920ce11b406fc60503be46e203dc1f9061a292c236916502aa10ea03cc1f900f201ec06f866b23720c3472340df844e07e403d80d9a4ba034e1828e4680f701e433e807b237218bc2c28079044e01ec749855703f246e423691ed113e162c06c820101fe0fe41b7835501a6106a06cc07900f61b24335407b817a07e48f6822724ba03640fc846d1f0601bc03d877d016103660fc822724ba01e48f6889f0b161614267893300de240433140d783be19f41724079844e077c1be81f923da15bc05e889f0b1619f481c8e4700f205d48b5407980f601e42118597063d01ee36486da80f30a4403d80b080ef0c5c16c831f0d9202f40fc91ed0b16089c33e807703be165c14880b108ce0dcc7d2856e80ef08041138e930b1616142ab907d07ea162c2c28f8700f201dc1f78605005e4434234835481ab1c3467440bd8b0a0bf405e40d380ee00bc30240d19626058a065c1630cfa10d42198668817b47747d740b9879a273a05bca1f09ba286204fc2350d8a4b8c20c84170045026617982930c761922049c91f0a5e006a02cc2e9001d015602a823100aa17b476c405580aa190c36387ed09b63b64177887f1c7a46bc02c809301320ffc04f8293019602f405b899712aa02e44c940cb8c8613cc3f640bd933e268c4ab80b98c62485205bd1af10fe190c36387ed09b6015402c809907fe027c71e8ed905de024c05b8963135e3c8c20f875b1e7902de8d78e3d10fe190c36387ed1db20bbc02a80590126136c04c83ff013e0a4c31985b3241a3cfc0f78958813f25ec4c4897f2416260c266897c8133015432186c70fda46bc2588a330d8e1214228409389b6190c4bb895112d2259c4b881ef012612dc25c896d09d2006a049c6310b6620bc90687eb0c2e0a2c76d8f3d08aa25b202cc0590baa21fc01586c7235e0c7c0b588dd241e2904046c0e50299016632186c705923c6a02ac6c705ba00ae01584d500b100ae3638287050a015401583d500ba19aa015c07d005600943638287050a015402e88d102760cf40168118810f101400d4083824e11d203fc47d212901ee7fa8ecd03b20d4c23e85dd07f209540d9864d1d4e01d487b40638632009418d40618a76226202fc16d193d0166143828500b20176244848b007d016e1b280ec80b31b1c02a9165087501563638287004615ac244893700aa0b24142843d0b220cec1418025056a14848e04055850e103c011402b8d8e0a1c01580230ad60aaa025c59f07e900ae3638812804b0c5472d8315001e00940bd830f0612012c4bb82ed127a390c77f875d02aa24bc015404f8bfe259c17a895080970c54007802512ee0ba44b3404593160ba44e7402b99ca0a946f14025804a0c3c1848315008a3742012c0e7061e0c2418a80450056012c007804f16263edc01280fb01820b7c6c78d23193e0b3411e8952809f0c54184830f008a00ac025804e80a328bc17689d6809f257467d404b91f639cc8578f0f00930bc42ff402b862a003c138804500960c3c18a82a91aea01248bf8d8f00560adc7db8cfa808b012c15280448097013c025830f062a0abc666404f809e0c54660404f80920c54007830f199a0a8c65f404b86120c5466b4045862a003a01bc6b90131004e1bf8816801f))) (q (q (ReplayFast.packedGroup 6 0x85c2ad87c3073e3bb409040bf82820a342f3811d05de030c09a816902d608cc17d812f003204540f6918923e2064c2d887590eae1fbc39687411c9228a46d7871f06ca073c161873c811701cc23e808b005616ec0e3812d0482023400d806702ba02fc5298120817f030c09a82ef09c2222c3fe8ec51ed204e41c784a70b31022e046801b00ce0bbc0398471018604d409385c90116036c0ae863909c249fc40087fd0f5a3b1405f812107fa490c7b488b322c2098c09c84b102ca0e3c817814f1b2502fe04580c300ce1d74180408b80e602340618127040e006c03382ef08e204d411982710282023c146909f10021ffc3d687471f9e048484283fd039e01e603c847d02b901e631d84e122c2051413481090575019e03980670cc2018a033c0c3026a02fc0a185d101c2022c06d815d028218ec046801b09c21a8440087ad00f2098c01581271c16490c27a8067024101e604580bf01c201cc072812703ce023c03181a5058e06ac03c40e59152181c0318415004502fe05f808a81c3022c0a080c3026a0bdc0a180bf80e602fc0d98062817f09e405f824681b711f4039408b80e611f4046801b0116050c03980630cc20afc09781410526030c09a82f30c76057427086c10ffe1d1c15c8097833a293c07e408d890a01ca045c06300e619640978141011a022c08e408d80e6018c33082c9025e030c09a814105e6023413886ed024e06ac0f3408b818604d41798829022901ce0458097018604d40a082f3025e038417b814301ca0bbc06d8073215e42ca039cfa30592191c316866308d60dcc02b807281cb025c06d80c3026a0574072801b09c2022c84c814105e60bdc09781431f460b840db834f11b1022e045809681cb025c1778063058e0b240bd823f25c5025e04b80e5081a02e2072c0e50282036c096801b126e030c09a86370ce20aac0ae84e111161ffc07781078272107c3da811481df131421d40e5812e030c09a80db025a18dc2ad856b06e60df409380b900363acc952880101fa1eb4842812104ca0e1426088e0817305ec97140978282036c09680e51026057406181350c6e459405c888b0ffe19c414680970272107c3bf8114812f0394409815d018604d406d812d0cd6459405c888b0cce186c2ad88011d4a17342a580fd0c6e152419f819d0ffa1d543d687ef1cce006c04b80ef020e049c84281210a2e04742a98114820f09d408a8ff3023903be73385e507c203bc1c584f9048e489408540ef894610ea04bce67071e179491b83cf1ece39947649071148e17dc04b40b982ba030c09a84e103c202e2072c0c3026a036c09682bf0592008c14680e50ab63c1c0a1818f01de1ffc3a3810681df0b24061813501b604b42e686371d661a840938241013e14e4077816e831f015c2ad80c3026a036c096863702ba063c75981270bae096a0c7c0c3026a173440087fd1d4a1d542a5819d017e09cc0c740e5851a008c16482bf018604d406d812d0c6e03940938eb30ffe1ff43a387550572067407e827300ae02fc0c7c24702170474840812e81cb008c16484150215036e32280db0cc503860a080c3026a0bbc17b81cb03fa050a06dc645018604d4338855b0aca159c09381150b4a18d40d081410c760a3406d8eb310021ffc3f787ad0efe3fcc2a1841d023a063c333867d024e156c06181350592008c2118053052e0a548b9822704be0384072812125c6421400d40db834205042b380c3026a0bbc17b81430bbe07c4164802300ae3abc06d831c83e306840a080c3026a0bdc0f88142834304bc14781150c6a159409385a50ab6030c09a8671028218ec1798eb310021ffc3f7877f0a821074196843c825715a42b3817302ee00fa061cfdb0c2605040618ea500aa049c71e8143025604b48c6811482571a8c00386a505fa086c00780551c7a023c0d28143025e07bc33a80c3024e172c095812107063b1c08a412b8cf20e140fb918707b20682061c12b00360154061812682571a2c0978055024e04ac1fe8121070a0fec3ac8e3d0286050479181a189aa3e8400c412b8256136c7ef81a0843b067476680fc834304ac26d8759034204e426e815d0c961ae473041a1825e136c71e814302821b6439b412b82561a2c097412b82560b2c3ac8e3d028613540d0813d01ae0064791814083431d6471e81430e6e0502095d1bf027238f40a181ef09ee1e9c3cb8055024e172c09081830b521ddc75481a10a1a14440668267140604ac79c421b89e204e2038c0b300e1005626784eb08f6005210ac47b1f2e12fc19689b122d23afc955420599fa372c1588dea8403131425441a78a4a069a0f1c79b0fee0fb20f0ce57003503b62e580ec83b71914191866483af18543088ea083a30f1427a41cd9d8a1b441f6406780ce3eb20e5cf8324ce3e020e4c85300f1071e3638e9c83874a748d4839105be1654101829706a107064bf86f512d9007e00f826e836b36d46938dcf0cae31fa0d9c489004504664f789f5096a04620d5c0e506f6008a0afc17b02bd069e333838d0cc502e68d780b880a346bc02841a5a35e0e220cfd1af05cd066e8d786a8832346bc4884185a35e27720c1d1af125d02468d7809082eb46bc3994171a35e1eba0b7d1af115d05b68d7887882d746bc4214169a35e20fa0b1d1af143905768d789a2829b46bc50b4143a35e) (ReplayFast.packedGroup 6 0xd410f801f0616003c0168039019a0a946304039861600a401a821f004a00b4489821904422ddc1f18d50805b11dc01b8029006a087c1388207003e0c2c1818025007200b46338d1901ea437478e880e807300e46328883007741fc6374039911e1c6479087170e0a028c86f800b101e0acc83f8d1c806f00a401a821f040e0094185801f14ea33bc63180cd02ce1c6479080a321be02146768477191500d677d8028805f0094185801f001e0a9465c402d84921562014c01f061600a42a2800e80530a8c007401f86060c2c00f8cfb004a34d404d802918f200bc64f80c702ce1c6437d915d1999007e0168743005a0c0c18580251a6a026c0148c79005e327c06381670e2e3cbc38e871b1bce00d400d801f09fa37746f1825d07820a140c4403586060c2c09980251a6a00bc64f80c7013600dc01a84d101560364082915700d607546ea8de91b1e00ec02d40378266038c1858303004a09fc10f8053120635d40698dd7021a37a201ac0e3016a1f7c691402d86060c2c0128d351bbe00b46f385010db6006a016c3030616009469a809b005231e40178c9f018e059c38b8711000e00b469188bd011208cc18082cb027e03cc666402d86160c0c6ef80251a6a026c0148c79005e327c06381670e363ccc0ab8de30a0e00b2017c24f21c900b607c8ec9046e110c6668dd706ba020a014c30306160284012802d0052056a016c30b0606009469a809b123900a623b8c9e804f0124027401f9bce140c69a401d9316253c3198072802728c493f896a80230f2c4e6400d802605ec09b848902ee00fc008800d004a025c03186510d8e196c87f84d5003e22e425283c50292007422a401f82f604dc2448013012e003403186c702ee43fc26a803f037a00441c982111f86007c6688dcb19fa081423180eb22b9007e008817b091204dc0bb803f00261b1c87f84d5072608441cb81bd001a009404b8027199633546618cb1013e0ac4162874b0e9a1c14790801f18be054c0658cb4804f00440bd848902ee004c36390ff09aa0e4c10883970cb600340128097054a373c67c8da91bca457437c86ff0e221bac3b4801f18ee054c85c8d211ba61aac1b28e88803f033c053401382ee04dc0bd8011001a009404b80bf002605540ac84c500c622e4108865b076e007c0258a3e803f06d46f5401382ee04dc244803f004e004c0d88329006a0fc2009c027002205ec244813702ee00fc01a83930422009405f8097003e004c0e983b7002205ec244813702ee00fc1c98211037a00340128097005a054c1048029044e0462016c02d005e0a9c1528d7c805f3354661823b190d00b66e78c9d1b5209ac690401f804e00440bd8489006a0e4c108800d012e018c328865b003e00b42cd86ae805b10d42128036803f007c609402782ee009c5ad80c0804f12240bb8137007e009c01a81b1065208bc826802d084e27cc21f402782ee04dc244803f001a0094013802f018206b40fd91a0805f05dc2448137007e00d401781af06520fc2017c489001a025c017803500c6194432d8037a07a0fc201ac17b026e122400884a5001a22e40a48097004a05dc01f80630cb6194422a8187078a0a62014cde119c60a946fe4011801a025c35c8062801b122401a80470d4a01540148975201a190c17f867902ee004406a830d02f6009404b8137007e00dc13681bd03b61a040ef80bb01b6003449a87d901220564113811707ce023c01c805f04160314072409182c210fc35780910152109c0c682a0801b00a417f84d506c205848728039001a06140cd84b5033d036e21b81a908fe05841e380d70772062a05dc455021e13141c590890d5d011e01a86431f7500d6008830d02f600e40238159006a12941529113042233a201ac04702b20044186817b012e00d2023c17b061a004404b8161098a13d41088856806b129488982111bcd004605d8a4d02f604dc0a9830d02ee009404b803901b603842c28341002232cc1528cfa8023023c01c80e5006a242402380ef199a363c08d89f7193e3e1c1198fef239a29e449a8de900223772077c20d019e08b41528cc113ee0acc64482c51f0e1d3c119873a81cb31841528c7881c305ec186803901aa006206dc17b061a00e4012815301aa089c00c40bb82aa05ec09b815301aa0c341778177004a025c0b2801301b60bfc12a825701c205244f384550912017432283f703a606b411380bb09b606641fd8471007205c40c287a31199038606d82ff02f6084427a830d012e215a06dc177026e004c0aa80d5061a025c18080db0dc2054206dc1bb0c8a199206ac17b05fa036c186809701c2035401c40e185fa05ec0e840db89b60e9c10840bf8d8e02f204fc11f0236332a04bc2c702ee0172046c0c30269022e362817b00560c7c242809e80e70bac36b40679306221449f4041818604d4039806705de022c08e808d024e17242d5804100320bec0a08143034a18ec84f81eb011e0f4c4008303004a156c74d80970d250236045811d011a019c17780c3026a050431d80bf028617440f580e10d42200406d8c23033a1f2407e40e181860c0409a84db074e05ba06dc08b023a019c05f814303d6030c09a85d1060200ac06d820f022a14c416e8121110e0f1409c40db822a002439687ef0116047403380bf028607ac06181350ba219c47f985b11c92)) (q (ReplayFast.packedGroup 6 0x18ec01784b504fa3de4722813d05c2419c01d803712ad00ee00184b50c6618ec17b87531fc100de001893b243a0bb42e68730805f000c3198695128a16d41768e530c9e003c3f589591c7200bc26d8395113500be77e8ed7005e26aa019c01b00660f144b6827d00061d7401b8f5712d100ce31d8033006f0f1400186330eba060c3c0806b00b604f47d78fd705de17f47f04033878a000c319801b0d2a136c13e889b072a00dc76987fd0da23d7c3ae898e805f00ec17082fb04ee3e8c0a58147007e00ba018c003133200cc4b24017851e006416a4003811a19c40a08003025e0bcc02580170b92006c01881210b5201e40f78041027205bc1c181d70b6d010606180030082005c018808d028218ec025812f05e63acc40087ad00360484842855b00f21fa409e807b04660c042e4924304c6044418b81651012021203dc07b030501e604681410c76000c025812f05e63acc40087ad002e006c0188121210a172492181cf07fa16a43fe875521021ffc3a387790526022416b80830b0207cc39c83b1075e12c41968f9b08e201e2044c08d028218ec001804b025e0bcc75988010f5a005c00d8031024242142e49243039e156c1fe85a90ffa1d5484087790082030c09e89fb24b604e403dc11100f5021672a815c80f71cac1004031811a050431d8003009604bc1798eb30ffa1d54840811d09aa3f3c06b921f0285000e0258003002f1b2402040038282000c090801700f602340b78ed710021fbc33e842b022a18bc14a8031010a04742a98ff3238604b2042c203015a464a03dc15d011a050400b816f1dae1ffc338863b020d005e00190770241000e1e2804b0b5202342e48397028218ec0b5816902720e0c042801b030605bc1fe825100f6000c76b80170ef21eb4401836324b6421436980cf0815021609c8383010a0234025808902ba4a04258815e81130214170808d0282050c17b863b2306200474d8085009613ac10e87cf023a07e4833846d1f2a0a2c310862d057a04b2042c04b072e02340a0813d029e04e4156815d002a020e09c808d003605bc52d860c8097011c020400b8096002a009c5e7002501fe045800a805700ac00540298052002a02ac055001501f68e5800a80eb094c005406b832a002a034c399001501962f383de80c71634005405f87e6002a02ec0950015016e0df800a80a7174c00540518992002a027c69b001501363ed800a808f1b1c005403f8bea002a01dc5d9001500e62dd800a801b052c857867d0d16012c005803b0d92013c01c8173078a013429c800d1c860b7c145862100a200c2006c1550f8e00341c34039878a0c5c01d86c9009600e4005868b215e00fc7d7917f1f5e19f431784f5053a011a01fc31700761b24025800b0d16052c33e828b0c4218b4018803f11c614e4028c04708fa014201fc31700761b24025868b215e1d74140827f00a60b3c94484f9001600fc5118a1121860ff443340539f9a017409d86210cd212042c9404f80761b24025868b029619f4329865f02220c4416483130a72013c145862d0062014405880531c86055c0e44053808e002a028c34d08d5013e33e8e4700ca163a01dc03b1f5e0144007403b80c61884316804f063a003c01d828100a3050c176893a80770b1c025803900161a2c1448eff0eba259401d8142809f0b240bb80970cc6077421e404b829600ac363831d00c605dc0b98231012e0f5c03480bd244624dc723832b0061012625a80a4808f011c5118129140e27542e488d70b4e18ec13d404782da02dc0808047143e058c4e98a130b9218cc176881a808f01240238131029a044c76b841f14a21ffa023c633096a1e0414f804680930494506805114321a14319832e808f18ec502403f80360f140a180390016256425a89510c760c1a01dc959038a255201cc0390076011c01f804909b60e9a024c0371435011e26d817b080500fe13e84cb002900ee345896480731a2c4b2868b007225942718956807325644ab84e10956006a01bc4df12b100c614a8030806b0a2c41191bd110900be31080dc800716a4001402d8a46069a014c02b038d00460919120801700443648011090a05ec05c8413081a008c005401f89be3f440e687eb0ffa3b6c2008698802300b400f848f00520044896842109b601fc4e2864b024e178c17e89610192261a014c127003e006c01781cd0ffa12d401680290d0e1fac76d8035139a029477e879305de271409e8a3f038600b201ac0352526261a01ac127003e078c784912d05fe25d47918960805f006c01680350fd600bc4e6812725260ba44c34035803e049c93c89be805f049c00f84b51db638e43c980a51dfa04f416682ef138a070c4c3402d803e049c4d0801b005a006c0178987024e007c25a86131c7a0bbc3e98960805f006c4d08127003e1a2c016c4c3139900a63198126803f007c1e289ac803f007c8df89ac803f261c4e689750dea049a005c31f00c6001e005802d1d9601d403e90f90052007c185800f000e00d41388283043e0c04068875d099e00bc20d801b054a1f32016c0290616003c012815b043e0064833917e801700dc0148035043e09c410380250616007c53a8303005a02740058c6704523242005c21f040e223c38b800b18ba458c159803a80171c6479087170e0a028c0058085101e41fc02f402d8052) (ReplayFast.packedGroup 6 0x102f6001400180fb0001000e00084cb0002133c0bd80070006266431984030012136c1fd82151cce26947ac89b0800f0004265800680131b241c040078002133c000800900162634364800680170054000400980021b240008e67000a000c2428015080e001c4cd896b096e071468884db0806149c0be817f081a00b401184391ed6378c2fd806c800f0004002800302f617242d384030702136c1fd840d082649f4011880121223daa002c07f0003000400286130d16000c17782ff000e24ec49f92a100a9001e17f800705de1a2c0018e530fd6398c84080550d72040c4a940058002015435c865500021ae432186630002002434586b90036000c02a800f0322002c16482c70c260c1425a80071c7a081c33c80f7001a004c00b90e5015e055c0328179010e0794464800509b6189407a80110041005e113815b02a2065a009c01b1236024c1f08065195a08a4642400d8b8202cc537400b8c861ae43334009a37e0006005800d0002253c00180ff1ca61fcc004800f008e004c4bc828d0fea0072009c0030cde3c0483b89651332099c0764001801a0f140058979001a0004001898b008a004c4cc8fcf0166259401392a10099004e00186330016006c2d984b91ebe0a6c3f989650ef21eb4138922b044e00e405083fd138615e41d6853f098a35ea000c00b12f20034009801b078a00044c580270061004e005828d000618cc7808fcf131601144cc85b3001e07d433d80030a260e3c2f2822500c20bbc186925505a5003600980470036000c00589b1096a25e42c187f30fd61de4731800d131601147918965002e3f3c4cc83a107fa26948b4832d21e9005e0058003003612d42c1894f1092037c001400d801626c4006894f0016000c00d84b50b061fac76d801712ca0b847d1813d0c4212644e189a508fa00d200bc0032322270a006c00b0006006c4d884b50019004e001800b002603fc00740138036000c00589b1096a004c4c58017001b169c2c187f30f5a1d744cc83fd0032098c00382710be2172c0064019801626c400d8003096a160c3f987790b4e1d744cc83fd24b602843d6822700de3a4c1de89c3007a272200bc00b0026262c0fc867d12f200ac01c8075005206e44b289c90346018c03b867d03f200ac01c806300be006c001800b136212d41608da302ae01a2009c0590005002e34a800b0026009400b81910131005e00d800b003e009400c802f000618cc34387f10fd6005c49f8967051a18ec8fd897d09c203a420e8983098a039a00bc00300361bd4005801f004a006401786330d0e1fac7318e39071e47ec4b583a90af60b4400b402f803e47ec001802f0dea25ac00d8003004a00bc147863300321a1c3f58e631c720ea42bd838f05a20b52017c0030c66006c00f800b006600bc4bd40338016000c31980250036006434387eb1c72007c74189530ba20ea48fd897c8033007c00580030c66006c00c82e9006600be33d80031ebe1fac71c838f23f625f493f83a900a217444a94025805e000c00d84b90016009401b86f512d200bc0008024806f00040ba4025805e000c258800b004a24fc0ba8e531ece1fcc3f589830fde38e4724832d09b6002c4b38ed700b90096017801b000612e4319828f004a25043fa8072804b0a3c00186f50c6600941c5402f8006004c00581c0803f004c001802f003e00dc41289451ca6084c4d44037800600bc00f828f0dea18cc3ca8025827a01cc49e401f80060094005802f0032007c31b85cd002618cc49f897f02ea16d494c8f66804b002c0178019003e000c31986950d0e1fac71c8ecf004e006c00f80030c66002c01780190d0e1fac71c8efd006e0e3c33d84db0b9a0ea431b85330bca00fc22285a3004a25f44a1828f0e9201cc20e9238804b006c001800b003e00bc00c85cd0c661a1c3f58e3907523bf401b803f1d9e0bbc26d87f31d4a395401d85e50c6e173419f834b0a9a067412c8261004a015c1ee848314c500fe1c780030c661a1c3f58e391dfa136c73181e903f607fc021813d002e25f404080030c661a1c3f58e391dfa136c1c781fb03fe010c01dc647085247e484b4037801600bc00c80130d2a0262017c0130016000c0e0801f0c6e002c001801b005e12c425c803305d20a3c81280370cf60e3c03e805112a900de00182e90c6e14cc31985a7115a1d2426d91f4806700044bd402f803e002c00181811dfa1ff43688fd11f5600ba00fc00b0066000a009c00b000618cc00d84b504fa3de40098019039a1ff477e801f0067261437a8972803f000c31980190d0e1fcc3f7801f0dea4a542ad80f11279007e001897d2436156c03340138036002c13e8033000612d4319801f0d061fac71c804905de3bf401b86f5001e011c2e481c5007600fc7fa8012807f003c023855b0cba1c8c131812b062d00ee19b8fcf132900de00184b50c66007c34187eb1c723bf47bc897d130a013c76b89668067000c25a8633003e1a0c3f58e391dfa1fcc3d68f7905d225f44c2921b06a63b342ad81d900a617240e285ef12f6098c038401f800612d42b885730b5a007c017c2e91305002e01983c5005e25b41e28033005e006c00184b504fa00dc17d82e1027a1ec40054037800618cc7bc896b000612d44a885d1127a16d4176879113be04f431b91e112e500be00186330036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25657 : (runProg 6 (evenMask 217) (s25657,get4 s25657 0) p25657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h64 h74 h78 h79 h91 h94 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u90 := (R u26 Z1288 26)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25657 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),Z5189,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2052 u39 39),(R Z6562 u94 94),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2907,(R Z7766 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z174 68),Z4248,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1222 96),Z5819,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u124 Z2276 124),Z6860,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3175⟩,⟨⟨(R u65 Z431 65),Z4642,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z6142 u74 74),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2461,Z7262,Z2461,Z2461⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R (R Z4972 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z6366,Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z7538 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4088 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,Z5296,Z1115,Z1115⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6626 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2938 121),Z7837,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z228,Z4376,Z228,Z228⟩,⟨(R u26 Z1296 26),Z5868,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2322,(R Z6997 u94 94),Z2322,Z2322⟩,Z3237⟩,⟨⟨(R u4 Z555 4),(R Z4688 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),(R Z6194 u94 94),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2497,Z7350,Z2497,Z2497⟩,Z3498⟩,⟨⟨Z926,(R (R Z5025 u15 15) u79 79),Z926,Z926⟩,⟨Z1933,Z6430,Z1933,Z1933⟩,⟨(R u117 Z2752 117),(R Z7626 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4114 u15 15) u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1153,(R Z5483 u91 91),Z1153,Z1153⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z6672 u64 64),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z328 u79 79),Z4482,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u26 Z1396 26),Z6010,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u106 Z2379 106),(R (R Z7106 u64 64) u74 74),(R u106 Z2379 106),(R u106 Z2379 106)⟩,(R u96 Z3305 96)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4909 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1787 u39 39),Z6278,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2581,Z7466,Z2581,Z2581⟩,Z3566⟩,⟨⟨(R u4 Z976 4),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1965,Z6482,Z1965,Z1965⟩,⟨(R u117 Z2789 117),(R Z7681 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4174,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1181,Z5568,Z1181,Z1181⟩,⟨Z2234,(R (R Z6747 u64 64) u74 74),Z2234,Z2234⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z371 68),(R Z4598 u114 114),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1497 u94 94),Z6082,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2407,(R (R Z7166 u64 64) u74 74),Z2407,Z2407⟩,Z3357⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R Z4933 u15 15) u79 79),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u4 Z1831 4),Z6322,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),(R Z7491 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3620⟩,⟨⟨(R u68 Z1013 68),Z5111,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),(R Z6534 u94 94),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7727,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3915 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1087,(R (R Z5216 u91 91) u114 114),Z1087,Z1087⟩,⟨(R u103 Z2058 103),Z6578,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2911,(R Z7786 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z186 1),(R Z4322 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1231,Z5833,Z1231,Z1231⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R Z6900 u64 64) u74 74),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,(R Z3182 u64 64)⟩,⟨⟨Z503,(R Z4650 u114 114),Z503,Z503⟩,⟨(R u96 Z1640 96),(R Z6154 u74 74),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2469,Z7279,Z2469,Z2469⟩,Z3425⟩,⟨⟨(R u65 Z851 65),(R (R Z4977 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z6390,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),Z7576,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4094 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u94 94),Z5305,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2121 121),Z6638,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7845 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z262 78),Z4394,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u26 Z1305 26),(R Z5958 u74 74),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2344,(R Z7026 u64 64),Z2344,Z2344⟩,Z3259⟩,⟨⟨(R u4 Z563 4),Z4704,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2502,(R Z7387 u64 64),Z2502,Z2502⟩,Z3506⟩,⟨⟨Z941,(R (R (R Z5030 u15 15) u79 79) u114 114),Z941,Z941⟩,⟨Z1942,Z6442,Z1942,Z1942⟩,⟨(R u53 Z2756 53),Z7640,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4119 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1160,(R (R Z5498 u91 91) u114 114),Z1160,Z1160⟩,⟨Z2196,(R Z6686 u64 64),Z2196,Z2196⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z340 4),(R Z4490 u114 114),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z6026 u64 64),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u78 Z2383 78),(R Z7122 u74 74),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u124 (R u96 Z3309 96) 124)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1791 u39 39),Z6294,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2634,(R Z7473 u64 64),Z2634,Z2634⟩,Z3577⟩,⟨⟨(R u4 Z984 4),(R (R Z5050 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,(R Z6492 u64 64),Z1971,Z1971⟩,⟨(R u53 Z2808 53),(R Z7691 u94 94),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4194 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1203 u32 32),Z5582,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2238,Z6803,Z2238,Z2238⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u68 Z378 68),Z4614,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u26 Z1507 26),(R Z6098 u64 64),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2430,(R (R Z7171 u64 64) u74 74),Z2430,Z2430⟩,Z3375⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z4954 u15 15) u79 79) u91 91),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u4 Z1837 4),Z6332,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2701 124),Z7508,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3637⟩,⟨⟨Z1023,Z5158,Z1023,Z1023⟩,⟨(R u103 Z2020 103),(R Z6541 u94 94),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2875,(R Z7732 u64 64),Z2875,Z2875⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1093,Z5257,Z1093,Z1093⟩,⟨(R u103 Z2064 103),Z6588,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2921 57),(R Z7822 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4346 u91 91) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5845,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2299,(R Z6945 u64 64),Z2299,Z2299⟩,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z523,Z4665,Z523,Z523⟩,⟨(R u96 Z1650 96),(R (R Z6166 u64 64) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2478 u64 64),(R Z7289 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3441⟩,⟨⟨(R u26 Z879 26),(R (R Z4995 u15 15) u79 79),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6402,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2743 117),(R Z7589 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4100 u15 15) u79 79) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1128 u94 94),(R Z5430 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z6652 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R Z7852 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4404,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1347,Z5974,Z1347,Z1347⟩,⟨Z2348,(R Z7050 u74 74),Z2348,Z2348⟩,Z3292⟩,⟨⟨(R u68 Z580 68),Z4716,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1734 u42 42),(R Z6232 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7428,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3538⟩,⟨⟨Z950,(R (R Z5035 u15 15) u79 79),Z950,Z950⟩,⟨Z1948,Z6450,Z1948,Z1948⟩,⟨(R u53 Z2760 53),(R Z7649 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4134,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1165,(R Z5505 u91 91),Z1165,Z1165⟩,⟨Z2210,(R Z6700 u64 64),Z2210,Z2210⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z347 4),Z4498,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1469,Z6042,Z1469,Z1469⟩,⟨(R u78 Z2389 78),(R (R Z7134 u74 74) u94 94),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3331⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4922 u15 15) u79 79) u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1805,Z6306,Z1805,Z1805⟩,⟨Z2649,(R Z7478 u64 64),Z2649,Z2649⟩,Z3586⟩,⟨⟨(R u4 Z990 4),(R Z5058 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1975,Z6506,Z1975,Z1975⟩,⟨(R u53 Z2821 53),(R Z7704 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4218,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1210 96),Z5680,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u1 Z389 1),Z4624,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1564,(R Z6112 u74 74),Z1564,Z1564⟩,⟨(R u103 Z2441 103),(R Z7205 u94 94),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3385⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z4960 u15 15) u79 79) u91 91) u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u68 Z1853 68),Z6342,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2721 53),Z7516,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3647⟩,⟨⟨(R u53 Z1039 53),Z5170,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2025 103),(R Z6548 u94 94),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2883 u64 64),(R (R Z7753 u64 64) u94 94),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,Z5284,Z1103,Z1103⟩,⟨Z2076,(R Z6600 u64 64),Z2076,Z2076⟩,⟨(R u57 Z2929 57),(R Z7832 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4362 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5856 u114 114),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2318,Z6976,Z2318,Z2318⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4674 u114 114),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6182,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨Z2487,(R Z7306 u64 64),Z2487,Z2487⟩,Z3470⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5001 u15 15) u79 79),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1925,Z6414,Z1925,Z1925⟩,⟨(R u117 Z2748 117),(R Z7604 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4106 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1135,(R Z5477 u91 91),Z1135,Z1135⟩,⟨(R (R u106 Z2183 106) u122 122),Z6662,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z4418,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1363,(R Z5989 u94 94),Z1363,Z1363⟩,⟨Z2362,(R (R Z7081 u64 64) u74 74),Z2362,Z2362⟩,(R u124 (R u96 Z3297 96) 124)⟩,⟨⟨(R u68 Z592 68),Z4732,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u106 Z1743 106),Z6270,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7448 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3546⟩,⟨⟨(R Z968 u91 91),(R (R Z5040 u15 15) u79 79),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1957,Z6470,Z1957,Z1957⟩,⟨(R u117 Z2782 117),(R Z7666 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4162,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1177,Z5555,Z1177,Z1177⟩,⟨Z2224,(R Z6710 u64 64),Z2224,Z2224⟩,(R u124 Z3088 124)⟩,⟨⟨(R u68 Z361 68),Z4590,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1485,Z6058,Z1485,Z1485⟩,⟨(R u78 Z2394 78),(R Z7149 u74 74),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3351⟩,⟨⟨(R u78 Z693 78),(R (R Z4929 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u4 Z1822 4),(R Z6312 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,Z7483,Z2665,Z2665⟩,Z3594⟩,⟨⟨(R u68 Z1006 68),(R Z5101 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),Z6524,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2836 117),Z7719,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4234,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1216 96),Z5794,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6838 u64 64),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u65 Z424 65),Z4632,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z6126 u74 74),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2455,Z7245,Z2455,Z2455⟩,Z3412⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4965 u15 15) u79 79) u91 91),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u68 Z1860 68),Z6350,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),(R Z7525 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3675⟩,⟨⟨(R u117 Z1058 117),Z5177,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u103 Z2029 103),(R Z6553 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2902,(R Z7760 u94 94),Z2902,Z2902⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1069 117),Z5192,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2053 u39 39),(R (R Z6565 u64 64) u94 94),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2908,(R (R Z7767 u64 64) u94 94),Z2908,Z2908⟩⟩,⟨⟨Z175,Z4250,Z175,Z175⟩,⟨(R u96 Z1223 96),Z5821,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u124 Z2278 124),(R Z6862 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z436 u74 74),Z4643,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1637 96),(R Z6146 u74 74),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2463,(R Z7264 u64 64),Z2463,Z2463⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),Z6370,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2736 53),Z7543,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4090 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1118,Z5297,Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6628 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2939 121),(R Z7839 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4386,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u26 Z1299 26),Z5871,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2325,(R (R Z7000 u64 64) u94 94),Z2325,Z2325⟩,Z3247⟩,⟨⟨(R u4 Z557 4),(R Z4690 u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1672 1),Z6206,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2498,(R Z7352 u64 64),Z2498,Z2498⟩,Z3501⟩,⟨⟨Z935,(R (R Z5027 u15 15) u79 79),Z935,Z935⟩,⟨Z1935,Z6434,Z1935,Z1935⟩,⟨Z2753,Z7627,Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨Z88,(R (R Z4115 u15 15) u79 79),Z88,Z88⟩,⟨Z1155,(R Z5486 u91 91),Z1155,Z1155⟩,⟨Z2189,Z6678,Z2189,Z2189⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z334,Z4484,Z334,Z334⟩,⟨(R u26 Z1397 26),Z6014,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u106 Z2380 106),(R Z7115 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u96 Z3306 96)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4912 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1788 u39 39),Z6282,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2582,Z7468,Z2582,Z2582⟩,Z3568⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,Z6484,Z1966,Z1966⟩,⟨(R Z2805 u114 114),(R Z7684 u64 64),(R Z2805 u114 114),(R Z2805 u114 114)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4182,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1182,Z5570,Z1182,Z1182⟩,⟨Z2235,(R Z6763 u64 64),Z2235,Z2235⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u68 Z372 68),Z4602,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u94 94),Z6086,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2413,(R Z7167 u74 74),Z2413,Z2413⟩,Z3359⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R Z4935 u15 15) u79 79),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u4 Z1833 4),Z6326,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),(R Z7500 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3632⟩,⟨⟨(R u68 Z1015 68),Z5114,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),(R Z6536 u94 94),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2847 117),(R Z7729 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4050 u15 15) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5220 u91 91),Z1088,Z1088⟩,⟨(R u103 Z2059 103),Z6580,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u57 Z2914 57),(R Z7795 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z188 1),(R Z4334 u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1235,Z5837,Z1235,Z1235⟩,⟨(R u124 (R u106 Z2284 106) 124),(R Z6916 u64 64),(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3183⟩,⟨⟨(R Z514 u15 15),(R Z4652 u114 114),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1641 96),(R Z6158 u74 74),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2472,(R Z7282 u64 64),Z2472,Z2472⟩,Z3427⟩,⟨⟨(R u65 Z854 65),(R (R Z4978 u15 15) u79 79),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1907 117),Z6394,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R Z7577 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4095 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5306,Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z6642,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7847 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4398 u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u26 Z1310 26),Z5962,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2345,Z7031,Z2345,Z2345⟩,Z3260⟩,⟨⟨(R u4 Z564 4),Z4706,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,Z6218,Z1706,Z1706⟩,⟨Z2503,(R Z7391 u64 64),Z2503,Z2503⟩,Z3527⟩,⟨⟨Z942,(R (R Z5031 u15 15) u79 79),Z942,Z942⟩,⟨Z1945,(R Z6445 u64 64),Z1945,Z1945⟩,⟨(R u53 Z2757 53),Z7641,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4120 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1161,(R Z5501 u91 91),Z1161,Z1161⟩,⟨Z2198,(R Z6688 u64 64),Z2198,Z2198⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z341 4),(R Z4492 u114 114),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1447,(R Z6028 u64 64),Z1447,Z1447⟩,⟨(R u106 Z2385 106),(R Z7125 u74 74),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3317⟩,⟨⟨(R u78 Z633 78),(R (R Z4917 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u103 Z1796 103),Z6298,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2635,Z7474,Z2635,Z2635⟩,Z3581⟩,⟨⟨(R u4 Z986 4),(R (R Z5052 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,(R Z6493 u94 94),Z1972,Z1972⟩,⟨(R u53 Z2810 53),(R Z7694 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4196 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1207 u32 32),Z5583,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,(R Z6805 u64 64),Z2239,Z2239⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u68 Z379 68),Z4616,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,(R Z6100 u64 64),Z1509,Z1509⟩,⟨(R u103 Z2432 103),(R (R Z7172 u64 64) u74 74),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3376⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z4957 u15 15) u79 79) u91 91),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1838 4),Z6336,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2709 124),Z7509,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3641⟩,⟨⟨(R u53 Z1027 53),Z5164,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2021 103),(R Z6542 u94 94),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2878,(R Z7738 u94 94),Z2878,Z2878⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4062 u15 15) u79 79) u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1098,Z5277,Z1098,Z1098⟩,⟨(R u103 Z2065 103),Z6592,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2922 57),(R Z7826 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4350 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z5846,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,Z6956,Z2302,Z2302⟩,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4666,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1651 96),(R (R Z6168 u64 64) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2479 u64 64),Z7290,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3443⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1914 117),Z6406,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z7593 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R Z4102 u15 15) u79 79),Z35,Z35⟩,⟨Z1129,(R Z5445 u91 91),Z1129,Z1129⟩,⟨(R u106 Z2163 106),Z6654,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 (R u26 Z2953 26) 57)⟩,⟨⟨(R u78 Z274 78),Z4406,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1349,Z5978,Z1349,Z1349⟩,⟨Z2350,(R (R Z7052 u64 64) u74 74),Z2350,Z2350⟩,(R u96 Z3294 96)⟩,⟨⟨(R u68 Z581 68),Z4718,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1736 u42 42),Z6246,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5036 u15 15) u79 79) u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1950,(R Z6453 u94 94),Z1950,Z1950⟩,⟨(R u53 Z2761 53),(R (R Z7651 u64 64) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1169,(R Z5508 u91 91),Z1169,Z1169⟩,⟨Z2215,Z6702,Z2215,Z2215⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z351 4),Z4506,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1470,Z6046,Z1470,Z1470⟩,⟨(R u106 Z2391 106),(R (R (R Z7136 u64 64) u74 74) u94 94),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3337⟩,⟨⟨(R u78 Z680 78),(R (R Z4923 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u103 Z1808 103),Z6308,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2659,Z7479,Z2659,Z2659⟩,Z3589⟩,⟨⟨(R u68 Z999 68),Z5065,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1976,Z6510,Z1976,Z1976⟩,⟨(R u117 Z2833 117),Z7709,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4220,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1211,(R Z5681 u114 114),Z1211,Z1211⟩,⟨Z2247,Z6826,Z2247,Z2247⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u1 Z392 1),(R Z4626 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1566,(R Z6114 u74 74),Z1566,Z1566⟩,⟨(R u103 Z2444 103),Z7212,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3386⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4961 u15 15) u79 79) u91 91),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1854 68),Z6344,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7520,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3649⟩,⟨⟨(R u53 Z1043 53),Z5171,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2026 103),(R Z6549 u94 94),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2891,(R Z7754 u94 94),Z2891,Z2891⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4074 u15 15) u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,Z5285,Z1105,Z1105⟩,⟨Z2082,Z6602,Z2082,Z2082⟩,⟨(R u121 Z2935 121),Z7833,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4366 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u26 Z1290 26),(R Z5859 u114 114),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2319,(R Z6981 u64 64),Z2319,Z2319⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4676 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6186,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2489,(R Z7310 u94 94),Z2489,Z2489⟩,Z3471⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z5021 u15 15) u79 79),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1928,Z6418,Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z7617 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4107 u15 15) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1137,(R Z5479 u91 91),Z1137,Z1137⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),Z6664,(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,(R u57 Z3012 57)⟩,⟨⟨(R Z304 u39 39),Z4419,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1364,Z6002,Z1364,Z1364⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7089 u74 74),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u96 Z3299 96)⟩,⟨⟨(R Z595 u74 74),(R (R Z4904 u15 15) u79 79),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u106 Z1749 106),Z6272,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7450 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3548⟩,⟨⟨(R Z969 u91 91),(R (R Z5041 u15 15) u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1961,Z6472,Z1961,Z1961⟩,⟨(R u117 Z2783 117),(R Z7672 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1178,Z5559,Z1178,Z1178⟩,⟨Z2225,(R Z6712 u64 64),Z2225,Z2225⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z365 68),Z4592,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1487,(R Z6061 u94 94),Z1487,Z1487⟩,⟨Z2401,(R (R Z7151 u64 64) u74 74),Z2401,Z2401⟩,Z3352⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R Z4930 u15 15) u79 79),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨(R u4 Z1825 4),Z6314,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z7485 u64 64),Z2666,Z2666⟩,Z3596⟩,⟨⟨(R u68 Z1008 68),Z5107,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),Z6526,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 Z2843 117),Z7720,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4236,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1217 96),Z5800,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2269 106),(R Z6845 u94 94),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z427 65),Z4634,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1581 96),(R (R Z6129 u74 74) u94 94),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2456,(R Z7247 u64 64),Z2456,Z2456⟩,Z3413⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4967 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1862 68),Z6358,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),(R Z7527 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩,⟨⟨(R u117 Z1062 117),(R Z5182 u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,(R Z6557 u94 94),Z2030,Z2030⟩,⟨Z2904,(R (R Z7762 u64 64) u94 94),Z2904,Z2904⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,(R Z5213 u91 91),Z1070,Z1070⟩,⟨(R Z2055 u39 39),(R (R Z6566 u64 64) u94 94),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2909,(R (R Z7768 u64 64) u94 94),Z2909,Z2909⟩⟩,⟨⟨(R u1 Z176 1),Z4252,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1226 96),(R Z5826 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u124 (R u106 Z2280 106) 124),(R Z6880 u64 64),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4644,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1638 96),(R Z6148 u74 74),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2465,Z7269,Z2465,Z2465⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R (R Z4974 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6374,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2737 117),Z7561,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4091 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1121,(R Z5301 u114 114),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6630,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2940 121),(R Z7841 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4390,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u26 Z1300 26),(R Z5914 u94 94),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2334,(R Z7021 u64 64),Z2334,Z2334⟩,Z3257⟩,⟨⟨(R u4 Z560 4),(R Z4692 u114 114),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1689 65),Z6210,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R (R Z7361 u64 64) u94 94),Z2500,Z2500⟩,Z3503⟩,⟨⟨Z938,(R (R Z5028 u15 15) u79 79),Z938,Z938⟩,⟨Z1937,Z6438,Z1937,Z1937⟩,⟨(R u53 Z2754 53),(R Z7629 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4116 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1156,(R Z5487 u91 91),Z1156,Z1156⟩,⟨Z2191,Z6680,Z2191,Z2191⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u4 Z335 4),Z4486,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z6018,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z7117 u64 64) u74 74),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4913 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1789,Z6284,Z1789,Z1789⟩,⟨Z2585,Z7469,Z2585,Z2585⟩,Z3574⟩,⟨⟨(R u4 Z980 4),(R (R Z5047 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1968,Z6486,Z1968,Z1968⟩,⟨Z2806,(R Z7686 u64 64),Z2806,Z2806⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4186,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1185,Z5571,Z1185,Z1185⟩,⟨Z2236,(R Z6778 u64 64),Z2236,Z2236⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u68 Z373 68),Z4604,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,Z6090,Z1499,Z1499⟩,⟨(R (R Z2425 u15 15) u39 39),(R (R Z7169 u64 64) u74 74),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3372⟩,⟨⟨Z758,(R (R Z4936 u15 15) u79 79),Z758,Z758⟩,⟨(R u4 Z1834 4),Z6328,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2697 124),Z7501,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3633⟩,⟨⟨(R u68 Z1016 68),Z5136,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2014 103),(R Z6537 u94 94),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7730,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4052 u15 15) u79 79),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,(R Z5221 u91 91),Z1090,Z1090⟩,⟨(R u103 Z2061 103),Z6582,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u57 Z2917 57),(R Z7796 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4338 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5842 u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u124 Z2285 124),Z6934,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R Z3205 u122 122)⟩,⟨⟨(R Z515 u15 15),Z4654,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 Z1642 96),(R Z6160 u74 74),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2475 u64 64),(R Z7286 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3428⟩,⟨⟨Z859,(R (R Z4993 u15 15) u79 79),Z859,Z859⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6398 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2741 117),Z7586,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),Z5309,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2125 121),Z6646,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7848 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z264,(R Z4400 u114 114),Z264,Z264⟩,⟨(R u26 Z1313 26),Z5966,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2346,(R Z7033 u64 64),Z2346,Z2346⟩,Z3261⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,Z6222,Z1712,Z1712⟩,⟨Z2504,(R Z7397 u64 64),Z2504,Z2504⟩,Z3531⟩,⟨⟨Z944,(R (R Z5032 u15 15) u79 79),Z944,Z944⟩,⟨Z1946,(R Z6446 u64 64),Z1946,Z1946⟩,⟨(R u53 Z2758 53),(R Z7642 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4122,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1162,(R Z5502 u91 91),Z1162,Z1162⟩,⟨Z2204,Z6692,Z2204,Z2204⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z345 4),Z4494,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1450,(R Z6030 u74 74),Z1450,Z1450⟩,⟨(R u106 Z2386 106),(R (R Z7127 u64 64) u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3319⟩,⟨⟨(R u78 Z634 78),(R (R Z4919 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u103 Z1802 103),Z6302,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2639,Z7475,Z2639,Z2639⟩,Z3582⟩,⟨⟨(R u4 Z987 4),(R (R Z5053 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1973,(R Z6494 u94 94),Z1973,Z1973⟩,⟨(R u53 Z2817 53),(R (R Z7696 u64 64) u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4198,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1208 u32 32),Z5586,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2240,(R Z6808 u94 94),Z2240,Z2240⟩,Z3105⟩,⟨⟨Z384,Z4618,Z384,Z384⟩,⟨(R u26 Z1518 26),(R Z6102 u74 74),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u103 Z2435 103),(R Z7187 u64 64),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3382⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z4958 u15 15) u79 79) u91 91),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u68 Z1848 68),Z6338,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 Z2710 124),Z7510,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3642⟩,⟨⟨(R u53 Z1032 53),Z5165,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u103 Z2023 103),(R Z6545 u94 94),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R Z2880 u64 64),(R (R Z7740 u64 64) u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4064 u15 15) u79 79) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,Z5278,Z1100,Z1100⟩,⟨(R u103 Z2066 103),Z6594,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2926 57),(R Z7829 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4352 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1279 121),Z5848,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2306,(R Z6958 u64 64),Z2306,Z2306⟩,Z3211⟩,⟨⟨(R Z543 u91 91),Z4668,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1652 96),Z6174,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2481,(R Z7291 u64 64),Z2481,Z2481⟩,Z3445⟩,⟨⟨(R Z911 u90 90),(R (R Z4997 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1917 117),(R Z6409 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R (R Z7596 u64 64) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4104 u15 15) u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1132,(R Z5473 u91 91),Z1132,Z1132⟩,⟨(R u106 Z2164 106),Z6656,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 (R u26 Z2955 26) 57)⟩,⟨⟨Z277,Z4414,Z277,Z277⟩,⟨Z1352,Z5982,Z1352,Z1352⟩,⟨Z2351,(R Z7065 u74 74),Z2351,Z2351⟩,(R u124 Z3295 124)⟩,⟨⟨(R u68 Z589 68),Z4719,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1737 u42 42),(R Z6253 u94 94),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3543⟩,⟨⟨Z966,(R (R Z5037 u15 15) u79 79),Z966,Z966⟩,⟨Z1951,(R Z6454 u94 94),Z1951,Z1951⟩,⟨(R u53 Z2762 53),Z7657,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4154,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1172,Z5551,Z1172,Z1172⟩,⟨Z2220,Z6704,Z2220,Z2220⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z352 4),Z4508,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1472,Z6050,Z1472,Z1472⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7142 u74 74),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3339⟩,⟨⟨(R u78 Z682 78),(R (R Z4925 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1815,(R Z6309 u94 94),Z1815,Z1815⟩,⟨Z2660,Z7480,Z2660,Z2660⟩,Z3591⟩,⟨⟨(R u68 Z1002 68),Z5066,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),Z6512,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2834 117),(R Z7711 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4222,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1212,Z5691,Z1212,Z1212⟩,⟨(R Z2264 u42 42),(R Z6828 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u1 Z398 1),(R Z4628 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1568,(R Z6118 u74 74),Z1568,Z1568⟩,⟨(R Z2450 u79 79),(R Z7226 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3388⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4962 u15 15) u79 79) u91 91),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1857 68),(R Z6346 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),(R Z7521 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3651⟩,⟨⟨(R u117 Z1053 117),Z5174,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u103 Z2027 103),(R Z6550 u94 94),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2896,(R Z7756 u94 94),Z2896,Z2896⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4076 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨Z2083,Z6606,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7834,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4368 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u26 Z1293 26),(R Z5862 u114 114),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2320,Z6989,Z2320,Z2320⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4678 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6190,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨Z2491,(R Z7331 u64 64),Z2491,Z2491⟩,Z3472⟩,⟨⟨Z917,(R (R Z5022 u15 15) u79 79),Z917,Z917⟩,⟨Z1929,Z6422,Z1929,Z1929⟩,⟨(R u117 Z2750 117),Z7619,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4108 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1146,(R Z5481 u91 91),Z1146,Z1146⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6666,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4420,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1367,Z6006,Z1367,Z1367⟩,⟨(R u106 Z2375 106),(R Z7092 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u96 Z3300 96)⟩,⟨⟨Z599,(R (R (R Z4906 u15 15) u79 79) u91 91),Z599,Z599⟩,⟨(R Z1761 u114 114),Z6274,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7452 u64 64) u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3550⟩,⟨⟨Z970,(R (R (R Z5042 u15 15) u79 79) u114 114),Z970,Z970⟩,⟨Z1962,Z6474,Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z7674,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4170,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1179,Z5562,Z1179,Z1179⟩,⟨Z2230,(R Z6730 u64 64),Z2230,Z2230⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z366 68),Z4594,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u94 94),Z6074,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2402,(R Z7160 u74 74),Z2402,Z2402⟩,Z3353⟩,⟨⟨(R u78 (R Z700 u74 74) 78),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u4 Z1827 4),Z6318,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2667,(R Z7487 u64 64),Z2667,Z2667⟩,Z3611⟩,⟨⟨(R u68 Z1010 68),Z5108,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R Z6530 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7722 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4238,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1218,(R Z5802 u114 114),Z1218,Z1218⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6847 u64 64) u94 94),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z428 65),Z4636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1583 96),(R (R Z6130 u74 74) u94 94),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2458,(R Z7254 u94 94),Z2458,Z2458⟩,Z3415⟩,⟨⟨(R u96 Z803 96),(R (R Z4970 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1863 68),(R Z6361 u94 94),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),(R Z7528 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩,⟨⟨(R u117 Z1064 117),Z5186,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,(R Z6560 u94 94),Z2044,Z2044⟩,⟨Z2905,(R Z7763 u94 94),Z2905,Z2905⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3907,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,(R Z5215 u91 91),Z1076,Z1076⟩,⟨Z2056,(R (R Z6568 u64 64) u94 94),Z2056,Z2056⟩,⟨Z2910,(R Z7781 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z180 1),(R Z4314 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1228 96),Z5830,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2281 106),(R Z6898 u74 74),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3181 u64 64)⟩,⟨⟨Z493,Z4646,Z493,Z493⟩,⟨(R u96 Z1639 96),(R Z6150 u74 74),(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2467,(R Z7277 u64 64),Z2467,Z2467⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R (R Z4975 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1903 117),Z6378,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z7567,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4092 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1123 u94 94),(R Z5302 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6634,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2941 121),Z7843,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4393,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u26 Z1302 26),Z5954,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2342,Z7023,Z2342,Z2342⟩,Z3258⟩,⟨⟨(R u4 Z561 4),Z4702,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1692 65),Z6212,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2501,Z7367,Z2501,Z2501⟩,Z3505⟩,⟨⟨Z940,(R (R Z5029 u15 15) u79 79),Z940,Z940⟩,⟨Z1939,Z6440,Z1939,Z1939⟩,⟨(R u53 Z2755 53),(R Z7631 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4118 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1158,(R Z5493 u91 91),Z1158,Z1158⟩,⟨Z2194,Z6682,Z2194,Z2194⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u4 Z339 4),Z4488,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6022,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2382,(R (R Z7118 u74 74) u94 94),Z2382,Z2382⟩,(R u124 (R u96 Z3308 96) 124)⟩,⟨⟨(R u78 Z631 78),(R (R Z4914 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1790 u39 39),Z6286,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2623,Z7472,Z2623,Z2623⟩,Z3575⟩,⟨⟨(R u4 Z982 4),(R (R Z5049 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,(R Z6490 u64 64),Z1969,Z1969⟩,⟨(R u53 Z2807 53),(R Z7687 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4188,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,(R Z5576 u114 114),Z1186,Z1186⟩,⟨Z2237,(R Z6792 u64 64),Z2237,Z2237⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u68 Z377 68),Z4606,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u26 Z1505 26),Z6094,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u103 Z2429 103),(R Z7170 u74 74),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3373⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4952 u15 15) u79 79) u91 91),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u4 Z1836 4),Z6330,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2700 124),(R Z7502 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3635⟩,⟨⟨Z1018,Z5157,Z1018,Z1018⟩,⟨(R u103 Z2018 103),(R Z6538 u94 94),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2859,(R Z7731 u64 64),Z2859,Z2859⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4054 u15 15) u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1091,Z5234,Z1091,Z1091⟩,⟨(R u103 Z2062 103),Z6584,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2918 57),(R Z7816 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4342 u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5843,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2295,Z6940,Z2295,Z2295⟩,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z517,Z4658,Z517,Z517⟩,⟨(R u96 Z1649 96),(R Z6162 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2477 u64 64),Z7287,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3430⟩,⟨⟨Z864,(R (R Z4994 u15 15) u79 79),Z864,Z864⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6400 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2742 117),(R Z7587 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4098 u15 15) u79 79) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),Z5312,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2126 121),(R Z6650 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7850 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z268 78),Z4402,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1346,Z5970,Z1346,Z1346⟩,⟨Z2347,(R (R Z7043 u74 74) u94 94),Z2347,Z2347⟩,Z3263⟩,⟨⟨(R u68 Z577 68),Z4714,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1724,Z6226,Z1724,Z1724⟩,⟨Z2506,(R Z7422 u64 64),Z2506,Z2506⟩,Z3534⟩,⟨⟨Z947,(R (R Z5034 u15 15) u79 79),Z947,Z947⟩,⟨Z1947,(R Z6448 u64 64),Z1947,Z1947⟩,⟨(R u53 Z2759 53),(R Z7648 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4130 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1163,(R Z5504 u91 91),Z1163,Z1163⟩,⟨Z2207,Z6694,Z2207,Z2207⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z346 4),Z4496,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1452,Z6034,Z1452,Z1452⟩,⟨(R u106 (R u78 Z2387 78) 106),(R (R Z7131 u74 74) u94 94),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3323⟩,⟨⟨(R u78 Z635 78),(R (R Z4920 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u103 Z1803 103),Z6304,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2646,Z7476,Z2646,Z2646⟩,Z3585⟩,⟨⟨(R u4 Z989 4),(R (R Z5056 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1974,Z6502,Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z7702,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4206,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1209,Z5676,Z1209,Z1209⟩,⟨Z2241,(R Z6817 u64 64),Z2241,Z2241⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z387,Z4622,Z387,Z387⟩,⟨Z1553,(R Z6110 u74 74),Z1553,Z1553⟩,⟨(R u103 Z2438 103),(R Z7201 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3384⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4959 u15 15) u79 79) u91 91),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u68 Z1851 68),Z6340,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2715 u114 114),(R Z7511 u64 64),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3644⟩,⟨⟨(R u53 Z1038 53),Z5168,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2024 103),(R Z6546 u94 94),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2881 u64 64),(R (R Z7747 u64 64) u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4066 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z5283,Z1101,Z1101⟩,⟨Z2073,(R Z6598 u64 64),Z2073,Z2073⟩,⟨(R u57 Z2928 57),(R Z7831 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4354 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1280 121),Z5852,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R Z6970 u64 64),Z2316,Z2316⟩,Z3231⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4670,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6176,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2485,(R Z7292 u64 64),Z2485,Z2485⟩,Z3469⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z5000 u15 15) u79 79),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨Z1924,(R Z6410 u94 94),Z1924,Z1924⟩,⟨(R u117 Z2747 117),Z7602,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4105 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1134,(R Z5476 u91 91),Z1134,Z1134⟩,⟨(R u106 Z2173 106),Z6660,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3010 57)⟩,⟨⟨Z281,Z4417,Z281,Z281⟩,⟨Z1358,Z5986,Z1358,Z1358⟩,⟨Z2356,(R Z7079 u74 74),Z2356,Z2356⟩,(R u124 Z3296 124)⟩,⟨⟨(R u68 Z590 68),Z4730,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1738 u42 42),Z6266,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7447 u94 94),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3545⟩,⟨⟨(R Z967 u91 91),(R (R Z5038 u15 15) u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1954,Z6466,Z1954,Z1954⟩,⟨(R u117 Z2781 117),(R Z7659 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4158,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1173,Z5552,Z1173,Z1173⟩,⟨Z2222,(R Z6708 u64 64),Z2222,Z2222⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z353 4),Z4510,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1473,Z6054,Z1473,Z1473⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R Z7144 u64 64) u74 74),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3341⟩,⟨⟨(R u78 Z687 78),(R (R Z4928 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1818,(R Z6310 u94 94),Z1818,Z1818⟩,⟨Z2661,(R Z7482 u64 64),Z2661,Z2661⟩,Z3593⟩,⟨⟨(R u68 Z1004 68),Z5072,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),Z6518,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7717 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4230 u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1213 96),Z5792,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6836,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z402 1),Z4630,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1571,(R Z6122 u74 74),Z1571,Z1571⟩,⟨Z2454,(R Z7237 u64 64),Z2454,Z2454⟩,Z3390⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R (R Z4964 u15 15) u79 79) u91 91),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1859 68),(R Z6348 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),(R Z7522 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3671⟩,⟨⟨(R u117 Z1056 117),Z5176,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2028 103),(R Z6552 u94 94),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2897,(R (R Z7758 u64 64) u94 94),Z2897,Z2897⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4086 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,Z5291,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6622,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),(R Z7836 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z225,Z4374,Z225,Z225⟩,⟨(R u26 Z1294 26),Z5865,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2321,(R Z6991 u64 64),Z2321,Z2321⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z554 4),(R Z4686 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6193 u94 94),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2494,(R Z7342 u64 64),Z2494,Z2494⟩,Z3475⟩,⟨⟨Z922,(R (R (R Z5023 u15 15) u79 79) u114 114),Z922,Z922⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z7622 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4113 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1151,(R (R Z5482 u91 91) u114 114),Z1151,Z1151⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z6670 u64 64),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u103 Z317 103),Z4478,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1394,Z6008,Z1394,Z1394⟩,⟨(R u78 Z2378 78),(R (R Z7094 u64 64) u74 74),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u124 (R u96 Z3303 96) 124)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4907 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,⟨Z2576,Z7461,Z2576,Z2576⟩,Z3563⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z6478,Z1963,Z1963⟩,⟨(R u117 Z2788 117),(R Z7677 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3797⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4172,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1180,Z5564,Z1180,Z1180⟩,⟨Z2233,(R Z6745 u74 74),Z2233,Z2233⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z367 68),Z4596,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u94 94),Z6078,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2404,(R (R Z7162 u64 64) u74 74),Z2404,Z2404⟩,Z3355⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R Z4932 u15 15) u79 79),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u4 Z1828 4),Z6320,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,(R Z7488 u64 64),Z2689,Z2689⟩,Z3613⟩,⟨⟨(R u68 Z1012 68),(R Z5109 u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),(R Z6532 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2845 117),(R Z7726 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4246,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 Z1219 96),Z5809,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u124 Z2274 124),Z6853,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3158⟩,⟨⟨(R u65 Z430 65),Z4641,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1588 96),(R Z6138 u74 74),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2459,(R (R Z7256 u64 64) u94 94),Z2459,Z2459⟩,Z3417⟩,⟨⟨(R u96 Z804 96),(R (R Z4971 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1864 68),(R Z6362 u94 94),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R (R Z7530 u64 64) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3696⟩,⟨⟨(R u117 Z1065 117),Z5188,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2047,(R Z6561 u94 94),Z2047,Z2047⟩,⟨Z2906,(R (R Z7765 u64 64) u94 94),Z2906,Z2906⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25657 ok25657)
