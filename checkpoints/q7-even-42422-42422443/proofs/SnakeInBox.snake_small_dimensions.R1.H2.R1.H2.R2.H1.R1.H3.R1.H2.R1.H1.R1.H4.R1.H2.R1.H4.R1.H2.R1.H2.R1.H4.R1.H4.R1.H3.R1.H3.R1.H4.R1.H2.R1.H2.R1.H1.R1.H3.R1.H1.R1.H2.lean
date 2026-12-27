import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22202 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 105562176487478) (lf 155655) (lf 155655)) (node (lf 4362346527) (lf 1144030866470240320) (lf 4362346527) (lf 4362346527)) (node (lf 14698537163) (lf 6789122473134578204686) (lf 14698537163) (lf 14698537163)) (node (lf 1958095) (lf 8117423167627042734118) (lf 1958095) (lf 1958095))) (node (node (lf 13624254603) (lf 126452763508836) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1022425976460066828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132995510293) (lf 855765297221992468) (lf 51132995510293) (lf 51132995510293)) (lf 3162371)) (node (node (lf 12147925139) (lf 8043591158634331406380) (lf 12147925139) (lf 12147925139)) (node (lf 12416622745) (lf 972868787232243750) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 7969849206241004863510) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 14832328853) (lf 864790088797044788) (lf 14832328853) (lf 14832328853)) (node (lf 106115691421857) (lf 8191093036038052151308) (lf 106115691421857) (lf 106115691421857)) (node (lf 5973352481) (lf 7674674284960909033504) (lf 5973352481) (lf 5973352481)) (lf 3539315))) (node (node (node (lf 1335443) (lf 927847085414924352) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 963886874261880908) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939109294114897932) (lf 7674593210272011567118) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111830139851395718072385586) (lf 891817184522125360) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370651179753903570950) (lf 9297933719155262193694) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11215908654132681310224) (lf 1022438071222370318) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 8560289130689348747284) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211535)) (node (node (lf 711652314142883974) (lf 1135001672419475500) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35738221977645) (lf 1022424880169648188) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718556749) (lf 6125039693076896153626) (lf 68725718556749) (lf 68725718556749)) (lf 3457359)) (node (node (lf 990895282853200020) (lf 954862083760619572) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1613893) (lf 8191210129628363997196) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 7674737335355692335136) (lf 57731273252903) (lf 57731273252903)) (lf 981871589245796382))) (node (node (node (lf 1171591) (lf 139650862153733) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 1135020364117344334) (lf 2751782949) (lf 2751782949)) (node (lf 131405532684431) (lf 8117450176030667472910) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007253) (lf 7674728341350577111096) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 864777996585140254) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 1022405086678351898) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881991) (lf 6936696430122569564182) (lf 122610110881991) (lf 122610110881991)) (lf 3277083)) (node (node (lf 10268893333) (lf 1144040760732860460) (lf 10268893333) (lf 10268893333)) (node (lf 12953559221) (lf 1022439175968505948) (lf 12953559221) (lf 12953559221)) (node (lf 122610245099727) (lf 846761396367917082) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 34636696870935) (lf 139650862153782) (lf 34636696870935) (lf 34636696870935)) (node (lf 8486466154191170060422) (lf 5682263785514463297550) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908937) (lf 846766893926055972) (lf 1908937) (lf 1908937)) (lf 954857687928700972))) (node (node (node (lf 1384581) (lf 981901276059746388) (lf 1384581) (lf 1384581)) (node (lf 1400875) (lf 139652607279194) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7010456383720266088468) (lf 6107603027) (lf 6107603027)) (node (lf 15571026104) (lf 8191345265104976052286) (lf 15571026104) (lf 15571026104))) (node (node (lf 10134659219) (lf 981871586896986142) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1044959918857977888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 8191102048734865047574) (lf 14564384969) (lf 14564384969)) (lf 3244337)) (node (node (lf 14698143899) (lf 116553870311470) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 6124994649384040972300) (lf 1581121) (lf 1581121)) (node (lf 6376104017) (lf 8191345245313766752282) (lf 6376104017) (lf 6376104017)) (lf 3539303)) (node (node (lf 122606352326799) (lf 139653412601910) (lf 122606352326799) (lf 122606352326799)) (node (lf 14564270279) (lf 8117243010447808053262) (lf 14564270279) (lf 14564270279)) (node (lf 1071986468854513834) (lf 8117450188125295378468) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 119855827861550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861558) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 1144031965981884480) (lf 12953329823) (lf 12953329823)) (node (lf 981897982089117834) (lf 7305631307199385174030) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040927441) (lf 7969930279830390702118) (lf 16040927441) (lf 16040927441))) (node (node (lf 13624369291) (lf 17046741092) (lf 13624369291) (lf 13624369291)) (node (lf 26941189349391) (lf 1022439170599796748) (lf 26941189349391) (lf 26941189349391)) (node (lf 119311307530437) (lf 7674674278363839266836) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 14295441557) (lf 1135001672419295276) (lf 14295441557) (lf 14295441557)) (node (lf 12819341491) (lf 124807186710576) (lf 12819341491) (lf 12819341491)) (node (lf 990912328639266970) (lf 8117450180428713984022) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195205)) (node (node (lf 10805747853) (lf 7896071253637961613364) (lf 10805747853) (lf 10805747853)) (node (lf 106115624304800) (lf 936825693676109836) (lf 106115624304800) (lf 106115624304800)) (node (lf 1859683) (lf 7010609512704666730528) (lf 1859683) (lf 1859683)) (lf 3219847))) (node (node (node (lf 106501) (lf 963875879145439237) (lf 106501) (lf 106501)) (node (lf 6641602578041397330052) (lf 139652204494924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465414) (lf 936826793187737614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859795) (lf 1044939574134423600) (lf 1859795) (lf 1859795))) (node (node (lf 113810124955787) (lf 7084360459103108497438) (lf 113810124955787) (lf 113810124955787)) (node (lf 3691405347) (lf 124804502257684) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 6789095455934860443670) (lf 1761367) (lf 1761367)) (lf 3178773)) (node (node (lf 963857191810515078) (lf 7896161321232462676012) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11658900736126696718380) (lf 1022425980218163268) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 138553297944788) (lf 7010483408616565243930) (lf 138553297944788) (lf 138553297944788)) (lf 3473749)) (node (node (lf 1302559) (lf 9298140896832749518900) (lf 1302559) (lf 1302559)) (node (lf 109964384813188) (lf 8117450174931155845132) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608413863) (lf 8117504229121800667168) (lf 128108608413863) (lf 128108608413863)) (lf 139648580173829))) (node (node (node (lf 204817) (lf 117656804573260) (lf 204817) (lf 204817)) (node (lf 3288670245) (lf 981901273710936148) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125297806) (lf 8117540248023215046670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443416757) (lf 8191345261806441168952) (lf 16443416757) (lf 16443416757))) (node (node (lf 5436219409) (lf 927828389892030494) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025198314593337380) (lf 1022408385615937568) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 7969714098252183502870) (lf 122609976631447) (lf 122609976631447)) (lf 3277089)) (node (node (lf 10805780629) (lf 1135006070465789998) (lf 10805780629) (lf 10805780629)) (node (lf 16980091061) (lf 639588116121894924) (lf 16980091061) (lf 16980091061)) (node (lf 122610245034143) (lf 8117414153830718210074) (lf 122610245034143) (lf 122610245034143)) (lf 3473761)) (node (node (lf 52231030431771) (lf 1135020364117164086) (lf 52231030431771) (lf 52231030431771)) (node (lf 4899528773) (lf 8191020979543525720078) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 999889283538354212) (lf 614443) (lf 614443)) (lf 1035922481221517356))) (node (node (node (lf 1646737) (lf 1135023663390621780) (lf 1646737) (lf 1646737)) (node (lf 11611234443) (lf 139654889177188) (lf 11611234443) (lf 11611234443)) (node (lf 14295916739) (lf 7969714097152671875092) (lf 14295916739) (lf 14295916739)) (node (lf 8389369917) (lf 8191345268403510935620) (lf 8389369917) (lf 8389369917))) (node (node (lf 10403111059) (lf 139648580747294) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1022420480512458788) (lf 30239992635415) (lf 30239992635415)) (node (lf 977398781112287384) (lf 936831191234248726) (lf 977398781112287384) (lf 977398781112287384)) (lf 3424565)) (node (node (lf 14698111115) (lf 1135020364117164078) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 8191029985643268849676) (lf 35738222010417) (lf 35738222010417)) (node (lf 778329) (lf 7231862355198526914592) (lf 778329) (lf 778329)) (lf 3309929)) (node (node (lf 105014032031887) (lf 963875879145537600) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012101) (lf 693632411162066958) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 8560289139485441769508) (lf 7315693613) (lf 7315693613)) (lf 138547525812270)))) (node (node (node (node (lf 1597573) (lf 138547391594550) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1144034165005172800) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 8191075022739054264334) (lf 51132727140421) (lf 51132727140421)) (node (lf 130857723298000) (lf 846777889042399280) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9887652990688889487364) (lf 139653412855910) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 34637770711055) (lf 1022405085873045518) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705007239381) (lf 8117414150532183326740) (lf 134705007239381) (lf 134705007239381)) (lf 3293449)) (node (node (lf 30238650343447) (lf 7896071249239915102252) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819259547) (lf 124808529051696) (lf 12819259547) (lf 12819259547)) (node (lf 6241869901) (lf 7969930271034297679894) (lf 6241869901) (lf 6241869901)) (lf 3227975)) (node (node (lf 14832377997) (lf 9298023803242437673012) (lf 14832377997) (lf 14832377997)) (node (lf 4765294659) (lf 7231952416195958210572) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 8191201133424225517600) (lf 1892579) (lf 1892579)) (lf 3473789))) (node (node (node (lf 1155205) (lf 105559827677189) (lf 1155205) (lf 1155205)) (node (lf 810742502202318980) (lf 139652607197260) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 122609573945547) (lf 8117396132835138928654) (lf 122609573945547) (lf 122609573945547)) (node (lf 2007157) (lf 972891874627551280) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764486) (lf 864777994169139230) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170899) (lf 1022435872601735188) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 7305604289999667413014) (lf 48934106488855) (lf 48934106488855)) (lf 3293461)) (node (node (lf 3825410071) (lf 8486466138791496826924) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 1022439174357893188) (lf 16980123837) (lf 16980123837)) (node (lf 6376087583) (lf 8117288053041151606810) (lf 6376087583) (lf 6376087583)) (lf 3473751)) (node (node (lf 52229017165851) (lf 1144040761269731380) (lf 52229017165851) (lf 52229017165851)) (node (lf 1630279) (lf 7969930265536739541004) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 8191345248612301635616) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 94566925844524))) (node (node (node (lf 79791760605869320014184452) (lf 126452897726540) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 1144040763417215060) (lf 7046897705) (lf 7046897705)) (node (lf 5436465229) (lf 5682272796012252938260) (lf 5436465229) (lf 5436465229)) (node (lf 16443580633) (lf 7969930291925018607676) (lf 16443580633) (lf 16443580633))) (node (node (lf 10805715085) (lf 139648580550686) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740181) (lf 1022420480244023328) (lf 101716973740181) (lf 101716973740181)) (node (lf 972895731106496662) (lf 6789140491931134230550) (lf 972895731106496662) (lf 972895731106496662)) (lf 3375405)) (node (node (lf 14563942553) (lf 17046093870) (lf 14563942553) (lf 14563942553)) (node (lf 35738356211743) (lf 8190993956846249820172) (lf 35738356211743) (lf 35738356211743)) (node (lf 140202699579551) (lf 7969849208440028119066) (lf 140202699579551) (lf 140202699579551)) (lf 3424613)) (node (node (lf 52231030431759) (lf 139652204494902) (lf 52231030431759) (lf 52231030431759)) (node (lf 5436416069) (lf 675618012652552206) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7969840206738331500580) (lf 1941707) (lf 1941707)) (lf 139649519812615))) (node (node (node (lf 7379454317793767374980) (lf 117656804687958) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538393350181) (lf 1022398488668962828) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430134419) (lf 7010501419716539875348) (lf 14430134419) (lf 14430134419)) (node (lf 139104597278908) (lf 8191327260602071187536) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 14161240211) (lf 864785690750468140) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 1022435873675477028) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 7969822184643240591382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3424567)) (node (node (lf 14698143899) (lf 139652204494894) (lf 14698143899) (lf 14698143899)) (node (lf 4362575921) (lf 7674566187574735667212) (lf 4362575921) (lf 4362575921)) (node (lf 778273) (lf 7674593220167616217120) (lf 778273) (lf 778273)) (lf 3539307)) (node (node (lf 122606218043535) (lf 139650862252096) (lf 122606218043535) (lf 122606218043535)) (node (lf 1663051) (lf 7231817309306648477710) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 990883183661023270) (lf 2072813) (lf 2072813)) (lf 864790093427638324)))) (node (node (node (node (lf 1597575) (lf 105558217064453) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1144040762075037760) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 8117306060842591354894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 855787287454646320) (lf 958547) (lf 958547))) (node (node (lf 11611021453) (lf 139654889177095) (lf 11611021453) (lf 11611021453)) (node (lf 35737416622125) (lf 1022424877082640398) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007206597) (lf 8560145015501272629268) (lf 134705007206597) (lf 134705007206597)) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 9298023798844391161900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466222497946) (lf 1022420481854636088) (lf 104466222497946) (lf 104466222497946)) (node (lf 68725718605901) (lf 8191327228716233981974) (lf 68725718605901) (lf 68725718605901)) (lf 3457357)) (node (node (lf 14832607381) (lf 1135006070465986612) (lf 14832607381) (lf 14832607381)) (node (lf 14161584323) (lf 8117414146134136815628) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8191210140623480274976) (lf 57731139018789) (lf 57731139018789)) (lf 774706006386376734))) (node (node (node (lf 122887) (lf 1035933476472012864) (lf 122887) (lf 122887)) (node (lf 1035920284480454790) (lf 139654889177164) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606508239) (lf 8191201123528620867598) (lf 131406606508239) (lf 131406606508239)) (node (lf 7852564565) (lf 1044956066809086000) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214731791) (lf 7600923336363444011038) (lf 2214731791) (lf 2214731791)) (node (lf 33538661834789) (lf 124804636475414) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215052822) (lf 8191048005539336503318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3227927)) (node (node (lf 5972893717) (lf 1144034163662995500) (lf 5972893717) (lf 5972893717)) (node (lf 1548461) (lf 1022435876628267088) (lf 1548461) (lf 1548461)) (node (lf 52232909938767) (lf 8117306067439661121562) (lf 52232909938767) (lf 52232909938767)) (lf 3359067)) (node (node (lf 34636831121423) (lf 981890277923356726) (lf 34636831121423) (lf 34636831121423)) (node (lf 127007486173379) (lf 8191345237617185357836) (lf 127007486173379) (lf 127007486173379)) (node (lf 1621353596925313064) (lf 7969741127546529169444) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 94566925910060))) (node (node (node (lf 1384583) (lf 113258623959118) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 139652338843734) (lf 12416524453) (lf 12416524453)) (node (lf 14027448465) (lf 8117243013746342936596) (lf 14027448465) (lf 14027448465)) (node (lf 16376463576) (lf 8560280145480326545468) (lf 16376463576) (lf 16376463576))) (node (node (lf 1204243) (lf 1144030864188538910) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1022431475360464928) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 8191093041535610290198) (lf 5973401685) (lf 5973401685)) (lf 3408175)) (node (node (lf 10404368998033136959498) (lf 963875879145439278) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 17114341567) (lf 7231790286609372577804) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530088606) (lf 7969876230037792391194) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3359079)) (node (node (lf 105014166282395) (lf 139652607197238) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047094345) (lf 7231799294908138962958) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 7969849213937586257956) (lf 1958059) (lf 1958059)) (lf 105562042269742))) (node (node (node (lf 1812062219) (lf 119855827943514) (lf 1812062219) (lf 1812062219)) (node (lf 90673421238059478307651620) (lf 1022408384273760268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1744981) (lf 7010510426915794632724) (lf 1744981) (lf 1744981)) (lf 17114710206)) (node (node (lf 10182836929063844724740) (lf 139649519829036) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11511056563710617518104) (lf 1022420480646676518) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 122610379350219) (lf 7674692293861860409366) (lf 122610379350219) (lf 122610379350219)) (lf 3227961)) (node (node (lf 12684894363) (lf 138546787418158) (lf 12684894363) (lf 12684894363)) (node (lf 4362543137) (lf 6789140486433576091660) (lf 4362543137) (lf 4362543137)) (node (lf 761937) (lf 855771894291759136) (lf 761937) (lf 761937)) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 1144027567935307840) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6107553867) (lf 8117261024846317568014) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 8117396146029278461990) (lf 7449927727) (lf 7449927727)) (lf 1135006071204577332))))) (node (node (node (node (node (lf 155659) (lf 8926101558) (lf 155659) (lf 155659)) (node (lf 10625612834976808763408) (lf 8043744292016778559552) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893197963) (lf 6936696425724523053070) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 8191210143922015158310) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403045515) (lf 126452897726564) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877763674252) (lf 1022431474018287628) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 936830091722620948) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260675)) (node (node (lf 14295408787) (lf 9297969755648862617644) (lf 14295408787) (lf 14295408787)) (node (lf 12953526441) (lf 1022438072832983078) (lf 12953526441) (lf 12953526441)) (node (lf 999920078253867210) (lf 8117423158830949711894) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473729)) (node (node (lf 12684845197) (lf 139650056765492) (lf 12684845197) (lf 12684845197)) (node (lf 106115691389089) (lf 828739301008605196) (lf 106115691389089) (lf 106115691389089)) (node (lf 729121) (lf 7969822190140798730272) (lf 729121) (lf 729121)) (lf 3252619))) (node (node (node (lf 1597587) (lf 954868679756480517) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 981901273039798348) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 7969741115451901263886) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 972881979022753840) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723237347941498886) (lf 1144008873955655710) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11215908654132547092496) (lf 1022405086275698708) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 5903651740395191353366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303)) (node (node (lf 7895918115861830975622) (lf 139649520074796) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311925) (lf 1022438074309378108) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853205) (lf 720660605996105754) (lf 14832853205) (lf 14832853205)) (lf 3211601)) (node (node (lf 990895282853200012) (lf 9298113875234985246772) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 55530505183301) (lf 8560145011103226118156) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 7969885240535582031904) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 86870344892446))) (node (node (node (lf 1237127) (lf 139650862719040) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 1144052857642647630) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092566125297862) (lf 8191237152325639897102) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007221) (lf 8117450199120411656248) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 8486367051903113101342) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 124804904910874) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 7010483406417541988374) (lf 122610110881943) (lf 122610110881943)) (lf 3522847)) (node (node (lf 10805780631) (lf 1144052855360946220) (lf 10805780631) (lf 10805780631)) (node (lf 12953559213) (lf 5534662810227242549260) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612375) (lf 999883785980215322) (lf 140202699612375) (lf 140202699612375)) (lf 3539291)) (node (node (lf 52228882915351) (lf 116553870311478) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466157489772093574) (lf 5903624714399380570126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1908905) (lf 855774093315014692) (lf 1908905) (lf 1908905)) (lf 981879285692973100))) (node (node (node (lf 1646725) (lf 116557158842452) (lf 1646725) (lf 1646725)) (node (lf 3154485291) (lf 1144052858447954010) (lf 3154485291) (lf 3154485291)) (node (lf 6107619411) (lf 8191048004439824875540) (lf 6107619411) (lf 6107619411)) (node (lf 1024123) (lf 8117459212916736180292) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 9298140884738121613342) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1022408385884373028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 846759197344661526) (lf 14564384921) (lf 14564384921)) (lf 3260721)) (node (node (lf 1269907) (lf 119852807847982) (lf 1269907) (lf 1269907)) (node (lf 4362592317) (lf 675616913140924428) (lf 4362592317) (lf 4362592317)) (node (lf 778333) (lf 6125057710773940551712) (lf 778333) (lf 778333)) (lf 3178857)) (node (node (lf 122608365609119) (lf 139654889177142) (lf 122608365609119) (lf 122608365609119)) (node (lf 15638012103) (lf 8191029986742780477454) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 8191327236412815376420) (lf 1941613) (lf 1941613)) (lf 8926298158)))) (node (node (node (node (lf 1138821) (lf 8926298166) (lf 1138821) (lf 1138821)) (node (lf 12953329817) (lf 981890278594658368) (lf 12953329817) (lf 12953329817)) (node (lf 51132458688581) (lf 7674566188674247294990) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906709713) (lf 8117540261217354580006) (lf 15906709713) (lf 15906709713))) (node (node (lf 7453250302387237781643) (lf 17046757476) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 1022398488803180558) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311307530389) (lf 7969822183543728963604) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 14295670933) (lf 139649519894572) (lf 14295670933) (lf 14295670933)) (node (lf 12819341483) (lf 124807320944688) (lf 12819341483) (lf 12819341483)) (node (lf 999919527894007962) (lf 8191237156723686408214) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342661)) (node (node (lf 12684894357) (lf 8043645206227906461748) (lf 12684894357) (lf 12684894357)) (node (lf 106115624272032) (lf 972854491231944716) (lf 106115624272032) (lf 106115624272032)) (node (lf 827491) (lf 7674692299359418548256) (lf 827491) (lf 827491)) (lf 3375485))) (node (node (node (lf 172037) (lf 963875882433953856) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 1135024762163740748) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100949364644900102929465358) (lf 990869989521489934) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859763) (lf 936856480001851440) (lf 1859763) (lf 1859763))) (node (node (lf 711647915559436422) (lf 8043591150937750011934) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3691405331) (lf 1022418280415428628) (lf 3691405331) (lf 3691405331)) (node (lf 52232775721043) (lf 6936669408524805292054) (lf 52232775721043) (lf 52232775721043)) (lf 3195157)) (node (node (lf 1253401) (lf 8043735273822407524396) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 1022431477776384068) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 18144022454295) (lf 1144034164199866420) (lf 18144022454295) (lf 18144022454295)) (node (lf 954873085387358340) (lf 8191237151226128269324) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143297191) (lf 8191291205416773091360) (lf 131407143297191) (lf 131407143297191)) (lf 139648581017630))) (node (node (node (lf 598033) (lf 119855827861580) (lf 598033) (lf 598033)) (node (lf 3825541157) (lf 9298140914424935563348) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125265038) (lf 8191327224318187470862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 8191210156016643063868) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 981871586225782814) (lf 9731956877) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 747685507328426016) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609976533143) (lf 8117288050842128351254) (lf 122609976533143) (lf 122609976533143)) (lf 3195173)) (node (node (lf 12416393365) (lf 139650056749102) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 6936615359831718608908) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612319) (lf 8191201130125690634266) (lf 140202699612319) (lf 140202699612319)) (lf 3514795)) (node (node (lf 34636696838159) (lf 139651801792566) (lf 34636696838159) (lf 34636696838159)) (node (lf 5436416071) (lf 5682272792713718054926) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 6936804524210208047140) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 1135001673023848492))) (node (node (node (lf 1384601) (lf 139652204896340) (lf 1384601) (lf 1384601)) (node (lf 1400995) (lf 1144052859253260390) (lf 1400995) (lf 1400995)) (node (lf 14295916691) (lf 8191075026037589147668) (lf 14295916691) (lf 14295916691)) (node (lf 114852565098911132447113276) (lf 8117540278809540624454) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12013723795) (lf 9298194927933650157598) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 846766898154012708) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 990874387568001046) (lf 1794139) (lf 1794139)) (lf 3473717)) (node (node (lf 1794203) (lf 139651801792558) (lf 1794203) (lf 1794203)) (node (lf 35738222010401) (lf 693631311650439180) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376071201) (lf 7674584212968361459744) (lf 6376071201) (lf 6376071201)) (lf 3359083)) (node (node (lf 122606218076303) (lf 981890277923455040) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564335817) (lf 6789095451536813932558) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 828753594659766310) (lf 8389501005) (lf 8389501005)) (lf 17046741038)))) (node (node (node (node (lf 1138823) (lf 138547525812278) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 1135012667535949888) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 6125057700878335901710) (lf 44535388872717) (lf 44535388872717)) (node (lf 15973843152) (lf 990893079265738800) (lf 15973843152) (lf 15973843152))) (node (node (lf 9887797105876965343236) (lf 139653412872294) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943850287122169894) (lf 124804099604494) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237781) (lf 8191201126827155750932) (lf 121510599237781) (lf 121510599237781)) (lf 3178765)) (node (node (lf 47830836387863) (lf 8043645201829859950636) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819194011) (lf 124809065988144) (lf 12819194011) (lf 12819194011)) (node (lf 8389369947) (lf 8117504223624242528278) (lf 8389369947) (lf 8389369947)) (lf 3260743)) (node (node (lf 14832607393) (lf 1144019870548492340) (lf 14832607393) (lf 14832607393)) (node (lf 97322144410151951708749891) (lf 7674674273965792755724) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859779) (lf 7674701306558673305632) (lf 1859779) (lf 1859779)) (lf 3506557))) (node (node (node (lf 1220741) (lf 105562042564672) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 138546787418188) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300559) (lf 8191183109130111352846) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389566565) (lf 990906273405468720) (lf 8389566565) (lf 8389566565))) (node (node (lf 927828394254614662) (lf 1134993975837900830) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466531) (lf 1022438071625023508) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 7674539171474529533974) (lf 52232641372183) (lf 52232641372183)) (lf 3326229)) (node (node (lf 5972893719) (lf 9298122878036193493036) (lf 5972893719) (lf 5972893719)) (node (lf 12685058221) (lf 1044959921273897028) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 8191075029336124031002) (lf 6376054863) (lf 6376054863)) (lf 3539287)) (node (node (lf 18144022421519) (lf 1144052855897817140) (lf 18144022421519) (lf 18144022421519)) (node (lf 56630687948871) (lf 8191291194421656813580) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 6789149506826970382372) (lf 1908841) (lf 1908841)) (lf 810742499852582956))) (node (node (node (lf 1106053) (lf 138547525812300) (lf 1106053) (lf 1106053)) (node (lf 11342766245) (lf 1144052858045300820) (lf 11342766245) (lf 11342766245)) (node (lf 5436448841) (lf 5903633724897170210836) (lf 5436448841) (lf 5436448841)) (node (lf 16443580601) (lf 8117504244514963456060) (lf 16443580601) (lf 16443580601))) (node (node (lf 14026940557) (lf 9298086841542593069086) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 1022421579755667488) (lf 103916265447573) (lf 103916265447573)) (node (lf 999917878962077846) (lf 6936714444521079078934) (lf 999917878962077846) (lf 999917878962077846)) (lf 3440941)) (node (node (lf 14564139161) (lf 105558217064494) (lf 14564139161) (lf 14564139161)) (node (lf 35738356146207) (lf 5903624713299868942348) (lf 35738356146207) (lf 35738356146207)) (node (lf 140202699514015) (lf 8117423161029972967450) (lf 140202699514015) (lf 140202699514015)) (lf 3457381)) (node (node (lf 86441664369572064459407374) (lf 1135024762163740726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5973286981) (lf 6789077437138304417806) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 8117414159328276348964) (lf 1941675) (lf 1941675)) (lf 139649520558124))) (node (node (node (lf 1138699) (lf 1135024762902249558) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1022399588180606988) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 7674584206371291693076) (lf 14698569923) (lf 14698569923)) (node (lf 1139544861982818492) (lf 8191345275000580702288) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 7748434236364146507923) (lf 94563100639276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1022438072698765348) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 8117396137233185439766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473719)) (node (node (lf 14698111115) (lf 139652338729006) (lf 14698111115) (lf 14698111115)) (node (lf 4362575905) (lf 8191075021639542636556) (lf 4362575905) (lf 4362575905)) (node (lf 6241853521) (lf 7969741125347505913888) (lf 6241853521) (lf 6241853521)) (lf 3285391)) (node (node (lf 122608365592727) (lf 7822347334334842257472) (lf 122608365592727) (lf 122608365592727)) (node (lf 5302231115) (lf 7305604285601620901902) (lf 5302231115) (lf 5302231115)) (node (lf 1941677) (lf 999890383049981990) (lf 1941677) (lf 1941677)) (lf 864790093561856052)))) (node (node (node (node (lf 1204363) (lf 105562042368064) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 1144052856703123520) (lf 12013854883) (lf 12013854883)) (node (lf 100344237589254090412032012) (lf 6789149494732342476814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 958515) (lf 972880879511109680) (lf 958515) (lf 958515))) (node (node (lf 774698310208405636) (lf 139654889267324) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365777) (lf 1022425976594284558) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510330671253) (lf 8191237155624174780436) (lf 121510330671253) (lf 121510330671253)) (lf 3293453)) (node (node (lf 84023517438318590189256710) (lf 1144019870011621420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103366039781530) (lf 1022421581366280248) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241820749) (lf 8191345243114743496726) (lf 6241820749) (lf 6241820749)) (lf 3490125)) (node (node (lf 14832607373) (lf 139650056945716) (lf 14832607373) (lf 14832607373)) (node (lf 13624729795) (lf 8191201122429109239820) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7674728328156437577760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 864777998933950494))) (node (node (node (lf 188423) (lf 1135012667535654917) (lf 188423) (lf 188423)) (node (lf 126455112851590) (lf 1144030867409764430) (lf 126455112851590) (lf 126455112851590)) (node (lf 122609573945487) (lf 8117423154432903200782) (lf 122609573945487) (lf 122609573945487)) (node (lf 7852564533) (lf 8117414170323392626744) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473615) (lf 7822284265248361283614) (lf 3288473615) (lf 3288473615)) (node (lf 33538661834773) (lf 1022424877619511318) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 6125039690877872898070) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3277079)) (node (node (lf 3825475609) (lf 1135001672419672108) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 1022438075651555408) (lf 16980091053) (lf 16980091053)) (node (lf 52232909938719) (lf 8191093043734633545754) (lf 52232909938719) (lf 52232909938719)) (lf 3391835)) (node (node (lf 52229017165839) (lf 105559827677238) (lf 52229017165839) (lf 52229017165839)) (node (lf 127008023109831) (lf 8560280119092047478796) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908967) (lf 8117315080136474017828) (lf 1908967) (lf 1908967)) (lf 864785695381127212))) (node (node (node (lf 1646727) (lf 1135020364855738446) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 1144040763551432790) (lf 15637749925) (lf 15637749925)) (node (lf 114912791167120) (lf 8191029990041315360788) (lf 114912791167120) (lf 114912791167120)) (node (lf 16376463544) (lf 7969930293024530235454) (lf 16376463544) (lf 16376463544))) (node (node (lf 1543675923) (lf 8043744273325080887326) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1022435873407041568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 7010510428015306260502) (lf 5973401625) (lf 5973401625)) (lf 3440943)) (node (node (lf 1270064574753816586) (lf 1035933474257109038) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 140200686117023) (lf 8117234002149041668108) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144036915530023070) (lf 7969930273233320935450) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408231)) (node (node (lf 88521357582479) (lf 138546787418166) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047159881) (lf 7305586271203111387150) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 8117423166527531106340) (lf 1859787) (lf 1859787)) (lf 105562176487470))) (node (node (node (lf 9597722763) (lf 1035947770123173978) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238057828838834188) (lf 124803965386764) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933972369477) (lf 8117315071340380995604) (lf 48933972369477) (lf 48933972369477)) (lf 17114579134)) (node (node (lf 10182981044251920580612) (lf 7084360466799689891884) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710483300376) (lf 1022424878693253158) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 122610379350171) (lf 8117414151631694954518) (lf 122610379350171) (lf 122610379350171)) (lf 3277113)) (node (node (lf 14832378011) (lf 17046470702) (lf 14832378011) (lf 14832378011)) (node (lf 4362477601) (lf 6936714439023520940044) (lf 4362477601) (lf 4362477601)) (node (lf 6241787937) (lf 936836688792387616) (lf 6241787937) (lf 6241787937)) (lf 3424627)) (node (node (lf 1318945) (lf 7896161332227578953792) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 8191048001141289992206) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 8560118003799113007142) (lf 7449731119) (lf 7449731119)) (lf 139650057412660))))) (node (node (node (node (node (lf 286731) (lf 116557158711350) (lf 286731) (lf 286731)) (node (lf 10805829785) (lf 963875880085143616) (lf 10805829785) (lf 10805829785)) (node (lf 14698504387) (lf 7010483402019495477262) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 8117450189224807006246) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 138547391594596) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1022435872064864268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726246480931749908) (lf 990873288056373268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3514795)) (node (node (lf 117110136283283) (lf 1144013272941756460) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526425) (lf 1022439172344627238) (lf 12953526425) (lf 12953526425)) (node (lf 999920078253867162) (lf 8191210135125922136086) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 14832328845) (lf 864790089602433076) (lf 14832328845) (lf 14832328845)) (node (lf 106115557171361) (lf 846753699786522636) (lf 106115557171361) (lf 106115557171361)) (node (lf 663585) (lf 8117396142730743578656) (lf 663585) (lf 663585)) (lf 3449251))) (node (node (node (lf 1597603) (lf 954868683044978752) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1035944469373550668) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535523106831) (lf 8117315068041846112270) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007251) (lf 990896377800671280) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590043142) (lf 1134993975837835294) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 1022407285298987028) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 6125012669280108625942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260687)) (node (node (lf 963853893275631750) (lf 9298086849239174463532) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810925) (lf 1022424880303865918) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980353243) (lf 6789122479731647971354) (lf 16980353243) (lf 16980353243)) (lf 3375445)) (node (node (lf 990895282450497676) (lf 1144030865664933940) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 55531042086981) (lf 7674728317161321299980) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 8117459193125526880288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 86870479110174))) (node (node (node (lf 1368199) (lf 139650862735424) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 8043744303011894837332) (lf 3825541159) (lf 3825541159)) (node (lf 8191291231262545068174) (lf 7969930266636251168782) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980549845) (lf 7969930289725995352120) (lf 16980549845) (lf 16980549845))) (node (node (lf 3288604689) (lf 9298023791147809767454) (lf 3288604689) (lf 3288604689)) (node (lf 33538661720085) (lf 1022424877887946778) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 7231844335302459260950) (lf 119311441649815) (lf 119311441649815)) (lf 3211553)) (node (node (lf 12416393367) (lf 864790088797028398) (lf 12416393367) (lf 12416393367)) (node (lf 16980123837) (lf 5903597691702104670220) (lf 16980123837) (lf 16980123837)) (node (lf 122610245099679) (lf 6936804518712649908250) (lf 122610245099679) (lf 122610245099679)) (lf 3318163)) (node (node (lf 34636696870927) (lf 138546787221558) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466157489704943750) (lf 6936642382528994508814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 972867685371478052) (lf 893003) (lf 893003)) (lf 94566926286892))) (node (node (node (lf 1253521) (lf 116557293060180) (lf 1253521) (lf 1253521)) (node (lf 11611234467) (lf 1135033558256894052) (lf 11611234467) (lf 11611234467)) (node (lf 14430150867) (lf 6789122476433113088020) (lf 14430150867) (lf 14430150867)) (node (lf 1007707) (lf 8117504248913009967172) (lf 1007707) (lf 1007707))) (node (node (lf 12013707411) (lf 1144034162723471390) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 124805575999524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564368585) (lf 855766396733620246) (lf 14564368585) (lf 14564368585)) (lf 3309873)) (node (node (lf 14698111123) (lf 138546787221550) (lf 14698111123) (lf 14698111123)) (node (lf 4362592305) (lf 7010438364923710062604) (lf 4362592305) (lf 4362592305)) (node (lf 6376103969) (lf 738678303040503840) (lf 6376103969) (lf 6376103969)) (lf 3228009)) (node (node (lf 87421577519247) (lf 927847081589702720) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399365) (lf 5903651735997144842254) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 8191345250811324891172) (lf 8389501029) (lf 8389501029)) (lf 126452763508782)))) (node (node (node (node (lf 1204357) (lf 9060515894) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 8486484164185122619456) (lf 12953329809) (lf 12953329809)) (node (lf 42336231399437) (lf 7969714093854136991758) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723298000) (lf 8191345251910836518950) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1155085) (lf 1135033558861054054) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1022399588314824718) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330785989) (lf 8117396136133673811988) (lf 121510330785989) (lf 121510330785989)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 864785691555921964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819341467) (lf 124807723647024) (lf 12819341467) (lf 12819341467)) (node (lf 1810525) (lf 8117459187627968741398) (lf 1810525) (lf 1810525)) (lf 3162439)) (node (node (lf 14832378005) (lf 864790091213045812) (lf 14832378005) (lf 14832378005)) (node (lf 106115490054304) (lf 990868890009862156) (lf 106115490054304) (lf 106115490054304)) (node (lf 843875) (lf 7969840204539308245024) (lf 843875) (lf 843875)) (lf 3416479))) (node (node (node (lf 303109) (lf 981890277923356677) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 139652338729036) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100949364644899552838074382) (lf 999877188910448654) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1728691) (lf 990899676335603760) (lf 1728691) (lf 1728691))) (node (node (lf 7600770206283894702214) (lf 9297969747952281223198) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482931) (lf 1022420479438716948) (lf 1482931) (lf 1482931)) (node (lf 65427317923927) (lf 7010456384819777716246) (lf 65427317923927) (lf 65427317923927)) (lf 3227925)) (node (node (lf 1677910037) (lf 9298113870836938735660) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 1022435875822960708) (lf 12953559213) (lf 12953559213)) (node (lf 6376087639) (lf 7674566195271317061658) (lf 6376087639) (lf 6376087639)) (lf 3408215)) (node (node (lf 18144022454287) (lf 1135006070466183220) (lf 18144022454287) (lf 18144022454287)) (node (lf 116561454579844) (lf 7674737324360576057356) (lf 116561454579844) (lf 116561454579844)) (node (lf 1071984270166999238) (lf 8117540257918819696672) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 139648580173831))) (node (node (node (lf 598041) (lf 8926298188) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 1144034166347350100) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092016033906830) (lf 8191345238716696985614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 8117450201319434911804) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715087) (lf 86868130103326) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 124805307564064) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917878962176198) (lf 8191075027137100775446) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260709)) (node (node (lf 14563877013) (lf 105557411676206) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 7010402336126691033100) (lf 1564735) (lf 1564735)) (node (lf 140202699579599) (lf 7305766421785276301338) (lf 140202699579599) (lf 140202699579599)) (lf 3375461)) (node (node (lf 52228882882575) (lf 981901273039798326) (lf 52228882882575) (lf 52228882882575)) (node (lf 5973286983) (lf 5903633721598635327502) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7305739405685070168100) (lf 1958125) (lf 1958125)) (lf 139649519812613))) (node (node (node (lf 1646745) (lf 139652204912724) (lf 1646745) (lf 1646745)) (node (lf 1400971) (lf 124805576613924) (lf 1400971) (lf 1400971)) (node (lf 14698602707) (lf 738671705970737172) (lf 14698602707) (lf 14698602707)) (node (lf 139104597410012) (lf 8191345269503022563398) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 14161207443) (lf 1144040759793336350) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 1022421580024102948) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52233044189211) (lf 999881586956959766) (lf 52233044189211) (lf 52233044189211)) (lf 3522869)) (node (node (lf 10671579283) (lf 981901273039798318) (lf 10671579283) (lf 10671579283)) (node (lf 4362575929) (lf 8191048000041778364428) (lf 4362575929) (lf 4362575929)) (node (lf 778321) (lf 8191093047033168429088) (lf 778321) (lf 778321)) (lf 3391851)) (node (node (lf 122608365592731) (lf 105559827775552) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638077641) (lf 6936669404126758780942) (lf 15638077641) (lf 15638077641)) (node (lf 8389500973) (lf 855775192826642470) (lf 8389500973) (lf 8389500973)) (lf 17046757422)))) (node (node (node (node (lf 1204359) (lf 17046741046) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 139650862448704) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 738668407435853838) (lf 51132727140365) (lf 51132727140365)) (node (lf 15973810384) (lf 999900278654697520) (lf 15973810384) (lf 15973810384))) (node (node (lf 81000834017446539126980612) (lf 139654889177093) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91277957943850287122169870) (lf 1022418280012775438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311307415701) (lf 7305766418486741418004) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 47832447000599) (lf 864785693166534700) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222563498) (lf 124809334456368) (lf 104466222563498) (lf 104466222563498)) (node (lf 51133398294605) (lf 8191291199919214952470) (lf 51133398294605) (lf 51133398294605)) (lf 3375437)) (node (node (lf 12684796045) (lf 954862082686812212) (lf 12684796045) (lf 12684796045)) (node (lf 13356277955) (lf 8117396131735627300876) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 7969849211738563002400) (lf 1859747) (lf 1859747)) (lf 3539325))) (node (node (node (lf 1351813) (lf 105562176782400) (lf 1351813) (lf 1351813)) (node (lf 92370185240710) (lf 17046470732) (lf 92370185240710) (lf 92370185240710)) (node (lf 122609573945543) (lf 7010609502809062080526) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389566549) (lf 990910671452045360) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 139648580370462) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 1022401787874983958) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 7969687076654419230742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 2214797333) (lf 1144031964639707180) (lf 2214797333) (lf 2214797333)) (node (lf 1548469) (lf 1022435875957178438) (lf 1548469) (lf 1548469)) (node (lf 6376054815) (lf 6125057707475405668378) (lf 6376054815) (lf 6376054815)) (lf 3211609)) (node (node (lf 34636831121431) (lf 105558217064502) (lf 34636831121431) (lf 34636831121431)) (node (lf 98530627489893313900199942) (lf 8117540246923703418892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 6936723459416915230756) (lf 57731273498697) (lf 57731273498697)) (lf 810742494416699399))) (node (node (node (lf 1187975) (lf 17046741068) (lf 1187975) (lf 1187975)) (node (lf 12416524455) (lf 1144034166481567830) (lf 12416524455) (lf 12416524455)) (node (lf 12396576851988690042896) (lf 6789077440436839301140) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443449529) (lf 8117540273311982485564) (lf 16443449529) (lf 16443449529))) (node (node (lf 14027071633) (lf 1144027565653606430) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1022424878290599968) (lf 101716973625493) (lf 101716973625493)) (node (lf 999917328870719638) (lf 7010501420816051503126) (lf 999917328870719638) (lf 999917328870719638)) (lf 3457325)) (node (node (lf 1269787) (lf 927847081589604398) (lf 1269787) (lf 1269787)) (node (lf 34638307647519) (lf 6051198665889813790732) (lf 34638307647519) (lf 34638307647519)) (node (lf 1144036915530088654) (lf 8191210137324945391642) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3506533)) (node (node (lf 88521357615255) (lf 139652338729014) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047028805) (lf 6936651389728249266190) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 8191201135623248773156) (lf 1958115) (lf 1958115)) (lf 8925921326))) (node (node (node (lf 1006739467) (lf 139652339130454) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 1022401787203895308) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698569875) (lf 8117306064141126238228) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 8191345279398627213400) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220629) (lf 927836086473179180) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 124805710217254) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584816600607743361050) (lf 8191183113528157863958) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522871)) (node (node (lf 10805797013) (lf 1135026961187029038) (lf 10805797013) (lf 10805797013)) (node (lf 35737953509409) (lf 6125057699778824273932) (lf 35737953509409) (lf 35737953509409)) (node (lf 761945) (lf 8117315077937450762272) (lf 761945) (lf 761945)) (lf 3482023)) (node (node (lf 7010483411371519295630) (lf 927847083066114112) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 6107537483) (lf 7674539167076483022862) (lf 6107537483) (lf 6107537483)) (node (lf 16980484269) (lf 1044926379994775590) (lf 16980484269) (lf 16980484269)) (lf 954862086109429812)))) (node (node (node (node (lf 1335435) (lf 105562176585792) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1135020364117164108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 100344827939109294114947084) (lf 6936723447322287325198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811091) (lf 990895278289027120) (lf 811091) (lf 811091))) (node (node (lf 43433863667727) (lf 7084324430306089467934) (lf 43433863667727) (lf 43433863667727)) (node (lf 91880723694654925561987088) (lf 1022431474152505358) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 7969930269934786052116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221)) (node (node (lf 84023517546404981246148614) (lf 954857684640301100) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104465551409306) (lf 1022424879901212728) (lf 104465551409306) (lf 104465551409306)) (node (lf 8389369941) (lf 8560280124589605617686) (lf 8389369941) (lf 8389369941)) (lf 3359055)) (node (node (lf 846764701211852940) (lf 9298086853637220974644) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 14161600707) (lf 7305766414088694906892) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 7969876233336327274528) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 86870478913566))) (node (node (node (lf 319495) (lf 1135012668140126272) (lf 319495) (lf 319495)) (node (lf 126455045701766) (lf 1144031966921408590) (lf 126455045701766) (lf 126455045701766)) (node (lf 113813078204559) (lf 8191210130727875624974) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852433461) (lf 8191201146618365050936) (lf 7852433461) (lf 7852433461))) (node (node (lf 5435957263) (lf 7896071241543333707806) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 1022438071759241238) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110882003) (lf 720658406972850198) (lf 122610110882003) (lf 122610110882003)) (lf 3162395)) (node (node (lf 5972959257) (lf 139649520271404) (lf 5972959257) (lf 5972959257)) (node (lf 2072765) (lf 1044959922079203408) (lf 2072765) (lf 2072765)) (node (lf 52232909873183) (lf 7969741122048971030554) (lf 52232909873183) (lf 52232909873183)) (lf 3440987)) (node (node (lf 52231030448159) (lf 1035933474257109046) (lf 52231030448159) (lf 52231030448159)) (node (lf 7896134315035445444742) (lf 8560289126291302236172) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 8191102056431446442020) (lf 15638257865) (lf 15638257865)) (lf 94566926090284))) (node (node (node (lf 1187973) (lf 139651802259534) (lf 1187973) (lf 1187973)) (node (lf 15637881001) (lf 1144052858179518550) (lf 15637881001) (lf 15637881001)) (node (lf 1728595) (lf 5903651739295679725588) (lf 1728595) (lf 1728595)) (node (lf 16376332472) (lf 8191291221909447508030) (lf 16376332472) (lf 16376332472))) (node (node (lf 1812111379) (lf 9298122870339612098590) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 1022438072430329888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 7305658333195195957270) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3457327)) (node (node (lf 10671579275) (lf 1135012667535654958) (lf 10671579275) (lf 10671579275)) (node (lf 17114325151) (lf 8191020978444014092300) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915261587614) (lf 8191291202118238208026) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3424615)) (node (node (lf 105014166282391) (lf 17046470710) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512069) (lf 7674521152677973508110) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7674728330355460833316) (lf 1859755) (lf 1859755)) (lf 8926101550))) (node (node (node (lf 10403029131) (lf 1135026961925505114) (lf 10403029131) (lf 10403029131)) (node (lf 103915460010125) (lf 1022418279878557708) (lf 103915460010125) (lf 103915460010125)) (node (lf 51133264076869) (lf 828743699055116308) (lf 51133264076869) (lf 51133264076869)) (lf 140203706269886)) (node (node (lf 83418980840614172431630340) (lf 810742496027377708) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526453) (lf 1022425978204897318) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439131) (lf 8191201127926667378710) (lf 121510733439131) (lf 121510733439131)) (lf 3309881)) (node (node (lf 10403094669) (lf 139653412601902) (lf 10403094669) (lf 10403094669)) (node (lf 96716463925156082222497824) (lf 7969732107153134878732) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 761889) (lf 972865486348222496) (lf 761889) (lf 761889)) (lf 3473779)) (node (node (lf 2214846489) (lf 8043735284817523802176) (lf 2214846489) (lf 2214846489)) (node (lf 6107521035) (lf 6125039686479826386958) (lf 6107521035) (lf 6107521035)) (node (lf 1958119) (lf 8117414160427787976742) (lf 1958119) (lf 1958119)) (lf 139650057429044))))) (node (node (node (node (node (lf 286739) (lf 116557292929078) (lf 286739) (lf 286739)) (node (lf 10805829777) (lf 9298122889031309770816) (lf 10805829777) (lf 10805829777)) (node (lf 14698504331) (lf 7231844330904412749838) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 8191246172719034187814) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624270987) (lf 138547525812324) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 1022438071088152588) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510599237843) (lf 999880487445331988) (lf 121510599237843) (lf 121510599237843)) (lf 3383707)) (node (node (lf 12147957909) (lf 864785690750533676) (lf 12147957909) (lf 12147957909)) (node (lf 864792845361676440) (lf 124806918242352) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 999920078253801626) (lf 7969876227838769135638) (lf 999920078253801626) (lf 999920078253801626)) (lf 3457347)) (node (node (lf 14832607387) (lf 7822284277342989189172) (lf 14832607387) (lf 14832607387)) (node (lf 106115624304824) (lf 882782497342357516) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986931216839938277408) (lf 8191183119025716002848) (lf 12986931216839938277408) (lf 12986931216839938277408)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 954868683179196480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 1135023662652096588) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232104501263) (lf 846754799298150414) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007219) (lf 999903577189630000) (lf 2007219) (lf 2007219))) (node (node (lf 113810124972175) (lf 139648580304926) (lf 113810124972175) (lf 113810124972175)) (node (lf 3691421747) (lf 1022408384810631188) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 693636809208578070) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293455)) (node (node (lf 963857191877664902) (lf 1144027566593130540) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1423172670715232300) (lf 1022435875420307518) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 16980353237) (lf 6936696432321592819738) (lf 16980353237) (lf 16980353237)) (lf 3424597)) (node (node (lf 990895282853150860) (lf 1144031965176578100) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 97926090784102505085681668) (lf 7969876222341210996748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 7969930276531855818784) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1134993976576671774))) (node (node (node (lf 1630343) (lf 116557292929100) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 9298122900026426048596) (lf 7046766631) (lf 7046766631)) (node (lf 8781587041621250719886) (lf 8117504219226196017166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980549813) (lf 8117504242315940200504) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436088337) (lf 1144019869072097310) (lf 5436088337) (lf 5436088337)) (node (lf 93089501971846011145191444) (lf 1022407286104293408) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122609976631495) (lf 7674566193072293806102) (lf 122609976631495) (lf 122609976631495)) (lf 3244321)) (node (node (lf 14563877015) (lf 98962757812270) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 6051171644292049518604) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612367) (lf 8191183115727181119514) (lf 140202699612367) (lf 140202699612367)) (lf 3408225)) (node (node (lf 52228882915343) (lf 17046274102) (lf 52228882915343) (lf 52228882915343)) (node (lf 1646665) (lf 8117234003248553295886) (lf 1646665) (lf 1646665)) (node (lf 811083) (lf 990882084149395492) (lf 811083) (lf 811083)) (lf 94564711235591))) (node (node (node (lf 1384593) (lf 1035944471588290644) (lf 1384593) (lf 1384593)) (node (lf 1417387) (lf 139653412601956) (lf 1417387) (lf 1417387)) (node (lf 14698586323) (lf 7674566191972782178324) (lf 14698586323) (lf 14698586323)) (node (lf 2072701) (lf 8191291225207982391364) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 1134993975838277662) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1022418281489170468) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 882787994900496406) (lf 14564368537) (lf 14564368537)) (lf 3375413)) (node (node (lf 1269899) (lf 17046274094) (lf 1269899) (lf 1269899)) (node (lf 4362592289) (lf 8117243009348296425484) (lf 4362592289) (lf 4362592289)) (node (lf 6376071249) (lf 6936714450018637217824) (lf 6376071249) (lf 6376071249)) (lf 3260777)) (node (node (lf 122606218076311) (lf 954868679756578880) (lf 122606218076311) (lf 122606218076311)) (node (lf 14564270277) (lf 6125012664882062114830) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 8560280132286187012132) (lf 7315693645) (lf 7315693645)) (lf 138547391594542)))) (node (node (node (node (lf 1335429) (lf 126452763508790) (lf 1335429) (lf 1335429)) (node (lf 864779649745617040) (lf 9298140903429819285568) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 51132458688525) (lf 8117288046444081840142) (lf 51132458688525) (lf 51132458688525)) (node (lf 15973843176) (lf 8560280133385698639910) (lf 15973843176) (lf 15973843176))) (node (node (lf 42334217707533) (lf 1135033558995271782) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637904994319) (lf 1022401787338113038) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510330785941) (lf 7674692292762348781588) (lf 121510330785941) (lf 121510330785941)) (lf 3260681)) (node (node (lf 1237015) (lf 7822284272944942678060) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 124807857881136) (lf 12819259563) (lf 12819259563)) (node (lf 6241869909) (lf 8191246163922941165590) (lf 6241869909) (lf 6241869909)) (lf 3211591)) (node (node (lf 12684894349) (lf 8486367063997741006900) (lf 12684894349) (lf 12684894349)) (node (lf 1597507) (lf 999876089398820876) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 8117414157129253093408) (lf 811075) (lf 811075)) (lf 3441021))) (node (node (node (lf 565253) (lf 981890280943468608) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 1135026961187029068) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912858300615) (lf 6936804512115580141582) (lf 114912858300615) (lf 114912858300615)) (node (lf 134155586912434) (lf 990900775847247920) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 927820697673220230) (lf 1144013272002232350) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12148170915) (lf 1022424877485293588) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 7231817313704694988822) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 2214797335) (lf 1144030865128063020) (lf 2214797335) (lf 2214797335)) (node (lf 1581245) (lf 1022438074846249028) (lf 1581245) (lf 1581245)) (node (lf 6376087631) (lf 7969714100451206758426) (lf 6376087631) (lf 6376087631)) (lf 3424599)) (node (node (lf 34636831121435) (lf 139650057142324) (lf 34636831121435) (lf 34636831121435)) (node (lf 116561655931012) (lf 7969885229540465754124) (lf 116561655931012) (lf 116561655931012)) (node (lf 1071984270166999206) (lf 8191327234213792120864) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 139648581034014))) (node (node (node (lf 598057) (lf 9060515916) (lf 598057) (lf 598057)) (node (lf 7046832169) (lf 139652204626004) (lf 7046832169) (lf 7046832169)) (node (lf 1712209) (lf 8560280120191559106574) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8191237177614407335996) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940559) (lf 1134993975838081054) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1022418281220735008) (lf 101716973740197) (lf 101716973740197)) (node (lf 999917878962176150) (lf 6125057705276382412822) (lf 999917878962176150) (lf 999917878962176150)) (lf 3309861)) (node (node (lf 12416458905) (lf 138546787041326) (lf 12416458905) (lf 12416458905)) (node (lf 35738356211759) (lf 8117206980551277395980) (lf 35738356211759) (lf 35738356211759)) (node (lf 122609976598687) (lf 7674701303260138422298) (lf 122609976598687) (lf 122609976598687)) (lf 3391845)) (node (node (lf 52231030431767) (lf 1135023662652096566) (lf 52231030431767) (lf 52231030431767)) (node (lf 7047028807) (lf 6124994650483552600078) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 8117396144929766834212) (lf 1941731) (lf 1941731)) (lf 139649520541740))) (node (node (node (lf 1646761) (lf 981902375571374166) (lf 1646761) (lf 1646761)) (node (lf 1417261) (lf 1022395190134030348) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 6936714443421567451156) (lf 14430134467) (lf 14430134467)) (node (lf 139104597409980) (lf 8117540284307098763344) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12013756563) (lf 1144052854421422110) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 1022424878559035428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 6936804516513626652694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408183)) (node (node (lf 10671579275) (lf 1135023662652096558) (lf 10671579275) (lf 10671579275)) (node (lf 35738221944865) (lf 720652909414711308) (lf 35738221944865) (lf 35738221944865)) (node (lf 6376005665) (lf 747685502295261216) (lf 6376005665) (lf 6376005665)) (lf 3457387)) (node (node (lf 105014031999119) (lf 1135012667535753280) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143177) (lf 7010456380421731205134) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 972868784883105830) (lf 7315497005) (lf 7315497005)) (lf 864790088797028357)))) (node (node (node (node (lf 1335431) (lf 17046757430) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 9298194946625347829824) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 6936714440123032567822) (lf 51132458639373) (lf 51132458639373)) (node (lf 15839592656) (lf 1044936275599491120) (lf 15839592656) (lf 15839592656))) (node (node (lf 9887797121270329483268) (lf 139654889250940) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91277957943849737030778894) (lf 1022421578547707918) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 8191210134026410508308) (lf 134704738771093) (lf 134704738771093)) (lf 3244301)) (node (node (lf 47832447049751) (lf 8486367059599694495788) (lf 47832447049751) (lf 47832447049751)) (node (lf 104466222563482) (lf 124809468690480) (lf 104466222563482) (lf 104466222563482)) (node (lf 68725718605909) (lf 8117540252421261557782) (lf 68725718605909) (lf 68725718605909)) (lf 3391821)) (node (node (lf 14832279693) (lf 981883680853688372) (lf 14832279693) (lf 14832279693)) (node (lf 13624713411) (lf 7969840193544191967244) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 8117423164328507850784) (lf 59930430971973) (lf 59930430971973)) (lf 3383707))) (node (node (node (lf 1613957) (lf 1035933476337795136) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 139653412601932) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858267791) (lf 8117414147233648443406) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566517) (lf 999920069864292400) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 864777994974527518) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1022405086409916438) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8117261029244364079126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 3825410069) (lf 9298140892434703007788) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 1022438074980466758) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 6936714446720102334490) (lf 6375989279) (lf 6375989279)) (lf 3277145)) (node (node (lf 52229017165847) (lf 963875879145439286) (lf 52229017165847) (lf 52229017165847)) (node (lf 118211393151171) (lf 8191327223218675843084) (lf 118211393151171) (lf 118211393151171)) (node (lf 1621353597059530792) (lf 7231871364596804927524) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 810742499986800684))) (node (node (node (lf 1253511) (lf 17046757452) (lf 1253511) (lf 1253511)) (node (lf 15637749927) (lf 1135024762163855446) (lf 15637749927) (lf 15637749927)) (node (lf 14027448521) (lf 6936651393026784149524) (lf 14027448521) (lf 14027448521)) (node (lf 15638143161) (lf 8191345264005464424508) (lf 15638143161) (lf 15638143161))) (node (node (lf 936836693155233932) (lf 9298113863140357341214) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134702591025301) (lf 1022425977802244128) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 8117306065240637866006) (lf 1777753) (lf 1777753)) (lf 3522861)) (node (node (lf 1270031589404983306) (lf 954868679756480558) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953575583) (lf 7010429357724455305228) (lf 12953575583) (lf 12953575583)) (node (lf 1004422578034032798) (lf 8560145018799807512602) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539301)) (node (node (lf 88521357615247) (lf 1135026961187029046) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973352521) (lf 7010438366023221690382) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 7305766427282834440228) (lf 1958091) (lf 1958091)) (lf 9060139054))) (node (node (node (lf 1812045835) (lf 119855693725786) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 1022405085738827788) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043744303020015894674) (lf 8191093040436098662420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114710238) (lf 8560289170271767347292) (lf 17114710238) (lf 17114710238))) (node (node (lf 46732801122323) (lf 1135001672419229740) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772813337) (lf 1022418281623388198) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610379350227) (lf 7010609507207108591638) (lf 122610379350227) (lf 122610379350227)) (lf 3211577)) (node (node (lf 10805797005) (lf 139652607197230) (lf 10805797005) (lf 10805797005)) (node (lf 4362543153) (lf 738667307924226060) (lf 4362543153) (lf 4362543153)) (node (lf 6241853473) (lf 846764694902800416) (lf 6241853473) (lf 6241853473)) (lf 3359091)) (node (node (lf 8191075032088930599054) (lf 9298086860234290741312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5167996939) (lf 7969687072256372719630) (lf 5167996939) (lf 5167996939)) (node (lf 7449927759) (lf 7231952430489609371686) (lf 7449927759) (lf 7449927759)) (lf 1135006071070359604)))) (node (node (node (node (lf 1597579) (lf 927847081589604357) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 139651801792588) (lf 1351717) (lf 1351717)) (node (lf 100344827939107644646129676) (lf 7305658328797149446158) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 679987) (lf 999902477677985840) (lf 679987) (lf 679987))) (node (node (lf 81604190059559036492267526) (lf 8043555122140730982430) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11215841098488869093392) (lf 1022435872199081998) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 8191345242015231868948) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162383)) (node (node (lf 118208171548823) (lf 981879282807177260) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548349) (lf 1022438074040942648) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 8560289131788860375062) (lf 8389369933) (lf 8389369933)) (lf 3440975)) (node (node (lf 990879889287708812) (lf 8043735278220454035508) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8338874188302428700867) (lf 7969849200743446724620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 8191237162221244547104) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 954849991481524254))) (node (node (node (lf 581639) (lf 1135012668274344000) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 1144034165944696910) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 7969876223440722624526) (lf 122609439662223) (lf 122609439662223)) (node (lf 2072821) (lf 8191210153817619808312) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 8043645194133278556190) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286629) (lf 1022439171270885398) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 6789122477532624715798) (lf 119311441748119) (lf 119311441748119)) (lf 3244315)) (node (node (lf 5973155865) (lf 9298194935630231552044) (lf 5973155865) (lf 5973155865)) (node (lf 106115557138605) (lf 1022438076188426328) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232641437727) (lf 8117315074638915878938) (lf 52232641437727) (lf 52232641437727)) (lf 3473755)) (node (node (lf 17044242358287) (lf 1135012667535654966) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486430125394151096454) (lf 5534689832924518449166) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 828752495148138532) (lf 15638257833) (lf 15638257833)) (lf 94563100622855))) (node (node (node (lf 1253509) (lf 963886877550231636) (lf 1253509) (lf 1253509)) (node (lf 1044936279962468516) (lf 1135026961187111002) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5839167571) (lf 6936669407425293664276) (lf 5839167571) (lf 5839167571)) (node (lf 134155989614776) (lf 8191327250706466537534) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1812127763) (lf 1144031963700183070) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 1022439171941974048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 8117315072439892623382) (lf 14564384981) (lf 14564384981)) (lf 3211569)) (node (node (lf 1302683) (lf 139650862153774) (lf 1302683) (lf 1302683)) (node (lf 139650863194270) (lf 5903633720499123699724) (lf 139650863194270) (lf 139650863194270)) (node (lf 6376104025) (lf 8191327230915257237530) (lf 6376104025) (lf 6376104025)) (lf 3457383)) (node (node (lf 105014166282383) (lf 1135033558256894006) (lf 105014166282383) (lf 105014166282383)) (node (lf 14027399367) (lf 7969669057857863204878) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 7969876235535350530084) (lf 1663147) (lf 1663147)) (lf 116557158711342))) (node (node (node (lf 11476770955) (lf 139652607565914) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 1022424876948422668) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933972254741) (lf 846758097833033748) (lf 48933972254741) (lf 48933972254741)) (lf 1024065)) (node (node (lf 10182981059645284720644) (lf 7822230229749414133804) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 1022435873809694758) (lf 12416622761) (lf 12416622761)) (node (lf 122610245066907) (lf 7674701301061115166742) (lf 122610245066907) (lf 122610245066907)) (lf 3244349)) (node (node (lf 12684845205) (lf 139654889177134) (lf 12684845205) (lf 12684845205)) (node (lf 106115691421881) (lf 8117306059743079727116) (lf 106115691421881) (lf 106115691421881)) (node (lf 729169) (lf 999887084515098656) (lf 729169) (lf 729169)) (lf 3506547)) (node (node (lf 2214846481) (lf 9298113881832055013440) (lf 2214846481) (lf 2214846481)) (node (lf 13893198019) (lf 720654008926339086) (lf 13893198019) (lf 13893198019)) (node (lf 2089199) (lf 8191201136722760400934) (lf 2089199) (lf 2089199)) (lf 105562042269750))))))
set_option maxRecDepth 524288 in
private def p22202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d3620180a901153d2e0a381450cb93d2632c865b02a60c1a7a2c64108ce18ba79fc059002e08b2741cc07198a06fc6954d319a62332c0df8c0e9b97190427286589113180422c86128db72ffc1bb8c00897f16342fc864d097d0cce119889080a71b6c0298332897f08cc2d242358c4a12fc32e40539e92014c030800f046a37dc01a80311e7a372c79c881511121f3c19287fa9113014c030800f046a1f3c01a87eb0ff6222444882251d05372e030800f00a600d40188f3d046a37dc1ac83571b953cc62c5874d0dce167416485b305e6196a741c233065e36d26e5c00d00be014c090800b00ba02ac030800f046a00d43f587fb111220543d587cf11220c9411282331b9537de2c88f449b9736d46678c13070206cc6b14aa79b96334c1738db48fff1bac36ac7750da91d861fc8e828667014c0308761046e164401880351e621f6441b8aa70fe23cfc19987ff0f7608cc57a8a7904e62b8a553c7610b223cc441b87d900a6018411b805f006600d415b87ff060e08cc57b8aa705862b8a3b0c6db0ec237da7a3c3351e7f00cc01a8f3b8c863a6a6fbc033006a19fc3f886431e8d1e5635e81568ec3014c030800f046a3d1402f805d0f2a3cec02f82b700c20c1c029800f046a205442187eb111222441a782a705ea162c2fc864d046637dc17685b30dea169438287608f2b1b6c79f87951dde17fc79c8613006600c400580111e9a0c34185819f0bc213e47a54f4d806600c40058011034e067427d83130bc23d2e21884088f2b1e544444f458b763cd279dceef1e72078c1074dc38b7617f430747958bca18dc3318033006200d442187eb0f9e0c8c1318299044a09e46b28dc10dae0d9c3828dc30f2a0c34335850d033d1c863ba87209e6319fc36d4f2f844a3d123aec2251e751b6e79885bb111a16cc442858b006600d43f385f90db63cbc408864d046616943ac87970e9a1d742d988850b1600c401a87f70c7616742f48f4a9e5f221401980351e5e00c401a82251e973cf43e54f439dfa3d0a7a4c033006a1d727a3c2ad066a0b8a7a2c5e90b1618ec19082a705ea167416487538ea61dd43754f3b8c76162c2f4829904c60c842ce82790ea21e143694f2f8fee1d7617e832b05b51b6e79885bb111a1f9c2fc85b3110a162c41e8f3b1022193411985a50eba1e1436d8f3f0f960a647974f43854e0bd41764f418bb2184a79fc031006a3cf6133833905093cee1a688971e7317fc33c4f37844a36d26fbc035006e36cc6fd85991bed3cd62fe85ae9e6715447774f31912e17fc3074f2f84c60a4a796c75d0f0a1c7a795c4df09993ca63ba87528d1b1e0c34680509e4f1d443c2878e8d6b1e1c35a47798f1a1de431046ab8f121aaa792c05101221a543454f238a3e28c2790c28d0fad3c7e06d811a9e3b14b42978a3c9e3729542998a3e9e333c642878511144d3c66517851b14953c5e0a381209e2b1be43704f13819e116a788c3c108993c3e26f85289e1b19344f146f18f0a1bc2785c63b0ef71e143bd86208d3f1e1c34f47238e461a563c486949e130fac32c4f0781aa01c204cc099050521e643c887700e13c1633f8a149e0722244458070894f033c038449f893e18942534f0182be3bfe19c8e8685e3193c17846458c8a149c336472f8f0a1cba77ec6f30ebf1dd43af4efb8bf6027414c82949df3118c29684ee8e3b1e5c38e4ed58b1a3b5277bc5db0c521422178c11705e1168e1d985a29deb17c43374ef387d201c2771ce7b063639f415982b51dc51af63c386bc9de31b24347c68f00a139ee2ef826b04da39ea37cc7830df11bf63a286fc896f118c25b476f8ede172a777c5ff0ced3b8631682b3056a3b842854eed8a0a18b418e4eeb8c4e18b425047398f2e1ce20b9c26d02e60c6a774c6011d613b9e07481289dcb11a423580268edb05c476e476b8c0217823a0c40307fe009a2d3c58d0b4d08de2c88595046d1a1e343876b0b951b662e582930eda1e3436c46858d0a1d0239dc78d0e753b8e2038ee1880a009a76fc5930b2a009a76ec46d0a8a142a38cc7750e313b6e0b6816f004d3b66230851509dd3b5e36d87850eb93b561d985a69da7172c39f87750edd3b4622f84b49d9f13bc20e8ecd8e721e5c38a4ecb8e721e5c3c546dd8eea1b72764c0b30162006c03281229d8f011411a4ec585f2014437d868f8ee61a3a761c395077d0b9601a8253042a08b216dc2db0c4e0b92362c6ab0f121b12760c46d0a09039607380e50c5d3afe15683149d7b12f43174da19b42368c1e58da69b430f341eb8da09d7700cc0a580709d7316442d585e09d6f08541154eb58c860b7a759c25304fd3ac613385e09d5f090c1248d629d5b011412a8070898f131c3174eab808e0f8c0384ea9860e3a9e32182e29d4b06240c782e28d971e243654ea384a6011410a82388e1b1e1c3864ea186060c140384e9f80ca13a274ec4e109993a162368e850a1610141df447588ea142a744c58b0c7617a47444e9b855a0b8a1a5c5f506963a6631f866e9d2f1ae43c186a29d2b0bf416f4e9387ce1962748c46d0a823a3e20085029d1b11b42a08e8b8802142a744c2250b3d3a1e13383189d0b1004236850a9d071994230851709dd3a061ca83dd0c820eaa73fc2fd02160b7a73ec5090c5a0c6a73dc50908eb11cc23a80269cf314cc1f983b30851) (q (ReplayFast.packedGroup 6 0x192477284a2a04302ec05c8d7aa03f01e4050501d818e02f45ff501b829e083a80cce51099d405e31684ce8f070f743c142138426089a80ac35f062d400e13390030c4e0c6a809c143024d404607c900f8d561ada806c1bf1809402e1538fce8e3b1c7438a4f7f8c6a3dfa7f7c5e71fdd402634c86aea00f0fd420f50058c7e1962801c5f50e470cec33740958e460252800c0e902453ffe17a82a705dd0a561a9826305293ff6133833906293fee2bf84189f57135c7d543bb8c0a0eec2d64ff9844a18ec2ce4ff78c8e19ba7fac63f0cb93fce11282c89fe311842784fef874a167a7f6c35f1f9b0cd47e64feb855a3da475f4fbf82163efa7f4c3f90bf610b27f3c23305e13f963a085e08c431bd43104fe38df20bea7f0cf69063539fe320832f055a39fa2e3c5c709dd3f4631b85ed1fa111c678884df1b9611c233dc3590cf53f7e18e818706293f7603d80269fb70a9c31b8fce9fb317ac7c04fd78c860bf432e4fd5828204827e9c64d046612fc77ecefd05d93f46192866a9f9f1634326877a9f9b0ab418b4dcb80c6372a3c2c5fb0f093f2e1368318852b02742fd82949a0306ac0d78d009f931bfc35680f89de33bc41014f5b813a17ec7ad4e958c863a5225bc1170c9e12da215c3f9013a17ec2154fc7828e049a376c6ed0c413f1612a823a9f87192408584a09f8311942504fbf8c920b7a78acf1505453ef615682de9f170ce47c54fbb9a3206cc6254fb9828604827dbc26706293ed6156862e9f6709ac7d8c26d1dc93ebe0a780709f5b0cac75f4fab8b6619627d4c10b09d13e9e0b58ee29f4b085c1144fa382d60cbc7714fa182d614227cfc5e709b218e422f851b1f3b0e947cdc48308321c643944f9988ca12727c8c2571d8d372e270806f00da01a432084651b963aac1f48f909f2f0ae42ce47078d0a1c1a7cac3a51d913e4e04180aa9f23128c26880e102413e3e0748f8d828a0482238cf4f028a04842388023077d3e2e133831a9f130cd418d4f879f0213ca7c2c08301653e0e02886e505411e362f3878c9d93145476487649f033b2c3354f7f8bda19aa7bec32f06293dee00f80aa9ef3020c0564f778a220fd43b74f7588ce140a7b8c4630a223be279ec59b0e57120c39587548eeb11443ba4f31819e02c278fc4630a323be61fa84ee9d8b09347624ed988c23b3e1fc84ee9d93120c393873c9d0b03a40904e7980a21b94151447189a6133423881208f2f11b4281478d874a166a3c4c5e50cd51e1e30386768e3f1c7c39784b48f0b098c3a844458bae11123c1c39507811d961fa87648f0318ec798477f8cca3b3a3bec0411ee1100e00984028b47192c2d14777808e3a123bac5f71cf11dce01d8f1e850f17cc14347718be63cf23b7c6651df11da60a283068ecf010c76447658cca3b622cdc58b0b3503e601580f8844f00b411343a7805e0e9a04ac029012902460148090812700a404940978052025a08ec03b0239046e01d811a823300ec08c40fd805603f204fc039013d028e01c80a2814300e405040a58072029207fc02b01fd03ee01580fa876b00fc1da45a58b1a169238bc78d0e2d1d3e3c6874e8d171e5c34547598f2e1d62004c77300111b363b986cc8d331dcc34c474b8ee61d9a371c7730dc51a963b986a48e271dcc38947118f061d9235cc7830d711ab63c186ac8e0b1e0c38846f58e0a1bd2376c7050dd91b5e38286d68d871c14361472b8e961caa38dc74b0e351d463ba876e87271dd41c946e98f0a1ba2393c7850e4d1c2e3c287508e031c0438547458e8a1da2372c7450dc91b3e3a286ce8e131e2438446818f0e1a02310c7810c411c1e3bf86208d231df4310468b8eee18822e5c7710b950e4e383839280a31a4402846898d160142341c68900a100263418008850b0e942f38639083e0234142821f0b3d19ae331866a89e7199427944ef8cca13ba278c66509e113d633284f48b3b162c2ce459f8b16167a7b3c0471ecd3dce2f988889e2f010c78b4f358b223cd2129c2531d8d3b0e0238ec29dcf010c7734eb784a63ada11cc045047108f6022823c8783011c1e043c5808e0f121dfc047077d0ef602383bc8787011c1e1423b808a08ea115c035045508762ca821c873f164c1cf40af808202ba059c041016516c62c885b08247010c091412580860492094c0430251049e02181268163010405840ab808202aa056c0410159026e018809a821b00cc0864121808604822d7c5910b5d16b62c885ac845300d41144231806a08c2116c035045908be01a822e875300dc1d443ad806e0eb21d5c03707550ebe01b83ae886701042194f5f8cc63d7a79fc0351e7d08de02282369d0300dc74046818d0200227b8c0ab010a021c2f04f6f80a203e4355868a9edb0f042c9839d0c5d3dae31780f31ec53da62ee826d04d618bc728c46f08e2009a6c5ce511b1615fc6c64e518b0a160c7284f638bba176c0458ede9e5f069c0d0807d0135373617a8f2f044a37342d08db28867033c2198f629ecf0e6c1df4f658c4619627b1c08701593d862f4822504f13d7e3328a629e9f3d3c02384d29ebb16542ee822d05013d6e1f9845108553d6632084e70cb93d5e1bb837b1b0d39de73b8de50b3239a27aac4cf1ea7189432e4f118c82137c32e4403803e100c7884f5184ce0ce40bb82829e9f134c267839d077d) (ReplayFast.packedGroup 6 0x408e09b90e6842709041094f5b8be642c2225c3cd0895163e29b8f5a8727163c1c94105820a408a167c259059d431e20090e89ebb173c7ae4aab8b9e2aaa2d1c5f70b45400e19d9002814702dc0515021817a408280ec0c920391dce09687728197032c8634ec387ba3b0a75bc0351d6d30ce0d981b718650ac61589124885714f42155139840e08140385137868a3bd289ac3a9003e026a899c7790dde0bb2898c3df086a0f0a0f5c0cf087607ac7bc512f8c021844896c5d1089140d620b9034a25710ec7984723835a1c8a894c5cd0bb209fa893c01907514496157802684a708541294f1388763c4a891c5eb07ea146420c4f0782863c1a890c16702c63b7a88fc3f3083108d62698235099944762c985910c52133488dc3df077d19c631f86709d033b7c74083950c5e0acc01351198c4a196288bc2251b8140e606d9038a22b07640f185068d9f04b436744cb8996048a049c07501252e1605b8b84812702dc0495113802a00340a683eb00e142ee1f0807083b7076c05541f183e242ea056c0cf015941161f0815109824112888c0f920b3416417d40f185860bea077c0f101dd11561f78454a047006c00a800d0042408a22ac15108a90fa61f483aaa21f0f8c1e0503789ba40dc39a510d872a0f741d5510b87ce13a2884c25d00e1441e291910588ce1422881c0cd21a710ec0585039825a40e4869510184aa0c1a87fc5d10899028603a80b7014143f682e8122a1f7038409250f988ce14123d5c7af0f5601c2823c03f208d43de32182ad1d7943d6006801500e10e5e005801300e1000e34a800285af0fac06a845a85a30e5c1d442cf859e08b2040c10d05a20b5c317407f80fe02042f050f387d6051c26184e8813f0a4404f50f1837e0a3404f50ef837e407a82bc02b20ad43b60f48f92a00317cc3094709828e400222ac03101a201c204ac3d1017a104c03a809508a90e9e1e48391076a0e9c384870ea1d7181c33e4f198a9a1e1a1ccc3990759288e8758f190a3a147c51150eb8a263c62874c5490a0510f621e84410bc1439e06e82c301f14396032806d08b5438e012822c81db13240768122a1c303a478b4e9f80d23a7a86fc46509be190425150dd805e0f4c347472380f2027a2fac5f50c461c8a86dc0831dbd2aae2ee8282954b2a945738b19058a2aaa86ccaa302722b6a86bc2c1026e03e286ac12d21a7036c08c50cd81e63b7a59ed0cd16660f4459e4213858a084a558c13d026a2ac2868c0cb00f602aa867c6fb05f52ba605f8aad80ee024254ec0c901762a72552cae9155a0afc5524ae985820b0c57450cd87b20f5459550cba1961a22001c6ab0005432e35580fea1930b5485650c780f602ba85ac3e1216926364c3898d074a2612856c5952159431621b83bea18718a42c8859309a2133c21a83be9673029c224474596721d12860c595217f096c1164f3d8bce0e9479e50bd95aa11fc56d50bb887640ca85ccaa30b062ac285bc52d08c613c27aec05d00ce034c7ae474595b215fc56d40518e8a014285ac5910b2613041e04701851a1c0259cc5830b0a2ce27a1c64d069e12fc1198f42a1670f941d450b184ba183a857c0d308b53c2631183ed1e1142b612c822ca15718ec2cc82c8959f42ac5678377159942ae1bc837b160d42a612e8306a14f188c33650a582d20594013503f828e40fa851c2550471251e31b8633128d4286159826b06293e462d88f910b5937565cd8dd504e6387a84fc0cd1f25426e0b88ee12135427684c831aa13705c484c831c9dc318b477050998bbe09ac1368474a12f3a8403885c30cc142561d2859aa127096411850918bfa16ec3064ff78d4a1b027ecc5f1066f0cdc7fb46ed9e3e14647ec4617844a1bb230ac6170b9a18522d1c58d0b45423e31f8ef4a11b18b427b84ff1cf60c72845c3590cf14226153864f0d15421e0108ec6a10b14d41009083822e3332840c145024d41fe03281209dc3142c2038ee0a0fb11b4266507b89fe3b8a83cc0c1053a024434a86de8ddb40a415386eca0ef3ca439f459b8b36106483ac71b0ea93a4e1d783e91d2541ce12d8230a0e30fa41d7446988d2414c32c4fb18c5a416c7d8831aa0df0544836c0d5041d41ae158810105bd3f0e23385231f8541a68318f16a0cf419c49585131259419e287851d126d41962e1805300e1418e07580ed20c31944317505f824a417607680eb0c5d416e159826b0635416637e86b08d670f241c880fb0d660e9a82bd0370d11415630586090bc1414e1f483a8889711fc1c883a6888b11142254d0f807e00ec687470180a21b9414f469d8e021a72828c3ed07d601bc03683070c861962827c6410cb54136233852320970584282504987c60f0a359c7010d65411e1e7868c8c8f191c339504589d219043175043825a036c0e680fb0d5a0282820c75f0d21409e06590268d5b1ab435140ef81de18ba367c0db01f5013e10b822c809b0134025804f044e1b3c358869b000703e40018090a07f1314092503d86ee0bea81dc77320731adc81bc6ab01f540d603a90348d431a5435040a380ea028a81ac0a1206a1a8235fc0df02b2046c35c86bea06b1a54049503380f6032c056503188021524285502f84ce0ce4141502d8c92042c16f82e3205709641155029854e0bd41644ef3806e3bca813c07b0135409623684cea047))) (q (ReplayFast.packedGroup 6 0x485476c512d8b9a44b290ad2150e7d3cb61b38e228eeb137c32c42d385a60c1a2d1c7751e5a168a91ac5c10b8601c287fc5cd21fd48ce23691b8a453100491446038c0645d2918c6010ba210c430651e18b7616b281fc3e1207e131401183bca373010c02384d4a27f011c236862f2372164c76f8063077d2096412882700e13f560708fd4a177011c85d4ecf8a36478214bc2f1227e0a5a30ec7390c3a3b3a917ccbd06ee32fa916c0ab1f263f2a915c1ad187947e6233852323f148a6303844ca2ff0f7c1e04ed58c963b52158c6430bb6101c15844ffa2fe142a210c4ff0ced106e21085c5083545be2f5851922dd489e3c88f291ff148962f386330a3219aa911c64304a63b1c12a82dca443096c115521f856609ac18e4cd584e6335236cc26305321b6276ac5f71da948761ab8f00a43701f40135219a0b640b2835c15f1f113a6e321906b020240ac74d4eb39d6608ea84cc31321313fa647c890b097e250229ec09d22e214f47f452158b164852908c5e70f1a146c9084a3f8a6e28fa90bc601088548562f48784a4270edc2215211a0ea447a8d7d1af0e2937f62988ffa986f387461b828d1bf91d863b085171f01483e1ac8f38a41b11841d285150909482e2f991290c251cc639884baa41314ec78f52078a421e34793866a9f230ee47c852058a8e3a2a7f4c73f0e423fa2901c175071948063ca86a8a3ff190432e4f9f88a20fcc7cf4ffb8eca1cfc38c83f5074a179c7fd8f9480a301442db51fd8eca41dc7f751fb87c20f028fcc4010a8e140a8fbc49d031a128a04cc5f3013147d626f8556a0134024367510987da44228f9c54b1ddd154e2a98786a3e33a7c8ef503182c240c21adc35b1e7144de31f9136a3df054403883e107d611128f6c46509be133a216c721085947ae2f891bb8c7e19b2383c2b50639185e19086168d8308cc50c46498cca3ddc231870680130024360815685c7042c32482e2a3033f44192822523761e3a7fecffd23023e2a8f4c16b1d19479e19a810b0c923ef2863c467218d1b1636280fea0af036c82b51e587ea1d42881c1e1220542c605d90b09fdf18e47f7518d86ae46323c6c6390f193fe62f48ff8859f085c1674e81808e3a028f1c7210b1d47862f3911ea3bf0fac22d51dda32e116a10cc2190479476e2ff9000a3b314744f7511f874a114488f51d78a3628e28ead05d0241474e0b081f6872b0e541d451d18c02111a48fc5130a3e247a7f2c6011fc9473e29190f8a39b0ea425251cb87ce12928e4c3a10949471e76184d0a38b148c39946bf89521afa8e1c5f10c8947062e885d70c1d41062c69041097d46e62c8916a802b00548dc51bf81d604a28dec5f30c1d46ee37482c8a373015c0864ed38b1a17e47694f5b876e0e7a1a2c3450cdd1dee12c91291eb5171e3c7878b0ef61ce42e351b784120e228a1d05d02511cc68a18730a36b0fb422d51b382be0c628d8c2570475191e1a48646a35f17ec1f98686a35b3a440bd8e8ca357176414151a98be60a028d3c169080e142a8d2c5f305054636197918ca34705ac7c5473382c21cca8d0d071075e0f94308519f8a863bba760c4010a92141a399c5451d811bd617786f50e65467628181870a15466e01a803305c5048e0a08122852b0a6414a46d98b1a17e411986d88b4f08cc2d3519987c6134a8cbc5470f0d46562a186769b2f30ec68181b31b2d464e1f283aea30f0e948c3411981b604b408c519182a2083a76cc50f1db1463e1f383aea31b057c18b518b86ba3f3276cc52f1db13e562308f94a313015401351878f1e1c9c2415185829604325ccc4131731460e813819ca303057c1af4fcd82be3f328bfc5db0c5d45f632182ad1ed23e22158c2b10c5d12b6256877a9fe3145c7f851458a2e45127c4c2ad1f1145ee1d2911ea2f3189c32f5177837e31328bac045008e16c28b9c06f047145c629e8ed8a2df0fd420e501181ba03e208cd011023145b6015802f090945ae236862ea00f14548034ed78e721b9a5c9ce6f08262ed25c8cb9308222e422d2d027033d0a4e1498ed70b494556071810c9c8f14548aa4b959c8e104c5ca51518a2a45428b4c3f3083d33166bf8d23038632f2603cc07039a33128b3ccc9039a30328b2cc03198207346c85163981e332c0e68db0a2c3458467e81bb17a945860db81b3187130ce6198d87197e07346004c33986633d40dd8bd2a2bf30ac71b81cd19d545766928d87038632fa8adcc5318d607345e14b5f96e62d140e68b5ea2b306ec5e85157a1323b8418d51338b1a19341199132a2a318e41d2915122ab11848aa42859e521c64142515587ea13d28a9c68b0e99454683b859ea29f3e34090810705bd45361f383aa99f730dc6c781b319f5452e4f1834f12fd45260a6810ca22f0c8488b51479da613d28a2c46109e93bb677685df0a0d450e3af85a6a2830bb4149913f8dba1bca84ec171213944f67c280b3010a0c6a091c0e1024516762f286330b3911ce23984050a0544ee0af9125855a3e2a878c5f304ce09fa874d05b1f1608aa873c3210532098c7b04ee98be610047744f8787ea14647c3506582c2142a822c5c120c940de85a9044891304e481b408182960202234c48908d13db60238f6c8eff0fd43bf5035816e40d2858c07921e141ee27b907a9d9311847644f958c723e52783c0431e0d) (q (ReplayFast.packedGroup 6 0x4142ca822f0e9e252a53cc3390eb526c64c992471429250609b8fe29123095c32d475b88f61774315912106351d3e17a822515cd11ee56081050b221d3c23d897d046622443ad816d06be2c6c585909f051a2a5a3adc59108f604142ee862b063a0d7c3ad8b0705ce2ae40ee8ace8eb718ac2ee831d0b2208cc082828d0532250489289b105ea2a540ef8ace8e9f2b042c88595047a2bd43ad8843108a1d3a3adc5910b2a08f4082837715ed1d3e2c88595047a2b0457a81050baa18ac2e785930c4628543a780270eb6246c30786130cba0fbc91085c315c60894139899314f20b84069814d072d1d6e5608af88e9f2b042c88a19142a165411e8af5020a175431585cf0c46196c32e85b3097e1d6c3a78af9123648847fc86130b862b8c4c9827305c229e4069911295f318ac7fe4ac18b22165411e81050bba18ac582832f15f20e3418d8af50b9e3d440bb8ac104ea29e2582c233065e1644448897d0b112bfe4a0890b046623e2082c10524a12bc62c18b2c95db01b4037830695cb164c85943db87aa0f6c5964ae18b2216548514ad38b22164c1e08541077d2b2653f8a8508fe29c24bec817112608cc3f64717832619b20b6c16d02de3b7a23dc47b12bd1b0631c92668beb492c58945898bba18ac92e447b8d8227021f4c37b15a90d160a290f51f190b4e0ef901a820b195c12e85cf0c460b4c08282fd060a430438b83ed068a162423d8b271616160c1468ad307d22a5a2c4c97b0fd61fb4938807101aa162223dc3050cae173c3118291051625ac54983e9870a0354020866f20890d162c886570b2a097411c85dd0c5611ec4934105868a195c2c8859504ba08e42fa830707d204144b98ae1124e0a2c4b5497392a2257c1a888a692d74984566410584ba195c1a285f5060e2b8408249478bba18ac2ca85930fd61fb476d831c87d3097432b83450bea0c1c1698b270b062b8456942d3868a195c12e85dd07d20d7c2fa906b060d04162ee825d0cae17d418385cf066e18a4315862300a6251c251810505a60c6c0b78ac91dbd251e32b874507da164c1d445f58c52164c311806d02960ea425143e98cae17742e782fd06fe0e0c860827f128e0bf48608383060a195c2c8859504ba08e45728745124e16241f6823312f61fac93843458cae0d1457685f512e20fa4182838312d61d121f4caed0bea1fb44b887eb12f60d142c983e90cae0d7c4be897309b22cb41d2896695db0d142c983e90cae277440b881513a22b941af897d13aa136459683a5138d2b964ee86570bba173c17e837f070643044c1827f0b12089448545f5868a195c2c8859504ba08e42ee85cf0bea0bf41bf8383218209fc4a38233124d251e2c88a671362250411285888beb0d1432b85910b2a097411c835f128e08cc4498a6711222864528897d14b6136433f8a6b0bea3f64910894113620894578497d8cae173c4be874507da430c0a281f3246a222488e497d8c52078c0ee84ce928f2bfc493856903c62c121a2c94706020d1432b85910b2a097411c85b30b9e25f45708745124e0fb457289dd102e20544e880711112272c90889c695cb16441198a19069e2c2c1bd8ad295c30c042ea85cf0c26035419b904515932114536c67f113525f64a3830112e2495c4b5c7ed0fd625ec12e85b30b9e0fb4038888912d648444b34947868a195c2c8859504ba08e42d98623060e01b47a5814f02961d1485c90c3124e29b44a3895f12e225f44b94a6d8cae42e42d989d1138227544becae109b20dec79649478b2208cc50c8a5114b60d3c26c8b26924f2bfc2c18ac88e2f195c2ee862b0e8a11ee1c28314868b173c311834508f516265788583158d11ee18282fd0cae16442ca825d0472495c860859307d216cc2c485910e2e29b45728aef15c62bc4576828b12fe25ec4be894b12a225c44a3859d0c9a0a9c23d91528e2f173c02985c10b260fa44938717113626cc84b8f5d249d249e527886d134a425c1128f5d125d1c5e33185b30b2218d428e871714ce26bc4bd89dd046619341538afb15fe11ec82047178b9e014c2e08717102e260c84b82251eba242a38bc5c10b9e014c93885910e2e26c4119924d15f51c5e2f2844f0b66173c2c8822524d23fa4936875b11121c5c493917b124549a6860834324d149c64a587ed044a425c7ae88f8a4df1b5c13d5263a4c6497a936c7cf0fa648d2935ca7f082a2caa568cacd04e22b42934c5dd0b9e09fa933c5e5240d499611287fca4c70dec930c583162544863f587ed2241497e53b8acd04e62b1a8c4c5950b2601748c44ac18fa61f3c8904ab5851a2b22547cab5151e06cc560525da2420c6a92dc06700d6083a91fc143247d29f65838ae704e629f292cc3a10945495e2ea85cf0c254956311865c867f0cfc1c644c58b22164c26283c0a4a7147428f8a28a4a317542e7860e9ec706240ba8f62a49f29a411289429e47144c79152458b2a164c922524d874a266a925caa908fe2c32924c5cf0c46063c0c88672a48f089448d423784ae08da922d0a51ded490e2968a10a48314b4530523f83ba083a86dc0e921b548f6311865a96372c6c585837515a542f616082c31ba52b862c98ae10cae0fa485e523ba47616142c18e6ea47736b42bf8da8a337174c2ec860e9fd7190c8cd8feaa47302fc09a8202894f0fac253523787f2) (ReplayFast.packedGroup 6 0x2c3458e8377000a2b1406e8097163a03c415b804d026e44420f7c273030503c65868005158a037404b8b1d026e03c407c86b10dfa013404b8b1d026e40f20c1c07701820242078c005158a025c58e804d026e03d401586290c5616442ca85930c460b0c1608aef164200d411690c11e7e08bc172827d161a01bc599826f15f629fc060803d155a1a5c346904714f22ca48628f6a800b025c58e800515aa03c41608179164103c60028ad5012e03d4314862b0b2a164c31180f114fe07bc57782e103062c8455582770f6e1ecc0bd90a5165e129448088ff0a2a23f20f7c00515aa03c42ee85cf0b2a07bc1178179050507be04b862b01ea188c16f8183800a0fa2078c00502ee2b52002c005018a2c32002c097163a0de404b8b1d009a04dc2ca80f104060fdc5928005056e0b0c1608aef164208b4117827d00ce09bc53f87230d2e1a6c37281ee809b09345864005812e2c7409b80f104060fdc59281a9068a1a5c37f86e1053a025c07a862b0c460b845778b1d026e18a458683db000a29fc0c28183165e129459082710652147447f4005805609cc04880030f6a0014026868887b717742e78281030609fa14ec595161a0f6c11782e504de3d7457d829d051a3e4c54c43db812e03d43158623061a0b7a1a2c09712822c72078c097163a04dc36386c90df21b8c0788aef161a09340f782b705f507be04b8b1d161a093409b802b0b2216542c990c1045e0b941168b3304de2bec0379047053a2ca414683bf086e2a62078c6c70df204dc12580f0812f07bc34a925707b62c343528ad5026a025c2cd86c7068a2ccc32b8af08b370d840628af704060fdc592894714fe061457343f7837a06e459881eb1531025e58686a515aa031409a83db24ae113c0f78695005617742e7837b15ce14340c281870b6a29fc1418ac1122a025c04880030c760fdc2f3859a95cf15f459745b5961a093c0628ae70bba173c2c88185030e29fc590828315820dbc2da89168d73108c1da4345961a093c3528ad5018a04d4573802b0d721a3453c834495ef034c0678a7f15322b0403a8090928f03145608723812201d48768a988d4b2c341ed925703de1a5407a85db0c52173c311817902ee05ec5908a7f165e129433982750182024403a8a9903d6140c51143e982f22b521edc1ef0d2a2b141ed8a7f161a03045608aac87b72b1406e8ae703de1aac4a38ad5026a03e415b90ad15de0f6c391824916190f6e92b85910b260f1c02583db0cae2ccc53c83cf15760d1459486bb077e1a94211843721de2a621edc0d300622cb41ed83e9079a2ccc0a28b2904ba3aaa573c03d15ed251e5868ae7128e03740f786ab01f20adc16290ad15dd2b9e0a7925701a600c40f786cb027204b45968abb07d63ab47838afb04b22bbc0c78b2104e2084a391cb0d15aa04d4562802b018a1a343518ae715321c8c1468af795c22bea573c02b15aa04d40628ac50062495c07a86290c5616542c9804100f6009c07981f1166206c41bd8ef095831654137827320562bba36fd26b0d6f061c59741ef95c22bec0f78abb025a2b9c015803d0d6e0d1434486df14fe0304586484381922c3236fc03115f607bc55d812d15ce00ac01e86b7068a1a2407a86290c562c3406280bb15aa2a64020807b02ee43322dbc5a10b6d0d1655d85910b260f1c1a283e90cae2ccc1e78b29077e0f0421a843709522cc454c81cd0ee50fa61e3862b0b22188c59683cd2186210a1a2caf9165507be5868af7164a07bc05a80c1018a02ec53f8ad5153201ec0ee80aa83df2bec12181ef15ee2c940a2803d0dbe00ac1f483450d1204d456a81dd15810d160a28043078e29e4599825d0cae0d1403881dd006a00c414f926305410fa657d824303de1b7c02e806700d2495c1508f0707d107be57b8b25028a2bec01e802b161a090c1468a9903de048400d80ab016a03340678ad5165604d43448af987ae2cf432b8b2c95ef17541a68af58cf20412573c24316192b061c1820e952f00f4123868894f30f1c1ed83cf12e71314594495181b63dba4a3c18f1641210e7b68b288cfb19f408248158b221654148823d15f51d6e31d8637127516d648a85b51cf11c5e05c80c5152511ee0198f62871720cc7fc87ba86a7188c5708a7886631d6c0d581ad151904160828331069a17743158f7c820b0cc41a9810506620d342ee862b06aa0d3c4638845108605b418e4353869a251c4b9410586620d3408285d50b9e0d4c4e0838b0c260414311865d02a2196c40a881701aa48d21a9c951102a205c198834d0bba18ac1a9831d02da22d2198c1050b9e188c23d833113822b045678ae70e2e11ec54b89e295cf2c641bb8b08958311ec40a8817063e162254bc47b066219fc4e0433188f62a5c198847b152e0c7c4e38623020a196c40b85cf13ba278c31985e50b6616444f0920713a23c447ac89d5208a168c44489ca952f188c082865b0cba205c2e7866f071a054453ec5d50b9e184c06a904494f308dc32d475b956e06fc548474f806616542c9808301c6009a23dc47b065e1d6a23dc5d50b9e165453c847b2442183a23dc47b12be29e43a785910b2a08f4082862b0c460b8453e8a9715822c2c57a835f03ba0b9c55c4ac186ee257a54bc105159d29f647c895f0fd61fb40828a7d159e05240688a95a46a49423a7c8f912f6)))) (q (q (ReplayFast.packedGroup 6 0x2a040718a89216a128c5648a71023629ca0b4c43f150602f4537411b8952036c03d8a77009218ac2e786230d9e1aa435a811b03e229d40bd8179150e19cc511816502d23a4489f41f1816a06fc537843f0161038e0268a8114e6012c31485910b2614ac07184cf07c20efc3c3810481c729c406d8001074218ac2c886231eda0f845648a85095e1222026ca73000218a41d88391009a29c406d847b0a5612cc26a80e30b6a191c53781cd084e07c2323c07b213e29da2dac0e3096614ac00083910c5218ac3118a7509fe070c0f8852f11b5038e259852b00020e441d8807b14ee17540d481f101c629bc262c1df0cf911ee2da8a8900f629dc2628a6f03c202d4869404d94e601342cd80b508f616d654180c914f501360268a8300f629dc0c68579150d0136026859b94de131605d8a7a809b01ec53b800107220ec453980b50c5218ac311804d14ea037c26281f10846166c54484d509fe063400083a10c52188c54382d709da2a1424e847d1489166e02080330c5207840c6845b248a0fac2688556898b013453a81a90386434c544447b87ee2a0425984b115122a1421d91de83e3012402581f087ef10dc2c88593223507c60f8811a86a70e441da41f18d761c4c1da407b818a031c314862b0e2e0d4c588804100f600c476f81f1021e0fdc58a8185032e03ca1fbc0c506a61c5c0638b11016a01ec2b28b17087602ba0f8cab903e215c458b43e9879e1a3a1edce9721a90d165708344878f09747794353818a02fc53d4345807e00f457e40e181c22cda194c23d04bd0b9656e857515b50b8612e8eba85b30b6486042df848609d41469078840717542e786570c1d038e54084271511000600080e315ca07562ea85cf0c2105061c1865a823b050c07481d5024103c6096905681c7164c82940e1967e12c455e40979faa1342002c6a1012100060008aaf012e2cb4002818d0b062b52002c001155e03c40708141000a025c14e80330c52188c597849d248a038a078cabb012e2cb408e8b2f00022abc002829d0406188c314849d02ba03c214ec62904fb010c02384d0812f09f456a8005012e130c55d811d15cd09f6002809709862aec08e8b2f00022abc2ed862902ea142426f815c844f247c490415d8b9e188c11340e38b9e04343238a22800b00140008aaf01c6048c55d811d165e2cb40ae8ef702ea03c62bb8ad4800b000455780e302462aec08e803304fa491477b817f02fa05d45908a7f15aa00140788aab0f3109f604b90b516520d4c57d8001155e038c0918abb023a2cbc2e785910c460a7413e8041153219b416f85a11666195c58e82e71e422c3216fc87b0a26223a14ec5cf0c4619b4511427d80022abc0818001155e038c0918abb023a2cbc04b857d0af22b54595910308f505760008aaf01c6048c55d811d165e18a42e78623093a057456a8227831619cc511415d80022abc0718123157604740ae8b2c823b000455781810239080e0008aaf006616542c99245214a04760c68ac515aa03c408e40e380022abc0718183828243ea071cabb01c6060c562415d8aee2cba071c09700022abc01980e3009a05740f68edf15322c940228afb102a0bac3eb418380022abc2ee862b02aa060c0c5831a83b701047ee418395aa06a4573811d81be00045578199032e2c8453f8077000a2ba43ca869281e3000455781ab03662b140268a9881b3173c85340979662025c5978001155e173c31180f101b219ca078c5db012e047453f8b31165e03c456284ed0c52140c0008aaf0b2a288c0858183045e2bbc2b28ad503162c8413b891f126d060e04b8001155e2cbc08e8b31155603660c580d8823b2cc404b8b2f00022abc0c480d881e300045578097165e2cc40ba80d98aca2b5204bcb3100022abc0c6857115a90136020874e800f16442c9917e800b09d458640018002025c0268b1c800300145958097163a04dc0008abb01b6036453f80f101f2210c00340f1812e2c742ca82b705860b045778b2104fa08ba06cc0011576036c01d80051656025c58e813700561654061800701f20adc1618aef218208bc5868b3d04de0ddc73c400781b600ec5958097163a04dc01585910b261aa435786b50d1e0f1c59e83cb16520f04254811d05ce08dc57d4001800a2cac04b8b1d026e00ac02180f104061abc0ed8001153200e434486950d96060c57782c3204603e456280d9000e089c14e8a7f012609dc93586b716410a762ca85930062486a0c1c0051656076c01580f1012e2c7409b8001153200e4344869504061abc02180f50c5616542c98623006a060c15b82df01f2036406e8027158a01f453f86df0125060e04b8b0d00722c7409b802b0b2a0b941178afb04de1c02000c0051656076c10186af01e2010c04b8b1d026e00ac2ca8b0d00022bbc01a90db158a037407c82b705820b94860822f16422bec599826f04fa2a5c53f86950305000610186af161a001459581db01e2010c04b8b1d026e00ac161902301f22b14000800721b61a2401886cb14fe09cc11341db816a02f406180c7153229fc56a807b03b5080e0028b2b1086001459580f1012e2c7409b802b0c461a3c01f8b2904060f841f1865e840700ac0028b2b01e2025c58e81370d1e00e454c803f165216442c983bf098a10fc5968567166103c61e383d7079625cc5964005812e) (q (ReplayFast.packedGroup 6 0x3caa02fc00d0cb23d4c12e8fae80bb19042504053851e0a347004037985630941458c3a806b19043ba4033a0522742018c0bb01822d3a008c6350a2e3e048a2400d9e8e0032007c6070cf10036007800d0fe216ac33f87f6801f00342d5800f0fce221441e863b00a617cc3e590e7044a0c8436986e920522042007c00d001e0044435885500c2017c02e80631e0616ac21387cf0be6014a008c6370b563ce47778053069a14ac2f185f3002200c441987e310c61f1419185210882098c33588770f22465c2a586dd10b23bec3d14031802216ac02985f3006600c43ef84270f6100ce02f805d00c2018c2448824806316ac02985f30bc63bbc295863700ba018c19180310f82481c22085b30f86477430a4031864618dc8738225084e1b4c3749029100900462d580530c6e206c24087dd109a0c8c87382250da61ba48148802801f00342d58641001e206c0298481109a1f74030875d0b663d22007c0370066437c320800d00be003c008806100c63b1c1838df7078200c4030800f1d8e37dc331800d0b56014c7a485f30b6600d441988370f760e2c2c582250bf2098c207403580c2003c76380350eba11f47a1880a806b01840078ec70f723d0c1f0403180c2003c7638df70b5600d43f187d90faa1f946e680530be61ec2006c32f0b56014c2e6800d21161fea006c5ab00a617340188035050e0034090908b112d04861928120801b16ac0188035050e003c0308ec71bee003440887d50f72202c401880f0cc6098c2fc840a801b01840078ec71bee00c401a82870b5600343f387cb110a22341198f36801b16ac02985cd006200d4143800d0243422c3e7400d80c216ac02985cd00be0174031800d21163c0a006c061001e3b1c6fb8035044a36d400683330fd5003601a8061001e3b1c1128637054e017c0068f3906b6048455382f3070646042be8d668b6b16d42bf858318cd16d664e858518d116ae19e908e8b5318ec7f9459b9f56120a276cecf1d9a3b62262cdbf04ee2e0a206c4151c55102e19285eb0b1608942078e8908163f443c886d5081a1d42205c40b082e49bc2e5440f864a17ac3a687570e161a1c36b878f04f6103c7e8440d881a09ea257c5fd23c1122621387ba890317cc3de447d9bee220223dc2a70789110628b86350bd63e043b24427874a1484213443d8b763d22213cfd11e4e3a22078c03b01e10fde2dd865887c337dc3e443dd874a08946f043c58b163c2a1dac2751b910e9e32084a4872b17ac7c34391838e06fc66642199822070c5e641f18db648bc0df8d2506ee348a0f5cd29201a330a0edc5352105065e0c38e8c82db2d6c1398c7482d304ec645411b9a5e11fc62e410187663b4205ec6391e79021668780bd010a345401e8ce102363adc66c810116d2104c3df827319d9021601e8ce10236021475b8cd902022da468783df0c160e546768d1f1a1609cc2cc87c6823717cc0424101810a17cc01c902717c502f6685808787ba0e52042c03917c602140678067007a3384687823b0b5616a430840859a1e00f467080870b5200e45f18085088210dc30840879a1e00f4670803917c6021455f821908790216057801f003a02140438eb922e60efa026c64d2081002e2f39094800f01ec314862b0016001c55b818902ee03cc0ed8a8d01762ae2024cb1501762a82003c00b000e05f403d8189032a18a42ed81970a122b3405d8a9103b6040c08080492192430491e40498b9e188c3398add0bba09fc5638ad120cd001e005803100f601240258001000e05dc0c28aa315ba036c24080fb0d521c3456680bb01922a4456c804107ee07ac0b68ad715be40cc1c884b30d71001e005807b0c5218ac07981db000e2a4405d8acc800f18a431580f3000e002c02480010742188c0a881912492129408d80bd017601341f584e9095200045618b151552037c0df84812075046e31485db0322142400083a10c46129492481db14462a82026c6290bb614245118b3a800f01ec0038acd15b62a8c05d80c901b62a4456c83f715ae12c408d40078016176c314862b032205dc924850901e6076c0268007153e12c40b44007895202f405d8b111626001c2588b0e809b07c40b480bd01762c440ae804c82d32a4c54d8169153907c631483b109a2013405d8a8b01b6046c54f41db806216542c981da8237012c00080e388fe1222026c62900020e8431184a30bea2c5452385131489002e03d804900020e8431485dd0b9e188c02680c10016046c0ae8007161e2b3455c8b13096247dc071818d03262aa42fa828301b61acc047892881c700040718b1482bb18a40ae84d08237013406080c31621002e02680c101862c4402680c1016e02d408d8151152601040f88a95001602ba0f8c001009a030405b8a9307ee2c3c1c88ab9023605441f5804b0c52108c21d84d5162e13a42598479076a0e9c38784170d562c5436784931551046e02680c100f62b32071c41708fa2882026c04d150201ec53b80e3023642d40f08a6f017a2a0c0b4c00702bb0f7c861411b81c6166c03d8a770baa1312071c04d1502011c539807b14ee012400083a10bb618a42c885930c46038c019818d02ea2a1c2848a7502ba127408190b507c23b7c54483c100e613b40e186be81c7013454085910b26038c544811b000e05a41e2411b8c5200041d08623009a) (ReplayFast.packedGroup 6 0x2172042c80f08ca18b4291850d0f6a021450889f11eee1cf4342872f0f26024c0ed88c702be41ac7c589931fa2246a0edca11138206a40e9c5590db6206a049c19302f61eca042c7b5101e204429185271ebe121c2468465091e18b422e86250a1a463419785590db61ecc18a815502f606141a681db0a5a021427889c711a21cf43a181170e5e1b0c62d8d1916d2342c25d81d308961a7404941db93b2239408b81db0a6a160c68c40859eee1cf404288b51cfe22bc15383c511d102167bb873d0e5e1bc42968085065e186c40f811703b612dc1788c5b19fa342c177813503fe091486e82c1219d207e73f8983078a277230dcf770d0a1e4c39e872f0e7e3ca42f5861b0cd6206c73f8659130616cc7cb89dc9037076c2c184b6903319fc4f8480f88ca2754291846514aa28b42938a5d1ebe121c247850d1036269c232862d101e206240dc3f50bd6119443a845d0c4a18dc15383f714b63f3c39e878f09ea19ac0aa831f0f65204624384650c4a20444ea864d07ee296a40cc67f1411204624386251022196240ac67f14212046325864f0b762782407c3411d29202e8e584a0900b09c41b482bf11f5200e0f98fd481cf441428480e702191fee12c82868fef036c86b47f18636416c31582b50f91056606f81bf02b11d8e34f87628fdf0f847d58f948fd7053424a910a896b12bc2dd83b10cb2135c25a47e389d614a238fc5bb0c1d0aee2c582c50576454c2cf4399810e0e648c784cc8c8b19fc521453988b22ce203fc07f0135129e33291e4858f083410587dc812f14e441480970c8a129c41d87e3211e17c431f802f000220643f584651e220b1c31782cd0dd620c43f78f290bce1c7a3f5c819105a00a4017802b10460cdc0cd819903261fbc5a9863d0b0615c476442c7863e00bc000802d00561194788862f05e60b3415282c70fdd1f8e253883b0a4a1912253c4a71031191640c91eb1076129e2538830812f1434322883b0a261474416882308da3a4432084df0a42471424e8ec3012d191628691ea8a7314e440c850d0a3e47ac41d4539906200b440c84a7107647ac2f885391fde1914411453990321d3439c8f770a4a20b2253c5e7094e1d5438d88410fc614e44169197103d1f8e2f587e2894f00b401785e5094d1f9e12c83068fcb03948a447e3805200bc1fa8519083d1c7e016802f0c76167a366d0751d1117de230916c8a7300a40179168894f18cc2cf421384260b1436686af01f110a632583b30bee14e41fc84630e3e10a2006c00d094d162600685888fbf003492247dd801a48d2158c00d05611f6600691388faf003485d47d5801a3e9a3e7c00d21311f2e00691ee8f9300347f247c7801a426a3e2c00d22ad1f0e006917c8f83003484e47bf801a3a023dec00d1f451eee00690a48f73003484b47b7801a42323dac00d1f651ece0068fb08f63003477047a3801a41ea3ccc00d1fc11e5600690188f1300347284775801a3da23b0c00d1e5d1d5e0068f6a8e9f003473d4741801a3b8a39bc00d0e811cd60068ee48e27003476f4475801a11d226ec00d1d59131e0068eaa804f00340134071801a01c2212c00d1d41038e0ba80e2881b10942068e33082638b2206c417081910965c68b8908222e1a1e6c41316cd038e0bc871703b20d7c0ec87170e02423c3a780d101aa033405a806500aa01a43218615200229f407791d502f63cec00686151dde423c32182532442009415783a91d6a18bc7d38657093e288c23b84a91e32131c0718425005e1c4c1e983cd0eae00ec09984dd0e6a1cdc355868f0d9e090c63d47578afe344a1e6c71308fe0f3462c4425975239947268e051882398c13a8425051a23d21e6c71307a60f32389ce55176a31247058b9304ea0a3447943cd807604cc23f8c7b19222d6c12183710e25038e7178e35190a33ac71683cd01b6038a3a7c7170c8607643a7901b0cb51d3e00686430e9e48d4180875182a219723a7c1d90e2e1c8e02b820e8e2f0e041c181750d351c4e01482751cf11c3613a8271168d1c062ff835e8113022420446ff8c52472400046fd8c661e2237cc00d056a0acc1338fe484af08ec7e282570cc11b7e2c5863b054e1de236dc6290c4a450a36bc3551fcd1b2e1568fea8d93179c8bd46c780423a6a35fc50f1bf91aee31b91808d73143c7fd46b78c6a1d82169c0cd05a51ace31c920c896f14ec25b46b18bce4542234c469073103e609680f886a70f241a946a588de3d6a350c54724511a6e3218fbc8d2f190c7da42dd8c860b72042c03b0109075e0eb909e8d2b150c91946938c8642fa344c14b029a1982343c32d21e119f6321914e8b8f19942e346738c863a92234c62508d103e606d80f88cdb05ac73e46478c0a45d2303c1ad17c1172e1468c4e8903119424045738ae6144c28788688ae7218428e887c8a43119426f805c8913148430084888a4301040238489088a14ac22384010ab221fc42b8511008e010c29084d108ca21b47fd888a8a43215c26b84df10da3e544454489891247ac44d448990ba215c22887af0082147c623809d0fd91206023804309be134223ec1b9036a2f8a207c5731b55102e2be85791b550f863b290770f190f2e074907f1f250e2e0a291d486670ccc5d883cd17590cce1e583d7175d0a3e29788e4824300348844063805202dc341406188ca))) (q (ReplayFast.packedGroup 6 0x2eca551c415082e399a54fc15f02d6156215fcc91191a0afc63a42af855e08c254ec0cf1f252a6e1488579021d1cae71c872b17192a0e8138403013523ee20e8289851246ba194c22f0651236e0a984e8817323ec46d40a1814202e2008c3f5002123ee47d915919d928f651e8cc48e5738746e3872b1c5902ae74f80aa85872a0c16143e787ce111e04382d1088d2a6628f851112e92a461bf81a6852f0d5414b4a8f93fe144c4fe4a83950631f415f8c6c910b188c31586290ead0cc61988a8e91032ad454840a1818a028241ec83d11090a461488a99035a220254ccbf503562f7254bc02f005a377254acc271a8206fc6714a9390a6144443e4a8d9242144449b4a7594ea27ba4b1c9650a26258a33ac6750bc129ee45d88c5088222fa522ce83148a06b40d58bd8905b096c7d24607905a181c0d681ab17a1181e5ff81bf197916fe06691908523331c60581bf1a59043e53d810f0c0e34c2029c5bf00e100de029803705223892545cccb0396303a544c51d0a1e283a543cd93198e0704696407d80fa026a27dc4fb0a510abe75a82af05b50a461488df08e2718ac3148712950b099423a4a8385860b141608dbe95032a048ec89e69503146c28f89fe94ff016c02b84e894f7043c65b4097812e3bc251eca3d036e06ac6a14935825a04c4646405380a600da239c46708e647322e6c5cd235523d647a893494f30c8c192890c8587370470882c318fd29d62888a0e932f2664289899694e70c94191890694e3009c39a839e94df36041618d6a905300fc01e8039183d00a6015802f00522d62064c2551051031e06380c8926b24d4629813118c9091611f823b0489031e06280c68193031c06480c116e1296e015802d00522d5252ac1b5192d2106188862e8dff188c37f41eb908207aa389c0f30e25262608b898892fb00ec4be4a4597e206cc6574a3f83762f2a4d3c449078311141ff83c091e700ec4d3483d818a23ca0f5c1eb107a2f940e58ca2910b22144794a3d994e06c46764a21835606d40db8d5493c333d40d88ca891eb04d447a488581922212125c217045e165431740ff84960b0c07f469f849a028e16080fe80c7018c34f80a2934f00fc01e8cdc92fb00f401c8bce92e725cc66882c519dd25ce16082c319a5251e673841319d125065a48b63037e2daa494c5850b0638c23bcc5710ef12236494888c927b00ac8654169906e05a249dccb5036a354249ac137026a04b465f4397872e026a494c929035a06ac5df492998a606fc5e14841907a21040dc81b51795245617590389203355c1f48d4c91ff0bf41c648fd894a202c89380708cbf190c17f865e818f23f405f80c7171123f65b780c31af502e605c8bff016e2dba47dc1b3036e30b247ac13b025e3152479d021203a30a246dcbff197a07346bf40b9817e02e45a44897849a03fa448c38d02a20834038488d978231740d98c50910b02ec6054881836632ca43bc8291d463a9a435c2ff00e1028605d80c11689001600280a090c70e74252409184ea01d40484859837606cc62d485583662da2362c1350d8a48e21f4c03f07d11dce03c904281ff04dc82c80fe8d6b00ec01580f10d0611e435a84e909521dca426c773201e1b3a147c531147d094614788d4848f091c70982491b9d091e125824d1b8d09161228247049e090c6fd4247848a37ac1238e16848b0914128824d1be9210e6018d27037e3302420ccad1a5206cc5f7483d907a07140d781c1179920f60f581ad03562f5a1c8c219072206ac0d88be2843320f41c88218907b2f9465181cd1a651bc63788c27169209dc60a4751a0361d4410745fba20a47d2048d009012117266448c8f18e620146414297846614fc1d98296885b053c06a812085e3145c7f88ecb1efd0a5e04e85fb05e20a5c37985c908590036020800c9077189c316849c906f04e409e813f18c920ce0a884e89063119c20085230a050e460d68390905b2fa469181b3194d20a610d8238821f043c69881ab03662fe2412cd4718c60b0c69d4823927214b449a481f9ea6128a40dcd5b0b0a34ba007c559001e155a408c8111b0615fc6c048118b0a160c722404d854e013210bc217045d203e3958ca08fdb16cc01a46cd9d9e0e943664061a1be021c03047c7935614b44d347af8c7218f44d743b59baa0ed41388277171d0ed61da8b808ef316142c18e708ea7193c32447438b521d4c744472b84ee16642d3470d84e62e5a378c70d182e09cc5a545358de214d42988a548de3239429688de8ddf466432c46db8a6e14d451e46c391aa14cc46f469d9e3a3c6a323ccb903662fea035c06f00d613a2157c2af0455169e2d3893c8c3717c46e145a7a41e245433f85ab1275149e29291ea8563101415844f18a921f1a25dc065060d0d461a882a70cca118c08b87790dde3ffa246c5f90b4d112e763825511210f1623083f5074a3fbc8fe82ef0eaa159c38d841885df0e943958fee83b719948a341d3884a3c42049c67f14c50216407881108ca11ac316845d0a4e148c042889b1472298c4f187b501263ddc39e872f03b6286c8c681d311dd076e5318f770e7a278c7af81db13660cd4835867d11de156484241db854e0f1453440858cfe203c232862d0a460214021804510fe215c40b88450a5a3ddc8c6873f0f5e156439081170fda33842c7897d0c8e) (q (ReplayFast.packedGroup 6 0xf8e0e28a5487830f041f1912e87831804224912f0b760f0253ac0d52035298632091f69077232c41d4a55987a35540df8d04947f358468d81c1155d268672f8d190382357a1b5c36b10d20dac28d885286df030405d8b4c86d7147428f884683730dbc1b58e14835f06e40d7922a837335540dc8bfa9197232c5108cb9037a32b24b1c6530c5d18462e985d90c2124ee2bf85691b5524e60e181c91985247e2bf8cc691c315fc69648cd919a06bc0d58cfe919b353c0da8cb2919706bc0d58d04919306b40d58bd480f302dc03c8ff721dd22ae2008a850d2914ce504853313f1227e680893a800b01d4002488990b22f22435c267234921565b9885516a11f7e61e8d0503663662226c2d10fbd0f8e1f18444875f11345458d96875b41c4330413f875e0eb403790e2826704cc09f8cbe8ed700bc0168d68825f04ec0978cf08e1b1dac6e8870d1c3520ee69981c119991fee22b84591d75099648f8a8c845b17cc14382830ff6099411647df810e03123cec46700b91dae3b58b8b04ee37123b5c27504e22df23abd25323ae294a390c0d300f91ade0988cc88d0718d43198637134119c60be849e8cbf0f941ef839e8af7115c22c8425071915be82990b30c2101fe082807e8873160c59f409b813610e22b0cccb1b4a12c46d6407f8ce201fa282c5090a0a10042ae41ed83da48ea0c1c1830ac101fe3ea807e8ad70c0443544398af610e42b5856f1cdd15ee6d68db10ace36a22bbc7dd0cb115962e1865e821b2aa46bf409b821a026a2b0c7570ad215c46d6455f8d7a1a0a21cce730b0239d2207c467154614120f6c5790afa15d46d341838ac61c8204dc09b081e36ba086c55f0aca15846d3409b8aee15ec738407f8d6e060c91d87570ab2155421c81ed08ae116454f8761034601fc04d85d30c16006c835831b226a1a2441d810c830714ac29a869d02be068c0d0818303ee409c2f986f91f1501fe069807e83db099c2f986f90fe207b47db47579cea160c6d846b78d6e19a436447218aea15f46d746c994c6144451c46b78aea15f46c646b59822072c66646958be61daa322c571147d14e668d91771ac114de53a85130a3e27aa297c3cf07aa398a293ca9912c5130e5448a8e897b32a45f581b31a4912261f783eb0c21113622681b5036630ea226cd0303722f820acca5518b50316300844c817f031405f8b8e81b30fac789401587de0fac30a400789c205643148007002a46e406c86950a8a1504292848881b3001c0ac80d902b218a400a91b90a56010402184df09ae064c0c383310a4e1e743d0879f1f2a1e9200ac00702b203640ac85d50c5218ac2e786230332061c0cd84bd09c63bbc30784c30b8600543ab400782b2001c8cf810489131f7c02a845b091100560068612800f149c0ac86290672188c19a824b065e000427184df09c23c3c29780430082011402380550ae60054003919115e62c0c5508add157a2cdc5598241025e06cc1e486b48a5f3c3c25e8eef0986149c197815909c6137c270831f0a5617542e7860f0c26195c53e8f13159e288c5508645157a06cc56e45279e6612f6082815887bb3e544604159867a056419784df063e17fc79c8eef1e663c648ca8309061a14ac25e84c321ee418430786150be641bc79885291446477c8c7810f00ce191411883dd0cfe235a1eec52711c2227c45583dd1195149e35b8ac911a507c610081f086f33d5c70a83791afd05662978527065e056426f8a53032f19fc50041598a5e149c2978159065e137c4448539032e080429b45398a5e0cbc26f831f1436147431a85388a6f19fc29b458f8ba2175c309453789ae28e4521851b0a6e11442c387490e42163c4bf4539832e27c44fc85eb08a219ac3c887190d922852297c159065e137c297831f067a14e2444c8c70cfe23ba322ca7b116d14e629c80930cfe135c477853114723e545344539918e286c5088531119105660ac846d0a8a05c43b692330f6223320acc32f09be0564297ca010cfe0cf45294159867a05641978339066a2b0419a83390a5e191449c854f09c6138418f8539158e222430a493994c628c449c89ab084e2982444c44f09ae19fc4444ac19436246c4c989f1084e28520acc33d065e0ce418f8ad1143628440ac8ac112352b460498ed90e7e19fc38c8a691d9e28e2444c46114d228e431c83f5074a179c7cd452f8a3a14ba29cc5390ba22222563cac711361f72466d0612381232622089f08d6f110446488cd0bca1ada564c8cf09da239a563c5c30b661f7478186c110ad2b1655c8c86832f065c7484ac391a2109c4744ac18bda1ada55fc46d233928fe2b68da8851f458c1478d1b03663132323c1c718090e461c88bf3036632c21c8c1ad03562f6a10cc3910432191c0db8a3e832f065c2944abb8fbe288a37cc62b0df11b1e8b0916482d304d40b4439182aa0e4229cc6010a71102e2b1840a8d4b0cd436343cb83ca0f2a169c38305a50ffe1ff86a48db30d3c36c4ab998ee09cc5ae4ab59bd209cc5de4aaf9a06354c0e18e60955b34241a98d0c889733545b2428f836e06ec5f04251851e094210dc21b089514be2878a6282b314bc508407980f20562555c5df043a1cda551c5590aba10048824413954639cc5dc84131cd12aa66c383691b2129669208a58882b2e4420a84171c812a8e5518bab0822) (ReplayFast.packedGroup 6 0x6c40dd8bee857706bc6cc429d8c4e1972141c0010ca60e2a140c15507c509fe3db8eec81c3143c0704237836224e2002c0b70009080e2b186448093138402441d58be61be20cac32d10d50576143872a82770b6c2e441218c760aea082c64f06a1038631c83c4812f192c398405f8c4a017a045c3690d3d01ee320881e809320dc377403f8c720bba01eca930a26147c4254001811600042ee862b007a05d418d400180f6495c2e7804900aa000404591bb008e010c37f803f06d61c3c1018b23157a2acc35587f7163d022e0008007009201ec02d808b0079012601e85dd0c5601240bd831a800301ec01e8001074218a42e7862323ee025c8dd829d008e010c424836b01c1025e311865d007a17542ee85cf032606340c88283012e0e0c57a40978c5601ec02c85950456015c754407b820a00f404b807b02a2173c311866f14fa196a082c03d24ae03542ea85cf029e04843074097807a01ec0a88007012e0fac274804903161bfa04bc1d500f6001c01e83ef0092022e0c586ff106501ee7b2803d24ae188c216865c8093064c01e403fa3be108c0008a7f09520dac1a98b36807b17542e7860f011601ec2e786230cde00f432b8acf071a041402484df007e025c29b403f807e00f204bc5db0bba19b2024c03d24ae022c0a685910b86003403d85cf0c4619bc32b8acf071a04140008a8115ba2c5458f8049154215c409d824d00722d0485a90f3166e2af41e481b3012d00fe56e803f162904162ee862b01b3060418d408b8b9e1754307807b007a18ac32b8acf071a3ad48608aa50fe6162203dc5d50b9e183c06c82d90116173c8dd807b0bba0654140810504ca15f492f4105811605fc77b40d9807a001c04586ff14fe173c8dd8abb00f7022c58a803d000e2b742ea85cf01b2183c01fc0010b22164c8fd8b37079200fc03d802f0cae2c7c09d8ec5049a3bc411b81a916063f1c1738abc81b32b741bd8b148117066401e9257000e022c2ea8acf020a19dc06c832f0336061c2ea867906ba3f1c44283310f35022e101803da4aa022c01e8181011600f40cc8344807b022c01e85cf02ba1d1401e8a7b0bb616542c9852909f61eec554824980b6015422d415d830e3a6201ec03d01170b942be8438807b173c311803d0cde0cf401ec745011600f40ce80d30bba0bf48568303060a173c13f8f09072d00f604582fd215a2b841b08745152e29ec0cd837f1e12249c01e896b04920574000802f0c5218ac311852909fe2b4c78986b71f0639e4440828b0b062bba045c08b068b18ac2ee831a82bb01ec56680c114ed02862ab835d0aa9022e31186590e8a3c241a3825d12d6066c53d85db0c521774315852909fe2b4c7898345011602843b4815d0e2617d44248adb15ae12c455b45f59e1218ac311862909fe2b4c35b8f13152e29ec2c880f30e260cc48c480450ed6092481880970f3e00041d0837b0be91da619a876883e707cc84048498002212442f83a510e11ade35b8000868f1654860834724412a5e55890d881fb11fc07e42498492090c571476b8baa173c30791b50c2516062c791d08993132434b402d805e00b454b876b0b02377a1e9d053216618521c8ca4507a60f241c88da295f71bec37182a091c31cd42504675862619d240dc2e71ae9178630085e10862184a25ec4bd103630040df8cbe903706b40d58bd284d3238440d4013803a004c00d82690f9110460878a4508220a42563ccab03662fb235bc3c907a62cd2099d14d158d04be099812f0d6e360a269c5ff0c02156a267c4d3106e133c02386ef00bd2be66be857f1af52b5601a85bb08ca437c26f91c682df2b540ec816f21421e5256ac4d3008e2b5257bc235098e1982440c88115992bce2e98f4095e31804896861295df2e7c71182731bb12ba676e8e8d15cf163c572d1b523812b7e268808709392b66017802d1bc12b5626788370c5a1e62568c46509a12b26124824d048636ca120ceaf1ade09046b2479589a6011c3ca48378c4a133a2e5c5cb1c1d0f4608f830682d305a46d383d31b3505a61eb83d11b3904f60b48837159104ce09e81329593360c09b813b18d116be02985ae8b7b138c270807080a716f40294ac7a21a1342560c2cf063508a612d822889770d7479c44ad80ce12ea255c4ab095909ee11285e904f52a3e15382f5151d04063258100955f27e41d98a188b8f118c29685c69553010402380c4953f42a432c4a99a296286a253c58d0bf2129a508c97713b20d3c508447b8c9e11ea13cc29904c609e23c2c5ed0f091f062f5890c82e305c43d887c08737190c2b5865c828b051482f408987360222547c64f04660d3c77e8ed4872b18dc1ca4a8d8c72002a545c1f5087607e20dcc2f5054e0d3c899410d8372043210ec26b05660872544ce3f151234123dac62d0f69018e01c806295130b9c701460d8ba2175c3064a718c4a196a465c73714e1218e8fd878310c520ee827806a86eb20ec4658d98837306e471e83751c3d2a1e49c8d29039e328a542c58518890b7e03a82de94f7188c314925900011ed63da831c927704240858306919b09b404547b78f6e1422391c0550e45227e4668a86913b2274462832511511de644f8d2f1b2a070466444498ef211221f1c3e314aa07045f148e18b0623823bcc779127511263bc8daf0ada369a157c25b055d))))) (q (q (q (ReplayFast.packedGroup 6 0x16c22d91c30f0e10c42958f39008e12bc2a986410902162c02b801700b2269c33f82e90692196c90788131056010432586490dda173c152831f205a0c1a1a4c05506b2016c22d84311e72011c257864109020f1490780418cfe0104021872310261e6c41587450c96192424382a5068d0ba633f805506b2016c22d8787086214ac79c8047095e154c32084810bce162c22780410086196430583c5241e1c8c409879b10561d14231864b0c921bb42f0877f054a0c7c0468347091e067203cc5e7109100661ac8055008e010402d80790032116c8f583491e321a843c3852b05d221a4443887d0d72214a174c66314fe011c257867f05d2217c4338861108e219441384631eee18cc7eb873d100e402c3fa42e9808e12bc174887b10a21ae444142e98c6a47ac2b98a7f008e12bc38983db00ae0154022804300b2016c43c884f10e2136432586491c16345c174880c87b719fc8f5857314fe011c022852507b639ac20d8e628a4b3814705841b874a136435b43db8b42483c1ed434986b247ac02a805b08b6108c2278047008a0104436889b10ae1d5c2d8888b14da0e947318c411c0a16843c686c10eaa38b438d82df0835006600c805b075501e600c805b07560d24436852500f2226a292c52510fe215c2f8834b11160cdc3e985e724ca038203cc34900ae015402c805b0cce222c31f87ab0fc621b41ac80550082010c02d887f08b6215c211840115520e9427d8541148a21d453f819109b2341c6ac8c3f00f22e9a31fc67f108a0d6402a80410086016c104863f10fe05840fb854908b518fe33387e286931fe41ac805700aa016c31f845b1dea3c641a48a7f0fb51fe6023804104921a84294424984920d623edd1371fea42a4802435986b23ce43fc47a792c61eaa389c58b0b1a220a1acc7f90f4e0d6433f87db0f4e19fc3fc860310420d644098eef0e460114020835d100225ac11987131841204e33f88388ff3208402384af1126185444585b310ae48442d1886d090221d23d3c7a70b56226a3d3c5ff008e12bc4108055008a01043fc920f10ba223c41f881323160cd43f487a70466027460e836d06e6306c80d8bfc8ff3483c2ff885d107e17fc42e87f9008e12bc4478057008a010402c835d0fd20c1c40987a7013a0bd41198c1a90bb17c4309485b8bfe184a410c9e1104216ac42d482193c2217433f920f104127a677785570cfe0d6c41049e584c6129a4f0c041008e16024d3c8730f4e3ddc39e872f096e204a417c87d0cfe20ba4c5c8530cfe20724b5c79b013a1f6a4b1c041008608241ab815f03e909f6232827c8b63011c022885d112618142d845038802140c0bd8e8a891b19342464939980e06ec0db8bd8924f45744f081b70356351a2edcf770cca0fd41318ed283d3409c0ef81e90339171e32785130b8d004e2f980130bb5244e20081610a9211d2455c14f060d222674f9190910b01fc0ba879c8ceb148c2a58674910319042498109153e47fa425c67f1309212623083f51f3921066cf8c430366342a40fca6305b61d92405c38b1e21200e068820e878f3f04401846515bd08b680091bd07da46d4106822c868b14ac1a28534802317ac00842778c821394405849f22320f1c7a9421384ee084a391c1e30e451ffe0038e9e8fef0b0482c87f68fe7122c1a347e5800e13a23e4c00700d5027e05b809e898f097426344918922121c17747c18af234523ddc2b502c63e2a3dbc5230f791e7e119829904c645023c2c10f061a33ea3bec5eb0ed71a0c33547699c9a2e647294745821e0c4c1d742938c9a0a4a1edc835105e209c1f0881c813f072c17583db013d1cc629481ec852717e411982928e57161466447138b0a2ff2387c5291446043a21cc4391e2d19a614786690d8d050616381408dff198c3c246f9887204a2377c32121ce1ffc2d446d786be3bfa116c34320020e34857822c856311b41588edc8cf70d7c18c400f86b2003c33d46b7945a483c4f485ab0cfe28aa34fc1a3034243447ea810e8d2f190434ac465068d0cfe17e833e8ceb058487c466f8bda1f021bac3251235071630089a683630dd40d881c48cdb17cc1a841058b1618ec08246478e6e484c013442793d6244c4c58427141519160ca862f830a0b62315c6270cb118a619a869a8b9b0d0c2e6462387161972310c7890a750cc632783308c3f279478c89e88beb466c18d44c9822e26fa17cc24d1e2a0be2000c0010991178600086748027000400945dd800217820a2c0010289176e00088aa8bab00044b145cf80021a522e4c00121f91656000905e8b2700043f2438b80020e2a2c8c00122d5162600091d48ae300043e4456380023ba229dc0010d2d13fe00090f681df000407740818002020221cc00120b90f8e00090628793000483443c5800241521cbc00120c10dae000877c86d300047a240e5800203921a9c0011d790d460008eb0868f0004317434580021904788838b23d90cf61aa89c08663163431086d6865b0cac34d40978c3e025a177c0011081046e08d8d2a85cb17cc13387f085b7297429d8a6285b31a1c196826715820e3215dc88922b508de11b9167037606dc5ef42379f7636ba0e2c375046e2a1c5108cac82b3056463541b1837a2a1a0d7c1b1035e07240de81d117c906be0d881af1a66071460841b1857606c43238d288363) (q (ReplayFast.packedGroup 6 0x27c4191804d0cd50af607082670b6648744689171143e47042e740e18a2e038215cc4610022002c2d980790c76162c33282bd0e521c943938f290e721e3c1ca859f069628e43358323057227c4178868a872b17142f284f50be228e215ec4610b6618ec2c58665090a0d2c51c85e5057a167c3a6870b0e721e3c3358323024227c4178d21d138e2344844864d22e228b451b83bb143d0af6230863b090a120c13382c5057a0bc41f883f90b9e287a178c34b14721794335878b0e721e3c19c84610b16199427584ef0a5612ac51683990a523932111c3fb07fa1a0210bc34b113103861a58a38806716ac529401180f218ec2758033002244dc19785110a52088c11280e114a60c946e9822f042e416c8c681550d620e52070c2250bce0382111c511125e02f639a856d0d7100ce03c8a291246089405e89f1226e28e41928517065e44dc27585291ba608bc10b905b231a00ca05ec3e1124601e41908225145218ec28b8fd1009b1e3c3749029138d00ce0aa86b105e1004603c863b002224bc2d58a0114a6089419285191fa21e3c37480328023179c03c8011009a246a008c00b00f202f43e687d10022030e2d58942802314541d285e707ea18ec191866b00221e443c78f290e321c9c7f7841f22461acc111807707b2030c79240bd8bce01e4026c22501c1002e03c863b00160cdc2f385ab14a6146405e804d14020c8c33587911e52167410f892f0acf0ce4878404d8a3202f44978687032a087c04689d10b3a1d343aa87590e3645bc4b8844f097e40042fe8a508017002c02643e18b5628e2026c5ab00f2143c230863b0cca28e405e89230be6370c4b389c7009a28da05ed2271fa1002e23080790c760fd428a83e1017a159c00546b388c214541d286b30272120a03cc9a50f32266c3d785151f2a15b403c47998ad2269435c899a88d711ac15a83468f1b0a9c3774789861e09223bfc4a108d2127a3bac4590ad51d3e1cd806d0aed1d1608588808e8318147c84737809e0b3c12d806b22f11ac629888d911a21ac447447358d7215a403c41a5834606940a4906c8e5708041b68d868e47439483647138b0608da30dd1bd07da4002292c15f04ce14922f8c15520050cee0a1906c866f0cdc4f3920f14510cde30d8a25138619344b0834f0bf219fc51385f1066e423c4ca833b054e0bd43cf891c8d430cd425344c1895e16ec32183f70cb613040358e9f06021f5a30dca290c36289c907867f13cd039635080e5211d1b2e579842d23351a86525867f149a483c4fe40e592da0cbc19a833913fa267c49589cd054e0bd43778a48817f02fc6bf80c116e5005e07291848027005c0094679802e244a333c017110909de00b82768283005c0a04647802e1eda158c017056118fe00b86468c43005c31041d3802e074a172c01705c90e6e00b839a885b005c2164603802e23822d7c0170b5d014e00b80528b7b005c2de4171802e05c22f0c017119516c600b87b484ff005c13f457b802e1fea2bbc0170aed15ae00b856a8ae7005c2bd407f802e01fa2b8c017155513c600b84f08ac3005c44842c7802e0b1a292c0170fe1017e00b805e83ab005c0ea42e1802e0b82279c0170fb912de00b87d8894f005c3ea448f802e1f3a240c0170f9511d600b857088ab005c3e24429802e1f0a212c01708a9106e00b87bc87b7005c3dc435b802e1b2a1acc0170f650d2600b87b085d3005c3d1427d802e1e62130c0170f11092600b87748367005c3a7409f802e1d0203ac0170e6d01c600b873480b7005c23a4027802e009a02cc01700e1015e00b842480ab01542c1891e80ab1cac688400f88c6198c33f800f116e3c7c39e88c108f622c2007c4eb0952003a023d0b709e60fd435b4045839632e2021c1b71809010665281b317cd00f65fe81bf1a41006603a809e802f015c02380430032005c26b803d0aea160c8e1804114da12042578845112621d42c6864b102e092442b80450c9221fc2918fc30f3a10042b0817501cd01161538e7f0ff900f626b8575007a01543128359238609247778431008a17fc32c83c500b2422c33f881d106a18cc174405984c2470c3018349111e221c7bb85e70e7e129c3f440559dde0d6426b8249086217fc33c83590c8219641a3830f0789011613e88730cfe483c415403d86b2015402d845b2386180c26b804500863c642a991f910de1e8443d882f0b061f8440486411e72197408b8233070632ea00bc01906b2015402d801700b2470c22d91f90079016600b80192386226c28f8856802f006402b8055008e016402d801723860d6c536887f090212bc422889308ce148c43a8249218e20c43d58aa307b6190402b8055008e011402180591a2e337c68685a11a3a195c47e817f24050f6e08b881686b7470c1ac805500b6116c78c855323f2003c4174017802e00641ac805500b6470c020835b0c66120422d83490aa6269a1adc35906b6213a020d1c3113618cc44540178032005c445835900820d6e02a805b08b6154c78c887107ea1dbc39e872f0f4a12dc40640178032005c42b804180820d268e188528083010424086b680830d6422784a90cce13ac0208553001e262a020ceef0952180c27589e90aae10a41ad8812802f006402b805500b2016c8e18481002e29b443a88451eee1cf43978817096e1e9a00bc05506b2) (ReplayFast.packedGroup 6 0x5ac19583d7200218542dd85c10b8605541a685b31fb2190c15b83471eda117423483dd021640b475388770efe084410f88f30a1a14640c28677005214ac6c585b500aa036c07c86a9008e003c08c867f114a228447582990525011e20483530956011c111873f03b63ca408b859d14091026100837115f10f7608382ad15e60c6c0b58fd90e610f5e083832b055a2bcc18d8ebf02be1c021e9ce730b0a36c20b9c2ad02e6190c18d905b0bbe016c1a341db937e26f44a68907137219bc2c685f904c6076a149c26305250d4e2648a068603033c1b5407f830201fa15cc389001d08ae23a826d004d041e1158301020e1a6a115c2b90aca08aa17ed243141108ae15c82ad0c8608ac124827d0b220d1c23781670cb20f142798459081108ae1a98eef211e0ae4156864307ae0bf41ee906d202a01fc0c2886b0a4a0b540b58529010a128c11583d28a4b0ae4777807f055a0bf480a81811d4d0f761eb83531dde423c15c82ad02e20f748788ea70af61a74292807f20d6042c33985d30bb2288c1da85a7085a468473b43dd87ae0b541ee84f3233641aa1eec0d501a6057c0ce43d786a63bbc84782b90d360f5c06a832b00fe0f740b88525821614a21eec1811fd90f5e15c84f30cc10d4e156864307ae016422b835287af0ab4321845906a702841748346814315540508f3885730ab432183eb05720f5c75a8ea702a6096402c84591d2a195c1a3919b1d7e0c6c380835f0cee10841a980a087af0ae408583dd029a0f5c7c4817506560af427fc4ff0a033bbc1af43d787d60c4c1eb43dd829a0fac75f90a104da18847d442b987d60ab40af83d70572034c103819c87af0534085842909d10ae62b58eb4807700ec0158950813f13cc30a400f918e0f7404f88bf07ae140446282b90c823bbc8ff865907ee2304295825d0b66230c2c58633116e0fd429288bd0dda1dbc007864b063e1cfc45486491e52042c152859d043e3a9a292ceef1276085a280d1c307ad0f761eb91c3013e22fc1eb88c509ca137c27388c7117a17fc777852d1182155c31983dd08b213cc007904f0ad622a21eec09f117e0f5c26f88bd0a5a40041eb84df117a231404f88bf0c2a22dc32b86ed07ae479c44e409f918e3ce41ee83d708ce3e841eb852507ba140404f853f86120da2292ceef118d0f7629183d787ae0f7445f9197118d0f7645d8525117a136445b852d07b914961eb8f19118d0f5e45b88bb1172231c46084ed1f3e22fc8cf88bc866716642dc422187ae0ccc8868ba4839308840e781d103922f2a162cbf9039a32da12dd0bd1b9e0b1471d416f990a31ec1468bc6828321ac13381410a7e449418d816f0ace15a412d416f84ce14fc18d886b031205bc0c88eea82df165c29281dd02de099c29f831b224a1cdc87845978a7e099c18d886b0282034431387508ad3053c3f3425b84b6107a29fc17710d51496292886a84b7096c212414190d6099c0a0817706350b9e68d8e0d05ce3922292c1771d0d0506313886b04ce05dc0a083188a37057c0d1451989fa02142944517a292125c3f9432781b60c9a15dd15b10b22efc0db82ba8a2b052c8aa44f59e461b2216dc2db11dd0c9e7e4832689df29c4285405b89ee016a255c8bf1372045c50144859586228a241c51b223d0dae058860106d50d061a080bb17090d0661380c11695004617e8341071a0e1c07182ad00220c6a19fc33f1cba15a472d433f8afe15b472f432b865623fa116c33f045911ee28986ba88570cbc1c3441f8c4e196a1fdc1ab0afe30321ecc6430e9d0eee19c85248437189c10d427780d209da1d6d1ff075904e6012874081fb04e407e43b38f761a921ccc5bd15ed0e560ce84fb034d0e4e534800b14c50dd600588e8862f047418b82b51f710d2e0e781d117a9085e2a6821715a90cde868819c8647195421c42f184aa421c7c6422b804a08aa172c3eb10650b260698058857b0fac27442b9917e144c46242979c9633dc0e68c34850b2954110c221038e070c5eb422197de073465642178c82202a090c5bb006903de0058a4e812f0a5c08b853f0766025a070cf991d862b4203cc46d20fa13442a2838a809b0dd44c94011858e466a005c04d066e16ac5298011001616cc03c80e1243a23640ca808d237a18544b88601089e28ec8b7871d085503864e882a70b56294c28c85e707ea18ec500832305ea48943c8878f0e321ba416490ab043e107c0468770809b0134276812100f2118402685150c760e9400580110572121407b85f70696179c1fa85b30b161994275828501c2290c10b89e30c0a0eec15385ad14ba0ec4844847b0c9e1d3438a873d0d223fbc8038e47103e0e4c110807700110386008804d00f2118428a80e11c8e05547c586270c760e9400582b90b350a1603c863b009a145423083a50016004415c848309ae0d2c2d98a6b01c2391c0aa862b1f150486230804d0a2a01e431d83a500220ae4242833904ce0d2c2f383f50cca0af409082850c76162c3c886910efa0a9c4f142bd80220ce41a5804d0a2a118403c8f0d0c9a03844e58e4702aa0b9215cc33904ce14541fa8729050b17cc14240e1874a18ec39f873d0d0a3ca439387931fde1214162877c809b0044005807901c20ae42cc859708c218ec332804d0e7a271c1538fcf146e17cc6e1404d869628e4070863b057a))) (q (ReplayFast.packedGroup 6 0x1d347cf867286d31d543ac846706d214ec10d86a51bee2a3c392404191aa1de433f920f001d00f6217803d03560102217ccbb194a06b45e74417922e263c1928736881f210c4648ac68817346c73081b51b610f4e20583d287ab208c2a980d0869f0d3c47c43c78a46103a199c16b1fd905ce350833502e50be628f87b88597361440d8cca858b147428980e4853f0f1c290414f869e284447c8715129625ec17a847a814b05ac27c4089885e022201cc42304120b14103814f09ba12dc12c8601047e10b48e080c5010e16bc14f80391c7237c471680a51b8d0a7e60c8c25189e3104052c5991e0a03e42e982330b5900e61048207035202ec01c8037051a172c0ec8dbb1a7e381480f8763059500e605d803915b202944af86a30d4e0dc41b287110dca0a7c17c8de71ba637846ed818b07aa48fc63a868d025a335a17cc27305f20b2c726818f17510be672c818f17750b2e1ea8332858b081c0a78445098e44ba0e1c53903860b12029c0530cb5089e7c787071f19025e39b879f012e1c72023c335008d04c62f785da812f1e4c11985f9012d039e40a86b881a33bbc34e404f881a0dc43b44005800a035406682cb041a081c091810b031605d424980d1092a122c05a80670292163c30a8af301ce195c1cb8529009e089c206828106ee14dc00783b902621bc40df8d49100a34e2098c1311222045c17c42278c2a16ec2d9858f044e3bbc2fd91d123f6009411c8417079a19fc29b8c3712a5105e3d1864b0c9219dc3ae85c4879b29e442543b99a260f3468442cb9d3e0012113c81907c105763cf8a73130100160a48005031605d4279919b063100160c5800481eb208c3e3832105f900162fa919103c63bbc2fa9191031a12240c481d903be078c0d487eb01ea1f44211848100d6170c24b848b0216040c3ea905b00ea08bc06288cd004e0ee411e825f05e60d1c15280050de2208c6268c4316a2105c1134005800a296441187c7044a18ec16586eb1e523a243e9903502ba09d46e947d396fe2ddc3eb8b7a800b1f4c1da85a7000a39dc5c787d786e214da3eac5c30c0246f23e9cb9b1cae393c81a8c388fa3052416b809e891307640f19115239e17442eb8489106517d61c1817507db0b1c20f85f48593034c1f58056839b44a4143920b0ef646f41f682c88087073402147cf82be0f5c0fb43ef87de054c02c40178ca6005a3e6c58d013d1f2e103809e8f8b197421686588f8724e4420438b871615140a2477588ae1dd2331c33508a916ae3318fda85b716ac16d43538b560d4a1c9c5ab07250e562d583948e1f16ac38747bd8b562a62132c5ab04c91d5e2d58756898716ac26145378b5614da113c5ab044d149e2d5852689eb16ac27a44fb8b5613ea3dcc5ab132d1d6e2d5875a8f6f16ac51147b58b56419a3d9c5ab1ebd1ec62d58a128f5f16ac44c47ab8b5629a23d3c5ab11291e962d589188f4716ac4f747a18b56277a3cfc5ab137d1e762d589d68f3716ac4e947998b5625d23c9c5ab12b91e162d589488efb16ac46e47798b56234a3b8c5ab13391d662d588a48eab16ac459474f8b56238a3a6c5ab11ad1d062d5896e8e6f16ac50b47358b5623ba398c5ab129d1ca62d589c88e4f16ac4f147258b5623aa38ec5ab13ed1c6e2d589688e2b16ac4bf470b8b56281a380c5ab14d51bfe2d58a1a8d9316ac52146b98b56298a359c5ab141d1ac62d589b28d4b16ac456468b8b5626a2343c5ab12051a162d589908d0316ac50e46778b562592339c5ab119d19be2d58a2e8cd716ac4e2464b8b562662324c5ab124118ae2d588f68c4316ac49b461d8b5624ca30bc5ab124918162d588a08bef16ac49f45f18b56297a2f2c5ab11cd174e2d589788b9f16ac52045c58b5628ca2dec5ab135916e62d58a568b5b16ac532459f8b56273a2cec5ab13fd166e2d58a468b2f16ac4d145958b5624b22c6c4ad15da116a13fc0c11e4906ce0d9921f04fe0c742028407090b0ad4013424f8b562364457848511dd014612780508af7078c80d45658b5629722aac0cf001a15da296c1af036206a47ea83368a5306248d242bf8ece3e140d8425b84b60afa292c8af064a228a28cc785075d13fe1fc8fd10f221e2c30e86fe83a7372c0e942938b56242433f82931215138e27084e3041e015c2798a7089f316ac29440938b56024a264c9d50a5a2762258c4b11799092632182ad049241aa23bc58b08ed03ee00589ae81bb037490080fa896330342588c0888ef193c23744758bde2792237c63b0c2d11a6256901a867b0cf44af443b955e282220ac77903d615fc21d889e8813150481243dd95f60bea1ebc1470b290f1e788803504ba24ea166c4a7234605ac27c83488527483c483424b838e092a142c00b14290a0620a8b951c85071e849907314e101161408285008a2fea0e1c1c3038e2f82111cc311c92073467942178dee0bea108c643059a0d1a03fc17f00fd076e73a857f1ce505567dc8f8d071900fe22f803e817b18e405e411995ce142a07cc9dd01f2483c4dd40f98b5619fc4ed40ef9dde3ce426f86410aa2085c3a283c6807704b401d4047820e2bcc75f82ad06361854321832b07ae40040238657072e03bc16e8fbf2442057c0b5802509fe11da023c107055a2bcc18d8fd902d6011c34b8730808f0ab40838af30636058c75f815f0cfa) (q (ReplayFast.packedGroup 6 0x72c61c41bd8c2a46f43904191a17e0a1a047c60b0601014602181bd03a22f32020ccef1a8a06fc617400f801e483c1a9800f008201440b5841b032a064416c4051849e191c0074041801e01441a1804111ca144c1a988af116a0a9c31b88a31fa21e4479485c711be22bc47483750fda3fe2028c04111ca22d41a988af068a228c29288a70082144c7e887910daa1c6479485ed054e1ea43d6826311a223a41fa84751ff209ec18386bb1ec2023c17b8050868b0d4c13388b50be6370c75988a711da08cc1b1814104ce003c2f98363032a0104472851306ea0d143178e0c86c717742ad43538022003e1a9800e86bb05ac36b4357855a190c2c8869509f10d4e33f8040869f1004883408988ce02221a0c66b05ea192a19ec68b0d660bd43ce4327863e148c253430788a60e8c20c42f9888e3dec1d442ed92f6002c4bb41b5836a0a4a175c64102f605d429080770c050b963ca84d1076e156a16ec32f050a0e241c3820d04160b1c00c86cb07b6027c8e09119062a197c14d42cd85720b3425d895e859b19fc16642d595e641aa166c4bb0e290ae61ab832f236d0a6e159848485170d4c0ab8cd6850b059c7e5414585f20512021c1cf0085016e27e805a84ff01dc44442778be60eea139c06d04ed09660b5866284af0ce4166421784ba0fba107c1a90d3d080e21386b283df19043bf41e583f61c4a0f0c58b08dd07660b583c68373332c2ba8cc88367030412b4159830a19c207dc0fb135504d63638c3305820aea074c2ad05b903068d88fc50181020e868922d2142019c03280cf06c621ac0d9852d1f0a43ac1c4808307963b1c19e80e915122e847138275120d020e875852d10d60d8c18382b71d7e176404180e903720b540ac833d174236647138d05026a09d419341b986c60ed448d41b586aa23e20d9c363057103a667e8e4b036a3642041c08301d20794850863f1dcd03de3d980e7072603dc0d98461001603ec34189dd12f606e453341b3850a039a08dc68f127a1abc808811a82db08241ab838882af1a143d282250f61053e3d580c3044a1ac20a2c64b0a221a2a08ac7ab01861ac41f086c90d9a00ca06ac20307a5031661b816f058230c46fc828d1c25000e0018216818320ec11d4077803208340a884f3013e413c172404b8db61b0a00cc2f302a2031422280d507d610b402c84dd047e09640ec81a90caa0c0c2b5820f000a0b9423c8f390d9637dc0a282ed068246cc18f819302f2218c0d985b1063a129415283a1009601dc0608157003204540f084f5006e05b481c814f12bd045652d8ab515720d9481c812d0d9e257c17586af05360fa47034019800a06a400c811482af1f1c3a18a58803300140f084f5171a321461580191be104566f98915190d030606084f519d5030603b8365022a09cc0608cce822b2d84060c28b12bd01de48d834f0525012e479804b19ca336c2258afe8097296c0258c6118f232046388b57192a32642d0827300ee0f3c4988293022a09fa025c1a901b6213409686cf0d521abc35e8699009638846eb8b9d03de3532025c74b035212cc0ab804b018238a42db8dec82af24041f4815700ee2e8a060c36f018207845d04341831e05dc18c42ed888a1b2c06a815107d6016412c877b031e46a2107c0c503b2001c36591b283b3111406a815107d6015c83641cd81920d1a062c0c5070605440e6857b247e083c0ec82ed06ba0d0467e856d19f20fac17280590ad6473c777877b04b229641ea87c7044a334a1aec6570c2a05441c181cd247e15ec10791ed03b20b4c7998ae906e50d06176838302a2073410781d90af6195c06282d3000a0d7422283eb06ce0b9402c84dd0ad211e48e7877b1e6a0d0470f8c391926352c6ff86cf0d5a42c21a0c69d14b20f543e384230c0208945418c6f1a6e305c1a0877285db05440e680070cae195422283eb09ba3cd4176845a888b195c30a442f822e193c37a84b885db0b4c1c1815105da10bc0f1906d0c2910be240835181aa0d42176c601000a0b4c1c180670f9215ec307819310c643fa062c0c5070605440e682ed041d0d761c181cd0af63bba176c6cb20d5073632b80d50c2903161c184ad05da0e0c18f8151041e15a406281cd0cfe0d743d586b1222e030a176c383095a0dc4062c38302a2083c0ec923f0af6195c18f82d3069a0bcc0a0835d02ba44044af8df72336470420b831b0c9a08cc152862d05da1bcc3af848d07621354062843a86e70fac27c87b700720b5a1b3c64307b2196c1f5856a83cf079c7c7404180821cd21b1c37306ce0d8c1b983651aed0d8e1b18373885e11141b98e18888b0dec217cd7906e236221a8c0cd15e1094e083832b15e63e2438b8fac82ff0d3421540898a460174282817f0ccd01fe0ba807e80830d4404486a50ce6190c129874d00821d3c3f785e486a314ac777408984a61d3431e80410e9e1184907800f0cca17fc2f287590eaa06e417a82a70e4a1bbc6fb84af0c0a086c2f983511f160224848425380821d3c1b4877d08c63bbc2ab920f001e19943aa842f0c0a094c35284770bc9094e77783690efa01042ab842f0c0a1d3c08583351e7619cc3ac8253026237dc392442f8eaa01043a785ff0be60d4433984311eee1d6439f92310ebe16cc25f90910e490da690780ee8083483c007919f232e1df42f2804106d2) (ReplayFast.packedGroup 6 0xa4c4db89bd026226e2031c3e50945017e1a1838c80a31834277403b84a608ba018cc5f18ae06fc5e24025804a0b741c0838307d9009616e8383041a082c01282c7013e477c330402585ba0e041c18175065a00940b18167004e0bac09c823d0062198403b84e10ac20ffc09f825e8063009416e920f02c6059c0138139047a0e041c181a902ea0cb40bb816b023a0c440c880310ab209841cb80ec8063009416e8381070606a49078175065a08a40b382eb02ee08340bd816b023a0c4401881c100ee138c1cb4031876a0a4c3da82e6805300a45c68dc71be238741098c8480530bec37d86e30dee1aac52d803100a21a3c1518c3702de1c3413a80db01fa0882012c175004a0b741c08383241e0cb40b5817b041a00ec3db825b01f500960128215005100ee78882730c8201dc02f84a0805305dc105820d02f605ac16e83810706483c19681d7023a0c441b082c71bee065404f866114e209141f5807709521a5c099845b0f6e108c0778029206e088c031803b22bd018e06282ec80770bb461b816f026e1fdc5b38275120900a64be852f005230dc062816f00c600c401d8b6717c20b7c66f4063971a30ac67580b7007500a60148b8d185633ac642812d00c500a6014803105423e0c3708705126a2ab2077ce391c1e313c72c82df177503b613082e481d70cbc075834d071103ae1a6842b069a0824075920f070a006436590a106320c540f3862d050a05ac14d82e50ab103ae1a6820901d605fc1c2831681d70d34215834d0412003c90783850d9605047d6831903ae098c07581b5064a072a075c72706aa1c5206fd2210c21025604a856d1b79025606f80871b6e108c007843f182603ac66781bf1a6a05dc5ba809504ea05e46da40eb8286132c07680eb206e15fc6dc40df8b0a358a064c00f024606040c6821881770cd41ad40b1805e0d840118eef0aae03e433f879d0e5203bc2cf84ed0cd502a601184f90f6e363a017ceef005e0a4c33f806d1dde1534011879b0cd61e743d081310e6101b62dd84af086a1852017ceef0be6099c2ee402d96be21540db81bb1685008e0b58eef0a96003c0b9920f005e151c2a181c909d60a743308f530b7641248d891a320e60eb403680a904d200b401190330ece02cc06380c9025e23cc02a80731592037c0d5815b1b42157a054caf30b1e0c6c0c9850880db483c77785470a961c8c0478022805f483c777854b0a8e05cc256901b0162008e0548df71dde152c00785470a8607240a4802312fa00f40dc84f7005644c4007802b232629141c8802f012e181c0368243017607fc0fe85831f060a345ef81ab17ed02ee12184b101760a347c184db0226332204bc6b7039e19fc2cd83a50b7101b630381f106e21634108840e805701541488269037e0fea011ceef0a8e152c2a181c9024e008c87281ec80473bbc2a1854b024e01b40a4812900460eac0e4862300423ce40f986610d26190c8df8fd50152151c295850d1bee198482485b3001e17fc87285b510222bcc309831b0bc60c7c064837710220324126883d04d220a40f580970ed61e3c3978101027a160c2bf8a6f0055040608081e9035a2a12064c92915f102a6777854b0a86072405482f10cc204a42e185bb004208e2054ceef0a96003c0e481b909ee0724064862702923bbc0548547023619842e185bb0475046e2ea858d0c29032632e834707ee0322054c6430982073432e402b805605a408d4043808602a2080c95712b2256c080895483d727ec35b8a050d821c2a0e7c9fb0d6e0e9450241c9829217fc8ca8e9f232e47cc05891df231e003c90791911e723bbc00a809f0c2a236c0a3814d0ca207241cb82ef0612223425e81f1148a103c160853b1319072621084f7153506e6087857d021e15d40dc8c0d037e34ba0a4c14902d6148c23385ff220e1744202856f074d052e0bc814a829305ac33a800f23f2052488391cf080e150c091832703920c1c29f840e8393003c05981ea8293119c0a48175240a19d488385d103920834572885a839341b42c74051849a0f72022c00f0362014402240cd8f060b442214051819a0d4c007805120de033479c81c9134215d451f41c9a0de406c0e0c4cf039101462df8051001e0cfc0e781c11aba15fc6af4051819a01441a9c19324590d2e043921680a3003c02887c1147d014679c80cd2322406c7aa8f5300a10d160d891bf06390c1e219858e839314ac7a985350a06012a028c52b0a6a3a3c025404380a2010c5eb81bb198501160e4804485b3003c29a8559015302a43ef42d38be60daa157c50d094e13d2131c98306aa252a0f4cc0d1ae60a346be414b8c2a19442dd85c30cae163c5798015232220cc002842502f6218c04c91d1055e052c777816b0aad052e23c855d009611cc1da82651c6e392472b808b193d02a623e86b480731dd4131800f08b2115c2a980a900320b4c02f8503089a298427c87b7007102a6131800f04ee057c0fb902704c6003c13b815f03ee02a48498437095e3f1410e86790aa6052c27c81d10c820b640f482f786120d1a16cc49b020617820a5c263001e115c0af851b033e0c240c1814b0caa1fcc3f2426388b2115c02b8262852f0c4c1e24287976e160c5b9427b9bc6160c6b6426383521e1c1af424f8a2e069a0d8c1b103f2003a0e8c08509f1072e14b834b19fa)))) (q (q (ReplayFast.packedGroup 6 0x409c04e808b0826061c041401b802a09fc00a800500361c240078f390ab214d405287b70815006e00a80051f8e3ce42ac81b0802b001400e80bb02be3f34166811b0c4e086c1eb801b0b2613e43db8015006e20cc2d2401b89ce006c54581f5014e027a00dc20700320162002c01b09760d3405d8101000a14ac02980fb0176013437f40058176006c08084bb000a0b340af834d0082014c18f80ed20b608bc0398de509f2124c8c186410f9d01ce05d80731361014e04e80bb00a601f44c98a1500d60894149407d817601ce33f814e80a7027416680bb00a601ac03e829900e61b4c36886d50dd21ce43818095054e0bd481485a906fa186431b85f10afa3be204ac09d0cfe15947bb868a80fb027405d85a704ca01f4482875b205101f605d86e70dd21ce43c786fd0aca3ddc31040738bde09e2035c993054e285431d858b01ce1d4c5044053852603e42f780530daa01ac13c898080d7439c4e040538e7e039c7b889d480830f5407a87c714b20bf4112863b21ce1b4c37490290991001600d82cd02be12ec0d4801d0c02135c05d81fb040a081c0f181dd003200140ef84f30c52120404e806f047e01ac23c864100a629c420f844d1506071420180f3094a113c286819320b608bc11e85e1076201041ea80f50f8e29641128c6f12e62a9c81c40418b0e1d243a3875f0e7601cc02083f501cd01ce6498c9b16ba203c63b4041808233f467a836d0145010681c884d091a1dbc0498a0c807b41bc2df83c08063074424980408037003c00e80bb0062011c00d845708b214047898435095e3f1c060807d0c82092c10e80710c0e00f404a810f00e6066c207837102ba036c1198416812b14dc13282990a4d01c60b3807105dd01f6274870f029a0c3403e83948037006c280408b8c02021c25780cc803700c4023800f003a02ec7e3801b204e025427c84930336061423c84e7111a103c04f8607095a022c25e40958c02409c1f3809d1f8e003c208807d02fa3a7c03685810c82218a00dc09d1f8e00c402380730036058c188830d049d006e00781a3033e0c243f585170822006c08180aa80e713e4249848709221904020c2f7033900c6007834d003a180426b80bb02a2006483780050c5201cc295855904fe496c40185bf08f21904272823100da160430a84471f8e0ec4887839d10c63db41778193054a00c402080ef052610bc30e867f122100c630a809d236203741bb8031016e2532018c581001e025401880ff154d0256045880501b6105c09d82330129037604e800f12822a54161894706da26240174073803a0d448c8401d803a028428080a1003a3f1c007804500e6010c837814a80e700747e380a11f0a0112010c4130139007625d80210d3a028400e811d06f10166279841e803b0074010c153020212b43e6401d8176246c05d81010042007402c882d083d016600a869d0142057c00e841f0b8612dc0fc81f70612032c1da401d8142057c08e801d03ee3a7c067861501aa02141cb4021802a051c09284e907c6413a00ec0150176040400e8147207e01642798125095e0084194401d823a005405080bb0202057c0fb80af003e0074039826d077a08bc18d84af01ba066422d80d481bb07dc065869d035223d407b80dd158903de23c80f681bb03745b68d33104a1b1208ec015040a081c22d809e8237057c18e815f23362bcc00a85c30ca212dc1eb8a8b014207e205dc2670672026405d8eef0bfe04ba017c02f130102ee08d8f01067202ec0f181408177046c13b815f0be63ff481780cb0c4e04740fb80a101760a741678566823b099c19c80990f763d2c09285770177137c27c80ba8237099c19c8099001e3ff431381d50ab6046c36b83111ef20a743a882270085046e133833901321eec78b9191001e099c19c809905a6044e1af8042820b10042a08abe8177057c19c87bb227645240d040a98a8220c204ec11307c2046c3d1811d016202ec3258341054e027419c86490b8a1bbc33b409d82260f8408286b706d2044c08d87a307c2047405d834100460274007820109f202a43db84691c7502ee08983e1013a046c3d1811d001e080408286b70c860cd415680bb0d2a09f407180a8813b044c1f081050d6e3c6408983e10236041435b811d0cee003c011831f0f460804340809d0246190c156835701761a5413e913d0f6e038c607412382260f8408d85ff063e1e8c325832102661922082c11302361e8c1f080230cde047400780b11e72171408281230c95047608984bb07c1046e089920f07c1044e33f811b022612ec007411b93e2044c15c800e8227046c08e920f004a28c4197920f055e271c096892311fe044c1c6412d8c8a106a08ec9f1004627aa08dc11d023604b44f8890d026f17fc19c813384ce3bbc04c812f8be6476c8de85dd236904b627581a9241e0094197892304ce1eec0aa85f3032a0d8c8688669030a086208ec967241e254a08dc5130a62046c90789b51e7227b408e8123866a011c08380e315e63e2208ec63304de144c1e689850dfa0a9c27f85c70c3d046e4f88025065e0e3419589c702270bcc4cd82a70d7628d2080c2d5066a041a07ec6011ee6186c1a191bd00ae0b1c1c640fb8cfe1ac419080c281df131413a827116f103b60a285370642099206dc9450f260c9447840c580e2178424c8346816f) (q (ReplayFast.packedGroup 6 0x8c010804902f6000c0c98af30cf50126010804b0a460124007806d00460084025809d0a46000c22484d70092003c28690330c2a163c3288657066602942c98927033a28f4285831f06ee117401b80668097012401084f923da0052024c003004201240bd81430b1e012c27c804f0a15012e32085888093000c0108449009213e426f8fc68093000c224814706460f2474280508007000c02483eb20de001c857804b1faa43840ce404b80460124798906f0226003a024c0030096006e024801a8097439400185890c4a13341ef86250c82133402585d11b863d9a025c02109f20294285401b906e0fdc7a7400380460084025801b00aa012c001802109f2017431291a7232602b4011800f019208dc3e182bb08fe00ba02ec055004243940258003001e0174036c0a504310176067857680ab008429187230029012e872812680073f1c011906f07d63cc4010804b001e143402386c700aa13a401e812b0e56000a02ad06f0a460052010c02300aa003c010818301aa3cc4038804b1f8e02e402e806d0cae47047ba801480db003c14782191eae05ac29b405d80460154007802101aa060c79880711f8e086405c828f009600f402e8f5702ca01b2038c02101aa01540c183eb1e62003c26f800700e23f5485781a680e3008c3ab828e80430154039802114ea0cec8378f548043008c039805524b618542c7879704a201c426f8651084a3a4c01040738046015402580730e4601d6002807080e7008c02a804b0e4618542c785c11eea20cc038c1db0af215d4738406d804600bc007812900ce147468d8a09022e2702033c0230dfd0176011802f0986143c04940598c4e15da02ac05900aa190402e85c109ca0f9488c849c80bb008c02a904d035242bc22d8067040e060c26f80d109ea060c26f86411b622ee471b837b00ba01b421e83c280db008c257843b1cd9017623c82b702161b1464f405580aa016402e90af08b6081c0c187ff0a35017601187b70b820f7c1f583e522323a7434e8e691cea00bc26c809680b3035410287ca803329c400c911880ab0584399904b0a0e18942c791f10f8a060a029c0cb0339013e312846d0b910136011851f1fa21e2c39c87910e323ca42f681a90cfe27e450a84831ff200bc2d9803503b2282490480e6808f011c14781870431011e0bc819303850116011867f1235004e0b085490025010e12b866c805b18047b984f3237900a619a802d06b5008e907802306d200a2011c137241e008c77785510051008e021802301621e7a011c00f0086008c79c8029008a00b40238665009a130c2ce87a50f621c743c9804f22e10136021805305ea0132029c6650d0e1dc42cb80530f0901363328f39069a010c011804d0c2e1a1c2ca862b0f6a0a9c3ad84610a7a44cc1d884af0bed013602687850e361d042e982a706423b6476b85a8809b0804332804d0ee2165c029d2370b79013e1fc9214809b0a6415383210dde0df42e787030dba0a52023c6b30c4217c43cc833d0f1a1a2a021d20f00860116777854d0051010e90780291e66003c79c8eef0a56008c16280bb005a19fc021809d04061d9422086bf0e7e036c8f189f4808727cc0728987121e13fc4ab402d808e038c2144003986602e412686c7043206140c080bf005a04d415d827500050106197838c807b195c0a982bd0c2900de01785eb1e0a18d48c3876a805f065c01940299e7212ec01b803d0aa6008c00a800524b622ac8ff829d09f200a40c5817503120c6c0d28af2805300f42a98023002a496c455800523fe1edc05d82311dde13e4123865d0c6201b40d983ad053a3d4c3309013013a003c020816302ee05e418981d70ae2096c1e2897d005e0ee4140804f022200a2020c21d09f216cc80980bb013a003c29580f30ae20104579831b063e063c1dc840d05020ddc14581eb0dda12aa020c4350c160e7c115403d9dde008c05040398b7637dc21e82550cb500de3218023002a0014156833501c61974365831a803b02ec00a82ad066a038c90c401b82f60d7c0224015802a006c3db801c8037003c00d8201002a3bbc29a84f90f6e36c200dc0150986006c00ec015001e001405d85570ab23ce427c804703da44ac2188459003a0c7c1858519078a07cc330401d841e1d8414b868922a9006e00a84c31dde14d4002801b0b0613e46d8401b9dde14d427c8e74802b00540508eef06be0054050800f00360afc021401b801e1d9c00d4015800a02ec00a801d0ab200dc01c803d0b62021403f849e807b190402084a2807300dc05d8005002a00742ac8039007a01067ea807f036100f602e8041068a059c01e40418bbe0d2a01ec03d068a058c03a87bf242d00f613582b31fbd00e605d8005002a00742ac8085013500de05d8005002a0d7c00ec6010c8211e40078f390cba1be432c804707ee424c7e284ad15da0b8410e82f903de01c425183590336031c13485b500aa06ac0b4824101e1005632080050176115c22c80151dde3ce432e8435086211ac1cd85770cb20fdc8498fc502120f1410e81ef04da0c3c0624015802a14d42ac8479001e001400e8037043202e401c830d00fe30cc09a810d112e0aea01bc6410df100762ac800f05b2006e77381ae802b190400283010c161962002c0bb003a001479c8015003613947e385590a6a011401e82d9153a) (ReplayFast.packedGroup 6 0x1c05e80ae801b19fc0024007800e00341c182dc801b0ae416e800d000e007c00c8005060a027428f8017001e00441bf820f083614547428a9d034e0a3c26981bc802f003c18183050022194c27980170b1215540698a91075d007e01082b9001e001c182800d09f211b401385c10b76195c32985d50b1201e480b8409077e3d9c27d82dd0f12007c1e280b30055009e010800d09f211b400391c1004e13ec16e861523360dfc18d82b50c4e020432c82c90339009e236803080430ae400684f9004218548e08029004e00c60b5850a804f00340038305007a049c00780ad09f610541bf8572804300340038305060600f427c82b9024e003c008865309e6005c01080ad09f6105422c837f066e00aa010c127001e11242aa816b0431007628f809c800f009c3308021000e00741c640218042009e1638040801b0ae4018802709be01dc2738641000a003c21c80330c2a106c1978095071a19a4181800c8067009c26f8077006500c601384df00ee00c4019c657008100c60428523004e137c03b86410c2a0cbc16e838d05920d1c1888030804f0ae40198027011100ce3208033010a00dc105820d23ee027c1f283da806f00cc042800f0c8200dc032858900721124049809509a210fc04380d702b200aa01cc64100ca162405a850d001e0fdc23c80cf08b2034c04980c5050e11c40f280b90192011c0278d91199a02446354037806602140e98095089200dc87291b5009201648cd819901b100de2b984570332015c03d8661011e1132019c033030607b4049809508b2074a019c641041608342bb402d8126000a014d119007a29c2009d0310c4a15240b08ec108021db4009817109e20964247819b1e9a071c01c805b03660872013c0a9238a148c32081211e22137c238838b01c100962518085093d002605d80ed04ae1db2002c009000a00761048025001d001603e80a7013a179c0028009068617cc2c5807f00be03f40368451003a17642fe85cd1d660264038808d019608cc013861523be0fcc228802903d237bc5808c230afa23ea014c3f308a215d42c1841d1ade2b2c1448bfc804f182410b8d710b06382200ec005001203f41164009800a01fc033800900aa02ec2b1804301da095c03685fd0eda01f40388a8f00e500260048004802b3dcc1ec400b89be006c273802c80130ab4060400580160044005800505e6002400e8335020e03a400a815f20d6416c06f401d8012017400282f300ce002c03f82ad076610a48f38335049203a434d867d0066003c75b818102ea143c10082ca8013002c073800505e6002c0538161056201cc8f3833501d21a84019821f0a1a00fa002c00b014e018c2f4802900e60074019863907660cd400280e704b20ba4818809d1f3e01b2002c335055a01cc22f806700fe02ac05280b100ba001400a81a902be41ac82d807d019a09b4911802709b237dc1c780710db208cc89983fd1a7a0aa41558008802b0cd40838015017e036c0bd809500e90076014800b055a479c19a82ff05c640b487490a102be05ac00e40298052002e03180a700fe0154153803b001601cc01b82f31e22034407191ad020a0e3201bc00b00e6012c01a8615006e034422c8457235a041402b838c809701fc02a82a70b6616ec03880eb1fa601f201bc00b00e600d4071400b81ca029c01b800b00ba0c7c07880670c8e03bc019803f813a136401f4037814e015403f82a700c600dc01dc06705ea1bbc03e4037814e0394005805d00aa018c0258037065e05ac575905b0075012e22f8647006500de03f864f095218ec153858b0d22422479486e71ff216a42d982f30043198403b8040801701fc32780550c760a9c03185e90b1613ac3328463001642240f086df00ce1cb4320878100fe193c2548055054e0c7c0b6807d001e036c19884b500e1006e050800280330c1404f86150cae08340f64003804200640258449006e000c00d811f00d2057c080858d0cc23c4411a85bb0eee13e2034c06900de41441cc4037806e02ec061800302020b3400c804b089202742c686610b760de403580b6806f000c080815f0032012c224844f004214348268349013a16340608f530cc241cc83285b307e200dc063827b005e055c54680ae806f19fc0714023804600da017c023005d01ae011806a8063008c01840f1804603ea077c023055d03b6011835c8113008c04440e780460cca072c023029d038e011811481bb008c07340db80460b6a06ac02305f9034601183928017008c00540cd80461ef2063c0230a65031601182508187008c34e408580460212060c0231ff902fe0118fec8163008c3d940af80463c12056c0230ab902ae01187ae814f008c3d540a580461e9a051c0231431026e01189c0812f008c4af409580461562049c0230ab5022e0118a088107008c4fc4033804600ca03fc0230e4d01f6011871480e7008c2b2407180461c02036c0230d91018e01180c280bb008c35c405580461ac2029c02313250146011891a809f312c2c18c108097012c002804b0042137c27c404b80060584025800708a9012e001904d02c2135c00c80210a1a3a7c01e91f100a213cc0a3814d23a6014c18f80af067209648d3845d0046027401b81148033000c1028207013e000c102820709e60064010817b031a0b5c08c804989f2116c32080628007))) (q (ReplayFast.packedGroup 3 0x175c307871f0b66168c051400b801a00040058523000e0274002801d0cfe00bc2b191e901ce0144045805309b2117c1928022801b000400380128017002c0008e91000e0274002801d0cfe00bc045845f09b2004c07384a7063e008a005c00102d60d3a000c007001a14dc00380110016000c00d802d053e3c4401a874504ba2b5400083d080170274003800d0022005c045809b0c9e037423180d50c823ddc39e872f096a028c00a800b003100560038017000a022c7bb873d0136118c2d58053002a00660288131012d005e32084df053e3c4423280350e8a009403080870a9e0a0c2684011800e0374017809d000a) (q (ReplayFast.packedGroup 1 0x1c00080e7001b001c006802f000a19fc0058003000215140458083013a3e7c057400d800e001433f800b000600042a2808b02c2020c883809d0ba2) (ReplayFast.packedGroup 0 0x280070016000c33f800d001e02b404e800100a6013400480448003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22202 : (runProg 6 (evenMask 217) (s22202,get4 s22202 0) p22202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 29] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h48 h63 h64 h78 h87 h88 h91 h93 h102 h112 h114 h120 h123 h124
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22202 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4320 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 Z768 48),(R Z5616 u63 63),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u117 Z1911 117),Z6935,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7601,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4674 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1125 u88 88),Z6002,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2154,(R Z7109 u88 88),Z2154,Z2154⟩,Z3317⟩,⟨⟨(R u78 Z472 78),Z5080,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1436 124),Z6431,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2336,Z7260,Z2336,Z2336⟩,Z3613⟩,⟨⟨(R u78 Z685 78),(R Z5314 u91 91),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1635,Z6803,Z1635,Z1635⟩,⟨(R u48 Z2472 48),Z7438,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4428,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5663 u102 102),Z873,Z873⟩,⟨Z1950,Z6965,Z1950,Z1950⟩,⟨(R u57 Z2929 57),(R Z7653 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z303,Z4919,Z303,Z303⟩,⟨(R Z1207 u56 56),Z6086,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2185,Z7170,Z2185,Z2185⟩,Z3384⟩,⟨⟨(R Z540 u91 91),(R Z5136 u102 102),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1511,Z6538,Z1511,Z1511⟩,⟨Z2365,Z7294,Z2365,Z2365⟩,Z3684⟩,⟨⟨(R u78 Z701 78),(R Z5376 u114 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1712,Z6853,Z1712,Z1712⟩,⟨Z2623,Z7468,Z2623,Z2623⟩,Z4092⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4465 u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R Z5741 u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2022,Z7012,Z2022,Z2022⟩,⟨(R u124 (R u121 Z2975 121) 124),Z7706,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4985 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z6234,Z1300,Z1300⟩,⟨Z2220,Z7192,Z2220,Z2220⟩,Z3446⟩,⟨⟨(R u68 Z574 68),(R Z5186 u63 63),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1538 78),Z6690,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2438,(R Z7333 u88 88),Z2438,Z2438⟩,Z3739⟩,⟨⟨Z717,(R (R Z5442 u63 63) u91 91),Z717,Z717⟩,⟨Z1815,Z6885,Z1815,Z1815⟩,⟨(R u124 (R u120 Z2709 120) 124),(R Z7502 u88 88),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z4150⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4560,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1023,(R (R Z5827 u63 63) u114 114),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7059,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7791,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5030 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z6342,Z1338,Z1338⟩,⟨(R u124 Z2276 124),Z7224,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3547⟩,⟨⟨(R u78 Z629 78),(R (R Z5248 u87 87) u102 102),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1606,Z6751,Z1606,Z1606⟩,⟨(R u48 Z2456 48),Z7392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3792⟩,⟨⟨Z740,(R (R Z5502 u63 63) u91 91),Z740,Z740⟩,⟨(R u68 Z1853 68),Z6913,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7542,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,(R Z4224 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4340 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z787 78),(R Z5624 u63 63),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1919 u102 102),Z6939,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2891 120),Z7618,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4690 u63 63) u114 114),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1132,Z6018,Z1132,Z1132⟩,⟨Z2164,Z7122,Z2164,Z2164⟩,Z3351⟩,⟨⟨(R u78 Z479 78),(R Z5100 u91 91),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u93 Z1474 93),(R Z6454 u88 88),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R Z2346 u125 125),Z7268,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3633⟩,⟨⟨(R u78 Z689 78),Z5343,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6823 u88 88),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2507,Z7444,Z2507,Z2507⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4433,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z911,(R (R Z5671 u63 63) u102 102),Z911,Z911⟩,⟨Z1998,(R Z6976 u88 88),Z1998,Z1998⟩,⟨(R u121 Z2942 121),(R Z7658 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z322,Z4939,Z322,Z322⟩,⟨(R u57 Z1250 57),(R Z6122 u88 88),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,Z7177,Z2189,Z2189⟩,Z3412⟩,⟨⟨(R Z545 u91 91),Z5148,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1526 u14 14),Z6602,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R (R Z2395 u102 102) u112 112),Z7298,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3712⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R (R Z1761 u102 102) u114 114),Z6859,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2649,Z7475,Z2649,Z2649⟩,(R Z4117 u63 63)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4480 u102 102),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z5762 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2027,Z7027,Z2027,Z2027⟩,⟨(R u121 Z2982 121),Z7727,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4991 u102 102),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1310,Z6298,Z1310,Z1310⟩,⟨Z2228,Z7197,Z2228,Z2228⟩,Z3472⟩,⟨⟨(R u68 Z583 68),(R Z5206 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1545 78),(R Z6719 u88 88),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2442,Z7358,Z2442,Z2442⟩,Z3761⟩,⟨⟨Z721,(R Z5462 u91 91),Z721,Z721⟩,⟨(R u4 Z1822 4),Z6898,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R Z7509 u88 88),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z4170⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4584,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R (R Z5862 u63 63) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u121 Z2117 121),Z7077,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3174 64),Z7812,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5046 u63 63) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,Z6362,Z1355,Z1355⟩,⟨(R Z2290 u112 112),(R Z7232 u88 88),(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3566⟩,⟨⟨(R u78 Z634 78),(R Z5266 u87 87),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1617,Z6761,Z1617,Z1617⟩,⟨(R u64 (R u48 Z2460 48) 64),Z7403,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,Z3799⟩,⟨⟨Z745,(R Z5589 u102 102),Z745,Z745⟩,⟨(R u68 Z1860 68),(R Z6920 u88 88),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z7564,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4248 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4362 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z5631 u63 63),Z811,Z811⟩,⟨Z1935,Z6943,Z1935,Z1935⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z7633 u88 88),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4706 u63 63),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1146,Z6042,Z1146,Z1146⟩,⟨Z2174,Z7133,Z2174,Z2174⟩,Z3357⟩,⟨⟨Z499,Z5118,Z499,Z499⟩,⟨(R u93 Z1485 93),(R Z6470 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u48 Z2350 48),Z7278,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3645⟩,⟨⟨(R u78 Z693 78),Z5350,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u1 Z1663 1),Z6831,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7450,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4445 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u114 114),(R (R Z5686 u63 63) u102 102),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2005,Z6988,Z2005,Z2005⟩,⟨Z2946,(R Z7673 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z332 u87 87),(R Z4953 u91 91),(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u121 Z1271 121),Z6150,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,Z7181,Z2198,Z2198⟩,Z3418⟩,⟨⟨(R u4 Z554 4),Z5160,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u93 Z1530 93),Z6618,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u48 Z2405 48),Z7303,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3721⟩,⟨⟨Z709,(R Z5411 u63 63),Z709,Z709⟩,⟨Z1765,Z6869,Z1765,Z1765⟩,⟨(R Z2665 u123 123),Z7483,(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4496 u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z5782 u63 63),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u48 Z2032 48),Z7037,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u124 Z3092 124),Z7754,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5001 u63 63) u102 102),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1317,Z6310,Z1317,Z1317⟩,⟨(R Z2239 u123 123),Z7204,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3527⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5221 u63 63) u87 87) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1559,Z6728,Z1559,Z1559⟩,⟨Z2446,Z7365,Z2446,Z2446⟩,Z3778⟩,⟨⟨Z725,(R (R Z5472 u63 63) u91 91),Z725,Z725⟩,⟨(R u4 Z1831 4),(R Z6905 u88 88),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7526,(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4187 u63 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4600 u114 114),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1087,Z5958,Z1087,Z1087⟩,⟨(R u121 Z2125 121),Z7086,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7834,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5060 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1367,Z6382,Z1367,Z1367⟩,⟨Z2318,Z7243,Z2318,Z2318⟩,Z3575⟩,⟨⟨(R u93 Z641 93),(R (R Z5276 u63 63) u87 87),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u64 Z1621 64),Z6787,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u64 (R u48 Z2464 48) 64),Z7417,(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,Z3809⟩,⟨⟨Z749,(R (R Z5597 u63 63) u102 102),Z749,Z749⟩,⟨Z1871,Z6924,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7574 u88 88),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4421 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5646 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z6955,Z1945,Z1945⟩,⟨(R u57 Z2917 57),(R Z7643 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4731 u63 63),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1184,Z6070,Z1184,Z1184⟩,⟨Z2179,Z7143,Z2179,Z2179⟩,Z3376⟩,⟨⟨Z514,Z5125,Z514,Z514⟩,⟨(R (R u93 Z1497 93) u125 125),Z6494,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2356,Z7284,Z2356,Z2356⟩,Z3675⟩,⟨⟨(R u78 Z697 78),(R Z5361 u102 102),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1694 65),Z6844,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z7458,Z2576,Z2576⟩,Z4052⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4452,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z5707 u63 63) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2011,Z6998,Z2011,Z2011⟩,⟨(R u57 Z2954 57),(R Z7683 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4980,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1293,(R Z6186 u88 88),Z1293,Z1293⟩,⟨Z2214,Z7185,Z2214,Z2214⟩,Z3425⟩,⟨⟨(R u4 Z561 4),(R Z5171 u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6654,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2412,Z7316,Z2412,Z2412⟩,Z3733⟩,⟨⟨Z713,(R Z5435 u91 91),Z713,Z713⟩,⟨Z1803,Z6878,Z1803,Z1803⟩,⟨(R (R Z2692 u56 56) u60 60),Z7496,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4530 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R Z5806 u63 63) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u120 Z2066 120),Z7049,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7764,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z387,(R Z5020 u63 63),Z387,Z387⟩,⟨Z1331,Z6326,Z1331,Z1331⟩,⟨(R u48 Z2243 48),Z7212,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3538⟩,⟨⟨(R Z621 u14 14),(R Z5238 u87 87),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u93 Z1583 93),Z6740,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2450 u112 112),Z7372,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3784⟩,⟨⟨Z734,(R (R Z5487 u63 63) u91 91),Z734,Z734⟩,⟨(R u4 Z1837 4),Z6909,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z7534,(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4202 u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4628 u114 114),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1098,Z5978,Z1098,Z1098⟩,⟨Z2136,Z7098,Z2136,Z2136⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z461 u14 14),(R (R Z5072 u63 63) u87 87),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1419 u60 60),Z6410,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨Z2323,Z7251,Z2323,Z2323⟩,Z3583⟩,⟨⟨(R u78 Z681 78),(R (R Z5301 u87 87) u114 114),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u64 Z1625 64),Z6795,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u64 (R u48 Z2468 48) 64),(R Z7425 u88 88),(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,Z3835⟩,⟨⟨Z754,(R Z5607 u63 63),Z754,Z754⟩,⟨(R u53 Z1885 53),Z6928,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),Z7584,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4322 u91 91) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z779 u14 14),Z5617,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u117 Z1913 117),Z6936,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),Z7602,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4676 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1126 u88 88),Z6006,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2157,(R Z7112 u88 88),Z2157,Z2157⟩,Z3323⟩,⟨⟨(R u78 Z473 78),Z5086,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u124 Z1438 124),Z6434,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R Z2342 u125 125),Z7261,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3617⟩,⟨⟨(R u78 Z686 78),(R (R Z5326 u63 63) u91 91),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1638,(R Z6818 u88 88),Z1638,Z1638⟩,⟨(R u64 (R u48 Z2473 48) 64),Z7439,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4429,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z879,(R Z5664 u102 102),Z879,Z879⟩,⟨Z1977,Z6966,Z1977,Z1977⟩,⟨(R u121 Z2932 121),(R Z7655 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z304,(R Z4920 u63 63),Z304,Z304⟩,⟨(R Z1208 u56 56),Z6110,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2186,Z7173,Z2186,Z2186⟩,Z3385⟩,⟨⟨Z541,(R (R Z5137 u63 63) u102 102),Z541,Z541⟩,⟨Z1513,Z6554,Z1513,Z1513⟩,⟨(R u78 Z2381 78),(R Z7295 u88 88),(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3690⟩,⟨⟨(R u78 Z702 78),Z5380,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1724,Z6854,Z1724,Z1724⟩,⟨Z2634,Z7469,Z2634,Z2634⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4466 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R Z5752 u63 63),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2024,Z7013,Z2024,Z2024⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7708,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4986,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z6246 u88 88),Z1302,Z1302⟩,⟨Z2222,Z7193,Z2222,Z2222⟩,Z3467⟩,⟨⟨(R u68 Z577 68),(R Z5192 u63 63),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1540 78),Z6714,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2439,(R Z7340 u88 88),Z2439,Z2439⟩,Z3741⟩,⟨⟨Z718,(R (R Z5444 u91 91) u102 102),Z718,Z718⟩,⟨Z1816,Z6886,Z1816,Z1816⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z7503 u88 88),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4566 u114 114),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z5837 u63 63),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u57 Z2095 57),Z7065,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7799,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),Z5034,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,Z6350,Z1339,Z1339⟩,⟨(R u124 Z2278 124),(R Z7228 u88 88),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3548⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z5250 u87 87) u102 102),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u64 Z1610 64),(R Z6752 u88 88),(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z7398,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,Z3793⟩,⟨⟨Z741,(R (R Z5508 u63 63) u91 91),Z741,Z741⟩,⟨(R u68 Z1854 68),Z6914,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,Z7558,Z2753,Z2753⟩,(R (R Z4230 u87 87) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4346 u91 91) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z796 78),(R Z5626 u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1929,Z6940,Z1929,Z1929⟩,⟨(R u120 Z2897 120),Z7623,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z225,(R (R Z4692 u63 63) u114 114),Z225,Z225⟩,⟨Z1134,Z6030,Z1134,Z1134⟩,⟨Z2166,Z7123,Z2166,Z2166⟩,Z3352⟩,⟨⟨(R u78 Z485 78),(R (R Z5101 u63 63) u91 91),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u93 Z1475 93),(R Z6458 u88 88),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2347 u125 125),Z7269,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3641⟩,⟨⟨(R u78 Z690 78),Z5344,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6824 u88 88),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7447,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4436,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z913 u114 114),(R Z5678 u102 102),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2001,(R Z6978 u88 88),Z2001,Z2001⟩,⟨(R u121 Z2943 121),(R Z7661 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z328 u87 87),Z4944,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u57 Z1251 57),Z6126,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2190,Z7178,Z2190,Z2190⟩,Z3413⟩,⟨⟨Z546,Z5149,Z546,Z546⟩,⟨(R u93 Z1527 93),Z6606,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2401,Z7299,Z2401,Z2401⟩,Z3713⟩,⟨⟨Z706,(R Z5396 u63 63),Z706,Z706⟩,⟨(R Z1762 u114 114),Z6860,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2658,Z7476,Z2658,Z2658⟩,(R Z4118 u63 63)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4484 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z984 4),Z5766,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2028,Z7028,Z2028,Z2028⟩,⟨(R u57 Z3013 57),Z7738,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4994 u102 102),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1312,Z6299,Z1312,Z1312⟩,⟨Z2233,Z7198,Z2233,Z2233⟩,Z3489⟩,⟨⟨(R u68 Z586 68),(R (R Z5207 u63 63) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u78 Z1546 78),Z6721,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2443,Z7359,Z2443,Z2443⟩,Z3763⟩,⟨⟨Z722,(R (R Z5463 u63 63) u91 91),Z722,Z722⟩,⟨(R u4 Z1825 4),Z6901,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7512,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4586 u63 63),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5868 u63 63),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u121 Z2119 121),Z7079,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3183,Z7823,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z427 65),Z5049,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,Z6363,Z1358,Z1358⟩,⟨Z2295,(R Z7234 u88 88),Z2295,Z2295⟩,Z3568⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z5267 u63 63) u87 87),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1618,(R Z6767 u88 88),Z1618,Z1618⟩,⟨(R u48 Z2461 48),Z7405,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3801⟩,⟨⟨Z746,(R Z5590 u102 102),Z746,Z746⟩,⟨(R u68 Z1862 68),Z6921,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),(R Z7567 u88 88),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4250 u63 63) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4364 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z5641 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z6946,Z1937,Z1937⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z7639 u88 88),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4708 u63 63),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1151,(R Z6054 u88 88),Z1151,Z1151⟩,⟨Z2175,Z7134,Z2175,Z2175⟩,Z3372⟩,⟨⟨Z500,Z5119,Z500,Z500⟩,⟨(R u93 Z1487 93),(R Z6474 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u48 Z2351 48),Z7279,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3647⟩,⟨⟨(R u78 Z694 78),(R Z5351 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1680,Z6833,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7455,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4446 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,(R (R Z5696 u102 102) u114 114),Z935,Z935⟩,⟨Z2007,Z6989,Z2007,Z2007⟩,⟨(R u57 Z2951 57),(R Z7674 u88 88),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4964 u91 91),(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6154,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2207,Z7182,Z2207,Z2207⟩,Z3420⟩,⟨⟨(R u4 Z555 4),Z5163,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1531 93),Z6622,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u48 Z2406 48),Z7304,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3724⟩,⟨⟨Z710,(R Z5417 u63 63),Z710,Z710⟩,⟨Z1782,Z6871,Z1782,Z1782⟩,⟨Z2666,Z7490,Z2666,Z2666⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4508 u102 102),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),(R Z5788 u63 63),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u48 Z2041 48),Z7038,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u124 Z3093 124),Z7755,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z373 68),Z5010,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,Z6314,Z1326,Z1326⟩,⟨(R Z2240 u123 123),Z7205,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3530⟩,⟨⟨(R u68 Z592 68),(R (R Z5235 u87 87) u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1561,Z6733,Z1561,Z1561⟩,⟨Z2447,Z7366,Z2447,Z2447⟩,Z3780⟩,⟨⟨Z731,(R Z5479 u91 91),Z731,Z731⟩,⟨(R u4 Z1833 4),Z6906,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7527,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4188 u63 63)⟩⟩,⟨⟨⟨Z175,Z4616,Z175,Z175⟩,⟨Z1088,Z5962,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z7089,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3209 u125 125),Z7837,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z436,(R (R Z5061 u87 87) u102 102),Z436,Z436⟩,⟨Z1394,Z6386,Z1394,Z1394⟩,⟨Z2319,Z7244,Z2319,Z2319⟩,Z3577⟩,⟨⟨(R u93 Z645 93),(R (R Z5284 u63 63) u87 87),(R u93 Z645 93),(R u93 Z645 93)⟩,⟨(R u64 Z1622 64),Z6790,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2465 48),Z7418,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3823⟩,⟨⟨Z750,Z5598,Z750,Z750⟩,⟨(R u53 Z1874 53),Z6925,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7575 u88 88),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4422 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5652 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1946,Z6960,Z1946,Z1946⟩,⟨(R u57 Z2918 57),(R Z7647 u88 88),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4732 u63 63),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1185,Z6074,Z1185,Z1185⟩,⟨Z2180,Z7149,Z2180,Z2180⟩,Z3378⟩,⟨⟨Z515,(R Z5126 u63 63),Z515,Z515⟩,⟨(R (R u93 Z1498 93) u125 125),Z6498,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u48 Z2359 48),Z7287,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3677⟩,⟨⟨(R u78 Z698 78),(R (R Z5362 u63 63) u102 102),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1698 65),Z6845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7462,Z2581,Z2581⟩,Z4072⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4461,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5716 u63 63),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z2012,Z7005,Z2012,Z2012⟩,⟨(R u57 Z2955 57),Z7693,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4981,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1294,Z6202,Z1294,Z1294⟩,⟨Z2215,Z7189,Z2215,Z2215⟩,Z3427⟩,⟨⟨(R u4 Z563 4),(R Z5181 u114 114),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u93 Z1535 93),Z6658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2414,Z7317,Z2414,Z2414⟩,Z3735⟩,⟨⟨Z714,(R (R Z5437 u91 91) u114 114),Z714,Z714⟩,⟨Z1808,Z6879,Z1808,Z1808⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7497,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z4138⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4548,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R Z5810 u63 63),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z2078 u102 102) u112 112),Z7050,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7782,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z5021,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1335,Z6330,Z1335,Z1335⟩,⟨(R u48 Z2249 48),Z7218,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3539⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5242 u87 87),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨Z1589,Z6744,Z1589,Z1589⟩,⟨(R Z2451 u112 112),Z7383,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3786⟩,⟨⟨Z736,(R (R Z5497 u91 91) u114 114),Z736,Z736⟩,⟨(R u4 Z1838 4),Z6910,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z7535,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4204 u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4632,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1101,(R Z5982 u88 88),Z1101,Z1101⟩,⟨Z2138,Z7103,Z2138,Z2138⟩,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z462 u14 14),Z5075,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1420 u60 60),Z6418,(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2325,Z7253,Z2325,Z2325⟩,Z3585⟩,⟨⟨(R u78 Z682 78),(R (R (R Z5302 u63 63) u87 87) u114 114),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u64 Z1626 64),Z6796,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u48 Z2469 48),(R Z7428 u88 88),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3837⟩,⟨⟨Z758,Z5608,Z758,Z758⟩,⟨(R u53 Z1888 53),Z6929,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),Z7586,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4310 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4330 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z785 78),(R Z5619 u114 114),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u117 Z1914 117),Z6937,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2844 117),Z7608,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4686 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1127,Z6010,Z1127,Z1127⟩,⟨Z2161,(R Z7114 u88 88),Z2161,Z2161⟩,Z3337⟩,⟨⟨Z476,(R Z5087 u63 63),Z476,Z476⟩,⟨(R u124 Z1439 124),Z6438,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R Z2344 u125 125),Z7262,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3620⟩,⟨⟨(R u78 Z687 78),(R Z5340 u102 102),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1644,(R Z6819 u88 88),Z1644,Z1644⟩,⟨(R u64 (R u48 Z2474 48) 64),Z7440,(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4430,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z5667 u102 102),Z882,Z882⟩,⟨Z1984,Z6967,Z1984,Z1984⟩,⟨(R u121 Z2933 121),(R Z7656 u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z306,(R Z4935 u87 87),Z306,Z306⟩,⟨Z1235,Z6114,Z1235,Z1235⟩,⟨Z2187,Z7175,Z2187,Z2187⟩,Z3386⟩,⟨⟨(R Z543 u91 91),Z5146,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1518,Z6570,Z1518,Z1518⟩,⟨(R u78 Z2384 78),Z7296,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3707⟩,⟨⟨(R u78 Z703 78),(R Z5381 u63 63),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1729,Z6857,Z1729,Z1729⟩,⟨Z2635,Z7470,Z2635,Z2635⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4468 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z5753,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2025,Z7022,Z2025,Z2025⟩,⟨(R u121 Z2978 121),Z7718,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4989,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1305,Z6262,Z1305,Z1305⟩,⟨Z2224,Z7194,Z2224,Z2224⟩,Z3470⟩,⟨⟨(R u68 Z580 68),(R Z5195 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1542 78),Z6716,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2440,Z7343,Z2440,Z2440⟩,Z3756⟩,⟨⟨Z719,(R (R Z5452 u91 91) u102 102),Z719,Z719⟩,⟨Z1817,Z6891,Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R Z7507 u88 88),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4568 u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R Z5855 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2112 121),Z7071,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7804,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5035 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,(R Z6354 u88 88),Z1340,Z1340⟩,⟨(R u124 Z2282 124),(R Z7229 u88 88),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3550⟩,⟨⟨(R u78 Z632 78),(R (R Z5256 u87 87) u102 102),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u64 Z1615 64),Z6755,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u48 Z2458 48),(R Z7399 u88 88),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3795⟩,⟨⟨Z742,(R Z5587 u102 102),Z742,Z742⟩,⟨(R u68 Z1857 68),Z6917,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2758 53),Z7561,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4234 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4348 u91 91) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z798 78),Z5627,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1931,Z6941,Z1931,Z1931⟩,⟨(R (R u120 Z2906 120) u128 128),Z7627,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z228,Z4702,Z228,Z228⟩,⟨Z1135,Z6034,Z1135,Z1135⟩,⟨Z2167,Z7124,Z2167,Z2167⟩,Z3353⟩,⟨⟨Z490,(R Z5115 u102 102),Z490,Z490⟩,⟨(R u93 Z1476 93),(R Z6462 u88 88),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2348,Z7274,Z2348,Z2348⟩,Z3642⟩,⟨⟨(R u78 Z691 78),(R Z5346 u114 114),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1658 u88 88) u128 128),(R Z6825 u88 88),(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7448,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4437,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z914 u114 114),(R (R Z5679 u63 63) u102 102),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2003,(R Z6979 u88 88),Z2003,Z2003⟩,⟨(R u121 Z2944 121),(R Z7663 u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z329,Z4950,Z329,Z329⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6130,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2195,Z7179,Z2195,Z2195⟩,Z3415⟩,⟨⟨(R u4 Z548 4),Z5155,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u93 Z1528 93),Z6610,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u48 Z2402 48),Z7301,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3718⟩,⟨⟨Z707,(R Z5406 u114 114),Z707,Z707⟩,⟨(R (R Z1763 u102 102) u114 114),Z6863,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R Z2660 u123 123),Z7479,(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z4119 u63 63)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4490 u102 102) u114 114),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z5767 u63 63),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2029,Z7031,Z2029,Z2029⟩,⟨(R u57 Z3014 57),Z7744,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4996 u102 102) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R Z6302 u88 88),Z1315,Z1315⟩,⟨(R Z2236 u123 123),Z7199,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3493⟩,⟨⟨(R u68 Z587 68),(R (R Z5209 u87 87) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,Z6722,Z1553,Z1553⟩,⟨Z2444,Z7363,Z2444,Z2444⟩,Z3775⟩,⟨⟨Z723,(R Z5465 u91 91),Z723,Z723⟩,⟨(R u4 Z1827 4),Z6902,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7515,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4185 u63 63)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4588 u63 63),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),Z5899,(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R u121 Z2121 121),(R Z7083 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7827,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5050 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1363,Z6366,Z1363,Z1363⟩,⟨Z2299,(R Z7235 u88 88),Z2299,Z2299⟩,Z3570⟩,⟨⟨(R u93 Z637 93),(R Z5269 u87 87),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u64 Z1619 64),Z6776,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u64 (R u48 Z2462 48) 64),Z7408,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,Z3803⟩,⟨⟨Z747,(R (R Z5592 u102 102) u114 114),Z747,Z747⟩,⟨(R u68 Z1863 68),Z6922,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2762 53),(R Z7569 u88 88),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4252 u63 63) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4366 u63 63) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),(R (R Z5642 u63 63) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,(R Z6947 u88 88),Z1939,Z1939⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z7640 u88 88),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨Z251,(R Z4729 u63 63),Z251,Z251⟩,⟨Z1153,Z6058,Z1153,Z1153⟩,⟨Z2177,Z7138,Z2177,Z2177⟩,Z3373⟩,⟨⟨Z503,(R Z5121 u114 114),Z503,Z503⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6478 u88 88),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2353,Z7280,Z2353,Z2353⟩,Z3671⟩,⟨⟨(R u78 Z695 78),(R Z5353 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1689 65),Z6835,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7456,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4448 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z5697 u63 63) u102 102) u114 114),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z2008,Z6992,Z2008,Z2008⟩,⟨(R u57 Z2952 57),(R Z7678 u88 88),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,(R (R Z4965 u63 63) u91 91),Z334,Z334⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6170,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2210,Z7183,Z2210,Z2210⟩,Z3422⟩,⟨⟨(R u4 Z557 4),(R Z5164 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6634,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u48 Z2408 48),Z7307,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3726⟩,⟨⟨Z711,(R (R Z5431 u91 91) u102 102),Z711,Z711⟩,⟨Z1787,Z6874,Z1787,Z1787⟩,⟨Z2669,Z7491,Z2669,Z2669⟩,Z4127⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4510 u63 63) u102 102),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z5795 u63 63),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2053 u56 56),Z7042,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u124 Z3094 124),Z7759,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z378 68),(R Z5011 u63 63),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,Z6318,Z1328,Z1328⟩,⟨(R Z2241 u123 123),Z7206,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3531⟩,⟨⟨Z599,(R Z5236 u87 87),Z599,Z599⟩,⟨Z1570,Z6734,Z1570,Z1570⟩,⟨(R Z2448 u112 112),Z7367,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3782⟩,⟨⟨Z732,(R (R Z5480 u63 63) u91 91),Z732,Z732⟩,⟨(R u4 Z1834 4),Z6907,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7528,(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4620 u63 63),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1090,Z5966,Z1090,Z1090⟩,⟨(R u121 Z2128 121),Z7091,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,Z7843,Z3257,Z3257⟩⟩,⟨⟨Z440,(R Z5062 u87 87),Z440,Z440⟩,⟨Z1395,(R Z6402 u88 88),Z1395,Z1395⟩,⟨Z2320,Z7245,Z2320,Z2320⟩,Z3579⟩,⟨⟨(R u78 Z679 78),(R Z5290 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1623,Z6793,Z1623,Z1623⟩,⟨(R u64 (R u48 Z2466 48) 64),Z7419,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,Z3830⟩,⟨⟨Z752,(R Z5602 u114 114),Z752,Z752⟩,⟨(R u53 Z1879 53),Z6926,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2788 117),(R Z7576 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4424 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R Z5661 u102 102),Z859,Z859⟩,⟨Z1948,Z6961,Z1948,Z1948⟩,⟨(R u57 Z2926 57),(R Z7648 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z301,Z4908,Z301,Z301⟩,⟨Z1203,Z6078,Z1203,Z1203⟩,⟨Z2183,Z7158,Z2183,Z2183⟩,Z3380⟩,⟨⟨Z517,(R Z5128 u102 102),Z517,Z517⟩,⟨(R (R u93 Z1499 93) u125 125),Z6502,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u48 Z2360 48),Z7288,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3680⟩,⟨⟨(R u78 Z699 78),Z5371,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u65 Z1700 65),Z6849,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z7463,Z2582,Z2582⟩,(R Z4076 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4462,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5724 u63 63),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2016,Z7006,Z2016,Z2016⟩,⟨(R u57 Z2956 57),Z7694,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4982,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1296,Z6218,Z1296,Z1296⟩,⟨Z2216,(R Z7190 u88 88),Z2216,Z2216⟩,Z3441⟩,⟨⟨(R u4 Z564 4),(R (R Z5182 u63 63) u114 114),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6666,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2416,Z7327,Z2416,Z2416⟩,Z3737⟩,⟨⟨Z715,(R Z5438 u91 91),Z715,Z715⟩,⟨Z1813,Z6881,Z1813,Z1813⟩,⟨(R u124 Z2700 124),Z7498,(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R Z4142 u102 102)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4552 u63 63),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z5816 u63 63),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2083,Z7053,Z2083,Z2083⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7784,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z5027,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,Z6334,Z1336,Z1336⟩,⟨(R Z2266 u60 60),Z7220,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3540⟩,⟨⟨(R u78 Z627 78),(R Z5245 u87 87),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u93 Z1595 93),Z6745,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2452 u112 112),Z7385,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3787⟩,⟨⟨Z737,(R (R (R Z5498 u63 63) u91 91) u114 114),Z737,Z737⟩,⟨(R u68 Z1848 68),Z6911,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z7540,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R (R Z4206 u87 87) u102 102)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4644,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1119,Z5986,Z1119,Z1119⟩,⟨Z2147,(R Z7107 u88 88),Z2147,Z2147⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z464,(R Z5076 u102 102),Z464,Z464⟩,⟨(R u124 Z1433 124),Z6422,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2328,Z7254,Z2328,Z2328⟩,Z3586⟩,⟨⟨(R u78 Z683 78),(R (R Z5306 u63 63) u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1627,Z6801,Z1627,Z1627⟩,⟨(R u64 (R u48 Z2470 48) 64),(R Z7429 u88 88),(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,Z3839⟩,⟨⟨(R u48 Z765 48),Z5609,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u53 Z1891 53),Z6933,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7593,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R Z4312 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4332 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z786 78),Z5623,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u117 Z1917 117),Z6938,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),Z7615,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4688 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1128 u88 88),Z6014,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2163,(R Z7115 u88 88),Z2163,Z2163⟩,Z3341⟩,⟨⟨(R u78 Z478 78),(R Z5089 u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1441 u91 91),(R Z6450 u88 88),(R Z1441 u91 91),(R Z1441 u91 91)⟩,⟨(R Z2345 u125 125),Z7267,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3627⟩,⟨⟨(R u78 Z688 78),Z5342,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6821 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u48 Z2476 48),Z7441,(R u48 Z2476 48),(R u48 Z2476 48)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4432,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z885,(R Z5670 u102 102),Z885,Z885⟩,⟨Z1995,(R Z6972 u88 88),Z1995,Z1995⟩,⟨(R u121 Z2934 121),(R Z7657 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z316,(R (R Z4936 u63 63) u87 87),Z316,Z316⟩,⟨(R u57 Z1239 57),Z6118,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2188,(R Z7176 u88 88),Z2188,Z2188⟩,Z3388⟩,⟨⟨(R Z544 u91 91),(R Z5147 u63 63),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1521 u14 14) u29 29),Z6582,(R (R Z1521 u14 14) u29 29),(R (R Z1521 u14 14) u29 29)⟩,⟨(R u78 Z2393 78),Z7297,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3710⟩,⟨⟨(R u78 Z704 78),(R Z5389 u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1734,Z6858,Z1734,Z1734⟩,⟨Z2639,Z7474,Z2639,Z2639⟩,Z4116⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4476 u102 102),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),Z5759,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2026,Z7023,Z2026,Z2026⟩,⟨(R u121 Z2979 121),Z7719,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4990 u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1309,Z6294,Z1309,Z1309⟩,⟨Z2226,Z7196,Z2226,Z2226⟩,Z3471⟩,⟨⟨(R u68 Z581 68),(R (R Z5202 u87 87) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1543 78),Z6717,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2441,Z7350,Z2441,Z2441⟩,Z3759⟩,⟨⟨Z720,(R (R (R Z5453 u63 63) u91 91) u102 102),Z720,Z720⟩,⟨Z1818,Z6897,Z1818,Z1818⟩,⟨(R u53 Z2731 53),(R Z7508 u88 88),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4572,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R (R Z5856 u63 63) u114 114),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u121 Z2115 121),Z7076,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3158,Z7805,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z422 65),(R Z5045 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1349,Z6358,Z1349,Z1349⟩,⟨(R u124 Z2284 124),(R Z7230 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3563⟩,⟨⟨(R u93 (R u78 Z633 78) 93),(R (R (R Z5257 u63 63) u87 87) u102 102),(R u93 (R u78 Z633 78) 93),(R u93 (R u78 Z633 78) 93)⟩,⟨(R u64 Z1616 64),Z6760,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u48 Z2459 48),Z7401,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3797⟩,⟨⟨Z744,(R Z5588 u102 102),Z744,Z744⟩,⟨(R u68 Z1859 68),Z6919,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z7562,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4246 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4350 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z809 u112 112),Z5630,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1933,Z6942,Z1933,Z1933⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z7628,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z244,Z4704,Z244,Z244⟩,⟨Z1137,Z6038,Z1137,Z1137⟩,⟨Z2169,Z7131,Z2169,Z2169⟩,Z3355⟩,⟨⟨Z493,Z5117,Z493,Z493⟩,⟨(R u93 Z1484 93),(R Z6466 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u48 Z2349 48),Z7275,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3644⟩,⟨⟨(R u78 Z692 78),Z5347,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1659,(R Z6826 u88 88),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7449,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4440,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u114 114),(R Z5685 u102 102),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2004,Z6982,Z2004,Z2004⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z7669 u88 88),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4951 u63 63),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u121 Z1270 121),Z6138,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,Z7180,Z2196,Z2196⟩,Z3417⟩,⟨⟨(R u4 Z551 4),(R Z5156 u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6614,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u48 Z2403 48),Z7302,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3719⟩,⟨⟨Z708,(R (R Z5407 u63 63) u114 114),Z708,Z708⟩,⟨(R (R Z1764 u102 102) u114 114),Z6864,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R Z2661 u123 123),Z7480,(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4120 u63 63)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4492 u102 102) u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R (R Z5778 u63 63) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2030,Z7032,Z2030,Z2030⟩,⟨(R u57 Z3015 57),Z7745,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z5000 u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1316,Z6306,Z1316,Z1316⟩,⟨(R Z2238 u123 123),Z7202,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3495⟩,⟨⟨(R u68 Z589 68),(R (R Z5220 u87 87) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1558,Z6727,Z1558,Z1558⟩,⟨Z2445,Z7364,Z2445,Z2445⟩,Z3776⟩,⟨⟨Z724,(R Z5471 u91 91),Z724,Z724⟩,⟨(R u4 Z1828 4),Z6904,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7518,(R u117 Z2738 117),(R u117 Z2738 117)⟩,(R Z4186 u63 63)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4592,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1076,Z5954,Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z7085,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7833,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5056 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1364,Z6370,Z1364,Z1364⟩,⟨Z2316,Z7238,Z2316,Z2316⟩,Z3574⟩,⟨⟨(R u93 Z639 93),(R Z5275 u87 87),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨Z1620,(R Z6781 u88 88),Z1620,Z1620⟩,⟨(R u48 Z2463 48),(R Z7411 u88 88),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3806⟩,⟨⟨Z748,(R Z5596 u102 102),Z748,Z748⟩,⟨(R u68 Z1864 68),Z6923,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),(R Z7573 u88 88),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4368 u63 63) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z5645,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,Z6949,Z1942,Z1942⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R Z7641 u88 88),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4730 u63 63),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1155,Z6066,Z1155,Z1155⟩,⟨Z2178,Z7142,Z2178,Z2178⟩,Z3375⟩,⟨⟨Z512,Z5122,Z512,Z512⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z6482 u88 88),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2354,Z7283,Z2354,Z2354⟩,Z3672⟩,⟨⟨(R u78 Z696 78),(R Z5355 u102 102),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1692 65),Z6843,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,Z7457,Z2572,Z2572⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4450,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),(R (R Z5701 u63 63) u102 102),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2010,Z6997,Z2010,Z2010⟩,⟨(R u57 Z2953 57),(R Z7682 u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4979 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,Z6174,Z1288,Z1288⟩,⟨Z2212,Z7184,Z2212,Z2212⟩,Z3424⟩,⟨⟨(R u4 Z560 4),Z5170,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u93 Z1533 93),Z6638,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u48 Z2410 48),Z7310,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3729⟩,⟨⟨Z712,(R Z5434 u91 91),Z712,Z712⟩,⟨Z1802,Z6875,Z1802,Z1802⟩,⟨(R (R Z2691 u56 56) u60 60),Z7493,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z4128⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4512 u63 63) u102 102),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R Z5805 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u120 Z2062 120),Z7043,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u124 Z3098 124),Z7763,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z384 u88 88),Z5019,(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1330,Z6322,Z1330,Z1330⟩,⟨Z2242,Z7211,Z2242,Z2242⟩,Z3534⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5237 u87 87),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u93 Z1582 93),Z6739,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2449 u112 112),Z7368,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3783⟩,⟨⟨Z733,(R Z5486 u91 91),Z733,Z733⟩,⟨(R u4 Z1836 4),Z6908,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z7532,(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4626 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1093,Z5970,Z1093,Z1093⟩,⟨Z2131,Z7092,Z2131,Z2131⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7849,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z450,(R Z5071 u87 87),Z450,Z450⟩,⟨Z1397,Z6406,Z1397,Z1397⟩,⟨Z2322,Z7248,Z2322,Z2322⟩,Z3582⟩,⟨⟨(R u78 Z680 78),(R (R Z5291 u63 63) u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u64 Z1624 64),(R Z6794 u88 88),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2467 48),(R Z7424 u88 88),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3833⟩,⟨⟨Z753,Z5606,Z753,Z753⟩,⟨(R u53 Z1881 53),Z6927,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2818 53),Z7580,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4425,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R (R Z5662 u63 63) u102 102),Z864,Z864⟩,⟨Z1949,Z6964,Z1949,Z1949⟩,⟨(R u57 Z2928 57),(R Z7649 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z302,Z4913,Z302,Z302⟩,⟨(R Z1205 u56 56),Z6082,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2184,Z7167,Z2184,Z2184⟩,Z3382⟩,⟨⟨Z526,(R Z5130 u102 102),Z526,Z526⟩,⟨Z1500,Z6518,Z1500,Z1500⟩,⟨(R u48 Z2362 48),Z7290,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3683⟩,⟨⟨(R u78 Z700 78),Z5374,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1706,Z6851,Z1706,Z1706⟩,⟨Z2585,Z7465,Z2585,Z2585⟩,Z4084⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4464,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R Z5731 u63 63),Z970,Z970⟩,⟨Z2021,Z7011,Z2021,Z2021⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7702,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4983,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1299,Z6222,Z1299,Z1299⟩,⟨Z2219,Z7191,Z2219,Z2219⟩,Z3445⟩,⟨⟨(R u4 Z566 4),Z5185,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1537,Z6674,Z1537,Z1537⟩,⟨Z2419,Z7328,Z2419,Z2419⟩,Z3738⟩,⟨⟨Z716,(R Z5441 u91 91),Z716,Z716⟩,⟨Z1814,Z6884,Z1814,Z1814⟩,⟨(R u124 Z2701 124),(R Z7501 u88 88),(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z4143 u102 102)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4556,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1018 u88 88),(R Z5826 u114 114),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u57 Z2086 57),Z7058,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7788,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5028 u63 63),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1337,Z6338,Z1337,Z1337⟩,⟨(R u124 Z2271 124),Z7223,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3546⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z5246 u63 63) u87 87),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R Z1604 u87 87) u91 91),Z6749,(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,⟨(R u48 Z2455 48),Z7389,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3789⟩,⟨⟨Z739,(R Z5501 u91 91),Z739,Z739⟩,⟨(R u68 Z1851 68),Z6912,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z7541,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4214 u87 87)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4648 u63 63),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1124 u88 88),Z5998,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2151,(R Z7108 u88 88),Z2151,Z2151⟩,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨(R Z466 u14 14),Z5078,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u124 Z1435 124),Z6430,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2334,Z7259,Z2334,Z2334⟩,Z3601⟩,⟨⟨(R u78 Z684 78),(R (R Z5312 u63 63) u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1633,Z6802,Z1633,Z1633⟩,⟨(R u64 (R u48 Z2471 48) 64),(R Z7431 u88 88),(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,Z3840⟩,⟨⟨(R u48 Z767 48),Z5615,(R u48 Z767 48),(R u48 Z767 48)⟩,⟨(R u117 Z1909 117),(R Z6934 u88 88),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7594,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4318 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22202 ok22202)
