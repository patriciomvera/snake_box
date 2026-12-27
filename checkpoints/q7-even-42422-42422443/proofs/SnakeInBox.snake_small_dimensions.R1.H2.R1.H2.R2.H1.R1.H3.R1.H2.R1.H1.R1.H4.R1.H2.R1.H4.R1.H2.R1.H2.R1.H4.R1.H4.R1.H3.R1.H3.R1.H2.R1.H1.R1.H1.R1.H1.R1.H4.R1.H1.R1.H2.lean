import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35975 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473717) (lf 103366441533496) (lf 90119)) (node (lf 100617059377319) (lf 119858310889516) (lf 100617059377319) (lf 100617059377319)) (node (lf 16980091053) (lf 1022407284896333838) (lf 16980091053) (lf 16980091053)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812045835) (lf 3424613) (lf 999917878491414608) (lf 1812045835)) (node (lf 103915728511141) (lf 131953475846196) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1022421580024102948) (lf 7047028807) (lf 7047028807)) (node (lf 16980484325) (lf 999889287296352278) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403111059) (lf 95666437783598) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026328744) (lf 1080966172667134010) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901283135817486237712) (lf 122059750137936) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056403) (lf 999917874867535898) (lf 2056403) (lf 2056403))) (node (node (lf 12684845197) (lf 16107217008) (lf 12684845197) (lf 12684845197)) (node (lf 101717107859607) (lf 139654083887216) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 7010438366023221690382) (lf 14564384969) (lf 14564384969)) (node (lf 1720444884832141422) (lf 101166076067876) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597579) (lf 3162431) (lf 7674701321951836094524) (lf 1597579)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 140200551866543) (lf 1022418280415428628) (lf 140200551866543) (lf 140200551866543)) (node (lf 16175145189) (lf 6936714443421567451156) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000834017446539126980612) (lf 3441009) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 9298194940028278063156) (lf 1433647) (lf 1433647)) (node (lf 15638143177) (lf 1022435873809694758) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 7969840199041750106134) (lf 8523735087) (lf 8523735087))) (node (node (lf 5838921751) (lf 1144013269854748677) (lf 5838921751) (lf 5838921751)) (node (lf 12550856883) (lf 125358016593996) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 5903624713299868942348) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 6789194540624220913696) (lf 16980549861) (lf 16980549861))) (node (node (lf 4228128783) (lf 125353386082382) (lf 4228128783) (lf 4228128783)) (node (lf 31339772813353) (lf 1135024762163740750) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331803290) (lf 6789122473134578204686) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3416479) (lf 114360215797796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 319495) (lf 3457359) (lf 107764890763326) (lf 319495)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 8338874188302428700867) (lf 1022421579084578838) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 614443) (lf 8560136008302017871892) (lf 614443) (lf 614443))) (node (node (lf 95667176464518) (lf 3473789) (lf 95667176464518) (lf 95667176464518)) (node (lf 131404458762415) (lf 131953610063926) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124497688531386436) (lf 1022431476971077688) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194321) (lf 114359276273686) (lf 16175194321) (lf 16175194321))) (node (node (lf 5972893717) (lf 1144016568389681159) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 786516) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788998) (lf 999890386136907788) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783927) (lf 999903581618815008) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013838499) (lf 131950321729632) (lf 12013838499) (lf 12013838499)) (node (lf 34638710399003) (lf 1144052852273938516) (lf 34638710399003) (lf 34638710399003)) (node (lf 843875) (lf 6789194530728616263694) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 104464745218086) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3293529) (lf 7969930296323065118788) (lf 1253511)) (node (lf 26941055131661) (lf 819754093462863924) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 1022408385615937568) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 84672461881366) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 837764097616855084) (lf 14026940559) (lf 14026940559)) (node (lf 62125695688749) (lf 12482936890) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027648652) (lf 1044959920871243838) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974931) (lf 7010555466210603302938) (lf 974931) (lf 974931))) (node (node (lf 6107127819) (lf 14362402902) (lf 6107127819) (lf 6107127819)) (node (lf 1499191) (lf 131956025983066) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 999907978323214348) (lf 135804116066455) (lf 135804116066455)) (node (lf 1040507) (lf 999917875270189088) (lf 1040507) (lf 1040507))) (node (node (lf 99517413531813) (lf 1144052852743716988) (lf 99517413531813) (lf 99517413531813)) (node (lf 9224227823600260169882) (lf 1022401787203895308) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 134705543946405) (lf 7969849201842958352398) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309863) (lf 999902483180912688) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 104465953177656) (lf 155659)) (node (lf 6715398561535624495238) (lf 131952938975276) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228341815) (lf 1022420479036063758) (lf 4228341815) (lf 4228341815)) (node (lf 57731273498697) (lf 7674521155976508391444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403029131) (lf 3457383) (lf 14899937368) (lf 10403029131)) (node (lf 130304812916909) (lf 9371864822732938641460) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973352521) (lf 1022431475628900388) (lf 5973352521) (lf 5973352521)) (node (lf 16980484269) (lf 6789194535126662774806) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 1026922976333430842) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 124809469689944) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 12684796045) (lf 16912523388) (lf 12684796045) (lf 12684796045)) (node (lf 100617327796375) (lf 1144026463994495052) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 999881590177972238) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544902529086) (lf 7969840206738331500580) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8560145037491505184828) (lf 7158066364012550996100)) (node (lf 11342766245) (lf 819750794927980590) (lf 11342766245) (lf 11342766245)) (node (lf 139650796044470) (lf 936830092997951508) (lf 139650796044470) (lf 139650796044470)) (node (lf 16175145129) (lf 999890386673778708) (lf 16175145129) (lf 16175145129))) (node (node (lf 11610988683) (lf 3391859) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 102266795671606) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107537483) (lf 1044959919260631078) (lf 6107537483) (lf 6107537483)) (node (lf 16175194287) (lf 7674701301061115166742) (lf 16175194287) (lf 16175194287))) (node (node (lf 819738705199775878) (lf 12214902838) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12550824083) (lf 139651667968076) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 82472767504396) (lf 14698569875) (lf 14698569875)) (node (lf 8523800679) (lf 999895885037305888) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228046863) (lf 139646903238734) (lf 4228046863) (lf 4228046863)) (node (lf 11511025036863824265240) (lf 126450683084878) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 139652943790294) (lf 87970459942926) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 127554355527716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3375445) (lf 7969930293024530235454) (lf 1368199)) (node (lf 11611234467) (lf 95663954706478) (lf 11611234467) (lf 11611234467)) (node (lf 55531042054213) (lf 15234940950) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056429) (lf 999907978860085268) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3383707) (lf 2214731791) (lf 2214731791)) (node (lf 105015105904783) (lf 1080963973643878454) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124496039062568972) (lf 1022421581634715708) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175177937) (lf 999917874599100438) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893333) (lf 13691314252) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447589) (lf 16912449620) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748167) (lf 7674638245168773726220) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023657) (lf 999906880153747488) (lf 2023657) (lf 2023657))) (node (node (lf 8338730055520019054755) (lf 138547525812320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 94905178115550791936065562) (lf 1026940568519573594) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859779) (lf 96766553096206) (lf 1859779) (lf 1859779)) (node (lf 3408159) (lf 999913477626265638) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1253509) (lf 3473755) (lf 999917877686108228) (lf 1253509)) (node (lf 33538393350157) (lf 8855256909476329340980) (lf 33538393350157) (lf 33538393350157)) (node (lf 118210990497987) (lf 1022421579755667488) (lf 118210990497987) (lf 118210990497987)) (node (lf 7584194637) (lf 6789122477532624715798) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879587985) (lf 11543085063) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795126824) (lf 125356808634426) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12322920481182758551566) (lf 15235317828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 7010609509406131847194) (lf 679987) (lf 679987))) (node (node (lf 14698111123) (lf 786437) (lf 14698111123) (lf 14698111123)) (node (lf 31339772698647) (lf 15435874400) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 14899314700) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 999890387747520548) (lf 2089211) (lf 2089211))) (node (node (lf 8412490009117514285188) (lf 8043564137036567134252) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570860077) (lf 1022413881831981068) (lf 68723570860077) (lf 68723570860077)) (node (lf 9003056068993060733092) (lf 999906878945787918) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 107763951239216) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 999907981276004408) (lf 1204357)) (node (lf 8486322024707295297670) (lf 918828888426643500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8523341883) (lf 1022431474152505358) (lf 8523341883) (lf 8523341883)) (node (lf 62129454227497) (lf 6493974571253223391252) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 1144013269854961716) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399367) (lf 1022413883576811558) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 96767089967126) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836929063844724740) (lf 12080701492) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187603) (lf 1080966172667281466) (lf 3557187603) (lf 3557187603)) (node (lf 131955422757008) (lf 2056414) (lf 131955422757008) (lf 131955422757008)) (node (lf 8389566549) (lf 7969732118148251156512) (lf 8389566549) (lf 8389566549))) (node (node (lf 103364831690892) (lf 17046741118) (lf 103364831690892) (lf 103364831690892)) (node (lf 135801968320663) (lf 1144026463994642508) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696388194831515674) (lf 7010456380421731205134) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114718399) (lf 7674701308757696561188) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 565253) (lf 3293511) (lf 999907981544439868) (lf 565253)) (node (lf 11879653541) (lf 11677630510) (lf 11879653541) (lf 11879653541)) (node (lf 1597507) (lf 1044959918052671508) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 7969822183543728963604) (lf 893003) (lf 893003))) (node (node (lf 13758505101) (lf 3252619) (lf 13758505101) (lf 13758505101)) (node (lf 91277957943850287122169894) (lf 112162400469046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 1022431476434206768) (lf 14698520779) (lf 14698520779)) (node (lf 1974385) (lf 8560145016600784257046) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 12483338298) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33538930286613) (lf 786510) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 7969714092754625363980) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798647) (lf 101165807632416) (lf 7986798647) (lf 7986798647))) (node (node (lf 6509830169) (lf 125351037140999) (lf 6509830169) (lf 6509830169)) (node (lf 101717107974297) (lf 1135033558256894030) (lf 101717107974297) (lf 101717107974297)) (node (lf 17047478486) (lf 6936714440123032567822) (lf 17047478486) (lf 17047478486)) (node (lf 3293449) (lf 999895885439959078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 335879) (lf 3359063) (lf 118760007204926) (lf 335879)) (node (lf 12550791339) (lf 1135002771931119662) (lf 12550791339) (lf 12550791339)) (node (lf 112713432342723) (lf 1022407285701640218) (lf 112713432342723) (lf 112713432342723)) (node (lf 2056431) (lf 14899380244) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3506559) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 8486466144289054965814) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 1022435875286089788) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 6936696432321592819738) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805780629) (lf 1105998) (lf 10805780629) (lf 10805780629)) (node (lf 134702591025301) (lf 125358687682646) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 101164465455116) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007257) (lf 108862389141536) (lf 2007257) (lf 2007257))) (node (node (lf 55528894341157) (lf 139647037456480) (lf 55528894341157) (lf 55528894341157)) (node (lf 103916399648923) (lf 1135039055815114848) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 7674674275065304383502) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244321) (lf 7010591507102250238000) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384593) (lf 3375457) (lf 114362497499206) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 1022435873407041568) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693613) (lf 7674566193072293806102) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 1080958477629521964) (lf 1204243) (lf 1204243)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843434573) (lf 15235334214) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007267) (lf 7969849208440028119066) (lf 2007267) (lf 2007267))) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730989123407757334) (lf 126459138850916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 7674512145478718750734) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675347516) (lf 7231916400593078714404) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 12685107381) (lf 1022425976460066828) (lf 12685107381) (lf 12685107381)) (node (lf 57731273252903) (lf 114358739402766) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522863) (lf 114361021104176) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 14899675192) (lf 1335431)) (node (lf 3825541159) (lf 1135001672419491884) (lf 3825541159) (lf 3825541159)) (node (lf 8523341871) (lf 1044959917650018318) (lf 8523341871) (lf 8523341871)) (node (lf 132506789404901) (lf 7969714097152671875092) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 9298140896832749518900) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 999900282412793878) (lf 8523735143) (lf 8523735143))) (node (node (lf 12147925139) (lf 1026919680147488820) (lf 12147925139) (lf 12147925139)) (node (lf 12282405043) (lf 13690896460) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 6936615359831718608908) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 7010510433512864399392) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214813711) (lf 112156629106695) (lf 2214813711) (lf 2214813711)) (node (lf 9076626847213796245654) (lf 131948912214094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 84671925010446) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089201) (lf 7674728330355460833316) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1613957) (lf 3490125) (lf 999917877149237308) (lf 1613957)) (node (lf 15637815465) (lf 125356003328046) (lf 15637815465) (lf 15637815465)) (node (lf 14161584323) (lf 1022408384944848918) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 7674692292762348781588) (lf 909387) (lf 909387))) (node (node (lf 5301739535) (lf 3375485) (lf 5301739535) (lf 5301739535)) (node (lf 97318524510351) (lf 119858981978166) (lf 97318524510351) (lf 97318524510351)) (node (lf 981896882577490058) (lf 1022421581366280248) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13577312605488510992432) (lf 999906879482658838) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410071) (lf 102263641767994) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 16912449614) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 7010501415318493364236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 999902482107170848) (lf 2023639) (lf 2023639))) (node (node (lf 1335331) (lf 125353386082400) (lf 1335331) (lf 1335331)) (node (lf 12416622761) (lf 131948912312404) (lf 12416622761) (lf 12416622761)) (node (lf 193520556703776) (lf 7010510423617259749390) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453)))) (node (node (node (lf 335889) (lf 3490135) (lf 1044957172092174398) (lf 335889)) (node (lf 6862972516324592599178) (lf 963865984212058158) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412634141899923931268) (lf 15234973722) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859755) (lf 7010456384819777716246) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 783720902222528556) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 9372026953419035902006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936861435992506508) (lf 936853182742134846) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958563) (lf 87971265249306) (lf 958563) (lf 958563))) (node (node (lf 14563942553) (lf 1106004) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631447) (lf 7674701295563557027852) (lf 122609976631447) (lf 122609976631447)) (node (lf 1777849) (lf 114359947362336) (lf 1777849) (lf 1777849))) (node (node (lf 99517145063587) (lf 1144039658604183652) (lf 99517145063587) (lf 99517145063587)) (node (lf 9224227824150620029098) (lf 9372081028500401651824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076771388835266596) (lf 103363622961166) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227941) (lf 7305757426680649449520) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646761) (lf 3490145) (lf 999917877820325958) (lf 1646761)) (node (lf 103915728511147) (lf 119858847760436) (lf 103915728511147) (lf 103915728511147)) (node (lf 1646665) (lf 1022408385884373028) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 8560009908611962896406) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 11678031918) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849681) (lf 9298077849736501100602) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418185) (lf 972891875365814352) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 107762474844186) (lf 2023651) (lf 2023651))) (node (node (lf 10805797005) (lf 15435874309) (lf 10805797005) (lf 10805797005)) (node (lf 101717107957911) (lf 131956831289446) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 6124994650483552600078) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436585663037500) (lf 999895885305741348) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88858040197222780681601030) (lf 112161729380396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16980091067) (lf 1044959917515800588) (lf 16980091067) (lf 16980091067)) (node (lf 128108608413863) (lf 999917874062229518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 14899609648) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 999902483717783608) (lf 155655)) (node (lf 100617059360931) (lf 11543511084) (lf 100617059360931) (lf 100617059360931)) (node (lf 1135011022429913260) (lf 1022408384407977998) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9076870067985174806694) (lf 6789077440436839301140) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 2885787659) (lf 3457381) (lf 8560262142076933308496) (lf 2885787659)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416069) (lf 1022424878559035428) (lf 5436416069) (lf 5436416069)) (node (lf 15906676941) (lf 6936723451720333836310) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 981880385204600878) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1135009369000886330) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298454544) (lf 124809469624400) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056371) (lf 14899429402) (lf 2056371) (lf 2056371))) (node (node (lf 10805747853) (lf 16107044871) (lf 10805747853) (lf 10805747853)) (node (lf 135802102669463) (lf 139654889193596) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384921) (lf 7305586271203111387150) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902529086) (lf 8560118002699601379364) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3244351) (lf 7969849227131725791292) (lf 1335443)) (node (lf 3825606697) (lf 810743595673223214) (lf 3825606697) (lf 3825606697)) (node (lf 140200551833775) (lf 1022420479438716948) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241481) (lf 7674584206371291693076) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 9371981916323250487348) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 15235072038) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449731119) (lf 103364159832086) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517546404981246148614) (lf 1144013270325116980) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282388643) (lf 126457528238156) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 6051198665889813790732) (lf 14430134467) (lf 14430134467)) (node (lf 16980549813) (lf 7010555469509138186272) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812127759) (lf 126452897726542) (lf 1812127759) (lf 1812127759)) (node (lf 31339772813337) (lf 119853210615886) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020317460381850) (lf 7010483402019495477262) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3514795) (lf 999913477492047908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3490127) (lf 999906882167013438) (lf 581639)) (node (lf 3959791659) (lf 918829986730311726) (lf 3959791659) (lf 3959791659)) (node (lf 1613893) (lf 1022425977131155478) (lf 1613893) (lf 1613893)) (node (lf 109412288176133264657432618) (lf 104463537258516) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 95667109314694) (lf 3506557) (lf 95667109314694) (lf 95667109314694)) (node (lf 131403519221903) (lf 138550679928886) (lf 131403519221903) (lf 131403519221903)) (node (lf 12248998395249496195084) (lf 15235219512) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194289) (lf 999913476552523798) (lf 16175194289) (lf 16175194289))) (node (node (lf 3825475609) (lf 13690830853) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 15301640276) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788950) (lf 6936768482219049484300) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 8560145022098342395936) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 131948912312327) (lf 11476983971) (lf 11476983971)) (node (lf 94905178124558541550665770) (lf 8486529212276024311894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 811075) (lf 6936768483318561112078) (lf 811075) (lf 811075)) (node (lf 3293461) (lf 999903582021468198) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3359067) (lf 114362363281476) (lf 1384583)) (node (lf 24741897609229) (lf 819754093865517108) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687948871) (lf 1022413883174158368) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 999883789738131478) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 837764097751072812) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (node (lf 44535523106831) (lf 1022425980218163268) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 96767358402586) (lf 974899) (lf 974899))) (node (node (lf 6107389979) (lf 14630469637) (lf 6107389979) (lf 6107389979)) (node (lf 34638441930791) (lf 138553095848026) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 114358605185036) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007707) (lf 14899478560) (lf 1007707) (lf 1007707))) (node (node (lf 125906229469349) (lf 1144052852273938439) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 1022405085738827788) (lf 1548349) (lf 1548349)) (node (lf 9003074085041039229124) (lf 104463134605326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 104465416306736) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 999903583229427768) (lf 286739)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705591) (lf 1022421578547707918) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498665) (lf 7969669061156398088212) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 11476770955) (lf 3539303) (lf 127557845188696) (lf 11476770955)) (node (lf 130304007577741) (lf 1026919677798498356) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047094345) (lf 1022435873675477028) (lf 7047094345) (lf 7047094345)) (node (lf 15906480301) (lf 6936768487716607623190) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 12080021509) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8412697184591615311930) (lf 3691421747) (lf 3691421747)) (node (lf 131955422757064) (lf 138003609223256) (lf 131955422757064) (lf 131955422757064)) (node (lf 9224480056518695862450) (lf 6789140497428692369440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 846764701211852940) (lf 16912449543) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105015642742935) (lf 1026932871938080844) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558312547387064394) (lf 8559964868217642598414) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17114783967) (lf 103365099356196) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 106501) (lf 3342661) (lf 107764756545596) (lf 106501)) (node (lf 11879653543) (lf 102266258800686) (lf 11879653543) (lf 11879653543)) (node (lf 139650796044462) (lf 1022431474555158548) (lf 139650796044462) (lf 139650796044462)) (node (lf 8855486620552901755048) (lf 6936768486617095995412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13758472331) (lf 3424627) (lf 13758472331) (lf 13758472331)) (node (lf 26941189316623) (lf 837769591484006454) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 1022420481317765168) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 7969849206241004863510) (lf 17114718439) (lf 17114718439))) (node (node (lf 963853893275631750) (lf 12214255623) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6863008549520194945170) (lf 688206) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 6493974566855176880140) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800663) (lf 6936804522011184791584) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288063580436119566) (lf 139646433083399) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1405154423445192728) (lf 131948912312398) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14967062742) (lf 999887087736193038) (lf 14967062742) (lf 14967062742)) (node (lf 3211529) (lf 6789194543922755797030) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3424597) (lf 114361960628286) (lf 1630343)) (node (lf 12550774955) (lf 1026916379263615022) (lf 12550774955) (lf 12550774955)) (node (lf 55531042086981) (lf 138003608682518) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 114359142055956) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3408255) (lf 3288473615) (lf 3288473615)) (node (lf 105015105872015) (lf 1135007169977630774) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124497688531337228) (lf 1022424880169648188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175177905) (lf 14899396630) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 638981) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 17046683732) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 7969786150348663422988) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023641) (lf 8560172043696106668064) (lf 2023641) (lf 2023641))) (node (node (lf 1351717) (lf 139646433230853) (lf 1351717) (lf 1351717)) (node (lf 94905178124557991190806554) (lf 1080983764853325914) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 999895883829346318) (lf 1859747) (lf 1859747)) (node (lf 3490079) (lf 999917875672842278) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384581) (lf 3490139) (lf 8560262135479863541828) (lf 1384581)) (node (lf 33538124849165) (lf 102266661453876) (lf 33538124849165) (lf 33538124849165)) (node (lf 127008023060679) (lf 1022424878290599968) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584194605) (lf 6936696430122569564182) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 94567060324396) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 126456320278586) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12322920480632667160590) (lf 1044959921273897028) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 111830139851395718072385586) (lf 103364428267546) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12550627467) (lf 1089632) (lf 12550627467) (lf 12550627467)) (node (lf 34638307581975) (lf 16107044960) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 5534689832924518449166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056411) (lf 6789194542823244169252) (lf 2056411) (lf 2056411))) (node (node (lf 8412526037914533249156) (lf 98967589650476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810925) (lf 1022420478901846028) (lf 68723570810925) (lf 68723570810925)) (node (lf 9003074083391570215076) (lf 8560172033800502018062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 7969885249331675054128) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 114361557975096) (lf 1335429)) (node (lf 1384489) (lf 8855355984270085161004) (lf 1384489) (lf 1384489)) (node (lf 4228309039) (lf 1022435872199081998) (lf 4228309039) (lf 4228309039)) (node (lf 13282128667113555558440) (lf 6789122476433113088020) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3359083) (lf 13624270987) (lf 13624270987)) (node (lf 130304812884109) (lf 1026919677798547508) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 1022418281623388198) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 999895884366217238) (lf 8523751535) (lf 8523751535))) (node (node (lf 10182981044251920580612) (lf 918833289090400308) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959873587) (lf 9372026955618059157562) (lf 3959873587) (lf 3959873587)) (node (lf 131955422724240) (lf 15571116136) (lf 131955422724240) (lf 131955422724240)) (node (lf 8389566517) (lf 90170691190816) (lf 8389566517) (lf 8389566517))) (node (node (lf 103364428988556) (lf 17046683655) (lf 103364428988556) (lf 103364428988556)) (node (lf 7010591510958326464662) (lf 9298185946023162839116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388194831515674) (lf 7231817309306648477710) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114587327) (lf 7969849213937586257956) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 1155205) (lf 3342663) (lf 114361826410556) (lf 1155205)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 4765294659) (lf 1022401787874983958) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 101165002326036) (lf 892971) (lf 892971))) (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 91277957943850287122169870) (lf 12214452278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 15235153968) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913457) (lf 7674728322658879438870) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 15301640270) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623812) (lf 87970325725196) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986667575) (lf 999900283083882528) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509830161) (lf 139646903238740) (lf 6509830161) (lf 6509830161)) (node (lf 12416639157) (lf 1144040757645852750) (lf 12416639157) (lf 12416639157)) (node (lf 53332287299617) (lf 7674584203072756809742) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326217) (lf 8560081975002093977638) (lf 3326217) (lf 3326217)))) (node (node (node (lf 598023) (lf 3408215) (lf 999917877283455038) (lf 598023)) (node (lf 11745452171) (lf 963865983540953134) (lf 11745452171) (lf 11745452171)) (node (lf 125907840311491) (lf 1022418280818081818) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3539327) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 9298122883533751631926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 12617277500) (lf 114912724033677) (lf 114912724033677)) (node (lf 16174948529) (lf 7010483408616565243930) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393365) (lf 688133) (lf 12416393365) (lf 12416393365)) (node (lf 103915996881045) (lf 126458199326806) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 7010609501709550452748) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007225) (lf 999907979665391648) (lf 2007225) (lf 2007225))) (node (node (lf 88253503491431971867082756) (lf 1035953267547095140) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911276699) (lf 1144046255204073568) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076773038304280644) (lf 999900281875922958) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277089) (lf 101166881374256) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646737) (lf 3408225) (lf 999913479773749318) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 12080234548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 15235022880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501005) (lf 7969714098252183502870) (lf 8389501005) (lf 8389501005))) (node (node (lf 1543675923) (lf 1144008872278605868) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 918836583800078394) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750412361) (lf 124809469542470) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007251) (lf 104463939911706) (lf 2007251) (lf 2007251))) (node (node (lf 120409073868939) (lf 15301910628) (lf 120409073868939) (lf 120409073868939)) (node (lf 93696104730988573316399126) (lf 131956697071716) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 999880490666328078) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756220) (lf 7674638258362913259556) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 30239724216359) (lf 102266124582956) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021045) (lf 1022431474018287628) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 999913476015652878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 999913478297354288) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 127555697705016) (lf 1597575)) (node (lf 7046766631) (lf 1144008871808450604) (lf 7046766631) (lf 7046766631)) (node (lf 11732696719070832541742) (lf 1022401787740766228) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15638257893) (lf 87970862596116) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1080962874132398132) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (node (lf 7449927759) (lf 8560117995003019984918) (lf 7449927759) (lf 7449927759))) (node (node (lf 12147957909) (lf 1035926879402246196) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 117661435084876) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 7010402336126691033100) (lf 6107603027) (lf 6107603027)) (node (lf 2072821) (lf 7674593220167616217120) (lf 2072821) (lf 2072821))) (node (node (lf 4228128795) (lf 112159246516300) (lf 4228128795) (lf 4228128795)) (node (lf 9076653869361651826838) (lf 139646433132622) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 999883789201260558) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072817) (lf 107763145932836) (lf 2072817) (lf 2072817)))) (node (node (node (lf 1105927) (lf 3359055) (lf 14899707964) (lf 1105927)) (node (lf 15637881001) (lf 126455514972206) (lf 15637881001) (lf 15637881001)) (node (lf 13624729795) (lf 1022418280549646358) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 7969840197942238478356) (lf 909355) (lf 909355))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 105015240155303) (lf 12214599734) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 1022424879901212728) (lf 1679437) (lf 1679437)) (node (lf 111225344864161882050265136) (lf 7674737329858134196246) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5972893719) (lf 1026922978548154426) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593222676) (lf 17046683726) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486509076) (lf 7674584201973245181964) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023607) (lf 7674701306558673305632) (lf 2023607) (lf 2023607))) (node (node (lf 2617548835) (lf 126450683084807) (lf 2617548835) (lf 2617548835)) (node (lf 12416622745) (lf 139646433230932) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401054597152) (lf 7305658328797149446158) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3326221) (lf 7010609516003201613862) (lf 3326221) (lf 3326221)))) (node (node (node (lf 598033) (lf 3211609) (lf 7674737355146901635140) (lf 598033)) (node (lf 1417261) (lf 1035923578652721198) (lf 1417261) (lf 1417261)) (node (lf 1026930679425286276) (lf 138003608715290) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056395) (lf 7231817313704694988822) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 810742499852582956) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 9372080996614564446262) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 1022431477373730878) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 999887088541499418) (lf 958547) (lf 958547))) (node (node (lf 14564139161) (lf 14362001413) (lf 14564139161) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 14630518874) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 999903580276637708) (lf 118211661586583) (lf 118211661586583)) (node (lf 15638143161) (lf 999913477223612448) (lf 15638143161) (lf 15638143161))) (node (node (lf 99517413499043) (lf 1144040757645852679) (lf 99517413499043) (lf 99517413499043)) (node (lf 9224227824150620029082) (lf 1022395190134030348) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 130307766132933) (lf 999902480899211278) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260709) (lf 7674692308155511570480) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 8560262136579375169606) (lf 7379454317793767374980)) (node (lf 103915460059301) (lf 12080382004) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1022413883442593828) (lf 4899528773) (lf 4899528773)) (node (lf 16980517101) (lf 6936714444521079078934) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403094675) (lf 11677319175) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833321) (lf 963872580610670650) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 1022435876628267088) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 999907979262738458) (lf 2023635) (lf 2023635))) (node (node (lf 12684894363) (lf 15436128358) (lf 12684894363) (lf 12684894363)) (node (lf 105015777091751) (lf 138553901154406) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 6493929531958414721038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16980484285) (lf 8560081973902582349860) (lf 16980484285) (lf 16980484285))) (node (node (lf 88859811084653856798556166) (lf 11543363628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058221) (lf 1022399588314824718) (lf 12685058221) (lf 12685058221)) (node (lf 131407143297191) (lf 14899331086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326257) (lf 127555160834096) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286727) (lf 3473719) (lf 8560136028093227171896) (lf 286727)) (node (lf 127005338427555) (lf 125355869110316) (lf 127005338427555) (lf 127005338427555)) (node (lf 1564735) (lf 1022413881966198798) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 6936651393026784149524) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3506533) (lf 14899871824) (lf 5033271307)) (node (lf 130304007577765) (lf 139650057355316) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973286981) (lf 1022425978070679588) (lf 5973286981) (lf 5973286981)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 95666572099630) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026295952) (lf 1144016568389845050) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 101553901350691461164236816) (lf 1044959922079203408) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1859795) (lf 127553684439066) (lf 1859795) (lf 1859795))) (node (node (lf 12684894357) (lf 16107233392) (lf 12684894357) (lf 12684894357)) (node (lf 105015642841255) (lf 112156629123148) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311374549144) (lf 7674521152677973508110) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141374) (lf 7010609514903689986084) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597587) (lf 3350935) (lf 104466221613116) (lf 1597587)) (node (lf 7046832169) (lf 810743596881182766) (lf 7046832169) (lf 7046832169)) (node (lf 105015844192430) (lf 1022421578950361108) (lf 105015844192430) (lf 105015844192430)) (node (lf 15638241449) (lf 90169885884436) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887797121270329483268) (lf 3482023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637904994347) (lf 9372026952319524274228) (lf 34637904994347) (lf 34637904994347)) (node (lf 1663051) (lf 122056931565606) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 999902481436082198) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782161559) (lf 1144013270459334708) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7231790286609372577804) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 7674638256163890004000) (lf 16443547829) (lf 16443547829))) (node (node (lf 4228079639) (lf 138547525812302) (lf 4228079639) (lf 4228079639)) (node (lf 11511025036863824265240) (lf 1080983764853276750) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956382669815962) (lf 7674566188674247294990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 999917875538624548) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3244369) (lf 108864402407486) (lf 1171591)) (node (lf 3959808043) (lf 918829987938271278) (lf 3959808043) (lf 3959808043)) (node (lf 55531042021443) (lf 1022431474689376278) (lf 55531042021443) (lf 55531042021443)) (node (lf 1958125) (lf 999903580813508628) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3539325) (lf 1187857) (lf 1187857)) (node (lf 105015105904807) (lf 139650191573046) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827885064449117683724) (lf 124809469427768) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507191877809) (lf 8560226081394077073430) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972959257) (lf 13691297868) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995733) (lf 15435874388) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419007622332438) (lf 7010555458514021908492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16577781943) (lf 7674728328156437577760) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 131950455947360) (lf 12013854883) (lf 12013854883)) (node (lf 94905178124558541550665754) (lf 9298185951520720978006) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876195) (lf 7010555459613533536270) (lf 1876195) (lf 1876195)) (node (lf 3162391) (lf 999906880556400678) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1646727) (lf 3391835) (lf 999913479639531588) (lf 1646727)) (node (lf 33538393350181) (lf 7896026217641687826484) (lf 33538393350181) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 1022418281220735008) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194661) (lf 6125039690877872898070) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 11543085061) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 119859250413626) (lf 62125695672337) (lf 62125695672337)) (node (lf 12322920481182758551622) (lf 1022431477776384068) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811091) (lf 999895884634652698) (lf 811091) (lf 811091))) (node (node (lf 50031738707979) (lf 14630821978) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930775) (lf 139652607492186) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 999913475881435148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007675) (lf 127554087092256) (lf 1007675) (lf 1007675))) (node (node (lf 125906229502117) (lf 95669054717996) (lf 125906229502117) (lf 125906229502117)) (node (lf 33539064504365) (lf 1022407284762116108) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 999903580410855438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 999903582692556848) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 139649520484396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4228341807) (lf 1022425976594284558) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243913) (lf 999881590580625428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3178857) (lf 1044957173837004888) (lf 13624254603)) (node (lf 103915460010125) (lf 1080962874132250676) (lf 103915460010125) (lf 103915460010125)) (node (lf 7047159881) (lf 15235055652) (lf 7047159881) (lf 7047159881)) (node (lf 9298240007367613317292) (lf 7010555464011580047382) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 9371927876426256826426) (lf 3959857203) (lf 3959857203)) (node (lf 114912656949392) (lf 1044959922616074328) (lf 114912656949392) (lf 114912656949392)) (node (lf 2007157) (lf 6936714450018637217824) (lf 2007157) (lf 2007157))) (node (node (lf 87971266199692) (lf 16912539772) (lf 87971266199692) (lf 87971266199692)) (node (lf 135802505322663) (lf 1144026463994544204) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558312547387064346) (lf 5903651735997144842254) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17114783935) (lf 999902482375606308) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 172037) (lf 3162439) (lf 999906882032795708) (lf 172037)) (node (lf 12416524455) (lf 112161863598126) (lf 12416524455) (lf 12416524455)) (node (lf 139650796011694) (lf 1022435872601735188) (lf 139650796011694) (lf 139650796011694)) (node (lf 909421) (lf 7010555462912068419604) (lf 909421) (lf 909421))) (node (node (lf 112711552835723) (lf 3506547) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637904994319) (lf 837769591886659638) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107521035) (lf 1022424879364341808) (lf 6107521035) (lf 6107521035)) (node (lf 16040911023) (lf 104463671476246) (lf 16040911023) (lf 16040911023))) (node (node (lf 7896026202252887867526) (lf 100064618463286) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 7305631306099873546252) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 7010591498306157215776) (lf 8523800631) (lf 8523800631))) (node (node (lf 1288063580033433614) (lf 9060483156) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1405154423310975000) (lf 138546787385422) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 139652943790294) (lf 8560009904213916385294) (lf 139652943790294) (lf 139652943790294)) (node (lf 3227913) (lf 6936768496512700645414) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139271) (lf 3473749) (lf 999913479236878398) (lf 139271)) (node (lf 11611234443) (lf 1035923578652573742) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1044959918186889238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 999913476418306068) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3441023) (lf 5435957263) (lf 5435957263)) (node (lf 131404458746023) (lf 963870381587464246) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 1022425979681292348) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145169) (lf 1044957169407819798) (lf 16175145169) (lf 16175145169))) (node (node (lf 12416393367) (lf 1089614) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 119861129461846) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881991) (lf 96766418878476) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023609) (lf 7674737335355692335136) (lf 2023609) (lf 2023609))) (node (node (lf 29140078338083) (lf 139646903238752) (lf 29140078338083) (lf 29140078338083)) (node (lf 105016045559987) (lf 1080989262411497568) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 8560081961807954444302) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 14899527718) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646725) (lf 3539291) (lf 14899773508) (lf 1646725)) (node (lf 59926403915789) (lf 8855274923874838855732) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044291) (lf 1022425977802244128) (lf 127008023044291) (lf 127008023044291)) (node (lf 8389501029) (lf 7010483406417541988374) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 94567060373548) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 131953878499386) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1712209) (lf 1022431477910601798) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 999902481704517658) (lf 2023669) (lf 2023669))) (node (node (lf 14698111115) (lf 786439) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 16912449632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 6493920524759159963662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056379) (lf 6936768495413189017636) (lf 2056379) (lf 2056379))) (node (node (lf 8412526040113556504708) (lf 7527082324569524437036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1423171021246464044) (lf 1022421578413490188) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892455) (lf 108861181181966) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 108863462883376) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 999913478834225208) (lf 1138823)) (node (lf 2751782949) (lf 94564443078700) (lf 2751782949) (lf 2751782949)) (node (lf 69823216672815) (lf 9530269710) (lf 69823216672815) (lf 69823216672815)) (node (lf 13282160193960348811304) (lf 6936696429023057936404) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476885643) (lf 3391851) (lf 11476885643) (lf 11476885643)) (node (lf 6936768500368374268044) (lf 1144013269855010868) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 1022420480646676518) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 7010591492808599076886) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840614172431630340) (lf 98965106835508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405347) (lf 9372080998813587701818) (lf 3691405347) (lf 3691405347)) (node (lf 1080978823225868432) (lf 5903597691702104670220) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7852564565) (lf 999889287967440928) (lf 7852564565) (lf 7852564565))) (node (node (lf 103364831641740) (lf 17046757502) (lf 103364831641740) (lf 103364831641740)) (node (lf 9076653869361651925158) (lf 9372026965513663807564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 7674539167076483022862) (lf 122610245066955) (lf 122610245066955)) (node (lf 9408965512754617893054) (lf 104464611000356) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1220741) (lf 3375437) (lf 999913479102660668) (lf 1220741)) (node (lf 15637749925) (lf 119858445107246) (lf 15637749925) (lf 15637749925)) (node (lf 13356277955) (lf 1022405086409916438) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 8560117993903508357140) (lf 909411) (lf 909411))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 12214501430) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698504387) (lf 1044959919931719728) (lf 14698504387) (lf 14698504387)) (node (lf 62129454063665) (lf 7969876227838769135638) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677910037) (lf 12483354682) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 15435874382) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544182333624451366932) (lf 999887087601975308) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2089207) (lf 7010609512704666730528) (lf 2089207) (lf 2089207))) (node (node (lf 1297089471455625232) (lf 1144034160575987719) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12416639145) (lf 1144046255204073550) (lf 12416639145) (lf 12416639145)) (node (lf 193520556769360) (lf 999889286759481358) (lf 193520556769360) (lf 193520556769360)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598021) (lf 3424599) (lf 14899724350) (lf 598021)) (node (lf 12550758563) (lf 1035923578652622894) (lf 12550758563) (lf 12550758563)) (node (lf 125907840344261) (lf 1022420479841370138) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958059) (lf 6493947550754970746902) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 1105925) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 1080963973644025910) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 15235252284) (lf 130305886822541) (lf 130305886822541)) (node (lf 8892402629997261095088) (lf 7674566195271317061658) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14563877013) (lf 1089620) (lf 14563877013) (lf 14563877013)) (node (lf 6936804533563976614036) (lf 131955757547606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 7969840193544191967244) (lf 119311441649815) (lf 119311441649815)) (node (lf 1908953) (lf 8560181050895361425440) (lf 1908953) (lf 1908953))) (node (node (lf 88255274378863047984037892) (lf 1035953267681312868) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911211163) (lf 9298194966416557129828) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304280612) (lf 7010609502809062080526) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 8560118009296671146032) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1384601) (lf 3440993) (lf 8560226107782356140102) (lf 1384601)) (node (lf 90673421238059478307602444) (lf 12080283700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789254) (lf 138003608764448) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8389500973) (lf 87970996813846) (lf 8389500973) (lf 8389500973))) (node (node (lf 1812111379) (lf 819750798618968110) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 918836585008037946) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192783) (lf 138003609075782) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007219) (lf 999903581216161818) (lf 2007219) (lf 2007219))) (node (node (lf 981886983751221386) (lf 15301640199) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091763) (lf 138553766936676) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348761) (lf 5682272792713718054926) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065690684) (lf 7969786163542802956324) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 30239724199971) (lf 837764093925867564) (lf 30239724199971) (lf 30239724199971)) (node (lf 12685107373) (lf 1022435872064864268) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 8560226076996030562318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 118759067680816) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 7231979464182001549372) (lf 1204363)) (node (lf 3288670245) (lf 1080958476085887020) (lf 3288670245) (lf 3288670245)) (node (lf 105015911309487) (lf 1022405086275698708) (lf 105015911309487) (lf 105015911309487)) (node (lf 16175145191) (lf 999887088138846228) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652990688889487364) (lf 3375473) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 1144013269855109172) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564335817) (lf 936839988602601510) (lf 14564335817) (lf 14564335817)) (node (lf 7449927727) (lf 7010609507207108591638) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 1080962874132037639) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 999890387479085088) (lf 2007269) (lf 2007269))) (node (node (lf 2214780943) (lf 1144026464464650316) (lf 2214780943) (lf 2214780943)) (node (lf 9076653868811560468630) (lf 1026938369496236110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868874) (lf 8559982882616152113166) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17047716080) (lf 108862657576996) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 122887) (lf 3408207) (lf 1044957171957956668) (lf 122887)) (node (lf 8560118009301034123428) (lf 131953073193006) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14161600707) (lf 1022420479572934678) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 103364025614356) (lf 811083) (lf 811083))) (node (node (lf 783705509597364358) (lf 3416479) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524477583) (lf 125356540198966) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 1022425979412856888) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577312605488510795824) (lf 7969885235038023893014) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 1080966174076698682) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447603) (lf 14362001492) (lf 103916265447603) (lf 103916265447603)) (node (lf 1761367) (lf 7969732107153134878732) (lf 1761367) (lf 1761367)) (node (lf 17114783975) (lf 7969849211738563002400) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 126452897726560) (lf 11208532131) (lf 11208532131)) (node (lf 833265998702641304) (lf 1144040757645852756) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859683) (lf 7674593210272011567118) (lf 1859683) (lf 1859683)) (node (lf 3195157) (lf 999902482509824038) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79791760605869320014184452) (lf 3227993) (lf 108864805060676) (lf 79791760605869320014184452)) (node (lf 26941055131685) (lf 1080959575597514798) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026932878448541828) (lf 1044959918455324698) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056363) (lf 7674539171474529533974) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 810742499986800684) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 112162668904506) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697804) (lf 15235268670) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958515) (lf 6936714446720102334490) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 14362386518) (lf 1269787) (lf 1269787)) (node (lf 9002857884217955877012) (lf 125358956118106) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 7674728317161321299980) (lf 122609976533143) (lf 122609976533143)) (node (lf 1108019664322756792) (lf 8560226086891635212320) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 125905692565667) (lf 1135039056419192944) (lf 125905692565667) (lf 125905692565667)) (node (lf 9224227824150619963546) (lf 1022398488668962828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 7231979438893234110478) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309861) (lf 7969840213335401267248) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3375461) (lf 14899789894) (lf 1138699)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436416071) (lf 1022418281489170468) (lf 5436416071) (lf 5436416071)) (node (lf 16175177933) (lf 7674584207470803320854) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013707411) (lf 11678048302) (lf 12013707411) (lf 12013707411)) (node (lf 132503030833297) (lf 981886979388588090) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 13959454800) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023603) (lf 114359544709146) (lf 2023603) (lf 2023603))) (node (node (lf 10403094669) (lf 15436144742) (lf 10403094669) (lf 10403094669)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438467608) (lf 6789077437138304417806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139548161054703804) (lf 6936804524210208047140) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811120682653817520134) (lf 11543412780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139100905971885) (lf 1022401787338113038) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394310) (lf 127552879132686) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375413) (lf 7674692312553558081592) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3522871) (lf 7674701319752812838968) (lf 548871)) (node (lf 127005875364007) (lf 126455380754476) (lf 127005875364007) (lf 127005875364007)) (node (lf 34638576148527) (lf 1022418280012775438) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454243941) (lf 7010438369321756573716) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3424615) (lf 127557308317776) (lf 9597722763)) (node (lf 103915728511117) (lf 8043699249423435006004) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 936838889090973732) (lf 7047028805) (lf 7047028805)) (node (lf 16980484301) (lf 7674593214670058078230) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 819754097288069172) (lf 12013756563) (lf 12013756563)) (node (lf 1080961228892078224) (lf 963872580610719802) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178579145) (lf 15235481688) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859763) (lf 1044957169676255258) (lf 1859763) (lf 1859763))) (node (node (lf 12684894349) (lf 16912449541) (lf 12684894349) (lf 12684894349)) (node (lf 105015642841239) (lf 1026932871938031692) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 82472901722126) (lf 1794139) (lf 1794139)) (node (lf 1720444884832075838) (lf 7674692301558441803812) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1597603) (lf 3547567) (lf 999903583497863228) (lf 1597603)) (node (lf 7046897705) (lf 100067235512366) (lf 7046897705) (lf 7046897705)) (node (lf 1144019321196298414) (lf 1022424877485293588) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16175145161) (lf 8560027921910960783380) (lf 16175145161) (lf 16175145161))) (node (node (lf 95117487743115) (lf 3359091) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189349391) (lf 9372080995515052818484) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 138003608813606) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 7231979443291280621590) (lf 17114734831) (lf 17114734831))) (node (node (lf 118209782145171) (lf 837769595174993974) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 138552156323916) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 7010438364923710062604) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 96767761055776) (lf 2023543) (lf 2023543))) (node (node (lf 4228079631) (lf 139646433083397) (lf 4228079631) (lf 4228079631)) (node (lf 1405154423445291048) (lf 125351037239374) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 140202699612375) (lf 7969714093854136991758) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 14899511332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3342673) (lf 999907981678657598) (lf 1237127)) (node (lf 11745468587) (lf 95663149400110) (lf 11745468587) (lf 11745468587)) (node (lf 46734412161093) (lf 972859989528608790) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941731) (lf 999906879348441108) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3359103) (lf 1140973581) (lf 1140973581)) (node (lf 96218744414351) (lf 963870381587415094) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124497688531386380) (lf 1044959920468590648) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16175177961) (lf 118757322850326) (lf 16175177961) (lf 16175177961))) (node (node (lf 5973155865) (lf 13690830855) (lf 5973155865) (lf 5973155865)) (node (lf 99517816152213) (lf 16107044948) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 7231916387398939181068) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 107762877497376) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013887651) (lf 138546787385351) (lf 12013887651) (lf 12013887651)) (node (lf 94905178124558541550600218) (lf 9298194958719975735382) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892579) (lf 7674638246268285353998) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 999907980068044838) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187973) (lf 3440987) (lf 8560226106682844512324) (lf 1187973)) (node (lf 26941055082509) (lf 8486322028001467220020) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 1022420480244023328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 6493974572352735019030) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 11543814188) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 12483035194) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364581849158054887438) (lf 1022435875822960708) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811059) (lf 999900282681229338) (lf 811059) (lf 811059))) (node (node (lf 12550627475) (lf 14630469639) (lf 12550627475) (lf 12550627475)) (node (lf 65425170178103) (lf 15301640288) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571222) (lf 999917873928011788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072827) (lf 1044957170078908448) (lf 2072827) (lf 2072827))) (node (node (lf 6641602578041397330052) (lf 783720898799976492) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570860085) (lf 1022408384273760268) (lf 68723570860085) (lf 68723570860085)) (node (lf 8707908163813707907236) (lf 107761669537806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457325) (lf 8560145030894435418160) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 7674737348549831868472) (lf 1138821)) (node (lf 8486322024707362447494) (lf 918828887218683948) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823216705583) (lf 936826794463068174) (lf 69823216705583) (lf 69823216705583)) (node (lf 62129454227529) (lf 6051252713483388846100) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10403045515) (lf 3211625) (lf 15571075176) (lf 10403045515)) (node (lf 130304812884133) (lf 1135006070466002996) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512069) (lf 1044959919126413348) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 12080021511) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 1026922976333529146) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823225868432) (lf 1859806) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389566565) (lf 7305649331493499338784) (lf 8389566565) (lf 8389566565))) (node (node (lf 103364831690900) (lf 17046683653) (lf 103364831690900) (lf 103364831690900)) (node (lf 135802505322647) (lf 9298140910026889052236) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558312547386998810) (lf 6493947546356924235790) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17114718431) (lf 8560136017098110894116) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 303109) (lf 3227975) (lf 108864268189756) (lf 303109)) (node (lf 15637749927) (lf 11677581358) (lf 15637749927) (lf 15637749927)) (node (lf 1144019321196298414) (lf 15234924564) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 893027) (lf 7674674278363839266836) (lf 893027) (lf 893027))) (node (node (lf 11611021453) (lf 3539315) (lf 11611021453) (lf 11611021453)) (node (lf 34637770711055) (lf 8043618185729653817398) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980291) (lf 1022425978875985968) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 999903580947726358) (lf 17114718383) (lf 17114718383))) (node (node (lf 963870386017198214) (lf 12482723845) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 33538930286629) (lf 14630469710) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 7674566187574735667212) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 7969822190140798730272) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 125353251864660) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 139646433230926) (lf 101717107974313) (lf 101717107974313)) (node (lf 17047478490) (lf 6493992582353198022670) (lf 17047478490) (lf 17047478490)) (node (lf 3260681) (lf 96768163708966) (lf 3260681) (lf 3260681)))) (node (node (node (lf 204807) (lf 3490133) (lf 8560226103384309628990) (lf 204807)) (node (lf 11745452195) (lf 1080959575597367342) (lf 11745452195) (lf 11745452195)) (node (lf 97926681115941660810297348) (lf 1022405086678351898) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 999917874464882708) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3473791) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 1144014369366638646) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 1022431477239513148) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145137) (lf 6493974574551758274586) (lf 16175145137) (lf 16175145137))) (node (node (lf 14563877015) (lf 638983) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025317) (lf 14362083414) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 999895883695128588) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007273) (lf 7969885240535582031904) (lf 2007273) (lf 2007273))) (node (node (lf 55528894308389) (lf 139646433230855) (lf 55528894308389) (lf 55528894308389)) (node (lf 105016045559963) (lf 1080990361923141728) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930430971941) (lf 7010591488410552565774) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211553) (lf 6936804530807277813808) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253521) (lf 3318163) (lf 7969930297422576746566) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 9371783757939645825076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 1022431475360464928) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693645) (lf 7305631311597431685142) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638256168252850316) (lf 1080958476085460999) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11216124826914660876304) (lf 138550948364346) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412365) (lf 1022435875957178438) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 7674701303260138422298) (lf 2056437) (lf 2056437))) (node (node (lf 14698373275) (lf 1106016) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 17046683744) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 7010429358823966933006) (lf 1777753) (lf 1777753)) (node (lf 1711436586065756268) (lf 7010555471708161441828) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8412526040113757855876) (lf 9371756731943835041836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 103916399665325) (lf 1022424876948422668) (lf 103916399665325) (lf 103916399665325)) (node (lf 65427989127239) (lf 999907978457432078) (lf 65427989127239) (lf 65427989127239)) (node (lf 3457327) (lf 999907980739133488) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 999917876880801848) (lf 1204359)) (node (lf 3288670247) (lf 1080958476085739564) (lf 3288670247) (lf 3288670247)) (node (lf 8523341879) (lf 15234875406) (lf 8523341879) (lf 8523341879)) (node (lf 13282160193960214593576) (lf 7674566191972782178324) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624369291) (lf 3457387) (lf 13624369291) (lf 13624369291)) (node (lf 8707709976289488486564) (lf 9298122882434240004148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027399365) (lf 1022421580158320678) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 7674674279463350894614) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182981059645284720644) (lf 98965106884660) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3959840787) (lf 13690847308) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 6493893502061884063756) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 6789149504627947126816) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214813719) (lf 112159246368844) (lf 2214813719) (lf 2214813719)) (node (lf 9076653869361651925142) (lf 9372081008709192351820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 7969687072256372719630) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089213) (lf 999903581887250468) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1351813) (lf 3457357) (lf 118759872987196) (lf 1351813)) (node (lf 12416589993) (lf 11677728814) (lf 12416589993) (lf 12416589993)) (node (lf 13624713411) (lf 1022407285433204758) (lf 13624713411) (lf 13624713411)) (node (lf 1007727) (lf 7010609506107596963860) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 117659958689846) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698504331) (lf 1022420481854636088) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992464) (lf 107762206408726) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214797335) (lf 102263641718842) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 16107044942) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 6493992581253686394892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023655) (lf 103364830920736) (lf 2023655) (lf 2023655))) (node (node (lf 10805772432) (lf 125351037239303) (lf 10805772432) (lf 10805772432)) (node (lf 12416639129) (lf 1144052852273938510) (lf 12416639129) (lf 12416639129)) (node (lf 193520556769312) (lf 6936723447322287325198) (lf 193520556769312) (lf 193520556769312)) (node (lf 3244301) (lf 999900283486535718) (lf 3244301) (lf 3244301)))) (node (node (node (lf 204817) (lf 3473751) (lf 127556100358206) (lf 204817)) (node (lf 12550758539) (lf 1144009971320127534) (lf 12550758539) (lf 12550758539)) (node (lf 918844288368394372) (lf 1022431474957811738) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859787) (lf 6936669408524805292054) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 783720902088310828) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 8486529194683838267446) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062963875027697860) (lf 1044959920737026108) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 974965) (lf 7969714100451206758426) (lf 974965) (lf 974965))) (node (node (lf 12416458905) (lf 688135) (lf 12416458905) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 138552827412566) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 999902480764993548) (lf 135804250415255) (lf 135804250415255)) (node (lf 1908921) (lf 7969930276531855818784) (lf 1908921) (lf 1908921))) (node (node (lf 95119098552483) (lf 1080989263955099748) (lf 95119098552483) (lf 95119098552483)) (node (lf 102816351084699) (lf 9372081023002843512934) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598382910851810972958756) (lf 7674692289463813898254) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3195173) (lf 7010609521500759752752) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1646745) (lf 3473761) (lf 118760544075846) (lf 1646745)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1044959918857977888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315497005) (lf 999887088273063958) (lf 7315497005) (lf 7315497005))) (node (node (lf 5570207763) (lf 837765197128482862) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849705) (lf 8855355991966666555450) (lf 132503030849705) (lf 132503030849705)) (node (lf 53331750412305) (lf 1044959921408114758) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056439) (lf 7969876230037792391194) (lf 2056439) (lf 2056439))) (node (node (lf 10805797013) (lf 15301927012) (lf 10805797013) (lf 10805797013)) (node (lf 101717107957927) (lf 139653278580836) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287332425) (lf 5903633721598635327502) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 96768029491236) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 56628540203047) (lf 8043618180232095678508) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100906021037) (lf 15234859020) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563297027211302) (lf 118756785979406) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 999917876343930928) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335435) (lf 3195197) (lf 7305766440476973973564) (lf 1335435)) (node (lf 3825541157) (lf 8855464070661142249516) (lf 3825541157) (lf 3825541157)) (node (lf 140200551866551) (lf 1022407285298987028) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404873) (lf 8560009907512451268628) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 9371972909123995729972) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 1022431475763118118) (lf 15638077641) (lf 15638077641)) (node (lf 8523735119) (lf 7674692293861860409366) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237015) (lf 1080962875676033076) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 13690994764) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 999877191997177868) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 8560036935707285307424) (lf 2007221) (lf 2007221))) (node (node (lf 4228128791) (lf 9060384846) (lf 4228128791) (lf 4228128791)) (node (lf 1515577) (lf 1080981565829988430) (lf 1515577) (lf 1515577)) (node (lf 1126021967331868826) (lf 6493974567954688507918) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227907) (lf 999907979933827108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 188423) (lf 3440975) (lf 7674728344649111994430) (lf 188423)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 14161633475) (lf 855766399216762902) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 999902481301864468) (lf 811051) (lf 811051))) (node (node (lf 79174434898054) (lf 3441021) (lf 79174434898054) (lf 79174434898054)) (node (lf 105015240155279) (lf 126456051843126) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 936849884207251512) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194345) (lf 108861718052886) (lf 16175194345) (lf 16175194345))) (node (node (lf 3825410069) (lf 1080966174210916410) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 14630469716) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 999889286625263628) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 104464342564896) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 131948912312325) (lf 11476967587) (lf 11476967587)) (node (lf 1531963) (lf 1144046255204073556) (lf 1531963) (lf 1531963)) (node (lf 827491) (lf 91268994875406) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 7674701309857208188966) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3277145) (lf 999907982081310788) (lf 1187975)) (node (lf 33538393350187) (lf 100067638165556) (lf 33538393350187) (lf 33538393350187)) (node (lf 1026932878649892996) (lf 1022407286104293408) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 7969687076654419230742) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 819749699241558060) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 12482887738) (lf 1450033) (lf 1450033)) (node (lf 1062962225558880396) (lf 138003609010238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 999890387076431898) (lf 974947) (lf 974947))) (node (node (lf 6107127827) (lf 14362001415) (lf 6107127827) (lf 6107127827)) (node (lf 9002857885867424645268) (lf 126458467762266) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 8560172032700990390284) (lf 135804653068439) (lf 135804653068439)) (node (lf 1024123) (lf 118757993938976) (lf 1024123) (lf 1024123))) (node (node (lf 125906229436579) (lf 1135039056553410672) (lf 125906229436579) (lf 125906229436579)) (node (lf 9224218816401005428890) (lf 1022399588180606988) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307497435301) (lf 7674701296663068655630) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162407) (lf 103365904662576) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3391845) (lf 118761215164496) (lf 1006739467)) (node (lf 103915460059277) (lf 126455917625396) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 1022420480512458788) (lf 5973286983) (lf 5973286983)) (node (lf 16175177901) (lf 7969732112650693017622) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161191059) (lf 95666571952174) (lf 14161191059) (lf 14161191059)) (node (lf 797232803100295312) (lf 102261024473146) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62128917192721) (lf 15235416144) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056419) (lf 999913476820959258) (lf 2056419) (lf 2056419))) (node (node (lf 12684845205) (lf 16107044869) (lf 12684845205) (lf 12684845205)) (node (lf 135802505339063) (lf 138554572243056) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210304249880) (lf 6936651389728249266190) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2089087) (lf 7674674287159932289060) (lf 2089087) (lf 2089087))) (node (node (lf 96218610196643) (lf 117659287601196) (lf 96218610196643) (lf 96218610196643)) (node (lf 16980091061) (lf 1022405085873045518) (lf 16980091061) (lf 16980091061)) (node (lf 9076870068535266394278) (lf 1044957168870948878) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424565) (lf 7969840217733447778360) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p35975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c32991d8a3fb47242d186610a52149c12691fb849200a28fcc0eb036e01dc28950b187ea42c28fbc17b1e7d47d6194832722fd47ce3b1831302c6432c2c691f1903a209c43651c78e66471a8f7d09123db03a40db4855916621528f5c87b108547a6076807aa3cf209c40e51e5900a22264528888a2931d942059148a3c71d9418984090785231e46388130f071d843c186e3078547860d0904aa3bf21cc2db51dda1ca22e28edc6b905be0b528ecc6fb0f29475e28e858aa3ab1d940b1858ea3a722f443951798eda108435786610b3212dc25a917907c1474645c883b919220ea8a9c5c122a5473e1358d44a39b1ca434c8780a397037c05f5179864e45e28e4c6570e0a168a8e3c12106e5471623185f2a2eb21e48ba51c38eda426c1ef909d064e0ca48c1512ba256017284dc76d0cbe095412b909a901b22c44064895912a22f441e486190c220464378810a38314742a151bf8d261e0244bc8970c8546f635482d4a3031db43848327065246042d251b98eda46e42cf51bb8eda05bc2d0859f0cbe46e638483e08f431e8445d51b789e21af28b2c763095219cc8b247a78f4e46d645c8770a367094433051b1a2fe19828d4c76310f246a48ba5199a33221528d7c76d04a2108435783d90dfa1e528d5c68b235546b612583f5235702cc14d51a990c61e043d386d711721dba8d3c8c910c545d63b1858f0b1a18e48ba47878ec21e1a8d2c8730b71468e34f8786a3431cb43c248798ebe231c46587a70f4222e443291a08f471e8c43c512d80ba44b41d651a18b1e163431886db0edd467e0808130a33b1a4c87751938ae2150a181c67523261e02180c30300e20c022b5c747073915962b586fb0ac9466e35087610e5a10543c15199916623328cbc7610ede1fc48cac7610e521a643c145f78b8217da3bcc6730e221de28c9c7f10ee9464611782290bc9463e2e385cb0415224e3d388930c85463632188b91192224a435c7a310d5459e3b69166a31719cc8c4c761230e1dbc866c8b90f4e218c46390cca30f12ac34f87610dae1b6c3c085110b15461645e8864a30712dc8c0c4b5005145fe25984af005145f63c085118a2221928bdc097087e042401443f787ee1a2414b5179865200a28bbd155119945d63708780a2e717242e58028a2e31cac3c0516f918220de4528836a2db22ec45e889ea2d7428444e51698d16442a8b3c3f90ef9459646587a110ca231c3d388b90ede1b6c2c551638d2645863b08782a2bf1a0c330515d8b8a1c8434085e4a2b7094416c51598b8a1a14885515781660a623f8d139118d1e963d287f0a2ab22cc44350a9a152190a8a9c4630bed454644488a510ad453e0728304a29b190c43488a5112d452e059829ca2930c4c1e151478c66190435e82a709d1451627a82b50c8213a28a1c24506260f2a8a0c5190a811e063b08780a27f162c263913d90c6232441a513b90c644e646488b88fdf22943f751378fde229446751358186030400e806f025544ce10486ad041944c607c811ca25f0eac02e912d901e44ae44d87aea2530c943858105072d449e21a8470a24b00dc11481bd03d50d7e1be83bc86ab0d5437a835ea247012411582bb04111f3e45b87cea24314842cf511f81fe03f4385511d86360f6288dc1290e8e04aa88bc319072d425e3a290969eaf1bf438485628a9f151c2a7870a9e9f445c7a7847d1ead446608485970a55445e23f84891e99445601a815300f5444e0de81e8a21f012c887511187d242d27a5c22b04520a5a7a2cf451e96120c7ae510f887611ba886c1c304b13d1624584871e89442e3b6824b0cc144261bd82bb0849441e11183a49c2b05f40c08e14a20b16643305103848e1a2c880c4b10cc143fe45b87f2a1fb0a1c18350fb8b8e1da439e870aa1f305dc0bd835ca1ef060c0c3835c8faf22dc3eb50f3845243ca87ac157036d43ce02481bd041943c615d80490456083a416c8b5105920561e581ad102a22f43e447778ebe204c40d87a70f4622e4435858d0b1e1b6c31887768357103405d81aaa1df1d8439684170f1143b6876877711721e9c40988a7078618fc37550ed8c5e18cc37583c321d722ac4598816a1d301bc2c248999072190c3d18898a1cf14642b88540a1cb232440950e38ec20c4c39683cb21821e0a870d0c90b6914463d088ca8a17142c0398510a1bf13bc25384c6a13342642d250dda03a354c25f9020a1b713bc2dc50d98ec2103c35082450f0e43041e350b98b7e1c5c33890b8a1af0c6c1ae50d58ae216d2869c5c50bc543463a3870aa19f1dac25885a2a19b1d8434f84ab0f021b842c550cb82c60f2a864d0a110e1431e2298028a18b078403d50c38e2619d41f58770a17b1d8486150b58ec242f43d388b9216a20543d088cb21871e143c386d70c5a1dc285ac3c50dba42d2860c8cb217f22f440a50bd8ec2204c46383c50dc61e1285dc30d078542e60e885d8a16f13bc2da50b5878e18cc3b850b38ec2218c43287a70f4222e4465876f0c5a1e02858c24b07b942be0b182450b1a1ba41e550ad864210b2855c643119642a645e8894a14f1d8c28d858aa14b10d4247871d08b5428e3b18163078d428646488c6a13f1e8c468509d8b461c241ef509b8b46426629385290051425e2e386ad040e180a84ac7410f29424e253846309c942460378075060d) (ReplayFast.packedGroup 6 0x456016811483f701040fd41fd808207f20fcc04103f1045e0168116822700b4089446580861192233c04308cd1e163b087848beb17042fa4851917a21fa3d8c8c90f6120be46488508fb7226c3ed47f791361fda006c8b100191efe45887be904f22c44174807904e201a3f4c8270fd11f3641387cc90b321ec42c484f90f6213a41cc87b10711f2e43d87ca9123229444b4881914a228a3ffc8b30ffd212e459884a905722cc4404825904a20aa423c825108d20ce412883290df21bc44847f990de1fe23f0c86f0fc11f7643787dc903f22dc40f4821916a20823efc8b50fbd1bae45786ea8f6722b437547b1914e1baa02ec7b300b91eae3d8805c8f531eac02e479f8f520172006c79f00194a96225866f0e2a132404d829d2547072c2ec481d903a209c950c8d322c14a7e2088163078a1ba43b083c70c821b8c31d91611196219645e88650b21468e3b091a287871d941e143cb8eca0f2a1e2c76507890f263b283c88edf1d7c3b747758ebe1dd22c7c7630b1d162e3b1858a8b1b1d8c2c645918ec616422eac5bf0ba9175e2df85d68bb316fc2ec528b80964a2a944c045251148b6023922ca39701148e5523b8b8e48ea8d6c68b235948060259200a1631db48585207848e481a88dc047223544ce0249132a32317148c85131806a44c2893c04b224d0fde12583f6a33f011c8cf528d8d3e45c2890c76b224144763b6911ca22708a4889420980920822105c04904150836024820c842301241084473809611ca23bc04b08ed11c6025847088df012c2374475809611d23cac7690f2942563b49094841f012410741e9806e07a22d0c76b0b41167e3b5859e87c31db41f045a58ed616922cec76b0b39168e3b585a28393172c0e444418b921102061c0450185180e2e386028257011c095412d808e04b2098c047026104be023812e8183011406040bd808a02f205fc045017d02d601980b4823b00d408e4129808e04a22f2c5c50bc917a62e285e88c03171c30045ff8b8e17fa2fec5c70bf9079e01b81e683df00dc0f741eb806e07aa0f6c03703d9116601c845888af00e422b445d8072117222dc03908b5117e01c845e87b31db41ec43db8eda0f6a1eec76d07b90f7e3b683dea1871d7c86145e78b8a179a2f5c5c50bd51df63b3877ca49701149464019806e00622f1c6790bc5472633f924aa31f1dac8e450a58092463a44ac0392149190e44a86428a07036423e8502a53b02f4048929b8126198294cc05d02221ef43d5529796fe28fc1708a0aa52b11cc2e4843d0e154a4e32c825704aa1c2c948c5230a4a00a2947c659251d15fe0a080310afd4a3e32b809922e5427e0ca818f011202d2421c6990be91e263b0869f09d21e2484f8842a51b0384944528b887611c2944c093017d4a1e128841d05b14a16022804905ad44e62e3820722714a0e35080bb21de44dc15a52818ce207441385275a4ea012c2b2527f8b9619640f5829897ab16fc2e08bd4a4fb129c27784e8978f1ca43958bc6a4e70edc939527ba11e3e9c2e8906ca4f33d1c2e88f12a4ef092c1fa8179053549d639c85650ace10f42385273876a01ea938cb7b08c62d5a937cf151c3a0ccc799401980c600640f5526d9c9a35cc2718e48a4d7011c024839ca4d33b6473a81a31b511e9e3af87a6a4cf428443e52638b821a743989262a4cb19b43879261848a474e20792609177474c45d526383ee17d2930c6a1118f1d7c463525f827e44ba8dac70f0cda1d7c8da525d8e1e19b43b8c75f0ee1496e2e39138900320043f3c8a50fcd496625590a699e7118c679525787e2495601a803721af1c7c86b47738ebe1dca85dc245217544e630e8737247509e613c8660918f1dc489c88c6a4a7494c8144841914a2102929c5d12039204e01a803303291e9e3d38812a4a3137c4a2457f8a5e15fa2a4c5490e15493e195870aa48f1c7c923524d8eca091420383c2a49700cc01b82f5048e0a62924c7ef103143ae87586eaa48f00d401b8319248d1fae46487eaa48f0ecc1ad524583a231fa921c215195148be917805ca4830ae415f83e0a47f017491780a4a47b019c03582fea4771a942ff486390c6232443885b4a47344f426045e38b8a178a443c887116620fa2f1c71d0c42178a441c8a5110548de20b8aa8908b1a642f947ad91621eb402e45038a06211402e521180ba48440e95235910222cc45f5233829a01ea918c2bb04151f1645a87c4a433055c90c48a9917a22a437550ffa1fe27cc1f389eaa1ff0fa41f58a6a8f5f1ebc02e457f8afe044c42d87bd916e1ef23dac7b521fe0bba2bfc4850afd48be90f87aa8fa31f440da522d829e04a2915c80d0fe91f3e3e787b495b71ca43988ada900722cc40152298e2e22ae45988ab0dd5489e21482d4a44b2bbc2058ac2a4471ca434c856908c21e248bb85f2a443222440c51518e5e15048a885f2a43f22dc3da521d86d244ba90dc159243303a403d48db87d20f9c46d521781d601ea90ac0af0535484e02e81d524231f5c3d547af8f5e044c44d87c08a0b01742828845908a1eb242ec85d108b22c4422520f85fa01ea3ecc8b10fb14836070807aa41707c41cc415b82b601ea904c24307d20f1a903c2f5240b1aa416c5203a14e1c44318876e8b270f1c8f88592a403148421e846ea3ff0e741ca8101029a04aa8ecc76b0b42)) (q (ReplayFast.packedGroup 6 0x6ec0e95435850607a2a19c45b09ad50c615f80df05fd50be01c803309b550b639693b0a8571e1c86485b8904f209c3fa54298cea1dd2a13c76d06361c7c1ef86590e1550963b6832121a10c3e12583dc839b0c3c0e68338a8270c84a0954238a3214da918d23105b150860a5812ea83f03740604da38346368aa0ec30b2725506e1908396a83309449df52d18e224b42a0bc321083e0f6a9e2c66f278950560378304a8271074a08c25107c1503e25484c8a81744aca05540d95362f340e88a1ca817217c2bd5409a5260f62a03c207073950163398774a807040409554018dc24ffe31c858aa7fb0ecc9f153fb84960fd41ec53f991a2230c3c387850c5a1b5c3b74af7960213bc57b53f78caa0f829fac3e30ee54fce2088aeca7e30c8438553eb90da21ac8f388d127d54fbe0e887170ba94fb620b889aa7d710443c387850c761b8c1e553e988324f929f3c3e711694f963508786a7c70c6496653e18e9e17f29efc7110ee54f76191820aa7b710341228e14a7b31034122886d23ce38529ebc31907660d5a9eac24705354f4e12382d8a7a3091c33053cf835a0ad406b847d042e0bbc09b92e2a79b058c1e453cb83a20cda50fc66d0cea287a9e4c51b0b194f1e35784210f294f1622585d8a78707941ae53c187e20c6c99e93bca77f0fc488e53bd87e24e429ddc31b252644729dcc23106094ede25586a309d54ed61e8870aa76712a48ea480d8fea20341d652d78e4a4b5a9d8c76f0fe21e129d7d29307bd4eb63a1870aa7571a0c9d4c72521a54c6638e9318a74f18f42c553a5810e00a29d1c6750edd4e8639b8602a73f1a649c988cd21dd4e7634f90eea73719cc9695399829204a29cbc1e50bc94e568bb9262a3cb1d0c2ff436da3ca0db29c9c5c10e6222aa42ec50110ba15ea9c8c31b07b54e3e2048b12a71b21e43c251fd8d4647f29c5c163079619048ea53898e261dca9c3c24307d2478a9c2c0bb0d460aca9c1c19703363aaa9c0c62f0edd4dfe098919f02060f6a9bec313238d4dee05d86a324f94c069808542a6f3048439991938a32464a9bbc65f05354dd6090873323814dce25580bb0d4613a29b8c31307894dbe0a7812ea6db08b4107536b8c6a1e029b4d13b0b1d4d9e91582eea6cb01bc28a536386360d62975c3f525d54d861478660a6bf052c09453418d3e468c277934124f94d760f2935b8d0a17aa9acc68308b54d5e38892bd227647129aac6310edd4d4e0b791c2a6a312c4993534f82de433a9a6c243061a0f229a5c689269310043be53478a3214ca9a2c3cf08514d0e12583d8a68306842dc533f86361c2a99ec3df04a210b299dc8cb0f421dba99cc66d0e1e1dba99bc09101854cd6125911ca667076c14b531d8a364c72998c4b10b394c6639b9318a65f1c443958571264616da996c44b09814cae38593298872115a993c68b01661372859d0b30b1618c431c876f0fe21e02992c71911554c7638890cb2166162c465931ca33346642a1532390e621c43d090a126431dbc98fc62d0f014c7631c8780a637181423085fca633186c986531790d61632986c5fd0c0219143569191261a082298ac7f10ee14c4e35685fca62307040f3530f909e230a986c1bd0bc94c2e186930987ce4c0a983c43508dd4c1695e84ef25674acc46153038ee247741e2530190b21eca97fc6ab0e7a124c25085fca5fb04a400e80c2a5f708bc10452f991861dba97bc15307794bd68c2858aa5e71c4495e52f18f42214a22ac68308aa434a964c68125914b6622592d8a5df023c05e52ed829a04a2975c24b07bd477e86591dea5d30fc41ef52e7846e0ef2972c2d905b6093c10652e38ff21eaa970c25107b14b7e18683c4a5bb023c06152db8f561fe417652198cde486296cd28323894b5e0f28356a5ab232c8c291c4a5a744ec3b852d18cea1dc2865d1850f42432a967c44b0ae2146438a8532a59b1c7c1ac52cb82461f143cf52c98e42434a963c08f23954b1604780bea5870c341e552c18a664afe4278884a57b19cc3b748bd89de22f295dd13b0edd4ae607080c0a56f210443452b5833216e2959c7a30b694ac628e92af8952162a956c8c1108249f2955c223225d4aa611881eea54f08e4315529d8956162a941c5331096219a93fc10102514906254858ea47f1eac3fc82eea463037403d52238a42167290cc44b0ba5482612283ca907f20fc901c8550a8147fe06f80c0a3fb090444851f390d6162a8ebc143225d471625490a6a3431d8491145038086140a8bcc02b247d45463b591fca29709448bc45938eca164a8a3c6a3228d44fe3b1913e902b1d9440a50af881a42ba876c75f21d9450e022929ca26b171493f51198b824542181c75f060543f620491f2a1c749ac8ff50cb8ebe480a84cc76b213142ee2099282a13b1cbc8e250938eda427270ac7652195232620590e2917b1a6c84948438b82210a45bc76d248122d63b290ba908b170442248b3809248c2458c237243122be3b29208915b1d8c8eb435f829a0d7a453c04722692296345914a9147101c8a1489b8ec2468244bc1791c2921fe2a3911890f7039487e43c78eca0f1a2e9c5bf0ba5044601681108be717042f941d5805e07520e9c02f03a51136018844c889f00c422740a180560282051c02b01450276015809c813f00ac04f40a580560292091c03f0245) (q (ReplayFast.packedGroup 6 0x569e01381eaab4b1564082812aab47040491650e980e643a2ad0c5130a1a567e33e84dea60f123c983559d9e9622cc1cb820cab372d9c3038b68ab1b023c8b94d038cb25632679cd0319e556661d99568ab2f011c024945ca43b037c18282bf057a514a431c51b10c531066708bed1972325c62082270056033c0a1921cab2b011402f82dd0609564e91b8af108122b1291bc411246d5646573840b15753086ac18c7d196e0cd4610558f81923042ac6c29d2b0a0a6a60ecc1d028231c29a4c6890de24d22ac0c331027e0442abed57d19d6120c6825243ab02490c6475573866a50da616c145027a30b206dc0db2ae5562e01b803305395626067958781020272ac2c5c50b965152ac1d58318460cbc60f558386620ccc63f55818442086c63c557f806200bc641557d8916121c6725211837648428bcc4bf22f12fce06780d717e500263d687a90f6e1ef4004557b805a00c4613557981be55de15f8304aaeb0d34ab45573810e02f2aa8d551196a085c6545551844a086c6484d0989265542681cd030b663422ab8c89110320f22ab7ccff2adb1ad4659556b94ea29f42258a70aad317142e5954098a743943fe4c1b98a631441998c1a98d717446355567808600fc621556581aa48faab1c6f90e0a171c2e484710ad1558637c87070b8e172c106820b08460e5aaafcc732abb33fc2d98d06aab719042c855598b8a172c11a81eaaaaf14742c655558b8a172422d513580ce01c407380ed2269553eaa78c60aaa721bc3d555518b8e17242a68472aa9f17c4636553f806a54faaa6cc8f18620ccc663554b892e116a65dd1cd0822232c85f83c4938b31f42e88cba937b17142e389bd1372181c4e249b78b8a171c4db89bb0c0e270aaa4c20d05a94b8e97182e699e7171c5b486f90e0a158c5a78cf31661551e89282d4aa8b039c286554384160e623efc7df0f3d550611981eaaa7f03ec0449172aa7b01dc03a862aaa7721b48f383c4aa73127c368953781da144aa9ac7210ef954ce0b6816900514e5e392939690c30eac430857aa20f1eac4089106aa63191432682d8aa5f0714195552da24a545ca95c68521a554a60a785550259549e07c8128aa4b10d422d5523a92e04a2a90c55b0ac21c2aa8fd4970261547621e8476aa3708b41065131829244c2a8cc90f11d207444ba5517837a079a7d6c2af1f5954560f59125046a17faa89c32704aa0f62a88c5eb046a434a521c4fb09ea290aa87c68308a617aaa86c68b05394f8639b93e10e15355e6ab8f8d04ce3f82a85c0e501da136aa84c74d0ea61c2aa83c67d0a12038c26e550581ba4bbaa81c4b10b4146063849180aa03197c12a8257213153fe28e8590a9fb107c84a488588962212a7dc72d22c153e611981eea9ef008c0f554f58e760e5aa79c72b0a3a42ca9cdd39b256153c698a8780a9df1474a74509d8b824272a76c14b025553ae384859721360f82a74c76f22764a72431c86325394ad627a84ab0d2a199c3b788c11172230c42091a70f4613a495a858e8c1b088430654e78b4e1e52a72c8c111021ada8c0c5a5096e4602a71c5210ac51f463d687d0a9c31cec9f854df8d0a0a6aa6ec4a709c94fc63b693f0a9b742848e654d981a20b9c04e921f0fe5535e8b0863b078553563a185fca9a70c841ec54d190561752a67d32908ae10d42b154cd910621a2442c5d3098220e641c8884a99708d40f754c98936117aa63c61b0eb9531694e886b11861dd2a61c7690e82530618c870aa97f1a4c33484fb0d6d52f612183c2a977181416f86b8a97306f410454b7896212d422c54b58dfa0d5a428c851113d52ce0ac94b181d606daa57d0a122c152b618f811906b152ae14f829b03b6093401454a98df61d72a53c73b0766445aa52d0a10f01528e38994a187ce1dc28b5d16b0f01527e0b7949d8a42433a9cbc685272d4eee3b693baa9371c443b74807a4c607dc445880706e552660969497820a040c3855495849e081435682d48fbb053c3ee41158a5e03cc08a53a18c8a194c26d44e1a74218aa26cc4e10c961362a49c31d06460ef2a48c32704aa0f7aa47c111074a523640887c2a9171a142f2548989a61432a31c7df28c607e2a43c64d0cbe1372a42c34d0239520e39285ea8f8f20cc3e347f98d561e52175c7ab0ff20baa306c041005e06ec30681fb0fbe1f543cf860f03a9209641287baa90303b428a547f81ce144aa0ac07528294f46322865309b9484e34593d08c1b00bc3068607242551f603c80710a2551ee076851328f301e418254778632514aa3ac7450d5a081c2ff54738c96197c14b54718d120e6e391877c87270e6c37e83928bb7176c22d544b81b6512aa37c1070e1551b60e081ea80130444004809c8fbb1554095438387060de438547b98fba1ee2a35c7b7013951a62ee845a82271ef408954678d0a198413e85e4a8cb01bc2865463854202f2a30c6cd0a25517e04380db017d517638386f907311e0e4488819119e1e0aa2dc6df0dce51668b09457a1820f0aa2ac23103d5514e39d8394a8a303a487a544fa1fe2a0ca26ca0b07ca2bbaa25c087016951262908566a88f18b48b05445a46a174aa21c6e30785510606580c91e4950fe06b80cd1b3d50f62448d04994333bc65085f11a1950ee1be812e8c2f1eac43786169feb3c9c7fa85b31fe150e60858028a86f) (ReplayFast.packedGroup 6 0x5ade3d8887cad6b10dc33056b38c8a194c26b56b1886e1172b57c49908b55ab630d96ab8e6e17fab54c19501ca427ab53cdd91e6e067475150c78d06434c86385e4ad4b077c01456a383be0722afdc41d2bf55a0ea88968308ad5a8621b8456a67b4cf41ed53198e3a186c98c969f8bca17a424784350d06115ab4ec15502395a6e025846d00515a6632985a4ad2f444c16a82dd046259eab4ac4ed09b1501e3a29406acbb59742ce5693860e0b62b48c51b0b215a3e0768306ad1b10fc29551b9a372197c2d0568b8e120f442d1568985aa472c16e56879eae48b42b6568584060b5ab41d51100f2126cb415191a322082ab41c1e70bc95a06a698655212959fe010852aacfb1d8c28d88a8acf7037c1835679aa0246041f050c783be431aa88c5eb2a22079a871c8890bed05ce19094130a4205cc29390e3040600a297ad1710a3a4bd446556778fde2012a5ac6ed29694cce1249332aceb081cb29839d072a0094b39c14d025552ee35682d5297617fab38c6050d7159be128911cacdb4b74061809107bd59ae1278203039159a6a3a9097092a480488785a2accf19b438785d4a3071c2418f91830b495996b3195330b3e168429484b70051598e29384b50b39598625880b30d16137a9b4c4a926d24ce2b2fc1db039159763828660acb70c6c97556598cfe092c14b5657a9224bac0f455718eca55c28edc6ad28ea081c30291daac6722e431d9632acab091c33f86608b27058c3c387850c7618e43708592aca7425cae89474aca31dc43f893ecac9f430c3f893e8ac9b05bcb24c32107bd5156345950d28aa0a6a3f4c3eb04820b8486192810fd2231298ad31522c10db639881f706da5922b25d4a323ba4f9ab24c60724c5591e18683e5297921860a38860a75f1db49d754098eda50228d0c5c1234142ae3b090aaac83196cb20533b8cce4ceab1cc6672c71044e0a081128147085405155ad843656b21a0c153068156560319594a7c3171c9f0548f827e523aa33c5c528cd4e7e3b0939ea5271db4949529580964a5289fc4a9227d42be3b290ae903b1cb440e563187f658c29a3c711268d52363b6948c900f1cc4403545b8c6a516a96cc71525b1590e1899642a9f71a4ca7d5621806e588290bc047242d028606680a0aae70854ab9411582760452b15c0e52c550e6e1ff839a86a308cc1a85645829256daaebc22f2bad44d632391349a07191c681548582a65212a3bc3b328ed427634d909ca86b08c4a1a5441819a5102a1fc0d9287d50ee0a6943a943f199c50f48438e52210a422c729108922ce11588b291471d94451487f887221fa43dc23710f552e611494b8aa4b123ca9247f98e7a1fe29aec72526b9449e2479126a22700dc889481d881620748a456438486102c1e150ab8b8242ac8ca5641a8de025c0ba563f833a374ab1ec41f29a54cee99d94faac2f0c7cb0b563ba2fe47d40b383deac734c54a7d5137a26e4e128fdc0b30b8a12c48a884df0cc205a40b6845323f558de17a93d4ac6b479c4628772ac6743941e156318e4a0794452950f049a0924014831f02320d72b17d5cf0bf958b68f883c8a8b318b4319945882b708dc0ad562b84620a0c18355e588ae579422d56298d0e1df2b13c7430c014ea60f393a903d1075610d85d103760752b12c71d0bc92096412844cac4703849625621a226545c3928454ac3f19fc36a561d81be4bba3e7c7cf03691fde3228655052d1f4e3fb87d2ac371ce42b65619812e02543305617863a00a2b0ac0e10a19584e33e8660ac2305c401452178296485a99fc76d267d583e975910b2c1b05ac0b39172a2870ae406f9142ac17129c2605609a2da1af216dc49108e10b4e16d865505a5581e30d9474aa6b1a04a9a560591a61e1ab01c5a10b4614842d8560183ba07229acd35909b957fe8b98895086a1c2c1938028abfb230444185d8abf70c8497045bba37e43242dd55f981ba4b12afbc5210b4e1672afac667294557ce6fc908109c641e288cc4630c0e4462af8c49909ad57be88d95a50e1557b62ae812a90bf05341be81288afb44ac42f857cabd7035c3e855c9a43e5722af4c6790bc951be084946e9a87031c6a155e780ea01c40db55e58d061792af1c27d0cc157860dd81f8abbf00c4241912aabbb124c03d55db8d62142a42dc02510b557663c985ae90231d443a594968f87038405f429f8f8620441d64295852a193414f485b8aaa11ba3e3c1230f8e119a2bdc32d03d5044e2bd811310b5575e2fc820cabab126c22d55d383ce54ac0f555d1892a11baae7c435091e115aae6c4990b09572e06984bf013d5726040809e847708ec03d55c782b203740db55c581c606daae1c22d0779570606e80beab7f525c09555bd870e0e3c38555bb829e04aaadcc49308dd56de07c812a86ff0dfc1ba870aa91b1c7c18d854e869f0704195433f869e0cfc3854117a91a045aadad4972b5d0d4619f81ea868304741a083510e15022e045808d0cc156ce2a89470a8d3126ca3455178452545a3d7c02d0f5d56c6016814109121eba050c07f097e0282a38c14f280550de24e85148f730ff4a3842c38872117215cc2b90586198213ac0e7099e023405a40a381461ee4a1b426f84de18cc13a55af829e154409555ad808212042f887ab03fb1f840fe55ab804e008c22d8077023956a6039807108b6)))) (q (q (ReplayFast.packedGroup 6 0x516498a58158a3618bac09c8b90c7643948a453ad8b8e4eb2a6ac6ad29a960463a1930cb01f1a943a186190bf95c4618d9710b007005cc01545b8f4e0f0aa23c3e90f4e4e1a317d4470c5e18d4a2d876eb01b0574451580b8ca60b5abead7d523f55d7e098919f2ebd602633e9780b00f5a6c30158058cce1dbac01c0610239445611b911488a3141c22884d682e30ca40b883daa61b434cae7930ca75b14849d6481d84862072871c4a70d6e4c6c2724857a1c6215aa5dc24f29754886451922124c56006a2f962309b95ffe349933aaffb0914bf5555baab60f2abe7c24307d25f3c8ee83c2aff7105c55d57f98eca090cb68c4a72da118f620483130eca146c0b197f90b22190431e90eb1c29511e3af88a91156232c45f9446aff3102418981632dd909b6131826d11211c8e39183f327755e863b18781119a5e8446557f7a2260e62629c30d048607441e48c5306715fd62089646ad0700940119682afe71484a1257f19156219c2c557efa1ca21f2bf6d4e70ca657da95fc44b24324afc9a357eb8d46129c44957b587d25ed4968572b89565caa901d20311995fa628d97a4afcf195414d57e58cfe0a62bf1c20307295f8638496ff096a169229bc8bf109614daa23d4470edd5f7e2298440afbb05b425b85a4afb7080cb4457d98d3e1e02bebc67f05355f5632a91aa8bef1a642fb51d387d2090c33a91d2a6ab46143d093552d215f4e33a92baafa3103405d8de0af9f0fa4968563587ce58d2be6d13b27915f2e07a948eaf9343949e657c7831e06540448174af8b1034b254a1f943e1dbabe1c3212f8305bc97557bf8b4e4252b7fc3232dfd5ef6a2f82d6af775ac416185a4af73197c25a84b72b1600a2bdbc73f0e155ed68ee88aead4b5d84b5257b386861c2abd8c5210b4e1692bd7c65f0b455eb601b803506b95eae35794e78e7e539abd4cf231d1a06746e257a78dfa1e52b17c6a52c5d45f68be91c4ac5f1864b1790d2af4b058c9f5858caf4721ac8e257a191564e9e8c293a68c7f1d8431f570da31e5c342d1579f82de504aa57c16f2a05516ea5788b8a2071dac35491028dd7144494e463f8c7e1bac45591e7119a535a31fc63f28b558d6b1a88b4af3b1aa48d956558d525952bcdc6f30ad95e662b385650a4611c2bcbc22b05fd5e563b486af23655e4e0b793bcaf2312c4afb547980e651e2bc7c7690d5e440abc6d2bb24b15e2e283845aaf1305bc84d57878c321b52bc2c3fb2ef15e0e25890cf231e5c3629385292e1a1982bc0c06d007200cc03395a1285d5dfe8f893c8aefb0c6c1f89766aef7378c756819d1e7d5de617a9777848e46aabbac3fb0636092cb0788a503b658eabb9c49708bd5dc60b196b8aedf0fe4afd576dadce137abb5c159036d58f6125963caed3091c452576788424b821d8c31902360ec41ac57658d5617f2bb1c49908bd226644c960aaec300e401b85eaadbb1714bb056a5ad4a5b72bb0d33f0636148c9d796dd02d6077c94852d98a364b62bafc529219d5d760de8298aeb719f4bacc4b109b95d5e4258532aeab054c08e575382de0944974575182de0fc40c8574f8b821a6c2558890ae9b049c292810aae971aa421657498e8e4a4a004c0d30011460e8c197478cae1c2a27cc7390e3e0c6c94992e8888f111c27c5183863a460aba2c56f2e714b5e1fd92d6ae87585c38544f989f21302adbc71f06320ecca53835b023656daba0c5192de55cfe3029738ae7b1ad482c573b803e59ae191966b040606fc3299688a9770814a5d57398e761c7c1d9875c90df21bc309444d8ba21132b9bc033006a0632a88c71d2a2152a637994a8a5d30c6c97457358896582ab99c7370bf95cc637a86fd0eb95cbe2538890ae5b068c6fd572b8d462242b94c0490096180ab93c65f05315c96392933eae4705bcb2d572186365042b8fc3f526a55c760de839886e306f4105431587e24d4a0fdc36f06e20c5402087df03f55c6e0b796bcae331a0c869571781ea0442b8ac02d006214e2b89c6830bcd4fde190841f27ee53f2b88c725275d5a0620f9680ade71704b79570f864659aa927c025004e493ab86c253049e00a2b85c4f12c155c2625b84b52c2e00a40ed8356a7af1c7c9eb57078e9a0d02b82c10d0a6d213e0c8835303191ece299884f0f655c0e290870aae03009c2299510adff0c9401456f98d2a5be2b7ec45b09b15bee343839aadf313c435b485190a21adab7bd62d2d715bd6a25818cade71cbc455565f863a597ab78c6ab0e7a17fab77c0fb02395bb63b2886710da22ac8f3863f07955bae08f8398add3126422b56b5ac625ad2b2fc2492cbd5b9e325865f05395b7e21c96dead6b1714342935d2d6a5b7ab72d45f03215b8eb3f8174adc300dc0198294a12b1abc2119094adbb520cb6e85e4adbf4d749cb96dd8936115a5c9c6690cca2e4ab6dc02502e95b66a378174a7871c949e14d51a02612fc6a851018cfa4402b6bc07500de0bfab6ac0e501695b4e0be829cada319dc44856cf846e0bfab66c1db05395b2e0be834d0529217e080885ead9310dc25c56c79d4a06746ed56c59e6658feb1f8e98a66b0fbc99a56c38a3612ac2c851b78d2a46dab60c4212d7f09441ee56bd8b3e1684384865f07bd431e39290c6ad77134426a8660a8231084a0856b98a365ae2952c883106e4a92b5cc4a90b21) (ReplayFast.packedGroup 6 0x5bfc3a0870aa64b149c294864b31b5492628d9324a14709149c292492145463605584dea1db16fc336918d24b91e9e3d383c889971b9436c86df0dce43b2261c4cb0c62130ac97d2f3246a4f12a2bc88327dd231e463992f0dba515ac97d1610dae231aa7dc40b29f564b63338770a9af1cb4a6b592b8cde1c3c3b842b1880e49340fb9249056164a611a81e8b24f0c9c12a83e0b24b12bcc5b59239baa3cd40ce8e9ca2a71a6c8a959218e5253c28d4c69923515c0e0448028ac671dacb8154598dd21b6c31d862d28b54c56a2c93152c661dc2c8fc71f006e00d41ad58db896e12c439258638e7a1aacbb298630bfd1efe3df800d009e04427a5c5bf31b51f667a5820e83a7087417387f50fb21eb400281d2842b010410a47c98eca1f22c8ec67d09ad646ec2a8b2ab233058c9e686e90b19455e3459156915f0fa445791dda3ba49723e4c163095663b440c88690f924f6aa91c5bf0cde548c93e47c98dd216420d5c163095606ac3e49185217e16443749208b22f1e4c7b1591587d22832b1bc67f2c6d5ff63b297fcb22706fc12c59118cda511499c590f8cda5e32c86d1e707856406c809218b217197c26b590981be0af4bcb5907881e1054554590587c64972c81c44b25e64c3c9a35901a46a4bcabecc27301a209c2288d2590a225f62a52c8b90d425292bd7c16f2f5e4ba2c1bc4a7306d63fe34584d6b1fb45949f658fb880a1064a0c8a30b1f341540d08dfab1ef1044a2158f58fe21e1ac79c66d2935508e2b89422b0270fa4c0942638c82098ac78c241215163be1218411078d510e3c387850c76510a44cc44b113163b6122972ab1d74b4c92c58e9adda1642c6dc44b0cde636ac73c7330c7963960398077036d638e8f388d327d1637628c98dcb1c3233c9f458df8a36112c29c5253a4a63e12c6ec5710a651e0e3b0869f094e1e0ac6dc4ef11311326254851b0cde112c3b085bf315e471496c886910ce220c41b88911096486426484c10d3214e4110848b01a6050430a4857823e07c42a2c8570a8943ae3b0831321d645228b7c665089645bc97952398cca112c25491c509f648e2c6cc72b2639635e39686eab1ab1a4c3c353018a3215c498050fd8a3643f2c69c4f52936634645d90d4a6031d9418981210e664c0240ac1211029633ea0a91eca56f4adc8e258cd87c60f7a8b7d16f2e15632e0b198bab193486491a8770b18f181cc2958c589ea4352c61c72d302542be8d390e5215d63063549100b17f199ca4d88b9214246fac5ec667293562eeb5c913b25e562e6be6949ab16f19f4bce58b58fe24f7ac59c4f524b24ade95b9372b1631274a9b56d7adae47b2c4fc4ab313d554e12188c884c7098c2644615aaa61852c57d1c5299a4f12c56c49308e562ae39c875ca57719cc37086d725764abac54d16527f21e1443586e1255d4ad638992b4a42b19fc90a56d9ac325b62c53c0e9060d4be643c9175271a1e1c43586d70c5a4be2c52c01d0255628e08098a1811e05d211dc49f0475627e34f92f4b13b1a4c97a589b89de4352c34c4ef097615c4844908521d261a2c4cc72b237d625e27a86670b6a22ec3b758958f0e432c46558938db61dbac48c7350f29484642084ea842b0854908588f825e04a439c9496b11b11fc895588b81ca0c1ac44c1f716f9621e92c8b3aaf135e24c2b5885823a062ac41c42d27f5620628e929cb0ff599c91a9338b0fb03cc3d7587b89522242c3cd15d2a2e17fac3bc1d1150961d61ff9534b0e70f9c54245938822164a228c4af08a15e763b6979c889b121c22657018d065c02880c76b22015e1e33c9786b04f1cacc1353ad8ed64eb2b92c5c52e494f1638a93c48bef1ca42fb52198e2a48625c9c66717254fbe33893ee86a307041a8585787f205bc1ef86f530ae424aaffc04b2bfd61c609e87aeb0df21049bd586d8cde617ac35d259162d61a624e850caecb1cf4bb258678fda0ad2c32c4ed09b9511e33a94469d931e4c764467b8cf60e6a9b2c07726c9618ea5c969e915b46144565861a51657dabb0c6812ec1617e2259858afab5b843b597d4b0bb02ec6f1585b918220dcc2c4899894e2262c2cc4ef2c15615e325877cb0ab1a5427a86b6b0a71a4435b5523894e190a3d2c7a505693d5e3b4873f0e1615b47ab814f2a45614627a8b2eb09f110c30292c8b09b2a0451082e113d5612e11294d8a49b0c4c9265849848a0f0a8dbc669236d611e17a961e886b10d422c555ba17e4614aad584589ea1af2c21c4fb0cd21af2c20c6930d6d60fe13494d8b07b1a7cb6854dd89de5372bc3c6a52f0d60ee020803f06e560e64198464ae5f19ccb9758378b7e19bcc1ac7650d42091444858338eca090c3358890970f13d427d8b86a5ab4b548b046eb8dd6609ac18d1850b1d164e94f90c10b252ec68b091950d3e2ec2c17c2470d520bd416a582da3ce234c40d886b0a3a458431c8590b0571aa416b58298dca1642546c69f1519609e34f916094a31a8452858138626102ca2c877130264c52c12c24705ad608e3a186ad0bfd0a1613b82850cc1294634f8a508c3f03ecb4e446b8c3e1d0c352846b0bf91ece2df844b0f65608605584b309b96066341917f303200a2a6fc24b29bd607e3a18566b03b0524096581b81763792c0cc45309ad4ede05d93b6b02f092c17f56a58cf21c9639296a4a62b)) (q (ReplayFast.packedGroup 6 0xe6407c928f079e65daa17c7070de20d6c0aa991f093a565ca17807b241a039c08c817f251d50be100823c8677196432382970675273647985d30da6660c32c8647139a65f4506987719190cee542833b1419483e0a18cad01aa2df44c99962995b31ec2e88cac99c7308454249cd950a0c446108b6f1706660c37c86f10c0a0c441f1925d11861e8c3ae88f309da15bc2da48f3b306174c37c86f10c0a0c443ae95970c9e191c36a9995029e65ac23989a932fe23ca4d4c5c50b9600dc118920f03d123ce32786470c0a174c36a95970d62195c38385c70b96338c115820b05ea0be403d991f124650bc4e688f3135207444ce84ef1911338e4e286052afa0d848f68ce288e7171c2e4855508e565ae37c860506221bc43ae864f0c8e174c36a9995029e660c5c186b106c2171c2e5807308f2160424c849332d622cc0db999319c62712cc9d9950e0e1bc4ac299712c8a0d62671c2272afe31ac0a18c790082338c6448c8501ae17c430a4ce38ba206ec6728ce301ae56b263ccc790ba23262cb5c6f90e0e0e540f885c7267223044448b7d16b2454c59d54abac1a0f82922c6f90e0e0bd417d8287214a664c1ca50c584ce1762053d1730c8e1724a5580a721890cee1f592448623660c30286470ba6193c18886d517061964acc83b30eb22a1419d925d21860f8c14b8a0c8677174c4ca899116de0ecc54295990cda0e7c32c8647118220dc19d8a0d226a0a64939809b0a0e2cec86f8b28867722fc3ff88c111061c3c33683eb03a2322c2ec833b0a5e2d2a188c995132217145bb85d3170656641d983b70eb21b4c18882f507662a14520996b15e219b4be24311873e660c336870f150a28341f581d121860c448f68c5e862322fc3ff88c1110607446458c890bb20cdc19d85b3062215faccbd60d07bd665637c87070b8e172c1cb88b328b931ae6358c5eb3271964323829905ea10aa551c5c50b8e2a8acc8c333291d17d639785f4a31b195c323918c98bb313462e81a3183166062e585c933012a8e54f860715452ece34886951765663e0a2857cb31b0c341f383368ba7174c5c085c50f3a4d241d995990eae2ddccbc8a0d331a2a12ab6d56d1a2566360e88c8ea97b074450652bf96ee2e0c5a58b5916521c3c95f4ceb80e601c431545d399d617143ce85c70c0a2e0432b864716ee2df45b786650d22174ca5e882b11421adc27684fb09ae2ca2a5ed349141a17145bb86470de21df49f783ff1509174e5c085c516ee19942e38ceb0f3a2dbc9a48a0d0c8e1bc43be83e30c0a1be43838443093618ac1178395080a6634450889f105642fc9f785d3150a1b741f994bd15e166362e28b770cca662ec2a8b3ab30f171c5be4ceb97021be4378875d32f233aacc0d533231d65fe24c9554b2f317142e39107b2fe2dda675d979220e2e046638c8f33023064cc38c7702b247b465a8ceb331329041708a0c99d7306465a80cb007a087c327865905b20b5c1c581b7189a01cc07580e3027255546828bf919d655f41339178b30f00f46639107191e087c01783610192050ccc2c5c5330a2ddacc0ccc7220e323c10f802f32f20d842e29981196a571c63b814301aa2ddc4c99985969644bc23c84492aaa33aacc1c5c516ed6606cb98300b2ff181c5be597d852e062414c51078b961714883997903d965ee38386f9072a0f3c0479961b2c210aa883c5c50b96441c11881e932f34d243ce59778df21c1c2e385cb041665d62158394b2e71be438382bf057a0e52883c7070de265b41ac832d006e2e041b086590b8a191c2e585c9295a65cc0f4829b2356060c054845d0052441c0249550b2e71bc4cb683b1065a2e041b0807900e2084caaa81b7220f17142e38b7716fa264c4c78b4b0c0e331c65a8c7719d6050c06a8449220d65c62e285cb050265be11881e8b2db0ffc3ce556faade344acb5c64f0cae1c1c323960eb2d35bcc40b5967991a174467459658cae171432385c9092e137422e59638c1244baac6c1012b1948c6327865924624292cb0c64f0cb2080416b4f8b86620ccc7c5595f893a144a9ddc71f2f5a4eea906c49d241917de8e691770bed657651a82e114014346b7f90d0b2b7189c314807ab2b342146fd84e320f9655e2909330b29b1cfc290994cb2ab473457557298d561cf4b945953833a3d44ca8c4e31eb1653e2718d86b1e31874b9955298cea63c242dc49310b654a2ca6c047009615b2ca5d64527f95a1e37e9686b2931d1c191870ab0c71c7430d986292ab25544ac807aa73303e49cc55dd80965772bc0c65f0c9a5e02ca3c6890ef965160b790b08f671c543d95677a38e59dc15a5943af62194ca73481586262052ca0c14d280564fe8158e3d0a5e40da8a4c8cb217e23343ff88cf0fce220c3388243061a0f9438b81d127de452413883372fb20ce42ec8487044a497ac1cc51d2de50176c1c805c85631a74158593d87d2090c207993b8d42231ac16c72b305942ae34c82430cee42aac9cd1a70dca4a72a6dd4db11714df6204937caab706646f251618a3a60b4aad83cb119618ec8b05937a32a45dc4215935892211caa2dc30d0e26516ac99c72b22c164c636e8770a2a71cbc8a957438e3e1dac32b84b72e855d1e3b597470b49460e38f876b0a42169c39f91832f6118fe28c872b0c7d636e8c7876b0b3e168c25a84b70b62) (q (ReplayFast.packedGroup 6 0x193c32b87070b8a191c2e486f109da1b5411b955500ee0ef422e84bb09ba141487b8bba8a0b05142d980d7139614125decd050be2327a5ddcc610be231da19dc2330b9617140f4833b00112e36336870f2bfa4ce219dc6570b8a1724aaa845d092e4c9a004c00906760d24ab44acf8b8e172ca8d4a578f363202004c0092aea0cee64885c532ce2dda004c75919221c1c2e286f100120d745a58c5116ee0cec6418c27066a2a1219dc5d1191614bc60f40098eb232046488757014e195c2e286470b8e172c879956904660cb40f4833b0da650d417a957d09b600245de8acf14ae2e340fb8c33193d002632b864709b62eec0048bc1184d002612d957b178232646738ce50082086c0a0800897833174cc14bbb97de2fd42978bdc8677191c64085cb0b8a08cc0f486590536026c3cd998323562f0419d8bba9783172c2e2823303d219648d58c810f36660c0e58b83325e2ca219dcbc1171a19b499c88c1106e0cea648c7571a2532065c0875732f2344a63dc2372d1d31762258b28984b30945204c5199a2332c2978c22989f196438399969867326425f8be6984b622456245d395e2101c56240a7814e1e6c2e94b9ba7de5fbcb2343118b8a172ccb740a7814e1d5c1888d1293df2e0c491d87315e123ce4ca80350cb21c1c2e585c92a7e0f7c57883e9141a046405480288677437c5cd40a7814e248c19d87070de223cc1ad83fb031226a450649e198662ff40ce8c4e93b308bc10548f3950a26442e28b77014e23cc491833b2b2e27644f08403141a58340e88c5f186e065c62849e18e0a196438386470b96172414c818901520604a1c49d9950a2e0c3af85c516ee1c3c4c885c716fa029c491833b07c6565c32c86470b9617244ec829901660fd40548b2915e26604014830d16ca049cc958b59307222fa4ecca85170617145bb8311141a26ce9f7882b117e430a19dc7070b8a1bc41ab8b7706762e0a491c0a72b2e196438385c50c8e1bc4cca892306ae2ddc5c18991150a308407c9173133a31fc0e88a0d01520a724ceca851322193c32b87070c8e61cc1f58af12c1e2832491c92307ea174c49180a72489248e05395970df21c1c37889230806647c1ad817f023206249479973321265d2491c923247a665447980a72b2e0c4432c870707e226741f089b305fe50c4072928f01f206324d9c239226227ba4ced5970df21c1c1e7960d072a019cbcb492387c6565c18885d30cae19642e2841d28264efcb06980913c2248c4ec899d0e2619b4c6489b291e723cccca8a6f829647b24f7d54d150923ce6128c7b2b2e1be438388f3072e052c0db807300e2019c91848f38ba6309463d8647014e196414b87072b2e0c44202838b13de0f7c21582cb18ba1b3431387550c8e195c2e285c914de05440c181b709ba031422c8cd5198631246468cb31a0e33a45fb8cff11e600fc09d8265090a45e2537c6f10e0e0d5c67149ef8de21c1c1ab85c502ba05dc61089ef153e248c55388af2c1a29ba63dd5970df2193c32c8707072a0e640a581b700ce037416b9997085530960538c250cb21c1c32386f118f6061c0c2817b05320d6c1f0840298f7196438386470de2061c0c2829906b6100c20e95e721493096acb86f90e0e0e640a581b700ce0374071817b33024a3c09389cd8b5a343a4d4ccb3191a099c5fb48f3843e088c63d458f990232e41998c2485d312ac2c740a78df217142e586f105d21d74aac9929014e0fec37883b0814f174c37c86f105d21d7436785c50b9664a43139559006e565c38383fb06b2046405342e985d2565c18885d30c9e195c2e286470b9615bc3aa86d5332a50d40a789a932fe160426d92be85d3174c23994b305d111ce37c86f10d9a1d72174c5d306220ba4acb836108e6331c0a186d3196a264c4c7822301aa6612239c1cb0b8a172caac86d132522ddc5c19667105622fcc82849d0e0e1bc41ac8155241d0e9e11180d505dd0ba601b95970d620d842e285cb18ee3194aac86d10c5264a41968c6304b6088c1748cc505424294a2e43118ba61be4378860517060c443ae998311e61b4c4e68c91093a174c35886f90e0e17142e385cb16fa182c1d381e9222601c423943a7806e565c1b085c70b96096c65e832d03c23314a2e820b054252cc174cc6518c60e9c91582e8998b12740a7921700f6319463180c526ce0e9a65ec49d0df21c1c2e285cb03d6449489a847380ea0e6423981b72a9d324637c86050de21d7424e85d30da61ac438385c50b8e172c66281eb03da4494109825b073211cc5be8993131e182465e81432aca3242662c1cb0df21814378875d093a174c369870f0cda1c1ca13835907c6497446088830bb200c42438cc4992332bc2f88c90997b324c2f88cbc998b1c1c37883590b8e2df430583fb16de00dc1b086f90e0e17142e581e9222601d41cc942f198a5d342c24cc5932656bc0d991d7198950be37c87070732565c2e585c932f604040145427806e1274acb86f90cae1c1c2e285cb02aa0d4ccbf920f03d2444c0388395073203e48b995a10df21c14a9f8087284e6582907c0370cb2191c14d81e101ce01ea4e6c6f90c0a0c44378875d11e612742e986d33306565c1b087070b8e2734c8f93d706b605540c2942f30ee01ec109997f2afe27149078c6ab0ef565c37c870700e2039c07090a5072a) (ReplayFast.packedGroup 6 0x174401980c5008e053c03d822b180617c45e78829089a12ecaa24bcf80b601644374bcd8092163c0ad999497571cb418991609753021c8e5826e8da30afc05e460b893e1b42137c60b28be09ba0dac0d503692e9e05e82bf19b5140e674997f0a05272eae487a8937f2f446489566937b03d43d7462b8b8a171c31549b7844a08741118c8f2aea331a315c4730c5514160238c4c8a0733a42e285c92baa33a428285028c1703540678be88a0732646508cb719d2331465e89cb2aba326c2818c191a1a323c65a803d028a00bc10e87d08a07193c3238c9b0daa33a46628cbd1942320c64c8cb71396557401c85c50b8e26dc4de99812aaa123c5d38ba9179e2f344df860b17563014642940d0736140a602c4e308c6663c6094bab99da33ec231998e975332dc5d48cfb191205140178cb897531ad460284e3195d2e9e2e285c7174e2ea43038baa99373264aae896f19d23314641803933025554039848f060e1e6464c85af19e52f46021804119352ee687f8b6c8a073264aae85c517722f345e58bd10e1e3264aae990f322233fc6838cf1191a32ccab68145005e08842814cc580f2555265ec6570b8a172c2e481e9264e117265cc2210fa132de06b958e994333a465095548423084411e4c99993231ca2dec5c50b8e16f2656c2bf01b5320e32b9327190532ae893856c9943517ccb24c9999d26394aaa4c97842e09a415594d8992b04d4c3e46d18b8a171c36892a699230e045674c8b87d21dc2641c5c50b921172640c70f29e531f63879910984f052ca014b8f808e04046134af9971e058c57c4c5d808e012c2b44c55808a4e92628c6d32901313607c9172988703e4ad7499d808a2672619c5c70b9264d2613c5cb0b9200ccb814c2584560af48524c1f8102034404e4c1b80fe0272604c29908052fd611b80ed0da60c1a5f7c2a125b9044619a81108c13195c32382870c112f06150842c85b7171c2e482da977b05648f64aa381da1b4c2894921829606da1acc7070de265c41ac958491e703a40a881b68d7303cc94c460989ae512a2dec2390d9e18aa1d0cb5d03a22802137c0c901aa3012117c97327de239a00bcaa3032e06645fd4009801210141178a4104de005c32c870713221024a558af084df193c32c804500920b72117c017082600220a4c26729b1029e35c916d3259005e0538ac48013029c5628bc1148208bc1d0801711e626442e38b7d0e6217145bb8b830e1e19b43af8993132a029c2c7997105be0f8c00486f90e0e16f4378925d118222fc44187e7110224845c086d30d9e0bd417b82f90eba490c5068bbd0c122fbc1ad8a85029258341858c1b18fa17646448c1f04de22ac1d180f50a5a034c3d74bef82aa65fc9cc95dd18f227141b48bdc977b002405387070b8a1bc46638c8f195205241b4835b27323132490c5c716fa65e45fa48f38b8e2df439885c516ee0e845c1870f0cda1d7c11782df002e0f8c2de8af10626497446088bf1172220445590e528b20f0c1218a0d05ea2e04cbc86b88b1f171c2e5822b041908be05388f3124208bc2c78428924324842c7c58f002e0fc454249218c0a00242c788f3002e2f0405386f90b8a1bc4542892117de2ddc612875d177a3022612c60500121be42e286f116ee32b4cbf875c981365fc0c28c6a97df002405387070de224841ad4bbd81aa08943028009014e1be42e285c70de22df45bb898f132665e449086090eba4b6ccbf814313892a8e61a81a317fd163e1d08b830b1e0cb4389875f0616005c1f185c50b8e2df45bb8af10cda49741fa88c1117e052444187ff2726176419c852d1695267601a85cb0b92023c07d8028845f193c32c82d5045e3382492c08129b1163e1df832d0cb223cc1d080170012029c323840312420a640c484290b1d248632786590b8e43cc91348f3978229021d0c01707fe172c9a485c503da0524646422f8b8e172c00cc22f0419005e5e09987002e00646644149950a52f45bb40198012029c38386f1029230f400c939906b1006600c8a84829300640048cb7014e1c1c2e285c70b961bc401f8369027232541068211059643c48798213045e3024655835719ae032c4908a9f1546182496d4019801232dc00c80a70b8e172c1d08149192a083410882cb21e243cc03a8c09195631fc6109527187a068c62a953f17d6099c03f94d88293002465b832d014e17142e58369187a23cc0948075029207acac148f3865a002465b85c50b8e172c2e480f92b0655640f58cd700f217c42388ccc8033011c0248bbc802f00242e288f3133a005c0308019124a0474610499d91e626749a48991150a28341f28c4f15e126764ce8b8291e7661c5e080090cb21c1c2e286470b961bc41ab8359039629045bb8bef0c0a64a49a48b830cda23ccb33829b2c6e20ac16f8b8111422fd634886b897df002437886f90c8e1d74cbf877d00121c1c3788359169617145bb83570396195c3238b83325e23cc26f8b2897bb30e462685f118852f0615080a70b8e30942e385cb014e0a84108842d192d2ef661e836919292eee03b80790779295ecc48b808013295c004433b977631b2004c00932fe00242e391270675272e4e5848d091633ea4e5d43d1a190ceecc3879d0012029c5678757194233c419d8bbd0a0b125caaa433b88fe010c35880a7159e1d5c19d92430012))))) (q (q (q (ReplayFast.packedGroup 6 0x53c2609c6a531e13046122993a98170fa44634c0398062602603c3e327bd300e0088c03117242849f488f8980700e42f1933912e5300620793e697fb004447c4bf98d26105c99d49d588962ffa418c71d0bd11f5e9ef88b90da3439485098f6886b387472685b31c9d08be46788813081004621a822f13aa1f5c8e48247248e20c40088929130224c44c494fb0fe21b4221ac43513a91b463688033006e64b497983e32a1a25124eac22f248e20c400888e712521b444ea898917fa298e396981293ab239c117883100ce00cc01c806b0b1e25cc4ea96fb128a298c225826b04ca351c5edc79b060d2756117924712520fcc498801111ce2fe440e46d18e2a1c444b9858f131117ae01b80390d0617aa117c831002200dc01c890d0e322754473822f12e6163c2f1871d0bd217ac30d89891302198c4bd83eb0d266482117c8e703a208bc4c486d114c720c40338037007201b44a2844b0f3625ac28a8a63130108be47381d10b9a16fc418801107d6497446088bf1172220c3ff90a1045e42e43028c01125251d45ed4c018e321d84396830b0f6214b419c46d18f361b424eac0110066004c01b8247239226044ea897318022514345945505320f8c16f8c030cca1a4c019803924ba2304602c8812d2a1af24eac03700722752600d1c913023004601c43513113006418916f12992ffe86192352171132638a84c897e31e845f84bfda4ae24c25fdc03f19292fe634f894c97e71c3c95e4bf1a18624325f6c6930cce53c25f5c72d21d52fa615d839897cf14bc8364be5a1861dc41f4890897c30b6489982d297bf00fc9654bdba39a25ea5e7c6e1237d2f3627d94e48da301b403386d0978716fc9144ba984d23de24b2c6670ee925768ea86413231204e0d18e768a633c2c19a8f2a8a0b3b4c6d18e6c80232644418896500221cd43cc8505278e24c2282c6af0a0a1e4c498806700d60944ca29692802301a40338965036e1e643cb896b17522f0c00885a710260f8c4ae4011877e01a4036853100d20044094879900ce00dc01c8521111e4cc43aa8751286e17a42909331007226044a2897309f6112c8324bc38f2e26225d4c06900ce06dcbdf881307c626244aed3df11861e8c4ae894d318a2602298c5850a612e9ea9d858c92cb1e644c0879700d2019c0db89651312199cc5c815d2e6d2b5e33398d28a6301a4008812d126224a44ae853112d5298e27d8f9893ab1c749ad49d3a4f23d921f9c3f324a927160a18e30911f1cfca244531824200d401c8571188e382c75a8531260122162319140906301b4034806b00ce25523edd7cd27bd141603385048faf0fbc92a47d58b7e224c3f192808f8f11c42b646d18a261b423add475040e1d6c1c946d1807200cc26c460b861a1c6433993088c131d1c38f83192c65163e3909760886b100421a448f8e3e0c64bd64435848e1a24ac5433b8092011432f865305b907f6247843483ab29040adc4111455042e1998e4080b719bc4424059a0ca138c82f400b9892002c0788059030631ca02cc00b01e201640bc8c7280b31c14383810b001601640d18c5880b3305c02bc0330b96172462a400b97ee034465981d502b609bc6198bf7018e03c40628503088617142e3860b0c12002c1b0858f21ea30d45ff8c7118ee318419d8c6d06d614fc6348bc3057e31ac97799712aea062a005c60917ee031c07880c50016309487a8bfe801718240ea860b02b609bc61980f100ae016c02c80c50a061b4487a8c7118c20cec63684330a7e119c3e38831001607f2368c60901e2031487a8c348c130754305815b089909be37c870504de15a20eac15b17ee034406380d301e2031428187070de231bc6228c11196233ec6128c9f21ea3304cca8369036e0544615835906b614bc644833314c5056e0ad8bf701a603c4637815903a9141600780be82b7031428184430cae056a1e0c5030886174463c89c506d230da16dc6570c8e137a137c4912ac5075606281b6822315a42d540f1819e03240788bf317b604445ef9623032e2f820adc49d2b41044606780f104de2fcc3058bf901922f6c6128be705b62fc42f8815b008a5634088415b8a0617142e3803703aa274a088c0f1019e09bc0648bdb184a2f9c5f9860b17f20b6c5f885f10cb21c1c2e38be102b62fac1ef8aeb078204445f641d58ba22f920adc0f1019e09bc0648bdb184a2f9c5f9860b17f20b6c5f885f10a0617142e3997117ca17445b84111857e4ae2078c26f01ae0314281844302b632dc3048045010e30946678c9f01e2044462b86d10336336a088c5cb0b8a50d464485030886195c323953f185655cc12d84d7016903c606b815b0a06172c13785c5286a322465b8c25193e06ec0228033010e45cc07884430c12015c06287d50fb61f040888c4503aa2e9a088cccf006614140888c2a83ab0164062836b28c5056e2e5826f0192171c5d4815b1166302c0ea8b8f03362ff20eacc0b033e2fea0adc0c91752056c16d8c0d0a0609bc3058c190b961714a1a8c010ba2016c02c8c030be21134309888f0da61f5c63d825b03a9113637c86f10eb9056e0648ba905b63034281826f0c1630642e585c5286a30042e88033018a171c24e844d17f62f3460185f113aa056ccca8c0706d22b5a226c49d0a0603245d482db181a10cc137860b1832172c2e294351802) (ReplayFast.packedGroup 6 0x265c20884b12c06267c9a8815d2f6a23aa46fc8d90e4225544c0806100be06dc025804511be3d44ca88da891bf17143048521008a011c4a490cf26a2057446f81a1033e361a46fd1a311961e8446f893911c619d4a4d48dfa346232c3d0869f2222237c47688c90c66526a46cc95112aa24ec2d885212f5d22d6258816f2c051c86390987513191c86390953513191c864a8898d07c625541fc893512221c8402f806308220c348d188cb217e22d4b2383c50786057411f96030ca64d2c46c879b060e4a124c0c5b1127525ee6f8819d1d8125ce3aa92c892d7012c02385212c3525562d7893c929b06840cf8d88928b018402f81b6927b254449dc04b008a6562498d1c5299a4862494c8bf10966372493d8bd0fe26262486c00f04aa58421c3c3870e150d6e38f835a92131d4c3a694969207037487a48f9829a56941c18129025e157ca4b48f5801e44a48d848e784d2307a470d24b018202fc289850d01221aa4b09423b801e08ea306c217007e04ec246860d05d522ce01589ca910f087415495e08f5700ac06987aa903b08cc1a694f729091fa6241803101ae050c3d447cf8e761d722f9c5f3110e1392381c39327ba0e5a2f5d48727a2136414c85dd2c3d163e24e8c50814709ac051453b805a00ac69045358d2a220442084f121c5143e15682ab1f81139e6e48dbf0552378a247c66b04820b8413843f387ca090c18681d10e2e19c446088bf1172220c3f387ff21ca42e413897d9331a0ce41e48487044604fc4de436d801e1c0c8fa91b2815b1a2c12680ad05310d7e1be835f0e3e623a158c7cf2b110a9e27d84f115fd0a9629d86db0a690a8e40d91e710d623142c886310ee9029e12882d480db0a5414d81bf03d501ae35696072d5a545c98c40678cf21884b124039872e22cc1cc4037801e011c91940358e224b4cb484033804212ccc108013aa96137a008c6450caa0a72007c039001e0fcc008801300d6491c104803311ea264447c89290626101c01a839f06da25ec3ab96f0806b00cc00888f9001e491c494881d007200d401b835507c647749264033806624c201cc0331262003c01c806726ba25ca033c00f006e00e4033948312e5019e473881d07d2003c92380330e3e00dc01c89730bd219e430d82b1130100ce92b800f8b1e262400789450066239c00888f9121a019c30288e111ea1fa44b940678bd626045fe800f121a163c34b8989128a1c4c333803311ce0fac17080a680670044033806b0bd60c1401980370d165e0414c40699b9a3f9c1578fb2801f25345fe85eb0546003c27789c0801f17ac2c782a313ba19cc48687130ebe1a8c033806d0976143c247800f002202f4034803500d60a9c05d8d71181e0ccc95e8dd1118222e4b9797fd060a0ef449e8dc7083e0a946ef42a78bd6019c03684bb0a1e003c00880bd006e02ec6d942a3903a19a4486875f0e261dbc27886690d46129c033806d0bd612ec287848f001e004405e890d002601ac46088b91082220435e86b70c0a0a9c2738c0f08c25facbb282a3041636f2153c4f10cd2004401a8013006e01ac15682a705565fac64e8cd91852321c104837b066632fa480c6672f8923de33384072c9523d62f5898091b706840d48e6691af0ccc784481d8b1e26222f5c3f30f322642158c01111f2239c170801111f225ec4988929048a0ac22f3c7172795163e3cb848e8217042c80283351c69123e1f9899087fb61b489e925880b301646f443f78956453492c43f38ec20044033803700d62ff4350848f0bce0c1438d898107e6105420789291262491c1fb88e704820b842c743f397fa123c2f389810e360044033806b060a1a843bf8761006600dc1fe88e704820b842c783f3248e24c44948427103a473c7b7458f92d6163c4b989810022019c0358305006e01b448681d10bd658a44a2851509f63dca2f5c3e30ef617aa1fecbfd091e179c4c0801100ce01ac182803707fa5b841fb890d07c624c445a87d5a3ce234cc6a45eb8b1e096c0088033006e00e491e890d12e619c40e887d51a6e3dc425284bd24a1123e247879b1311179e247898887fb0044033806b07fa0c14b70410b865e042a247cbfd11ae179c2f583f1091d17ae4aa8c030d2617ac17088da91c300dc01c971291b7199c019803909b213b435e8bf1113d17ae60186b112aa179c61b88e68bcf235c4aa85eb1806199c2f38bfd185623d446d88e091eb300c3338bfd11ea231c49848f592aa1a2c46b8bfd1856300c3338033006e00e44848c1107c65db2463c3e71821179e60186670d2600442f388f707d2090c20888c68bcf235c4aa85eb1806199c34980370072474c1708c2b12122f943f488c11276220434196710bcd235e4aa85eb180626bc46b88f523a60b84602892691eb235c4d789550bd6004447b8a6311e9235e4d789550bd6004401c8c45120223dc47a88d706261cb420598152cc2240a622c92912aa17ac6018693006600dc20a8c052c720b7c1f1829511cd26be4aa8c030d6230dc62288e68bd71c34388870f0bd626ba622cc0317fa0b844948c0592aa300c3338693006600e48cd8c05119d30de0088067006600dc035868b04960c1414c495597fa10644a2806900ce01ac0368c3711961e849798954986f63546014c2b9806199c24783e3126230462078c1091b7236c9304c198e56)) (q (ReplayFast.packedGroup 6 0x25c604580b492d30fbcb2d824b06364f0c34281e52da5250e3b1987a91ab03b4a9c84550a25134e26980ab1fb1221e257844090731d2c87845d78d061db4330916904ae5c0401444c592f225a426289630bae261c41c897f0f32263c394931d12a520e689a89528baf1e6c4bf85d7128643ac41a90a10f2e47344c745d7805600bc343877d0f2e0f8c4c791cd119e233446587e7109646144a988870a361c642c5890b0c8218c43dc914c898b44f44ad873912d200c42818521098a261c38d879b2c660c242eb84b1219e1e5cb14968b02ba263c1f18cbb125d175e4a5896912fe13d4015802d1286142c2eb8d631c9625c40c49534898b20e44a18953006219cc4a584ef0056129c26288371182526a41cc76b11aa00bc01899570b4e263c8e68b8d119625c43d0868312a61c44c5e93a312fe23949a886c11a65175e2eb883921d544f64b49141130e44f43cb898ea27b1e6c4bf913d3131453613988e4a1d700ac01890eaa29712a497a514192d245044c791cd227b252c89e88cca283450445f879912a662f44bf5141929644f642a872f08c6439c4a951358e22221c9879804a22318849cb50f984660ef22ebc6650bad43de090919921dd43c688f969ca1db1c4c9cd4c87882a321a2ebc02f0062181c2eb50eb89f6130a871c02f00621c5c2ec50d7907242e2443c51b2e29200619c880104e51f7e01780410fbe221a868cadd07ce29c21afc14d06bd432639784630d3612ac28e883f09c9003e007920ca18f003cb064c4f801e313a852c00f3301428e007995aa13f003c8c1509b801e5d0a84cc00f2bb9419600790d0a00b003cc6d4fe7801e5e227edc00f300d3f6600798189f33003cb884f79801e5bfa7b9c00f2fc11c8e00787229ee3003cb864f47801e5d22795c00f2db93ad600797829c83003cb8f44f9801e13e218ac00f062938d600797749c63003cb844de7801e5a6a6e6c00f218d05ce00781729b7f003cb544dbd801e5ad26d9c00f2cc9368e007963a9a77003cb184d37801e585a699c00f23f5348600795fe9a1b003c9a94cfb801e5402679c00f2a6533b600794ea99d3003c8c04ce7801e4eba672c00f2811338e007929099c3003c9494cdb801e427a668c00f22f5333600792729997003c90d48b1801e22c2664c00f213533160079150997f003c8a54cbd801e470a65cc00f22fd32de0079172996b003c84c4029801e00a203dc00f00f532be0bb8cae996312fc6944caf82f632bc07180e901d603749fe8c990f3210b4214963707aa435c16b91132f0e43ca657c79902f64ff421490f513b932863cc8428990f07dc6434c9f842e088c7da4c9d84d2099469d4c9b9fb63f642718dc299331a9cba54c95812e12e2645c7692f6d321e8a99177304d265e15092b9132d32161f8835699071c1437d87010de6547a63cc6330c7663d43b74c718a4e148423b4c6db1ea64b2635c69f0e561e04864989a98c31abc355820a98af003c24e91e8902b102440a47bf805a1efa62ac76324910ac606782b098a70c6c9dd4c5187ce516a626c75f2a51311e3af90ec988b1cac8b04c37881a428a615c7092d0d06ae20681aa842b00bc10a4c298cde5cd260fc715321d098e3198262982314f4c344c0f8ec663b2602c7112f19300e38898ea8c7b1c4431e490d812a24320adc41902b518ae24f862a97fb19d46454bf18b9665225f2c71531bd2bfe388935493230f944c84a638e3e43e2447c5a7111d277e2e4992488a319f422843b18e3e0ec24eec71f26c5275e38f933e93971c7ca5649c18e3e530a1abc71f06ad0d7638f835c937b00fc76549af8b4e65324d2c6832fa9268e3a2967493431d7cb97499f8ec260f24cbc4193035264638b8c5293131c4cb1a49818c965ee24aac7632e55254633c962e92930fecb65493f8ed6597249dc6572c8124e60249594926f19a4b85492d801e128411c921a923f0e0497649178f4242fc18694a30c660f0a48ac39d072a0414b3948ff801e05bca75967891e3003c32c94aa91d7515c46748df8e36459a3bec71b0ef923760cc8d8691b30f8c2c948af87f254d200dc01b13291c862259062803725bc46c872112aa23ac27a88ff09622374b0188af122a006c02288de803725bc46c88eb12aa1c8427a88ff11ba12c448a801b00ca067c8d188cb0f4223c433e943291e3277c99c89d6915f05740bc935102de5d6433e89df13ae24fc45788f0922b012c0228047329e3afa46fc8df1b51244e0d081a91ce123ae47588d891ff25244b7893711b123b637686f30ad123ae022804711d92366390801b00ca268446c89a511ba265c22c806100be23fc0db88ea91ff2684225899e91d701140238f471bce067475b48e39a663d6425f8f4691bb255400d806509621a1ca1948d991c6232c3d098f3133d22be20888ae8e43255439088d911ba245438988e311961e8495e90c3132e4d4447548e380964fb49f491cd134624b484b88fe91bb24e44b788d90e4225540228047127616c4476804b09ea238c489891f301e245c48d8711239a232c3d093a326a22372471c9490a42011402386832eb2433c9a8816f030205e4b5383eb07ce238a49cc96f126f011402384ef11db3b046f888df80c2017c02588de91b323644b7806100be012c022804712a213bc7608df111bf06dcca948d991b21c844aa88df126e) (q (ReplayFast.packedGroup 6 0x397c0cf8ef09b8f04fc09e81351cd11fa60ce81a10fd23a526d2d53b0f26371a6c8c045257d35d688797649a9335dc6c881a1033e35d2695c71f07721d7268ecd1d019e035c6a44d1d9a56034c79240c7aa96367c0638d2a9a2b34746d280d3019a34526d2cd2f018e369268ec0cf01ae032468e4e0d9c1a387298bc19d1b9538367068d729c07050c09b8e02949b17c45264dc790264c5a6b7d441287e371a6b5d4ad1ade35aaaa6c8db033a3a32aa5c0cf0192345aa9dcd77262d30de59c8a3f15de30dc5b15533885651daa93d7290d56549c01455299bce1102a93c08b2c320632a22c6490cb6137292ed25d0e1e51128a8d15113f135c670b8e09033a35c2406c223027e2032a5ec13d2979045e09f811707594a6e129929b05ad53dea7b950d89f613c45984a498446203640682e6948b1ac45218a49148954060658da4a2cf459c50a89f8a2cf1ac4170916722a153ee3468970a9ef2c9cc3f8b20a0f711f483d54eb8ed204ac3c69496a117421c2d9908aa9870124a6140a584ce02926c1c03d1b05539606580d11a29048e0798122a9af28141708a38a99b067476654c39a6e00a40de835c9c1b067470654bd828204d47394e0b826e051470554ad833a068470354ab833e362a758c19d03423ac29d4c5cb0c8e1c1c9d4835aa947099c502548994060b8451b5483820204b2a35c48d2259518e408812a9adf067c6b7546181ce1452a2ec09505ad516e2ae8130a8b3052c4e58128a8934584520543d8d0a50e638e90d2a8670564ae64fd38ed2194432487670f3a3ee63aa86d49f6744c438f83869f571c7c1a3870a85070a0cb6a4ea79d4e3f4c10e8f809d4f087c1118f769a4f349c7538225042e3ee2753cd271f56086c7ea4d278432089c1118fb28fd300f46938ea71d623aa403f82272b96487c3f45431aa42320aa17c6610b325b62a13c559190550360a790989e8f0c847a350f78e5643da769c3291855396628d913c9b233964769819d1b2136262098a2a9aef36240d3819b034a35da6c4c5050332065c6c043878a960e1a409d4091026065c6c454099db6204c6d55401888234da8fac24523e94ffe6098aea900b07dc2318804a7f319d4120875f09561a8c9fc889110d2230494e86db27454fe637286d929d14f7625284e4a79b2284c2a53cb87d2090c33a993107854f0e3348881106e1304c2786b6a7772bbc4518ac28e8b1c7c2e38745298145a665c91689757058c5d5423b82ae03ac11d53af848e4e962e286850cc10db6383836ca7374e6c28d90cb27be232c45c8787234e4ffa9cdc417082210649ef88b9234e45d492c815d145e2acca098adea5a34f2489d92d09817090c6055395a1ca4284189840b29ad311e2558695188d4e4e38f97b2a6c719d4c9e535ba72a466a908c72b0f09201605d86a3238e59dc40286412421003e022800ea6ab08c4140830684fb09f49a9c1bf03cd20ce0a08145028e384a3ddc0e7092e5222232c49f28c1028623d843309c6028423288330f754cfea4b94ec822714fc0798112a67705642c251c9a826094421186af2391204e0cc8812a62f363c767819d1ca94c262b890e131314c067ca90090666390a953c01f254d4bd60e2820ca5a7047c9348197033a3662960cda51e360aac7924a1789de285a568c72d0e521cac5684a1589f6285295fc0df00f52a363498a8ca56f011c0248392a54f0074195529986161cb4bd0529388221f54b23529182c65dfc9e6528f8a960e6286bc56f2ead355e0e081ec9a7f61b422590d6953f1c5438c8a9e9753355c5d4826504d6353a5d4cba91a7d4a1605d8788949329742788a4896230c4c1218e1494db1c542ea4a6994da102c5344a1589e2285257bc26b15eb17445024af3854e2bdc58842a7854e2bd427a8af29aab099c6aa514b8d26452a939c6071735498639b861b30f1495e10f925ea4ab0094013832aa4a304fc0a38e4ea49b398c0ce8d9aa49301e403a8584a48f1744243861685930b249258660a48b18c436d858aa47b1c4c1f398c2a46b10440b192f8a4670c740f452318a42322a642c31b190948a606180c1003e01c4104522789e24ada90dc2230fa1485e122840f078d483e25a909a917716e445d8774a41b01bc1de51fb86320ecc1ad51dd82ba477271fce3f06663e328fac697112547a622592c127894776335876304821a5c17086bd113e4614c1490a8a3a71c64186863ea39f1ab4128841d040e504c8e4d689011e0b728e1c66909f6614a8d9d0c3141946c62f18b76a3334ce45ae4bc3861a2f0a8c1c265065e27aa8c0c34903cd45fe1249600a2f7126c8bcc43908b545de11b823305291efe07a9990800b001c002800300021efca35517381e6560248bc3e7122d459e2788a2e8c6b18e431a97f0a2c3641c513840b1455454659282e11459453602481bd1b6545062e2871d0e1544f698b86e2a26b5e8c37150eb8dc61e143c3886b28012c06342962495930c641ab4a5182aa5732527c23106ad1b8e468878511a21e1c527869f0c761cb437188d131aa4fe4528877f1036161c56485af1c2a415420e8b00949f2344c6a93f914a21a7c3508a4e94a343ac3cd88d114a143ae3cd88d1232a2dea528d1a30f0e226c52845418ade1502528ca5122722b2a699c11f232532ee25580352d8618ccb16437184520dc24bfc11b06b5) (ReplayFast.packedGroup 6 0x35da6eec14f290535de35883050f2e0fec1fa8d771ef61fa498b86b51be535de3fc8d771eb5362ea3784992ec61614994939703ba46440a7870b07260f441a744cf85261e4c3c784cf0ed2091c87492c527a60a2433085990b55133e3c987510e960a4c92487590eaa43a435883051b161a2c92490e90ed2657c6ee943d099e136a6eec68b2b661da4a37887f260e1c2cbb283d12a020fec1a7927109b9362e149817f21d24b14874829302f61d64ad987690eaa1e3c5808d250e961d4492486b1060a50f4267827b286e34743c983fb07ea357c72995fd1dca0d8495f87e91b1635f401f819f23ae37746ef55fd8eb256cc358924921d20c14a1b87930f2e1d54a8092bf0fd2362c0cf88f71bbd3b9697f97652de211bc0138208899f51bc2cc92712d1a5782149c7512bfa0a4c35787912b1e036c0c3850485271d44ac795fd04fe1da414986611dca1e4ca2f90e9030e1d5414386b1099e3672772d5fd04fe061c1438ee528be0b62267c4cf286d3b9606d850498c306f46304e939d26065c77255e3a1d25daa7ead0e92bc53dae55a8ab3157230145614e9bb2be136213cc28904f1357e74d8d5f1ed608847ea55fda1d21d443b483fb1072578ebb5818c9aeb4bfc6ba55e1a72654ba729ce531eb12c0624c976308ae2c0421b827aab1f053cac755df8c8a19543279393053154b6a9687070c9e5d1c1e79890aa5b1da4385952d07a25a64c484d918472364276cce751e7e069476c450f8a1e139aa77c607157d2a3e5508f1b151e29cc53b8a790e1e53ba1b2c365225d44b60a1912cabbb13ec59155cd84564bd2ae5c6470cb20a72ae4c3ad202556c69fe946d224a0e62acac6470cb20a6aac7c76902564dbc3a09496ab1b0e2c10653778c964dda701c6452fcd371e7018dc6a6c3124c23a427b84f64d82a75c14f29d5562e34584dcab13024c0615571848655c2ac2c2392cf52ece3498bb2988f090c1f48c46aaff55fcbb255498d6a4a5c92e94d69b1310246c44fcf8d5e0b5a7c7cf6d1f9e0ccc7154e27803e0244aa4410b82163e3c713541b883e506aac1cab109f62aeaac0d765070a55fe2a687f89aef35dcc48950127a223daa56ca5f07d627c2a26cd57069e450287fd0ff28994b0614895e2a4e3192cb9350c988de10f4927505b94e613d453d500f8cce19945ba4ffd95d6181c5744fb5945e0b844fd4f878902497a78dcb7116a22ccc8648b5c9c7313146dd8e2323ae37448078fb50be20aac51d4e2f9e363d749608f4d0be228ea711c4870902416a708d27116712a865508e2f1c720ccc7c34ccf8666404a5c3c18d050e063a46bce1111ae3c82550ce2f06620cbc7114387a92e0e1c9164a99970e2d9a54bcb2709f62db2547ca8f15422a648648a9691ef23dc5224c898b8e3084aa78c89199e3304a568d049eff1c4cc964e2f9efe38bc19a8ffc9b77010c020803d1b7555ceac2823105024c44385555d803e55fa6cecd9d28113496016803100563492a97d5d328da5572697c22d06ee4bd268ecd1d1a5d384e0cf819d1bbd360e0218d829b8f371c70081391c253a361b0952f06c5395672a819b032e3a3272acee1033e39526eec4831bb95336021803f1d75401e6f881a120993deea668dfe9abb3574ab94e9b9abe3dea6aec13702863a2435a8e9a9a8f35746a34fbf811e0b2c0614d1d81aa3472697cd1d01b203446974fa9807e00f46c34f439e3e12e2691c02d005e00ac6914f1f80425b6a783c0e132bd3b3635a908e870b5bc487d81c5070a0caa6d2cf07032e3b326cec8131b4a367478bc6b51d0937d61b48f1e91ef37d42788ab3167229cc47b8ade9cf34c5c7944df5945a2c9c5588add11ee29c26d6cdad1bea39e2743cec5033e413a6fac1a91e85347e68f821f044e3ea21b5ceb11be90d8e1b190071d520da47df436386d63a5c1b18e8686d70d941b58fb49a930d941b58f168a0b3524282425984b255fe0118174aaf71934c855573826e050c74b55018e821c0a927c5c9249d3676a668d9c8a6306040be85309da306947684e859dfe065c7614e5b9cce1ad473c4e539e4e1ad47b24debabbe1ad4a668dea9af300fc6bc4d939b26067472d4e1f9ef20e626c6c03f1d0935be06a8d6e9aef1fe4357909525c914162828d771b1a06a47294e179c3e385a732c3631cc9225ea808d6e8a6314c444b556d832e067c77a4cab8e7e1fe46554e03827a380a6c5cd850d6a362a98bd3171d2554b63b4878d079a1c2a785c21d04463c2aa80c0d92a013e0e057807a9abf089410e82232a5a3e0a6aecd5f0d6a35727bdd52d1ef5558eb0c80289aaf355c0f6955d8b961c2aaa7ca7b09f629c2a96c2132a5a349a7bdc21f044e3deaaa6c2651409387e70886b51c3d045e1988116a037087c80d554b865e29f42e89062aa770cbc53e54ad865e517653f860714f944660b58028a0370ccc08b4e85808601047424d79808200f46bc4d1f9f02088480d4d1b833e067468d87931a3d3d5634891189e8b0124115807a9c1f13b47a2848b08fa4c1c7aa45318a620cc41998f0c912f225c709832f1c1d48be01e922e9f1f3e0c1988f8e9afb373c0cf8d7c92430374490543fa87e3b840d48e54a88303d4ad8543f834e068c74652bfaa9a35ec98b819f0f263712792c5b31fed1386212945d02e907f624d81fd09c1271641989c49cbf)))) (q (q (ReplayFast.packedGroup 6 0xdac05e850486d70b54b4b836a8a77347429d8c4098d31e4c3c587512bc623dc3b4818d0b56517c85295b50a09311e7b58667158525ee25980988eb743fc7c7434780d243a492488f7188e05542c292ff2ed61ac418387510f1e1e4c3b48347214a591441c94a712f614121a3c06921d2492462381550b0a4bfcbb58a510d620c1c3cb87510eaa657c3c587930ed215bcab78839223e4ef43ad85e906a60d1c0c8870b2cfe02d23adc2930eb6421a149ca99152e0a4c3878b1f312e2c5a623c0692bc65bd403487932bc643a40c680b5003a56bc28242af855e459c7f14b018d6a39e2579d0f325ea0d6a4bdc0c11c4e02fa49cc03f1d7d225e7bd8dac901b4afc79447f78c8e195c26b475b9e36181c5758a07166a2dec6238b5e8d734b349198354855f1ac41808a4522ce139c145c2af1f5d01a603480b305151aae07c981c887b517c6ce43859a4e5b146e38e17112e3d6c7078f39005a0cc435c428b80d21ac43aa879721d24924a1b828b02aa29440be9099287a5d940c1838528be25ec07c8cc0870b0a2c3c98069030605f4b228d4686d74bd41ab4293952e13ec5a78b4132062d9a145c6b121d249243aa828b2de20dac3fc8b932eca503497f933b0d5650dc3a8875900d20a4c3b4945f2b72009421d843d127243ec1c283d31b390dae3cb87550eb201a414592ff26761da43a886ab1a062c042e38d75258243a4bb292c5052624e43c9943d2492503435894372b7210f487d85ab02de5a9c92a875b229e394c3fb836b2026552c7d047f78d622a5c5228af31202416a145c7550ed201a43a887f70f22340ca1e8d0502f20a2c3cb86b121d250dc92487590526517c64496c52d4e421463481cb065e0d54aa747f780d234140bc828b0d6243a4a1b92490f2e1d5414998910d5e517c9b0914f0fee072c630880d287a31a48038e2e901b4924145989105261ac403486af229e1fdc630945f1a0a05e487494370eb21d5412d84990b0a053c7298d6f2c7e35ac95f96a70662143c4064d058526578c0c74c89829e04aca7580231396574c6444d03aec6362ca33428b80d21da43c9874b0eaa1d643a8878f1cde578c58095b311ee1ac487494370f2e0a4c96293610b560a2c2cc893891ef01940308584851716ac2cb8599088205a43c999450f1e02a43b490a525821c2c6798f7904920714a1782dd0516357c47b8e2f06d63a346b78e39257d2c06149818e92f704ac6604939a59a0d5438392c080d30a4c3b4874b0ea23d0c0aa8a510b0a019424e80690d16136c32b96e7096612bc41c911f03b600a2034c6b1052601a48749249127262447a181552132161424e87552eca2944a1e879716020c14abb909526de06dc7b1897b153231a40e5927a998350244098da51d0a364c54c85d118d12c06358829300d243a4924893931223d0c0aa90990b0a127423c87552eca2944a1e87970ea21d2c3ac87692b2a0a5458094eb1072072c196834703b637748798d271b1a06dc68e8e531aba44ac40795c918d32a64a7b959b0c0e5772620ce0f0d73385c72d803f0d712e4e15d830492731abc1828e0280d30a4c35887930f1e43a492487550eb201a432387070cb2195c281997f2b2a340c6849343127200c496681550b0a315c23c84db036e310c00595612ace66546208b931a0a33046378363044e475a620cc4118d101a687486b132be43a43588f4314a23a6c7a181550b0a01943aa924921d24264bb287510ed220e43c9878b223e29443cb87590f1e0a4c0db80691c6202840c84b938d622bcc2049582814305b42cb94010e1501a69cb93350d620644ad998a1222e01a4182824705ba43ccae6835680d32e4c12d829527a643cc03483631ed501a654c8a4509ce143c0348d4d1fda3fa430380a09e8743a41498f17aed60652737d7631b16456492484992ec64ca422b8d8b0b0a4e5c92793a5029e091c38142938d620a4c3aa8e6f21d23c5c05994369e2f0a1cab74e6f85261be4cbf86570e0a171432386f10ed21ac4874924907f654bccaf84db1a2633fccb38a989b0700fc6c14e23812e3d0a6eed0952a85362e24c96a09aef010c01f8e6e9a8f517c2824b01806200ac6a349d3a5a63982173cda51e2e3a4a149c29303020b9a267c49908725792173c2930ea21d2c2678d77278e0b9c249c6af0ed21a2cbc796d885cf133c3a58d77052643a4962817b0d62657c3578795080a1d443b4946f212a48b49e38247054205fc0ae92490f2e1d541f18b01287a362c17382890cc25b642cd83fb0e160c24249897b17261ac4579954f1bba2a62249cf5b13a62a62173c755287a43a496286b132be10140bd815d0f2e1d443a5875907c6096c3b483fb1abe0b9c24990c885cf349468a8dc71f5253347f982e70fea423c71187ac9f532e4c3588af32a9e2a641868ddd8e2e4c0c54b4d779aee1ac487484cf05261d443a5995f27a243a43ca83cf0d62657c9a8893b264d35de87486b1286e492418284cf0ed20a4c0bf817b0ea21d2c3ac87551aee1e441e794eb25de2c04a1e842506c20fec6c58d5f1ca63774249846f1bd7598c78f4ddd9a4a371c68e96c5262e0eac4078fa923ae37ac711908e9b170a3c13d95e10b365b626bbd0e90d6250dc9248305099e1da4149817b0ea21d2c3ac875531221fe432286550532362ca1e95e10e123184a298ddd258a) (ReplayFast.packedGroup 6 0x3c126f5c3d308510cbe71e8e33065e38926efc13d1c653776016925e9b4b45ac35e4d9d8cca19ac5024d958d7207ba684cd091c95364e3818f62891f072c2474d5d9bfa415c0d38f049a9b3fec6ae8d4c9b0b3dec7b34d759b4a3d9a6b7d2c503193226bb18d8b04f6522a5d3c51b174d031e64480c69ad73a4c7944d5f893a13626aecfdf1eee2bdc7f445dfa6a6177c3304913a096244c6f84d478b2e5b8a02ec4f509fa017268bc6550c8a0a64aef834e9a13404c80d8fa09a0b034c06c80cd1a2d201620988049a0701c41de4cdb887214aa667d6450a093306a2695e493c32db45988b5b18062d0200bc01713c1322606a94e498d31a2c14d4c479b063a3c7598ebb1c123a5c6c28e7d08f6032c92b4c418a1e39746ca81a91ddd143e620850f1b0931060d381a31d512c0650183eb14f52bce7f8918320252a866e48e9103463b8a547c2332621274ea2f818c91ef1c6c46ec3ff21e1225e6a3818c90ff3e846678e4a901b08d498847e98ca603944b8475b93a64b4c46e92688a1f06946ef44e7aa1a2c5c27a8b1e8517143c273828b1fc507960f291fa8e073c0c0cb8eca8a770d0c98844e19a6a539404f443d848609c21c2c70907310d1e94b995d3172143c518412d9cea06a46d4410b9e7639c40d28ed481433c8c0d28ece80d3042cb22924921d2042c3aa86b132be01a418380a1025a05dc9628293a10a2c04847412da49243a408587550d62657c0348307014204b4a2f81831b3904b6096924921d2042c0aa8a510eb21d54358995f00d20c1c0508293036e030484a82cb09b20b9c7998f291eb6396c35a8df52b050a4e92490e9021605543aa86b132be01a418380a1036e3672096d24911ee43a4085815500f64bfc52887510f2e1d2c3aa86b132be02843ca86450ca61abc86984d7018206dc660410b8ea21e5c3ac874b0eaa1ac4874995f00d2492418388f701421da408583470f225daca38838528be06040448e53025a37ac21e956128de05d4a61914d09c20a4a21ecdeb1c3e109421e82d7049e36ca096c76900d2028487486b124920c1ccaf87550e961d643cb810b025a0d1c3c8976b28e20e14a2f81811ca61d4447b856f13ba506c6868421218e0f4c1ea81671dca1c2cb5d968d2e32135c0f78663151e13867669316870b43a408583472ed604b43a887970e961d54358995f00d223dc0508769070a065221ec42505ae138432c946e870b0f3c20184d91bd665fc24c845b28de09f46e64347825a1d2c35890e932be492447b80a10f2a19143298347029e57c403d434780d21ac4874995f021604b43a580a10f2a0d1c3fc86af0eb21d5492483070e06083c962853b03020e1421e90068a7743a4050874b0f2a1ac4caf93d1025910f644b86b510190d1e329864502f250cc26d412d821651c403490e90d62492418387590f2e042c1a3843d2ed61e443a8874b0eaa23dc05092c50ed206541e78deb080656e4b7493a90bfa51bc096909515e6138416b824f19e504b6212812d23f60c640ef8ddc868f01a4874810b087a51c41a3443d811202d21a3d0e902160284c4880690eaa1d6432286af2bc64b14358995f24920c1c3a58769068e394c40687e922ce37c21a3c4992ec65ba49949625228237acb929310825b0fc421291fb06325fda085c12d02161d4435890e932be0d1ca75836bb2fe1fda1a3c06901421d54af190e90d624924183995f087a3f5213ec4d9004212cc9ac412d82161d4405098910c9e194c32286b121d2657c9e884d728be50ccac78504821701a487486b124920c1c3cb87510e961d54caf88f701421da408587911faa02d4010801f003a5ba46d9852b2ade53ec2f481e727265dac0c7410b80d243a43589249060e1d443aa995f0142624432795e3031a512cac78d9c81431ac4874995f025a02840858a5102fa1362085c793025a56cc08594a700d21e3c3aa87590f2e028487492c50d624924183995f11ee0d1c0c0827d09b2521c98382d92eca083c1b18abb156e2b0c55a8ad715650d1e35c89cb259a3c5c9d5831d09a509f603490e90d624924183812d2ed64b143c995b30216529c196878b0f1e1d543ac87510f2e02846e3995f11ee1da41f1818109b2521c221997f09324c1c43f82d928de5d943859393041e0c74af28d270a7632e4a8784dd0cc64afc358954882171e5c034812d0f1e1d543ac875101420d1c20190e90d624924183995f0ed23c5c085829303de09f42e296bb2e310a4e2018aa1150629cc53b8a7515ae29ea085c2932e3207bc08542938f1e1da4cbf96bb04fa042e82d84030eb61ad408540a1a1d204b496295b300d21ac492483070f2e1d443ac995f11ee1e3c3c587930ed20a4c0aa8a5101f6161484c969d25fe529c972820f0142311c1578362814342942cc80a0852704b4874976b258a01a43589249060e1d54caf87930526394c82581a11be10a4e874812d2ed61ac4caf806924920c1c3c9878b0f1e1d543ac879719b60604ad983470806529c96288f70ed215bc2d590a50b2e4e4c1b5931905250dae1968dc715e64b94693853b22ce4afa1a3c16f0b5504b63a887590eaa1ac4874995f0f1e1e2c3c980690ed20d1c634815514a2161497f87f71072447c1b5812d28ee58849eb818909b10dae0aa858508aa529c52890e90d624924183995f09b255ec05581830312)) (q (ReplayFast.packedGroup 6 0x8f600a81231fa61ce447b879702fe463c38285c70b9216041ff91310b5e1f1a091c6b10a1600540c48015030a1ac43a8817f1d1e3a343ce8769015b20e41a28eb30a9e364a00ac0ad0eaa39bc00a818702460604358879d0423517c2a887930a09048e0568fd30ea200540c3879702460604a2f801b0aa2151c2d1918f011a12d48328fe708521412091c7970b5d005635880150246084404bc5210e72598c4b5859d2136167c04b86570ed616043aa87510f3a51bc6d790652b0261847ab4211824600542d381758d621e72091c1750e360054290876b015a1ce42c087550f2e006c091859d2cc6194c32b809721364194385946f1b5e30ac1958e392515048e2c18755015a05d40bd87970036057438d80150a421dac1a387390b0214f41f1854d0aa216647f3934b07fe05b4852870b0612048c96e92c5262601c4988915d2ec6394c2208cf320ca07146f584e71d0e0d8c76a92371589048e38d876b26963f9c0b48d1d01de01ec10884e70245084638d876b214a1c2c9a589730882355c11e8cf28247084c6c18dc719820d846b8802d02463d747388f4d01e63a12091cd83042200b489783ab10121f140918ec509023aea108cdd1033a3a5a0bac71b002a14843b58347015a1ce42c185a3231e167c32f8653096e12d42d3854d0aa2006c3aa90650bfa06340db95c730ae01c421492e503aa139c2878eee802b02b43aa8e6f015a00543aa83f92ade1ac43ce87510e72151c2a887931b5e38944054015851e02b47e986b10ea2160c3aa83470e721604249879d080655bc75982af02f65574a378175002a023c04a80ef00f60a4c2a3854d0f1e1e4c9c989c12eca0b6410842af9c4a06346fa81b71cde01c4ab78fd30a8e15343c787930a9e2704bb292e525ea0abc2874493815a1e5c3aa85af1cdd0a3e1fa8755015a0a3c2a88e6e851f0a3c3aa80ad1cdd0e162738912851f0fec1a380ad1fa61ac43a88755080255bc3ce878f191234942a787930a9a1ce41c284e102f651bcb6c98a1254e394c147836109ce384c62343859c4a37d4273850e868f02b435883472eb25e44343879c86d75384c474347870a02b4a2293d106d6160c35887510f3a0d1c249855129fa623a249c755015a39bc1c286b10f3a124c3aa817b2b8e02b45504347870a1ac43ce87510b061d5424981b700be02b426c94450b0209f41b58739068e100c7598c371cfa1a0c6e696250a4a4e4a61bc6b10ea20e143ce80ad06d60d1c2018eb30eaa124c0bd95c715410d1e1c287510eaa124c0bd95c7015a39bc1b594450b0209f4ac584af068e1ac43ce875515431e4c405caa11bea357435a850e870b124cae380ad09b2521ca22858104fa4f441b587390f2e1c6c34383ff08020fe42d7875509ba12bcaf283472a2e0e14b4481d51c2d124e05694450b0209f49e8836b0d62124c0c684e18e721d443ce946f02ea0f3c1e8854f3121124e05687390e361a1c26e83f912760632056c5810d6251fc05643478b063afa056c6b1015a65fc063c2db0a1502b6358850b0d623a643ce87690b0652c40c687510e7202b41e88daf0a9e152c7838dfc815b160ca58818d0d621d4439c8e990f3a1da4a37979102ea023c063807d09761d54276858128fa02b4201832d1d66371c1a396c51cf2088c1d6880b243e138404f8d1b1a510d1e35887510f3a100c75987390ed251bc0ba8095011e05743aa85470a9a1e4c3c7854f13825d94b6c82d925ea198c1a392bf1e4d02b60c686b10ea21e743b4946f02ea023c1f183fb0d621e740c684930d16096c3b4946f2aba3c7c0ba96d92a4e01f4056868f0f1e31843c884711ae630dc33386bd113e1e847bf87710e2229d26b9cdbb1a4e031c2628dfd2b460d847588d73055a0684a6c8d349ae737bc6ff8d731f0e374a758cdbb208e39148058f8720b13a6635887510eaa0f8c3bd83ff08020fe43cb850b0b0652c40c687390ece51bc0ae84ed0b021ac476685211d3258cc2588f0728fa15342a8830909be4c442218cc122ba3c1475894d51dca5ea40eac1d502b610345784ee58d62295c0ad94d731aa233c4658883217e0f1453590b913e53ac65d98dad9dca3c246d68eb129553c267fe8411220d3c1618484050856425c5d98ee59b3a3b5435b889f113a42fc85083c531aa2bc276ad45d1ffa0f148f388d331aa2df45bb927314193b3639c85810d6224ecaae8f1f09be5794a3e81e69d7f011cc47854b20c93ace3b48583311e152c4e047d58faa0f1274dc547219e16ba74cd9570a153a4e021803d1bd933069278cc09273010c49c48dd8ece2372267c4992aaa1d543a8883906a60d14cb684cf19153a3e3b3873911ee3a36cbf82da847b071411e4e8589024b2a73ed6af2a4a148c2b643858b021364a4393d109ba10dcb5795e524c2545c23882d7070a15b2737d0851d9a3fe2376c6ed2f35396e2ff84709c7307142ff4daf8eda4ed21c2c385084d35b69a5879c90a335b46e083331b5d175642885d49c6742146b484bf20d938be7858f09043e3c82713c2c722193896ae3818c9c3f050c09b8e989c2f4134b9e8fe49beb37d477e4395aa2e4c441ca4e0f9ece3ca435a8f5a81af383c06b80d51fe5383e79480d91eb50bceb24842c85e30bcc178807a8193035c0648df29c133f8481e86b5206937f66fd8f63033a3b2a6facee30d6a) (q (ReplayFast.packedGroup 6 0xf8c2b78d711ba237fc9ef8b87117213b48508dbb27da4fa48e6816f244615346098abf282628ea6ffc9d715062c9c59c876b07ea282c69f8b750bc645046c5968a9ba337449ef88c11172230c42090a10da21e8c56f934115b937465778b39164e13bc2da86d110e135c661488dd054e527c33e83e30ade37449ef88c30f4635c26e8caef19760f1e1f19957293a15340ae8c1316f6465446590bf242e0f1c51f823f318130a646e83e317061c4461482a7293e0a9c26788dc9b77192c3298fb89ae312c4a4e818130ca16d2267c3e317061c446b884cf18532ca459d867309de1dc4460883718523744c2c44cf8cfe655ca4e84b122061544c0084ce9ae32e0c5788403141a1824a238ac4899f10ac0ea84ce854f23741538d711b760a9c1fc88dd054e35c46ff8e0b87c62d8c9ef88b921424fb49f491cd157228d48e78b5e9bff23741538d7107c6374e9cd8dd324b221ac46886e3273a10645618a3f239e47345bd4d7196960f8c1fc8b650ade2e0c59d8711180635c43368dd1888646c2153c8dd054e37443cd8df5967e2b8491a8b489bd7591c5004dd191ba0a9c3cd87d787c6374457287d716c537461f18dd11ba74e6c59c4dd1a4b221ac46186e327be32ee2088aee854f2d2c46e879b16760f8c5788b8316ca0a9c1fd8163150a0c3465d4dbb87f2368e6d18b2a9b5b1dd492287729b470f8c59f8d1b169127864f08a030cea2db2153cb8316ca0a9c50640b18cfa1884851850901620d1a6cdd3d10da936461dc807a9ae3146c94192589adb0574ab84d1ba30e43343b94cc18d326482644d1a7310d237600a856f11ba30dc1fc8ad498db1c4c9824c3791ba00541f1875132da35b45c08aed14122a045928b3708221fa25e5c41122692b565a38b7f16d62cdc59287112609237639c80150ea21d543ce996d11ba0fe4200868715aa1484cab949d096215442a6818130025d646c1947d1ae245746918b8115da28245408b3716e610448a491a295ab00541f18a9b96c22e042c98aec94bb2d1c5c08c371796287454d931d2c9e4b443968a5d02ba504c56a4c37a7be22e48d38b61186e4f240cd91de986f432c46590ea976719b460143038d321ca41814b87a5664f7a47bc66d118d20463368a0487e723041f994568fd31a7c33b82432c8e1e0c8f386df25411dee033871d0bc614ec99542a78cea300a00ac0151ba2195c32385030886135c2738cfe82eb56445b740158d6200540ba84010ef61d9c18082a70573037c94482b8854f1ac400a8175080242448f682a6868f374c26e42a78d6200540ba84010f2e1d543bd87670e7223dc38d830107fe0fe46e883e3068e151c2a8854d0a9e16bcab994d5061245745d9838502ba06042cc9759056e36b41b18123054d0e162d7818d1d361fa4b0143479bfa05d46e880150f2e006c3ac87550ece1ce447b871b0b020ffc1fc854b10220e14ab9870b22ba0d1c5c38d1b09ce32225c3c4e1116e49bc82d48b7916e06846cd48b7aab63bd2270d04d1eb6066c77f4387a26206321c2c557070d084602280df23964b1c8ff8d911e8a0084178982308e2100c61b88b682eb005435881750a421d443ce8c8b0e7e169c4d7952d0b02160cbee9223241e194c25a840331223de4178842482eb084400a8bbd1ba205d42a885af0ed21d443c9854f070a037c963945f19820d140c644cf9b76378a0bac015177a05d43b487510b06133c35790953122623c15f8dfc899f1d4400a8bbd23fe37f463680ac84231ac410897910f39084600a8bbd1ba21ac45c3879d0ed21abc26784e11b4608440c64da3970e1ac43ce86af1b46138635885810f3a1da46e8818104fa1382267c189099e13626d1c0150d622e1c3ce86af31220afc5de8da2970f374400a86b1282a0c048f68289264e0a1c1fd83f50e72196c32984af09b25abc38e96d921e22e1a6d1c6b10f3a1abc39f87511b461e542a885049b471e4c636881297131abc5c882512b9a0b721b1cda306c613d45c44dd3895e5bf26cdc19b1b35374635898b100290ade15b82c10cc1371e333960912c936ee756819d23ed368e27d8362855f50fc1574d7ba2c2174e2e99448886710cc23d84669027204c92694089ae7444c1fd9124974f058c5d34d718ed658cc9c993109abb0cb40f64d57afba3dca149c29318e9031e281844328fe031a694c25b0805348676081a91be1346e0c08f1f2df93306a2f80bf031a0074b4e4c89a00e3d621cbcf79072d31b639f8769070d2e4e3498c6c806702ac01949158e1224524e2d6c71e7108ae1158b92827b04f44e240a581a20292409c15d10252eae2058baa98c31d8cba74c478cda497261bc3211da52c462048b10800b033c0024c2b8cce61525d7c0911c4d2e463a0941a954304f47054973895e5f7a4b5c233230123c638388f091eb26bc84f48dba56e23d2459c3f11e551836017860c83a700bc0e94173883a05ca2f5c6850bd517ce34d85f29017033c45948098ed63dc23eac76b1d691f1e38f8e308f8b1db469045fd8e863f6a287c68b1c69124e32f8da286c72ebc2788b90868f14843b5859d1b66598c3298bf1038a396c61542af9b8a35ec0d28d8e8527337c0cd8c5a851f1ca498e423daf52236c6bd819f1b3d048e20887d4815b63e47b140158eb21ac400a8185047a1e740918fd30ea21d540bf956f0159) (ReplayFast.packedGroup 6 0x167c4c3c5b12075167e2cf83ed289e16c44c387f38fe63d8a4c3cdb30046007c3b586cd2e7204c46fe80e1249602f412787da92b759143ad481f8a12141c03d46eb80ee51922bdc6c10af5167e1f68d0d0b3d16a611092468b3f0fb42cf84b10b621bacb01459f8cfe0fb42d8881f0b3e16a429490891ec616cc0c8818f210a551436980772666047240fc25b0d621bac8448f63028a16cc84286d30d9a492c9bb8ff9211e37ec0be8225091a00f4728802d2ac91baeb31876b0b3a595408486eb103e02544a5c2490051207e3b587db0fe742142d990888dd710ac0ea8f3e8c2f0e0c3e745a98b3e580c294898087db1e741f6861716b62dbc5b68b1f23162cc21f6c9ed0c2e27842d483ec8af71b242bd43ed8d621db48448f63028a16cc84286d30d9a1b043648ff9211e0354112848d07da1bac2bdc0e712e10fb635883bf04b6092c885965905de0a6c04687f32a8a1eec25c881f00f2178c013857b07d91bae6b4802b04d223a491f461793a227842d486b121123d8c0a285b3210a1b4c3668ff9235a423c06a8225091a185c5b28b83131e264c506894b1675185e246822501aa051435886eb0c2e2d342b88b3e8c2f089430b895f13fe256c596894ba7f24b6a30bd4f315361c3c4a5894f0c2d1bae06a8b63130e262c5ab8b3925b61cac28e84190dd52a6e8c394f294bb29e41f58a0093c327845b18b5717061cac59c8511169127864f08ae315ca2bc4c6c8ae093c327844f6c5a9207527861f489e116ca2d64c398a0d0a3a1e748888b770e1e19b4a748b3a93c30f9c1f489ed169a280453c872b0f3a44445ae870f0cda4ce49d888b9081e102c8508a35157247344f049ed87d21e744f68a5d167a4c743968729156e2d4c30e973894bb53ccc6c870f13fa44445a149ed87ce29dcc6c8a7493c344e45af40b18c4e02c24e8cb4f16b62dbc5b698d9168127265b68ae707ce29ea4dccdab035239da3edc6c10fb526be892980f21e526b65ca84ef1769266e199826713d9261636096b2920b007cb8780bc91fb140c22180b305b5238607088e091e33b2cb968f0284eb09d43edc6c90cc11f5e0d381a91cc11e9eaae8f1f0202558a3c1c6750f051286250849d0da91e0e12187a6899f133c76c477b8ef6067c0ce8de28ef73ab40d08d86899f133c0cf81971de5133e730819b1d590f1e23e848320b9033e06a80cf1a9d0e1668f95171a4d0be624e961483ff07fc16b42a78932357a140c503090e11ec67b4097881a2622004c581012e55541538009135e0a02178c9ad1372112c4cd42a7812e42940044211968e2dcc2258b248013002400a83e307f21e6c3cb8a9a801308442c0809700121e64aaa8281a31e42940c0805f00360b6c286400984220a043cc809700120f8c6d18dd31c150a061088799012e133c0044211842200542b782f90422025c00a8d0f2bb226144784211812e195c1e385812bee031c00d90a4812f025c3cd82a6812f0a9c3cc828107ea08445a0821105e20a9c3cc87390a420a044eb8581012e527c3b5838516da153e5018a7b163e27545b3438580ce08c43bd42818b02160c04b8211054e0a041c28b4085030f8c17a82810996241403389c9126a274493289b8870b0844178873908061c7c304963306120e145738a0302ea5f3a1c2c21116d90dae8f3960485e30a9c3cd8097054e08442c0858307c625bc26589e0854f00545b5821184220fe415342118e720a9c108852113ae1db404b83f502de2ef417885a72c06192c1c2875121e10bc6153816f224108461788799012e0a9c3a8836b07e22ef42c185810b5e08446fe436b8eda160c2a5836a8a8f37ec0cc8f0285e30a9c1fc82a705e200542b782f9a93e2b52178c2a707ea0a9c3b680970e720bc41808421278e1d443aa87590a8e1544a4690f10a9e36bcabf8b8928be3892178c2a7002a0f8c2b78b7f07e22972153c2f90f320be43cb82f90ed2025c2c187390b020f1c29085a7135e488cbee82a70ca612d417894e7084a1d4483243c7802a0f8c3ed8b4685f330dc3cd8c37012e160c2c083e305f20f1c17a88fc878f0be41f1856f099e2e1c61b82f90806133c30483e3078e4f7c45c90a10da24fb455443c788061ce4267876b0a424e4c033860907c648945778a0b16ea0f1c12185bf0ce22c9c3c18b38899f1f5c6fa42f9986e025c2c1858105f2133c5a542f996960f8c4ca8b6517062bc4265816325a2283217bc2f705f201ea4bbc7f121d523f614084cb00ce263449a88fd24ca25da265c2fb05fa01ea153c5210996100a04bc09707f20a9c3cc8097054e00546148c07168d30a639c85210b4e1d44a964c07802a2dfc5b08b3724b244ec6034097854e1e5c1538015012e30a43cc8b46812f0a9c2d38799012d30a61538799002a0f8c3ed48dd8846529a3edcaed16fe2d840b187da8997483c91142a791ba1e6c26582a70ade30a45a087390a42275ca4f8b49165629d46368b189853132c5a082a709962d2c2b783e3170f2b845a48411216a1b440ae8871293a2cac85b8b18957f19cc27788ba899723743cd8abf054e23741f18b6f16da1c445c38b1f0ce62cc43b884a7118222e4850939d1576132c57387512fe5132e20884cb306a465451b913916d12e1e55f8b6d16de0a9c1f18b87293e2b9a5c3c411216a0574a4e4abf98520a9c29088dd0e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120e2448482827b04f44198e189c4300b40178e209c333cbc09f81431c31120e241848b20d53d7e242848d20cd08aeb15822b0391391e01680311c8d3d7655d8b6f16b6635c5984f578b06160403d4f518c3650e27a6c453274135fe01f803d1afd39967328e689e8b0ab46db4f3d9e7a3ffa752d3491d493d0e1169132972b0924671497b840625ec671436386c62e52754cea909ce2daa79ece3b06663e222b2c56524ea159c24a94a89d4b092c3448e0326ee198229fd0390a7e3a9279dcfad1b853cae038920c9e430504702406d8d1601b23efc2170fbd3c7e0e8867104e53c6e8e68b78910b1cbc4424f17a2aa18c49e64f13881e0dacc244f0ba39a4a3459a4ef39de62e0a311d95d16c1115638e862308a93c2638e8623287a12643ae45d58cca1752783c51d0a362cf2782c2e114613bce51f841515853bc633a91fc9ddf19cc4fc4ee58d5a5cca76cc2e114653b5e39b861b261922662df8898978f0c641ad4adb95b62f1c5eb4ed5829a5262769c1f128ed2c2658494f09d9b118c42b4ec7840e51da762c7110e2629d2584c7110e1e2c2242bc72f28ee215ca534c958876325275fc8cd11964e9c62a433b896e12d419d802880b71c5402d45358cd214d22f9c4630be531161868c449d771cdc38e94c69d6b0944c0b47338e660c4c4554eafa9122daa71fce3f20053a06258959e84ab095419381c89c17402c75783691f8536d67408fd69a5338d49024c979b6a382c7a04397a56e0e5a03fc07f192d1f0655094bd1c3100ae015912b0f521f0490f97172b0e0cb46944ea989ce3aa2759d0910602100ca0992e69d631c7c6af951e9d532cdc2778b249d37095c04c4e9999da168a74bcf311c360ccc7894d47a6ca52c2084c1091a8d39e66ca833f03dd287e5498a1e9a072eec9b28d030a29389e11981e69b3313d473c425980ee01bc2894095812a09626c3d68f18f608e611c875c8217389c08547d78fae378c75681a31de51f5e3eb8d99034a361a747ce4b20260cc48194e7396ae2b8c1f38a768b3f167c5a44de19bc23b5c79e81a51ce53a369d782472a8d3a1e11194d89d0b08d46ca4e81a4a63e14a518d528f6b034411187b49b4f06fccb7495f92ae15c44af4d979b2e369c79e4e7d892e5a8273ccb2b0ae22cb26d3cd971dae069c6d348e79ec2066c82947b584d21ed44734e758c96194c36a4e7181d643d24bdc25312f537be021803d1bdd36d67058db49cdf379477a81a31d5d398e7818ecb034a4152730d307221e567a5f4d4f50e762fa26cdc67d1b3535668278f912042356457b903e9cbf1cec6af4e07827605047034d0f9a1e414272ec41115b9396e15b842a9ca71df43ce4e0b9c1655b47314e399c06587a71ac64d0caa1b52718c74d0ea60534adf4e279c4e066c0cb8ea89c4f3bbc0cf8e5c9c4b5c1c07e95089c271b4c3ce4e0b8336065c7574de1a706397a6cbcd971de206646f04d97833606846cb4c1b81e22674a9f8c1718362fda50ecde51d5e06747a0412d8ef604b4bbd4a158e5a1c3c9d84a119422285450e4dff893e51826fbc07103d537d622f845d00f2569a6aad069211a17447d24d3d9a7a3e246aa8fdc9b5336a46fb4db59db6069473b4da99be216cc6d446f79b6a3a040ce8f148ddf1bbc37b875c9ba7103c9044dd18d0e5d626c8cd271b2136ee258850a91ab23542854da38e9e1d24385422f845e63524d6cad10f010d8e1b189ac9b234e3c5604d7186461cec8a04891890241ba042c085010622426afc71f2981353e8458f649a1341fc8318d090a5e392a6a5c323073134f669e8d4b04d63dd269ec26904ca34f2693c4171581343e6fb81a11ebd2a4e388870f0e262a4a404c6a9101133de24b8491088107660ec8356902319d44084c6d8cc2022cc894c37833e3b1a614d051209616cc79f41ff849e07fa1f6cb671682112c58f41fb83f6273485281fb87da07ec6148b4f16b62dbc5a0872b0efa1e6c3438b6b163e1a4c8be4c299a1a07ec1f6953518521df43cd8687169e2b9c5b78b6b16ce2d0458f8a030a321cac38a844b186e29ec63691630c2205d2636c7150b7e1d9446788cd110622ac90c83130c0a5ce455d4c378b7e1d9418696b7217130a638d994683f70fb40fd85ad18522d645a58571211130a6a9a8c29169a2d4459e877d0f361a1c5aa9239163530a661486870ef930a62d690890ae21e6c59f8b1922962d1a603c9fd140a112c4fc41fb9a1a07ea5e9ce751ea214fc7af4bc38eca2f0a5dac4fb2611254e18681228c23652c2bac31907664f5c39d97f683f70fb45e9877d2a6a07ec5aa8ae316a22d643498411167a63544678883106e2204344868713fe2c6c22584fb30864f1413384c28ae71814b9c8a7683f72f4c1f695350efa198c3448687176a15d42b9857115c2255c58c8953168e2d2c5a189fd08221a4cc4c84fb0e56452446788cd14ea220440194bf0d7a1814303861105ca0b84b9c946b156a04840fd4bd38f360fb25dac5b121112e561b18bd28b3f27f41f48ae087db1e741f68d0d0b3d2e1e0ee806695ab093cc604987a17e1e849e5459f8b3e261c5b68ae713920fa45018b410e2244445b3866d16de2d3c3958b6d15ce10449d84a9b885610a435482f5048e58dc6d9945f2d09167e1f68d0d0b3d27861dd8d9093a35cc41ab498fa06e3cdc2d990328b3f) (ReplayFast.packedGroup 6 0x18c16d80170eaa03c4024821500960a0428180310076011c0058c350f521ef4c0195970096012402387070b8a171c1ac835b1842241c48c891b07822f746638cd722e630c2078c0170eaa0b6c03180570a0600c422187070b8a172c078815504320d5ca1a82310622315c12d957d032226746398d131986305c60d8d150286089c917421980ae005c07882190c3e064210cc0f102fa088210ac215044e086c6494215998e086465440f1802e0b6c03180570cb21c1c323835906b603c42c7877d189e2294a278cd481e30b6c031835900ae308438380170eaa140c22186f90cb2191c2e385cb2afa1fdc0c78dbf032a2e3c12d959d191a2a84651800b0429018e02b870701e20b6c17892cd06ae140c22185c50b9623f48c6811903d2018c65b42f181e217142e582f1002e015c3aa826e85e323f40f642db8eb2005a137c6590c8e0a5c28184430b8a33546598d13191a659caa641158a0600c413740f1802e1d643aa85030062171416d82f1065a31cc6598d13198603c44db848702290bc6898969d01f630ea16dc057002e1d6428187070b8a4b34ab58cd519860cc4617426f98e644b466140c78c8e193c36a85030b8a031a08ad12d12ae25d4225894681eb140c2e28c0680af140c221826f022a09bc2e385c9002e0024c5680f500ae65c40c487590eaa163c140817f0a0631cc67f8cc31a3e2fdc62c8143097e202a137c5c70b92005c00498ad01ea015ccb8850300621d643aa90e9249209bc6398c8d1542344c07885a90d62386c3ce426fa6922f6a08ac18905b503d607a85c70b92005c00498ad0a0600c46398cf1196603c4021847b0eb2330c0a192ab06c24dbc6248197033a3164b118c1681eb03d428184432afa30742e385c9002e0024c5680310b8a172c6398cf1196655bc6898043044a1d646618143225616a4ab2880f191a096c6ae83ac81eb1d5400b40c7aade084200bc017089a18ac1f6407dac52513a02bcc0d184a2f4200bc64f0cb2171c2e5805702a655d403e801702fe2674b7783b32a3605f493f95cb04de1d5c08a8bf505ae1dec0638424802f005c0c8848500ad005e02b81890cb21c1c1ef807d01ea005c66a86470efa513a07ac659031255d432382970da61452051cae714060fa45b6407d80ae55d40a98503088617142e385cb0b9203d40bf80fb2dde0cb41d9951b0fee557c0be82f1005201f467f8c8d17ee335465184bf014503d602b80f5032212161a58221a26230ea08ad5cb0a06171457b40f580ae55d428186590e0e17143ab955f231e06241ef8c59191a344c2e88bc902c62c3a02bcc7301ea0fb45f18485032a2f8c1f680f501e21d5c281803108861be438286ff0b8a171c2e586f1171e09bc61989bf00ae0884119952f2b3250d4196951b2aa20452110c3ed044208dc369988b0a2b23f4285422187da03d45f18485171e09bc61980570eae088406386470efa3192063c16f189e27340328799018d121628184430c9e195c32c86470302137c24293490f361e5c63d851511be42944e6826f10be324416a81d519b912163ab8181136203c424249b18a06110c37c87050dfe17143788233069254ba242cbfb0a06110c32b864709be1d5c2428c090da6142a242c5030062171c2e5832d07760ecca8d927f248609bc61c8c3300ae04563d487bd0a06341c6178115189103d60c783ed090a03d463944858df21bc43698239031903d63ab85cb031a2b3c0788503088617146838c2f18b232cc68984850a5e03d410e9967136261c21f6d55f0a06110c3fb85c507d930760788c6f01b2318a604c6590c8e55a46044bfb983a30b202bccef0a05005e1d9811900ae4e6400b42218016140c2218cd7184631fc61e993f04422fea632c70706ba19643238297289d24d649a891107ce2632606c043007a303262fc5c50b9655641fd9928985b0fc4863806300c20ef260ec6f90e0e431c1e7926a97c730b460e4af798be319c5f18af718ed18ae239947d0c5530ee6398c59032e312261cc041007e30e2567c28d12d50876aa88225043a2b3cacc8c8e8a2b019402f851483a74b0463640ef84ce074a048c09101dd30d661d8c65027230d261dc137028630ea7bacd231a3e1eb27b9c7471abe156488b4ebd849e0bfa2afc55f0ab2275a1d2c043007e53346bb85b31d790bb611182ed24560e92774c76b22093b462d7949d0b61399e701829526ee45640f54e55ab121982050ce550142399a735c76d1d6a1b2c3304e579dd2395c7688e6a9e333cb41b48f189ee31b0c13c4f6b8dea54ac1a84e57833e066c72b4ee99e6a3a740cb8ee899df11ec2428cee9ecf0ccc0e94f659baa3d7e74e81a31dd1266e25f899a9e8b5e2c7404f3b8916122483d4e2d844608747be4e1b802a01a270cc6a70b5d38069a9915f03dd377e746951685530aa479d460d85163f8c7e08f9520ae3ab46f1905101961832159c6a105652f9e7168fd106663dba5d4c031005e3e6a57ac1c32eb927662fc89d889a31344b644aa19542050c6ef4aa19e6204fc70d487ba07a3e348168ba915e90aa61548f4485573eec7eb82ab1ba90ab601e82ac8f832a843e042ad855a4b6a419ce5117ce42222a9cb2b16322d2c59f918b16910a1e83f8e4b0a5e418a11cc28710f608e4c4545498aa615223e0d4bd0f8204ec700448389063d7c841848720c1)) (q (ReplayFast.packedGroup 6 0x78c0334ca39da2540a2e3c7391231044e08985c6992719a4b7c4c918c3248eca8b95e8910b54d4ca38a04881f2c6c2078b19163e1464558879b164a1a4c2b890f6881f2c6c648840f0f362c92207cb1915ba1cac649840f145a2c7c8df8571119a21548738461212e2c5c4428b2299272c7c38d872b31aa23344658855217e464c08f934b194627e41ff8c9299471c6c9a5953513f215d4649d64714e1324658d872b191e5dbc58e8a2d163e10643718b1910b315c442c42f385e60f72647d8570c9a237a646c15d1cb1322e20b9137273931fe208891787ce1b4448b88b9119642f260dd337183531ee0c8818f01b64e643ad4c7783b630ca639c243061a0f94948485990d61e8c42c95570b6e065c8e04c6f89ea218a1c9c39305a635ea265c4cb0cfe092c1fa9659053608d47c14c6d8e5645c428e9202929709344a54c67992e4bf41e04c5b95ca0fa45004c4b8cea3bba5dfd91515e12c4e6258c75032e316a552cbbf162600d45524c6588122bc2631d47706e24f5a62fc73b0e3e2bdc2ba4c598e761c7c57b94a698af4ca48a04c4f8cfe191a624c7f72496481a3f4c3e50fd11a1638e861b0d0a4c3261ec3f113b930ee20c8a34806b058c388830d07ce1dc401a88b90c825f2261cc61b302130d620c8a2c98671ce467187be98631a4cc4a4c2f8cd219dc5044c2d947a57ec560453f8a7e40c210fc21f1c05309655c81f714691cbe0908ac28be71cbc2f94c2388324a121d5c22326ce0eaa168d2b905a20b22005c00b1dd1157e005855e9843002c7b94c1d8016380260dc00b1ca9305e0058f70981b002c735454980161522605c00b1da930260058e78980f002c72d4bfb801638c25fbc00b1f552f8e0058e5e97bb002c7584ad580162b525edc00b31812f460058da28fb7002c3ed4bc98016357a5c7c00b2a112e2e0058e2483a7002c0e9457b801615ea3d3c00b0f4d0ade00582b684eb002c13a4b0f801636ba57bc00b2b7d09e600582788bbf002c2ef4acf80164b0213dc00b04f52a860058fb293af002ca1849cd801645a24e0c00b272526fe0059462936f002c94d42c980160b224d8c00b267d26a6005923086bf002c1af4971801625c24cec00b21e120e600588388baf002c2eb48f9801623e2484c00b1211266e00596ba91b7002c46d4975801662da142c00b0509238600588e08707002c1c149478016322a304c00b0c1124b600591429237002c8324919801658ca48ac00b311d241e00596d891fb002cbce48f380165fca477c00b220522de00596189167002cbca484380165e3a405c00b22011fde00596548f7f002c4eb47bd80165232045c00b01151dee005946e867f002c19f437f80160dfa1a0c00b06811c2e00595ee8e0f002ca9047058016525a37fc00b27e11be600592128de3002c4e046618016538232cc00b2849195e0058cbe8ca3002c88f464f801644a2323c00b221518de00586608c6b002c385462b913e1af230bcb4924b22ce22e5c8b921422304444973f232a210c2028ed28b931fc4c6a45c79d7e43ba2e2c6d7300916f6098812f003a01bc05f45a98d52611a2c7c021004e12d465a4545805a0baa07ac6e901e914c60d08e948a2b373c6dc83691b01140e33c86d489a30c641cc44cd919612a4c18449f96524da45bb42b9a3fe002c15c42e7902655e41738e0e892b04547c244858016185a23dc38b304a10aa239c4171585113676c89fe87db45b4b7c43c1878222dc76d81a71b550f0645b8f4086b3002cade84288623125490042f188222b8216dc6a11e250a6674c91b885031c246ab40f18df603c213bc6fb122909be04684d08477133473e422184ee369a10fc6511a2d017627f805c843b0a546a642198e3e22ca10ac73b2b6105ce0179256822b00bc2d441138c6e18d207ac72f0a8903c62948172818f05e429840638cea302a02bc47f0225012638a91e88063087c3df4017829652c2005c00b128a002c02480eb00c6005c031800b009203ac24e85030886195c01881832b4100c603187550062015c0058707259a031c137406380160124075805708ca113202bc0491ce2002a024c00b0092015c03188f306b1018e0058063009224b402b80310e0e0d5c28184430b8a33546618d13191a659ca9d404980c61d5402440c78a06110c37c87050dfe171437895e72a5d018e018800b00ae1134031803b0b79018e28184430fee191c226800b0cb23354659806303062fdc14d826901e9018e66185030e0e17149668c2f2ab23e2cab540578016055c8f687570093140c22187f7018d00c601880092bc6002a018c00b0a06110c37c86570c8e1bc401880490eba26c40c384df0a16344ccb386d30cb21714323829913522812024c00b006203ac24f823b08e6144a018c00b030a00c4024800b0a06110c3fb99710b8a061c6838d1319fe2fdc6179967097e14bc5c54049806216f4005803b80ee47b2018c00b030a00ec37c86f10eba26c4005803102f6196432382990c9e1b5437c86f10eba140c6838cb319fe55bc62c8c2f17ee26a4068821d11de14bca20403b8016061401d87570e0e317c1ad403b8eae002caac81850062196432382990a06110c3fb8cb31986323467f8bf7133630ba018c1870015005e369995e80170b6c018832d002e1d540788049042a012c140803b008e002c08a403180ae) (q (ReplayFast.packedGroup 6 0x2dd44678799147e1a8c4f7842b326646544cb85051ce62dec2ae980e842f1b1408f8a83061a513c1f18217167108ee08f8a8316921c6449186c5061a26343b2944f07c61dac11d87f7147e10344ad85a7126a39cc983815d0a32304c904996916f5256e362811f289e1dac491823b0fee28fc541830d13de256c0ae98e31ba5256ea278923023e26341f18935892e077437587bb08ae52c4012988492471e644884217931a1dac0ae8169124628fc3fb82171301248e9bd840d107a42fc9044911a89e047c9a88b39124627bc65d89351222149c29085b1209a10a4215965318e238448394935823e27bca279351167224d42b78cbb234623443d190b6924713bc49a49118f3a047c4f78cbb1672513c9a883e3126a13bc4c689230b622442491ccbb09de248c8254935823e2c9a491c76b085210ac3fb82f5096e12d473a874f1b4d244654d904c9217055c1de46c5823e2bba0eec4b10d1602cc9a8806d026e331208fc90b21a219cc3628923023e0f9c0ee8aed0d4e513c33f875f15be272427789110d4e513c33f893507c6256cb1b82f5042e517c90287931b65256e56f876b1456306c05d8df11bf61bac2d3800b1b4652c44ad491195be129c49a944f047e197c1238cc514564b7435189c926f602ec41e8c152151242e3628923023e0f9c0ee8aed0d4e513c33f876b2f2202cc9a888430a0e306c7398e6114562b7c05d8ded08c64ffa0eec935289e0f8c35881dd00da43420eec11f07ce077456f473d95d6242c8e141dd8cce1b14491811f0e260f9ca2783e313924af446088371102437c49b96f9236e026c221860505be0a5470181dd12161cf4a1e951492171814a1e8ffc83bb18140de81dd2de23ff2451c695094e13c427446c5823e0f9c3898adf0d8a43443e689c88fdb1a7c05d8cb28f9b4af446088b91186210485087a326811b1608f83e715be1dfc49a944f07c612c434580b326a21f3457688ef026e28ac66292dd0d8a056cc2e47cda89e24d41f186b100d91b16215876b09621a2c60397768a3b091c17a963728be481210bc2492c6e1aa4a2f8216862f333c0c742178cfe0bd4c1281bd052d04de3628e02823f047c5428799026d047e539813701aa29e43b58a83289e0f8c3bf869f1392047c51088ef0fee58dc86884a5013619cc27784c7106a20dc85088c10f021b5c95e413781aa29e45358a831222513c1f18a810cce04dcc3986931d8a29d453984112346233c465888311021e849798a712cc202cc9a8844309da1af416f89a5052a4a8c53e4137826e29dc4e48a811506035453c85210b4e4cc486881ad89f6142c842413793922a045418a7515ae29ca06aca7314d62a0ca2783e3095604dc0d68d1514e25de48ea8a2110d221b43f788410f9a479c06a41ad9a262a0a0d5d399032504de255851d14d6242c487944f04b60f8c0b194ff10d221b43f788410f9a341c5408d1514e25de45108245081a1a8c05d87ed03564dcc9e793b681ab058c122840d03561a8c9b980bb270a4edc9ed88a301aa11f415a81ad062e085c09b890b17bd01b69a89661092e02cca3e9537134a01b26e2c819119e510a5e7c869119e2f3c2c54dbf82ba21e26dccf491bd2067475c4aa1871e2a84b224c5f8286035490d47259cba2ca207fc71f25d23d1cb2d83f107621db462f83b307e24ff43b68be301fe4f5c39d83b10e3e0c849748f990c9a095c57b8725073210e47a883709b5f1244a3f4da78e8e317448d4da3831e57140c94d819e4637140cc8ee09abf306c4db80be98833aa462041138e32146c396830b02253576573859316dd355e5ad8ae72fd22dba432d35f28421cfc382455790ca155c9b74d4d80de4b1268bc5a700d12a8e382854b2b75297e9ae939709361d54a6748d588463b1a2fec74723b6081c84b86ad2976094c23685fd1ef2049ca0348a582024d7a3e5c6b1314d15ae37594b0853f0cc414f917281f30554b22939901f244c488d854b17910d161a2863489b700242c2415382a643e21a3c2951c064ddc74643058b66405a01dc3f5060a092c45281dd0d1646b426d803b235a02cc1fa81950da647e201dc0b3032a00ec1a344db87ea46b412588a503ba02cc1e5811d2b5601dc55184d8860b0c141e5c32902ce4baa182c0b307ea092ca2a849322b222948d682310d161db426d90b125d60adc19083050d4e0f2a26dc0b307ea092ca2a849322b222948d682310d161db40b5856b00525de415b845325c2136c37a88d48ad7059c0b5830500521b147a643cb87ea124c059824b28aa456445291ad04621a2cc418329060a1b14993430589265054182811d01d2542c0c584532231047e1508a8514f6047c52f919b119e232c42090bf085a4dec538994519466034535411f94f62a1435082a127d2106405d88cf119623443f78841217e1f2c9bd8a712f8629ac2158245056a328c9a881f102ba265c0d683cb0b62047c184856a9a2b462c3cc8a849a272a04683ca750e22601445c91a724b229ca646c71f0e46339c2028c8c99ff1d6c1e796a699e310b464c82d699df19cc549877080b30164936852f2be5337600498aa99af0064a8d875c98cb105c6324cd58d5a449a663cbc906324a3a432c70524591fb69c284ab10ca1fb2661c75f1de11216b98848525d932fe3828130996f4bac85690b0996713a442098e09953) (ReplayFast.packedGroup 6 0x1f840178b2907fa146c04196b902ba4bac38b844b0f56034c299856f0a720fd430285cd2e622e345dd833508be40aa069c3f504961004225866f0952146c30287170b7e1d8c42688491096220c41b92a5234e22fc9e2940f0c8a19fcb5c81cb0136057414a92eb2162524418486fd06421ec489185ff01a6181c3988ad881a74bcc5eb402f805e2bc2041c44b0e2e1734434886710d6220c42588c3278a14e419a8cee805f1f843d583fd0e2e0d9c2e78165117200bc20094a1172d00be0b288b9109220d43d583670ba20ff40e785cf005e0c343f0825b0e2e173425484ad1696146ca078be5151214cc26080d3066a12342c887a9243e561c04e80832ded164620089e286cf05943f083fd10fa0d9c9e28b4a895b0f9c677436786ce10045cb436787ce46d20b2cb29234e5dc45a5408184860f9418681d10ce2146c38b87ad0f6e059404082730fca1f8c3ff8bc321ca0cdcb2383671bb90206040809e82cb090c1f2830d03a219c438b89911002059404f408187ca020425685908fc32ca45a583fd141a0744c5747ab965224c45a541f983f21f843d54a9587ea5962544c51b08962f940a0853290374ce455343fd95122a5454e83fd1521164628d8243061a0f2440d886b0b211c9e393879b168d1c9e2008727115e2d0a72ec693095234545e74e5b880a44f272ccf0513f91c9e3938e418f2e2d2a393cb410e4e27f43038b45167e1a4c33285bf1cb2233c41b88811c822c6427d84a91286610c13084c69cb346749f48ab5239e28c2720c6870e6e181434987671082220472082e10d6a28c412886ad262618dc23093dd165539064888b2a90571c6c1fc96288e4f1994c8d88a1113a20ac85091bf31aa626439384051c821c8c59e4e4193fa4fbc53a4e2584ae05ac1ee436bafea10441b545038c42140a39ec79715de2b9c3cc8e4115c62bb427d86730d5e12ec39f8e250b4e2b7c285869515c2340497989231182110c41b88810a6a268439e90df308609844f94e259c4a2b9272ac5212fba006a720cae70f322bb45708ad715bd38c6be3877b031d38969ab8ae0870714141e095a50705383e12496cc9c0322c40c54ded86f62b226f4c69509ea17526e9d1f30dc5373e20898d49b9b256c5974567a262159a6decc151b4d0c161828f329b6716bc82a44018f3610021d7c3af03c22b226d3c7471791103e2078b288d1313bc34f805e88031e5c20086891ca53696328811c9a9319543c8911c8d0b1cdc3424cb3a78e10846594d3b9d923aaa4bbc977267134debd286e908224e2a68ac4a909f64f0a665c2471995033e0678f2901a234d2689c489091a41d2686c009137f053c4df4d07931a1be2362c6512ea905160a2940a8037006c36241d98036076211dc01b047501b600d806c81ff006c07f4c8d803632322fec01b0bf900ee00d803a9297006c4a54c33803630ca265c01b099531de00d8c768b1f006c2c7497b803625ea67dc01b1ead0a6600d82989013006c4044cf3803644524f0c01b13c107ee00d81fa903f006c40f47a780361e9a17bc01b05ed02c600d80b08503006c14049cd80362732269c01b09a5175e00d85d6921b006c486436d80360db247fc01b11fd33b600d90a299d3006c9074ce780364c9248dc01b1235339600d900499c7006c7ec4ce180365a92668c01b1ef1260600d89808e47006c3914219803608623eac01b0fa9333e00d8e4089f3006c27c431580360c52287c01b0a1d1f1e00d87c6999b006c6e640f1803603c2665c01b1b79332600d8db28927006c2494cc5803634ea65ec01b1a1932e600d8cfa996b006c6794cb3803633b2629c01b18a531c600d8ce898bb006c6734c1b8036339260ac01b19c5301e00d8ce097bf006c6684b958036333254dc01b199522c600d88b0934b006c66449978036331232bc01b0cad265600d8cbc931b006c65c497d803632d2014c01b005101ee00d807a92df006c1f88c5292c319f4405968d0c6d25664ac8d491e3125667328e6c928b3c947f94305860a405249ed0530b6641323c0c4b10c6d1a9e353863680cb1a4c6d24061b1323c6a025c665318d011e9d685ae808b19b4a16401b8096006c0308045008e52c43ad405fa1c21e02025c06100be06dc49e80650efe006c276804b008a011c4a2816f0b2e04b421484050856425c4b7897d232a23443d185b50ade25644b0874718b925662b88958928b24f4032877f0b5d24f60228047128a37f2032c0651329144e0be97d680cb1e6402f801b00ca144a00dc01b127a1e4c4c645158176104c28a498d80c2017c0db8045008e04b24adc411234524d6341975889a31cec1d984d0924719ccc2d949a92231a54c2247bb8a421dac39c91408c3f064430f81948dd75b7c9ae46c58e3e34dc31a42c98d16092431b41d9803e34dc4f081d880b7181c02d423b8d1618dc1268b94842f4b3c55a41378e325d0208fc9c9023e513c1f18137131a01b408f813716fe2a5c2858911042e169c0348e73169215c483f4217826e142c08f8b7f152e42120eec6a1326504de0ee8923023e2634a2783e3042e2c9cb3080b3026e202c124823b1b650776491944f0cfe0f8c3b581dd048e3124354963705ea0a5c16487bb304a178c89241dd92460f8ca27811f131a1b140ee86eb29622c9c59c8765147e4ae4122840d0d4602ec9bd95231082)))) (q (q (ReplayFast.packedGroup 6 0x3e618d80f90eb24b32284c22d04520d5a07cc74b093a0c6c38f876d0c6a194407c86d30a120944ba994b325d205ac4b887bd0a9215b40708dfc8a130c6c28492eb0496144a284c76d063603e438f86510c6a257424e894725d205ac0b789710f7a152429187990ada10b42848ce10ae925c6b4687da928f12741ea894692bb055424e911d2a26095c6198584928f055427c8584926308dc52748ad82aa07ea445cc8f16b505160ae840525f1032e33384ab0d2a30ac27a8911310213a427285b50b7208940658481028920fea6d92f2903b146445e84630ae220fa3f4c8bf119a4c823c6c8491096428445f93208c931b4c9aa46038f26580caec45dd86465f8a2b2c25b2a2d14fe62b845e889b11bc29f844d19362e7a1a3d5131ccd0a6e123829b0c920d1a19acf8b1f020cd4800429185222a54301824b07be0ca429c840106424d7c3ce91af01b623c2148c2910c06596c12583df06421d8c29c8329235a4d7c37a86fd0306159403a815928da1d7431085dd1bfe24f22b2d5c50a710a46301824b07be0c8429c829129220ca405480290aca1db421d8acf19321e44729476382ae43e2301c1790a7115962b2853886d33b2c7e68369203115960bc830e83fb07f481d45398092092cbeb87e90f390d7e39b90f2846b20740ca41fd9ca20cc480c411782d630cc0fd40498092380c3c6888a80af229429c40499c0658f414a91af297201243ab96ab0ea61db4a6f87e9049631a4beb888b115a2e3c8bb835f0eb20f7c14d866300ae0a54b1e804922ee06541a692f680af05bc0ae876d21ea240c6a3817700e65e6494a82c300ae65642738b39173262e45d240499c06092c14a94df18d25f5cb1e888b115a0f7c8d794b900925aac3aa823503fa15946a381771ff23aa48198e4b2026327c14381168acb537c701824b052a46bcb1e94b9111622b41ef80492d561db45e886030ec61592024ce0304960a54a6f963d111622b41ef804913ba4e644ee91af02ee159696e8dfc8093380c125829529be31a4beb963d111622b41ef91af03961db449888a502ee54146a395e71cce009c6fa80490aca11dc49ecea900ad01266a3856f2bc61d442a4894732b2145c59b893d1656012458b493d95162a6474749319c060a54a6f888b115a092c1ef91af2c7a06549cc96ef00de4bbc6fe48ad87a60ca418d946d00ea04740c9488baf4e4d0a353c7690d4d21f649e8f4080af41fc1438ec120e2015c725421ba04a07e675181a91bb106ee10d81bb03f121ee71e90371d4640bcc9f8056853b19fc14e48658b2e32d49a283230c69218e4ad90c131dd1dde12183e902c61ddc4ae83c910d61b744618bfc909b1ddc45c91a712b920e687588cb217e1b8c4358d368c7315c439590e718da214c31c88ac900f05dc2d145ff8c0657442ff40d181a2032c6a140d19b86034468c47a58626091434e81f724c64884403888b03461e92220c5270881190e2538765048a4dec3518642906b20dcc3643f78ed60fda399c7650e65206e3b58e54900b1d948fa41d9804e0762226c44d16a920063a38cc684eb1b0413a45db938255ca13fc64d04fd08ee380823a8937126c2ed47fd8ed221923f4c76d1d491d8e38087628fcb2694849447f88fe344a3f1c6fb1965143e287803a8fc30a5443d47d3852a36d2156c0cb05591f262108b8880bb010c02e422b9e8a5d6a072c0e504551eae1428e8c8bbf177c0f745d7931a175a3d4d8fb05e11d8e37989d68ddb1d4441c46e782961c2a35ad5171e124492332c8a507b60ca49af45d1825204bc2928103128d0af615e91fe8b9f06341a581908adb33ec39c86ed0ada267429181d918291716b2293991b4e44c22c8c101123d162e021847f18bd08c61188a9a84ff195413f89708a734e640ca453396de10642088417146e2b9ca098aba895b0ecc610444986023f8a0f2c7690846237446a8c592c8a0794a9e4445812616921d3c6930d2a2cea0dac3a70fa606d221ec24529b1017e02f86d726090ff646088cf0b8a46fa07ac8050242118c07a43ed8cd20fb497940098e720024c5583f78a42538c47c856886cf0c6c64641cf8a5200a20e6c4110fd1059620684ab02c61f2437286d90dbe1b9cc7440638822018a087c2bb2d55027e2008a0c81030bd412397e4805f2d2c28d85cd153e00bc25d81cf0102059454889ab134e2edc0b1816102be19b4582803b14360fac86181d113662ffc46088bf1172112422287e70ffe469c2c586411e3e4a04bec809f044a1edc3d6800d021e07320b2c081169600bc0b2925881031e6c04041cf81022d2c017879b2792059643588c3103605944f7803b23662e0a0b2cb8317662cea040c0810f39034e3b183f681030204415802e81032bc45428b810cca034c04081650fc628340e883e5087905966448b4a81032d2c0178b6f01a6173454f8c890cca21f487187fd061a12ec50681d107ca0b8c17293ef21720ce430786b50a5e043c43189ab0101034e20083bf1696034c3328a85006a2e0a069cbd90cda2a92041c97513be0944a0986a9083a12cc0b397db005100be5a587e1005e0ff4594851b02ca12a4200824b07ea020cb5c815d25d60c8406984011705020e2258869010620dc95289370cfe2f620b2c7e1005e1004594851b07fa059419092eb02ba5ae40418bb682cb1f842008bb701a7) (ReplayFast.packedGroup 6 0x44845948b5918222cea109c88b15cd07be497893303a21c5c2e6871b08020cb428d98af15ba58a43cd8fa715da07b40f794cb255253e4349802300f201d4109908f1ff2337480c9299023a161430782e524a244ba247c79b141111b656f8ae50e52144457043c5969e2d345aa8ae31cba20ac20742058c361804a8b915c81ef2cc45958bb516590056506879b0c3601ac5c0915d091e2902004c5b108020814506801516ee074438b8b6f01ee1c6c3b383c516ca2cec1d384f5169634fc59486872c5212c4a4e81810baa137c302952500110f16196802e866f00bc5b24205971203dc3498401002a36742d8833713e62ba438b81d1040a233c87798d5239a2aa420281d506b217f4a3a88a10c0a5342102c0f7002a16c419b8ae715d210044f987391b3a220c44093ef0c0a3ff42d78adf12220b8451586ad30463b9429a820508da179c56e43378e7210046ce871b065a0c34208839f2fea0cdc5018a051b9e27ec46784f51102012c11783590c0a0f144f286ad30463b9429a820508da27e42f3ccb529390f1616d983707c601f44fc439fa3ce234c6e7433788221c6c200832d2fea2a9c0b1929f27d60f8c03e93b313f109c66e7989915c5011e18684110789005607b832d080222bc2f38271002a011c1ac9195119642fc57097f513f9011e38d861b22ba16c4a8b80470a9a589a00ac0150b620cb4200833704e21d842f388af0d0203dc38d8739008e0d642e08729232a23341cf83090b8e16ba1cfc7190e36100419687671156145c31a81c1101a1df44b59730808f3aec547804686b31a4c20085f4866f03dc13886930bce22bc200915d0c0a186c19b839f06b217d6575836b140d0d6639c87190ec21c6c200832d0ece17043949195119e233446588891156315485f88450a2e2a9c23091a107ee44c41ac9300873f1ce430d86050ece0c24186830b22822bac5548559326e1d5c90543378c36181438c80f704e21a4c3b085e7115e1a04200877d0eae1d241f18787119e2334465888910aa42fc19b872b23a614645738aeb0bea5bcca0e919303e20c24b758aa8866f2b8cbfa89fe84e3179c45780f70f361c6c2008b6f141a2bc43358765061a0f9412196471032205c3f388810ce20054138915d0c0a662a138cb4b0e321ffc506832d039609c419b8a57073e01ac5be813716b2171c40698aa802b1a043be80f7002a16c2338c401141a22bc5788b6518e62d2a2f3c5af01ee0cb4457867103aa3194562960716fa1a442e08401141a2bc41f2830d0cd6101438d85e70e4a16c42e3832506462cec19d84a71ada580a338c1d5080a1c6c2008693246e1044b038ae715d647344678841110216bc2f38725297e610c30282df22ba545c16980b711462b7a2f3d7010b62171ca4e816d19a114b65b78b2916ca47144348d150d1e1a449308b7c81ef03dc45780f708020cb43cd8a0917022bb49f997f523ce234c8ca8b7924c21a3c3c340f788020cb43cd8a0913062e045b985bf0e2e19c40e88b9f11be2bb49f9830d07ca090cbfa8b9b1032205c5cb88830fce1ffc5f590b925025f642f3833901ee14b4243822507461eba46fc40107f2544c46f81ed0c9a3e54a698d26973f10043cd8a09170210145cf8c8f10562d8459291350e4d2e7e202898317022bb421497f517360d845cbc1d10ce21c5c12183e5061a206440b88830fce1ffc85c92812fb2179c19c8487044637725c4cc8f0b5d226e20596432182226a56cc5c10d32250a3d8c76121424dac3d84aa79bd62b92489cea9122519266398648954b142c75490848c930b8451545318a6239a46d081a91e5903b607695392a6a19248ae4a9fb0aa2cba017c02f16ed12f65b28b5d14f22b945008b61163a5fd425e8818839b282457681cd166d2a766a8900c8f031d9c343878092fb008c00e877b12f9032e92c80ca9537177432788db04a600a254cc41102c631122ffc12f026201d40128023041217fa548c40d155106ae35793b90021015e02b81aa951700a460a952885471dcc3ba86db0dba18cc15183c8951337cc2d98df8949f1d1c48c42ab8e7a28aa154c2a905550c5eb72831694370c84a0892871a9a500a50bc6af22b5277e0d0819b1b1d275e7f28dcb03423ca2298cd7d033a14c24d3ce59168d14e606d961d0a7126464e58ccc819303247ad80cd1b5525c62a58da6868b1c7c1a2495d8e3e0cf431a494582fe07ea359c9451e5103ee07d8340897b1f9c44185bf04860f9485c93ef25023c7c35984bd3065216642c88d0928f144436f80d28f7b13ec50b472f867616922bac4b7005115b663892ea8a930f840c083d88a271afc36386368a131cbc5ab4415a496038447e80c087bf095c01440f981f207661dd811b13b9045e38f86cd0f9d03e607c8549077218a4a5481d9269e15241dc80f90e3e18a4c55831b0a12496c08b82510f320d5c0f0973919521e6c1ef8b39165a2cec5978c8116650f7e1ef8b4d16b22d5c408918887bf144c1ef8a4117064fe45b243df9e16232c3d0841507be28e499c8a3e882b2af499c8ac287bf10546438b7b16e2204450a41d98a9201e4038850c822f03e43cc807900e2076418d911d07be32bc08b454986361c7c3b6856d0e72301c62e85c70c6a148c40f876d02d615222b6c79901f252c40fd454989721f6a289c9e513e228344fd8c87140d)) (q (ReplayFast.packedGroup 6 0x146c9578867109621a441b87152472112cc57971504c613243cd891c83631e5c0d840f781ee0d9c0308b4f0f2e2aec1ff879b16d6146c0698b6f0d261cb41cf81751eb90e7e39c8c53080a4b5210cc68104310d9e3cb8b2906ce2b743cd8243164a19ac3498947162d0d9e0308b1b0e7200241fc8a7106ce1e5c594439b98ba306c1acc15d1cb50186069806116b603dcb7d8b1f09521e6c5b58797313a2dba030c00901a6018453a8a790f361e5c5408a850e562164c4c40618cf60d64b7d853d0f2e103c958886b11a201845a398991695018695891a710e221ac468857125b216d427d8b8116e61cac31c917d00c2186c230868f2e650d66b7d80d3167e2c7433d8b6101a62ed43cb8b6484e30024540426d919e234444087a3308216d43029744845f002453540f7801229ea069c26d0f2e034c594879b170219a41d38b3b03623aa42008c8f30ea28345788b7716961d94121889881a70d64138871b04da034c20083ff01ee27ec4fc88852346233c41a89fc81ef1e5c1ac839b0c96580c0ae8c8f0f3609b407b840f15ba2c943048243074e232455840f786b261d4647827101a603dc56f8ae92346233c41a8ae081ef0d641cd86630c8a61d43b0826d0f363aa40698243045e1cdc07b869f2346233cb6885350b7e2dca07bc79706b20e6c325960302ba1e6c59b83a7119203dc1b1c609156508be1b18b37166a2ccc303822e86c7090c3b0869f2346129c46790ab2da216fc5b8435984da1e6c75482710012034c5398a7115022a3425398d50cd21fb4467822f1442210430294dd08c23b942008c8f14fe27ac8558a6a84e31e5c13680d316de2cc434f8b1f094e002453d879b0f723aa45b58c2f31aa1fb44678a3710822204272984108c21814c3a8ee52b3509b664784b10d0e00243cb877d2c060f8c0ae840107fe27ac5398a6b10c606c2130c4b7096a246a12fc73b00f201d431283b50eba33742c24213a10a1e4c825420594221ef450784f5142506e60ae8ca281a7034c6478797037216c4304959281a70024647879701a506e60dc8405191e1e5cac981d519921df400f8203049e1914b4441ef82de564a069c0d3036106e620287670e361e5c1fc81d52b261cec0dc859d2b26075420285170e1214844d181ef167610145ac8b7d0362118c34d885683df1014208800915be2b8c5358aeb0d3e3b320dcc65f0ca612dc25a97db19a20cec29486348363002454241ad8a321c54399412388020ffc30840ed830e1d6a069c41114d5033e56f8a2f080e2aca03ed92707be0f8202fc4ef0d3e017a023c163215e22e4c0286db0dba4f642c640158b821a6c069401396ba323c57440098f2e1c6c00480cf002a004c3cd8aa48027598c34396292a0612c40c080131ba10056023801500fa20ac3cd83630e3658a41f1882b008e033c00a80090b2606b203ec047019e03b403e8b1f16ce0744c578b4080fb0054076807d0d26011c067800906d6048c0d6cae903de2b82091c01500fa03b434980470cd6033c004832d0246233c4658837110246140d684a909f64abcc2184c70dca09844a141ad865a002400a80cf008e01f4076812311964614c35872682470fe420091bf233a635437086df080a544c0f6812315625dbc61a41238d2619ac3b084a909f644fc5e7826d1102250c7c6825f308503b603e86b1019e0054200832d163a12f407688cf233a635455c976f187503b60678b5d08020e8444193c5167d01f603e879b16c101f602380cf0f362dcc59281d1315e2d1a023c0cf002a10040238a01091e100450289fd0802280c28d92392f4a27e441589f2808f00542008a03019e2814004871b065a323c3cd89f3141210446e7839f1b3a233c41b80ed02ba011c96183e300fa19044fc89fd09f64cb2076c401140a540c2d097bb13fa27e46dd8ea90e41033e00a800908021e6c0678a0901da2804647953513e627f41f1830d08221c64091863f02ba44844ff40ed8802280c38d8e5d13f220acb1488d913e5033e3cd80150e3610040d6882b2c520f8c067859315da2b8407681d50856192422440ed802a1c6c0d6962907c6033c2c9832d0f36161c4158aed080201ac2368358819f06b4415879b002a0d8c0d6871b2c5220ac3cd801500123324a81933132ae06e40bd81810a2e374427680ed019e081410983e515c224bc571866b0d2609c43958571119e233403290f70b762224440885505c22aa40d8984121ce28acb0395ad06b2454c56f42138012540c0ae8cc90e3658a41f18015061a43641b58123147a1a3c1278780840b0024a81815d0e3658a41f180150426254c5b541ad802a08140d682132fea07368f388d312b62cc20d6c2050f3600240e683e5115e06b456e402f8d0200ba1f2cb61191e2bb20e6c0150f3610041df97f523ce234c6e781cd16490d8e572929316c108163cd8015115e54d41f18d5d0b262bb472e8adc805f0814ae78f50802b10041968a0d002a2d945a5802f18e61e6c5788b81105614b2172cb7d18c22cea00ac401141a323c57883e504860c343b2879b17022dbc0048b4b05ca05741e48819002a2d64cab8b3b06c6142c1d38b291a025b4200acc8f15e20c342008a0d04860f940048b6f16960b940ae83c9102e215440c87e711061e6c5c0866b0eca264c196813726f22df400a8b7703a22e5c53642e5aa06) (q (ReplayFast.packedGroup 6 0x19443bd8bbb010e22c40c740878a5239d42d1403781fa3cac0458757006e1aa45ed8087003e03ccc2380b481e7328404380370d5203f45dd87990ed61d6407992e70d9622c4083814d0c6e054e2cc859b03f6607c93a40f3ac6e1aa40458503292a0b54a7c822d25ea03ca083cbbb1e5633cc70040f38f321d343a9875912320724ae1815703f5021e00480fd006e2f6c354811f17761e643b5874d0eae0cac5c7853f0a4e0b342f180290c6e55043658429240a021cac987d2806f002407e811f1776022c3cc86b10ed61d343a987590eae109c6bd90212052408c24480f31fae0364112803706562e3c48c852718163a7401f813b020e202cb0f850308b2389c24a901c820f1ac43528f4324023eec80f85f112f2185201bd02920422eec7958027003e00dc08386a5017a4db42388dd51f760aa480f84e31499041e4058503016a1164a7c87d2806f007c8148fd7044a408406c902309122eec79586b104b619fcb0f829703ae1a9405e876302a643cc01b8d7f0f8238dc154854481e700243cc8427023e1d646bd90230116408407e8bbb1e561dac97386c30d9633cc45896cf029a18dc71b8f351d3a260407985b3170e52dc2bf901c81fb3cac04587571c6a08dc08380fd04923af2083c00901161d5c71a92e7029a2eec458811f0f321dac3a687530ef6041c2138e56820f197c32682b71cad03f611b8f2b0ed60cac5c78527129600a412982fe81171d6404587991ce207ea045c2d31e561b243b586c1076218dc13f87990ea6171c0e383c501fa022c3e181070c8e0f5ca4e857a820f564c19584291baa041c0818f5e878b0f1428640fd9ce23cac07e850c878b0024290934f023d03f60e38521269e0cac07e810703150b4e004827f0da61e643b5874d0ea61d643ab83b5172a039c07083c50b8e0fdc29088f306ee0dd408f925b05a6449c0ea85e32a5e1f4a1e2c27f172a03ac3cc875903f50ec613f87990ea61d6425884b5096e14340758f2b19a20e8652781fa84ff1d4c3a687990eb212441fb85b100121e7424b85e304fe0d44a7c97c1073f047c81d427f8f321d643a9874d00e601dc24883f704fe06dc0fd427f801201dc03c83bd0ed6125c24886d30e9a1d4c13f839f080646ec0b783210cc232e41bd87db03920b321cfc76b24e25f944be8441129509fe03b8079077a1dac2838073030e09fc0c08cc9050224140e4837b07810e6e00482950fc25c6ca27437d8322517c1e04371824e14842d2973b0e5d0d9e45380c30a421112197d0271dda066c79c4039876600e41fd93e2859b10fc294857480730ecc19783530762076c0f0867f06320d9c87485852132304cb22873b29ea0e6401c8371059a12821b3c3b3065e0d4c4e583b10f321cec33f83190e3e1d740fd86270d9e132ca76818329ea4f54215433582a222b2197c3b307f62b22138c00916d909b60048b6284d70c8cb8e4265a572492c3e1850b04ca094c3b587da84cb4ae492587c30a1616bc12986c90d4d098e2a889be845f62f4978937884330cd419740fb8322065408480fa836333fc09641238d861b2c45b40ff8956430c46088b93272330a07bd80511822204420866709ea53a48a386e512a9034e004859e813f00245df8b8280cb00245ab4061894e1fb202dc2031a9500be00485a70e721e74290949d0962541c33e8179036e5dac87a975909be052c2328569112a1d7200ac015005e35141328d38805f09ac1348f6e802b3e147eb82671aa5004e1be814d122900263cb8013001210044fe4009802a004c20080d30012280c50089eb2df61e6c4fc8a090802397491c8a04802b027c009c0150026390200ac013001229d406987a9167e1c9c41c8ae08027004cb7d882b005e016c11786930cd6090c0048015128e29ca02dc0132df61e6c138402fadf606c2009c79b00250056069800914f1004e00a80d316c20054009802f01a62c7457284fb0eca090c02d8b2f1e96129c3cb8b5d16ca4f0c4678dcc80b7034c34a8b2e805f034c5ad40138f2e00bc3cd83bf002a018420080d300122d3458e8c2f16b62d845b28ab914f21ce427d86930e5a08648778013119e1c542258065110620dc86284c2805f1e6c00a87972ede10040698009163a30bc5ad8b6116ca28d453c84fb04da4fa200ac797005e1e6c00a805b06ce12a40048b6f150a2e04bb780ff09f64774520405b805e005428d80610f36002439d871b0efe0c841df80d307f20e6c53b83c5024500be00a836700b603dc1cf873b0a364abc4348677080200245358263048629f456c802f14fd0e7e0d880f780b61e5c00a8367080203dc578913507fe10143cd93d728ee2bb472e911281ef016c3cb83670cee12a48ea8869106e22045e584a90cf62e0427d923909822ddc22192c90c0a324c59d405b8f2e034c6ab401587be0d9c33b80f7073e0e84254879707ca1e6c39c8b7d170213ec02d8b7704322bc4121801516750f960308b5887bf0d9c07b839f074201843cb8b5906ce03dc1cf87970f360e8438f83df170248e45bb43df8d0230e21d0c06107420f9428d92af10d6234489a83df0f363c6a1efc79b0e6e0f7a1f2c51b255e21ac4689239233a2af21efcb55080a1dfc3918d908743146c957886b11a21c7c3408e5d239a1e6c76b8b78873f002407b81b106ce44d41318a7d0f3639744578a6884c7) (ReplayFast.packedGroup 6 0x4c1dd874d0ed657148f683fb052a0d34045833e87f32c6406990dc87cb15c469e8d5514090f7e2ca8ce88013002428443d7801227ba08fc009023d035600480d4878b002456d43bd801211ca1dbc00917610ed60048cba8763002430b40a38012028a1d0c0090aa50e7e0048ef280570024015439d80123aca1cdc0091c250e0e004944e86ff00245dc4379801227221bbc0091c210dd6004900e86a3002454b434f80124eea19dc00915f10cbe0049296865700245ea43238012489217bc00916e90bae00489e285cf002450542d780122c9a169c00913150ade0048ac285530024569428d801228fa142c009160509fe0048ba084f300244e3426180122dea11bc009159508b60048aee843f00245d641c980122ce20e0c009162906ee0048b8282af00245bf414d8012100a09dc0091505048e0048a1881e7002434640f180122f12068c009169101667958bbb0a1900de0048a2f146628fc51e8ad71461004e01b874d0ea6016400980d10b2e2c3a068c01300b203443c9808681a31d4c0098059006e1d3406883cd123216c2068c08700b1004e02c80370ea61dac06883cd171e0f3c00988f10b4212dc06180bf01e23caa068d1bb00b300dc3b5874d0ea603cc1db83b500b20344664801f29262e3c48c8bfb04ee080c091817b0275048e8ec81d5018639ba068c7530ed623e402c874d006e1b1406881870302225a068c7530ed623e402c80f30e9a1b140688377171e165c0c689030fad034600487530ed623e402c80f3006e100c3a6839d06460c9409181bb0d5e0342091c7530e9a1dac01b86c501e6016447c839d0e12048c0c6813ba5ba04b2091c76b02f6168c1308ce481a3002402c8037080660bc3ce405981e61d4c3a6876b006e0dfc02c879301a1016600480f306f600dc3a983750ed60dfc29384030a52252c02c8cb50b36048c0e44059801203cc01b87530e9a0dd448c876b06fe149c20187590d8a04ec039846f00e6540c99480af031a03ac06e814d1c66016458b414d9c662c6209dc7530ed60dfc1ba837b076e06dc00485270a52252c3b5808b03920a340c6859b024709ec3c8842b0fee1e72079c0090ea61d343b580370d8a100c09d81230e1214a44a5814d01e6022a0a6c0090ea61d3409d80370806048c294894b0ed614845fd87091e56055c0a68cb50b36165c0e092c5025907062148791084a09ec0e482cb1bf905360048157026601d43b581230a422fec3a9874d027600dc5dd87590d8a100c12d8757112e10a421287990f260a844218d03102635d4994848305ce0b2cabc846f1b1a35ac112945f1a4a347417541238ed62e3c091814d02ae4a9c79581c108521e4c0ffc0bf1bf9070605f812c8247002401b84030eae1d4c3a68bbb0ed62e3c0918f6b02763cac48a95c3077a4b9c0e085a30ef6060465a817b043e4b140ff81c7884a04b20e0c65324e24a24c1281870302109428241bb8ed6091c19d827905a904de1918cc8824704ec3b595e508ae0d3c3bd90ce81fb4144820852f1c8503ce87c95c303910346293876b10ca1654301408b8a4e14a44a58cb5059a00a4054818d12060262043c9a5324e0a641f084b5096e0ca40144037801200dc65e839e806f00243a981370ed623e42d387930e9a1b140918cbd023e00dc3ac8757026a165c5c7815302ae05e4afc91ed21ea47e40398f2b06c20ddcb788475055235fc068808b03763cec0798087035203f475041bb9d3e40840d48dd682a70654a2f821a82771dac293924e826f002401b879c8247002401b879d0e9a1dac3a981230ef65214004812302da1d343b587530ef605741198cbd023e00dc3ab813b0b2e16643c985a70f1e2e3c184931106a20d3c1bb82850f5601b49d296f1018608fc1548a2b0eca0f2440c881723ce210446281531682296452d81371449054e004815327be28fa0a9cb1914a6295445e8a46827700243a98759024632f408f80370ed61d343ab9663199245340e0891917f604ec8bf815321ea01ccad4846f10f5054e0ca80af258a271209dc13b032a517c4e2413b84661d8c73898a721ea240c84a80731c121132091c74d0ea6048c09ac18f02ae368a091c76b0ca25212083c0090f39022e0458ea1026a38ea045c13b1e41021e81090292046354c7c28fbb1c0e06ea01bc009010e00dc3cc876b0ea61d64a28808b020e047c0a987530eb21e6436186cb0116041ca2883b70ed61d3409181c706f2334411684b5125908b6a28992303aa0bdc0fd81d788d20fda0e3c7530eb20e82083c3210cc2534c1ed85271219022ea2883750741021e004803701161e643a987590eae38d4b26811f010e041c1bd83750856293c35482d7120607ea083c7530f3259343b5874d020e240c0a9ce5711f20cba083c3b70ed60e0c90281d51eca26c41bc85c681fb3a747028e7b1d163a0c0a087de81e736c46ea8dc30fbe36da043c009006e022c3ab8e352c9a047c1db876b02da021c87a95c500e638e46cd80f30a42042499485e329f20e6a079c3b50f321d4c3ab8b8f06fe0ddc98891bd00ce075422f87d2810f1d343b587530ef61e643ac81fb131e0fdc2908bf11bce449c5c5993f168100de04587990eb21d5c01b808702de39d43f240b589161234448408797763cac97386c3046e3034458814d02a6265201bc08b0ed61d343a98757006e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe68c287a131264a721fbc7730eea1b5c98f43e585ce27e450093691409035606a8a78878f19a422341e7b14a02fa049c01f012609ec0f343b98306061c9f1434d8a8e3d8a17fd24905fd06b62df81ac86971b649c0434585425f4445392dd283e3782183cbcd25790b6641d87eb0d2e02ec8a2421d8e6a4f1a0c8d1850f4236b208ec18d03220d1408e41ab8356380a10cc7090652221c01440898ed2107c19093fb002e1abc12894132efa47242a4816b02ce05bc1019517005202245c88757171e1d4c60a968d087217a445980f309b22fd43e182d88113005ca09816b02ce472410180292bf65df420f832127f6545c100817b02fe09442a490950d5e0a841b087692b660ba4044921d2c4608642ae8a1a8433347409e8d230e6a0efc3b4877f1d4e08645e885590872087418383c71a110c1e897879f2012208420d421d808625b44af907684331d7405a871d0432010ca8c8f9c8433348c7ba912f1046106c8044089802e504cafd817f02f61da4128909505d256cc09e81672392107c19085492efa4feca8b8d2304021abc1b09287060e4244b4780c50e1604acaf6871d0e9e14f405a8e931a3e343c895857d101e36a461481a101120ea479840b59e7602d423f9082834f36044ef81a71d9d005e00b82190696107c19093fb06020e5a0d3cd8113be069c6cf401784320d341a5841f06424fec1808769083e059c1dc832127f61cd410e80171e4d0eee580827087730c8420f808a843b3f8c0d08dc8802f0c84af3814b02f205dc00b817b036e1b9cad294d300e61c743a78c09290e117c10e43979fc63b8c0d3819b1b92248479342e98ea623e210cc41f06424fec1978219282e021c9de8623309a1c4c4d383e3065e1dcc45c91a724b23ed459b4219883e0c849fd832f069a0d2c39a876902ba05bc31182e910d6230c1cb8bfb2806591403a8c3d072a613410c871327e90e5e190855f0ab2450450f42e985d24f2472c8b98869b107cb4093f702f605ac06180ac86970d2cb4093f707c605ec0b580c303610d2e20f83210e6a2e443b4834b01162e3c3a985250a46306c03e83e302f606c21a5cb91002616aa1a0cf271d22067c7f1424184823134c33427d82de021a102c8e71e01022e04592dd07c1076e0b68521199259ac2ce41cf9102073a07ac1f70d3a03d20ebc0130eb9073e2fe8aea837b6084671418f8a1e0b048d641278e3a18843e740fd8072041a07dc025003a049c1cb40e79d8232c475b40e5a95a0ada057cfe51dea402c3da8d5a8117094499b4089865a4aa474b4015885a4efa009c0e50eb21d4c3a68013002a022405785a70116517c3c980fd025902be1fd81fb01ce171c0ca818f063a02bc65a81d713c103960448015002606f43cc83b907765c8c1fd8cc901f6524c12481db2cbe0d740e7819101ca47620e7c17d22120044c4841bd81120054009874d0eb20fecb31881b03f503f63b588f88113004c1d981bd0f32022418a84292b264152044c7590ea61d340098015037a1e6407383150111039e3b5834b0ca20d0429081fa8113004c0de8799076610a43ac87530e9a004c00a81bd0f320ee41dd83b30ed61d5c48a95930112257429085970b2a022c0738c29103e15ea073cb410a0a03f406d944b09aa2022044c3b32b260eec3b58da303f606542cb808907ee0cfc00d969f2a4a075c07e89e11682034c073898e837b1d6400981070ed60eec1d987530e9a005448a888f07721d5c18a81bd0f261e3c045988b28be14142cb8181171e0c740e78be125ca3b946d79307043655ec05182051851073e18a83b30772622ca2f85050302082410d80a3051600da0dec76b07760ecc48a96631992007c0de801a838f028cc9f41bd87760ee46649493003e0ecc0de8dfd01861abcc4885cf003e030c12780bf00e6008c2cd962303f224fc7df96a301e506f66648023003e598c18a988b28be204c0c0817d06ba530c0df8fcf038d03ee664949303b651cc1ae89490b4102663b581cf0035022e3b5975101f60d2c4ae8597031900563a68013002a33a42588ce72d620b342ca8521096e570425a86530cbe192c3b583bb07661d4c48a87590eae57140db91ed1ce201cc18a8e7508de041cc4884251f9e06f457a808b069624f2045c7e10146034c7548ff907ca327458d8721140900563b5801307760ecc3a989150e9a1d643ab8015004e007c011801b01160c54ae281b7120639c403981f908ae09f404c81df0bd109f618a95930f32081204cc3bb036e01cc00f80232b8a39c40fc83b92926026453187d681330d241a681db013107e626c8ccd22f1026616180fd07f1022e00a801307760ee4a4983b3062a10a42128793049e47b448185a11f9e06f453140158ed6004c1dd83b30ea624543a6808b2b8a47b44818e7101321efc4ae80152b261e64afb81f9076610141dc80a3040a521c5f08d89152200da102cea91a4100563b58759002602645c585a30e9a257419f87bf19920eec0db80731ce2240c8f695c501160ecc3a989150eae0054657975b00ce117c3e980fd01a500563b5874d0026257419f83b907661d4c3ac8757020e1e4c00a820517c2082430642058c9a521c2f2820508be356204cc01319920eec0db80731ce2240c8f695c50ed60ecc3a989150eae14a429385970052026474d827d1c6a094c2128c408117) (ReplayFast.packedGroup 6 0x142c3b4922302ba1fcc5a0808f0126380c0088195282a51e4b7780050ab62fda03ed45f00f9024e96e9958811f2e8c5c298bb043d01f60d580df1c0501c64c886b880a71cac154404f809e2712028cf3d2b6638fa027d6c506623832026c1552131010e55093988083549475d9126806302cc8d5947b2b15008e27a85f31e2e427200ecc0516b5003e13681c9045a0594146400799ee54da002c7f90e7e5e62001c143028e3d82000c9bd0082000491492dd283e0e2c149837d008226f400092290716030c00f80c100e2082c3fc8389266e4b741f088a70086000c2ad81d5208d000e02089bd000248a41c580c3003e0304038820b0ff24ae496e8389266e0f841c88361114e001c002856f057a517c3a2856313b217ec04983aa8003001c002856f00820af4a2f89bd05420b1c16782cb001e0e4410390950406000407d8003017e570460a802901c2158c21d8023003a1db4afd86590f7e18dc1f1817f0e1a377c33180ef04f20c142b786b30b6610d46b2804f1f450076007801d212a120a011c001137a010400782cb003a4254103941306e23c0c247841102c626d2001c007001e010416589bd0722000407d853d003a4254103838906c200140298051008602dc010808f00fa0dc4247841113560bac4ed89b509561a6c0b184eb1dce20f457f8860800301040078207040226f41c8836105960a8400382bd28be000c0008051008659140118021011e11dc7f78e491ac24044743948f0062096c1968394804726f400e8041001e081c02180bf2b8201cc037847528063bec0cd8f52803b01041659054801f010416582cf0542001c002856f057a517c4de800100a2010c9cc85bd001e411c66f900b1fca356c722855b0ac260fc02790271f2e43cc11489c10bf2377c049924b1cea570443e8e171385003e4de939928be003c9af812900de35ba007c9bd2732010416582c70542001c002856f057a517c0008025004600740808103020a02fcae083e100e2038410684e10ff21d0c0ba86b30b660c146888d3501de3a1c00d8564800f00142b78041137a16441c0891f2452008c00e8103058e0b2ca8d80bf2b820f843fc80e10919001602089bd000a05241b0838b07120e041c881db2262001c2aa93611346229a003c9bd008633d47249011000e2a8c31a40078086517c6b089bd029e01040038003000201340298051291e0ccc7cf82292a2e4494007825b0b9a1784839809d20be12fc41241db937a00148988041137a05241c0901728be359c15e8ff707160d84002800300020144727948f06663e94a8b825b29b20a8496e941f0409013e026804f00a6099c7b34149800a010415e945f137a0004028804324520a840ed885b1fee359c0f381491f49079e4de804300a20004020945f057a001491482a103b6216c7fb8d672a2e096ca6c41db9fde3584a6c825b04ce545c7cf400580820af4a2f89bd00861c7c0f3824124520a84165800519ea155c83c40058e3e0cb44de800100a2216c7fb8e4f1ace60fc81c826903b60c7c1a1833d26be03bc7d28267000909a68cf94210409090638f8041137a010c1c5838907020e4412081db114e081ca8e93611a162f22120c71f19ea41e432789712b75079e38f93992c8a0e240ed8cf512e241e20edc5551a161c1a020c1db283e01044de81db25ba3b7c95c88a700823c744de80431f8e15547e58fc90b66010478e81db01b635040ae89bd016e0d9c0cd8041194a013c47d82d3129e0ac44b386a3095609020edc041137a09a40ed95c101ba57e40a5801d1dbe079c9af8371282612420edc2d500823c741348fc3057e09a44de92c5314601bc93f81db28050b560208f1d04d23f0ca2f8d4100863f1c4de825106920b5466a8fc503363b7c08096230fba3f249d08fcb0b6611fa1a4c04104d23f0c96382bf83363b7a134c04128be350415f8fb104d2010420e82a100020144169983f29b219d47de83f1091509a602082bf1f62517c6a082a100863f1c65389bd0002124c1a48edf258a217c039806f1f6e480493f94031d0e369c12d8269029a3ef21a4c04105420144492825b04d2099c7de8f6912660b4c0a6832d06920d4c4ab8fb71c521c44a2397ca892701044de98a309223b7a018cefb202239240188f9e892324cc0b1896687570754026804f1fca402c6ad8f971c2e099c1d5448f8082010c57585f712811236ac9887d12d9122e202821d12560b4c48789930e2650b2241c9330822264a13cc9bb139e330413c40ef809a013c0298d351e5249bc0778f1488ff12fc4cc447390221dba238c13b05ce074417b446d8392627c13641cf8e52073a234c675183102be057902684330c9c10c4465964a0b5c4938b2888c73bac75181a31bb1117e1f48a0888b3444c6f644578cbe602a226c17b204911264b4803a888f0fa43c1444582ee2512220c7e3269d094e1278253013110fe2d78f6285ff43a417f44278e3a109c0eb4439996a433a213c621020d109646288d32179106ea0f942111e10e76848839d0ba23374ac28504802f1e6400b440f8d3e53720c7c31b266a063cc4141f98cfa03e40ec876d17c60ecc9fe89cb03f2524427c849319b6135a0fcc76d17c605ac0be80b103f20a9cb9c42fd85fa4852203d1af1bfa14e46c94403b19e0a42200c5c931790ffec798443125108ee292898d0475)) (q (ReplayFast.packedGroup 6 0x11c41f5956a809300c400e976706523894afd821d0d5e01241b6808700ae516c26a8218810f4094751821b033e57e479b40498a163aa48194031803a0574002804513ca0a34335816f146a62e4518401daa26001402296c127220c3c1ee941707b6193432a86f5065228dc4f28a21051a430c4608837003a19aca8885d7088628b4c2c8a2e803b0c3c4f2939114420a341f5951303da28e40e88edd1f0a066c0d28f0d0cca39ea00bd51326860ca44e64005800a0a84a3c8301003a4cd401d94810112005cb0e9415079604a4c678912803b0a8400283010f26633ca0a8089079604a41fa8406802f0014150941501120c041e58129319e0fd439a876d2cb64bac858879310261bd46568da50315001600282a1002e579c01883f50f26076c0bc90b0802f00140d78045041e0b841508eaf065e199c00b801d000a011410782e10542004caf3808900921e4c890841a809327c4150992732860824a0f89fb2842145200ec16f008a083c150832f0cce3abc00281af05c2005e50089fb09ea0fe48d24005808a083c002879305c20a8400b831b064e0f4c1e683292d7a0074024832f13f627ac95a8a008093012406d834c803b011410787910f260b841508a03166201244e680bb01b6142c2738df2802f011410782e1000a007415080172cda1e4420f8793010e27ec05d8dfa810f1db4287850b1bfa08a43f9401d84e2280c5988b412f82199c00e4017879e005c1e783e3008a0b8415092eb065e27ec4fe86670176526c60188c1010e2104a4f88a322a1005e02282e10542005c975832f13f627fc56b89fc802f0fd45014005802e46ec39a80170f2a011410782e105420014757832f140227ec33380f70db61c4ca62984d07c63522002c017021602241fa800526fd005e085820f05421db413182e90196544c00b80f52c7a4d0c045973125f60a2a07ac04505c20a84757832f140202249cc89dd03ce27aa00bc1710b4e005c09840cb8f1e032c2d39945008a0b84150873513f627fc04485ff01e9032e1f1804505c20a841fa8eaf065e23944748a0112ca064445c883d10e6227c8d380cb13f5042e09682a12572011410782e117de42c40858eaf09ea27ea11ecfd11d1206a46e042298ea2155a0d0cbe711ae0684428420f845202241508241049e275c11e81a70f1e509c8cf927f0aba01d4107951304120a2a107c2a10eda0f449f0820f0515093e12080890542022c96e80a08117022c06086f500de1742120c2a1283e09041cb82ae848302244528dc91d2206a47f142298f263fe207aca0701ea27c210fc4f509d108461508b2f30aa0b6430281f1184a47945af420b84da0724c5980d0840b0adcc5e8ab483cf4ad44fd41e587ea0a420c7c18f0075077638e825e83b74cd41a341d9882220e2070c24f01c1035608f80d4822f0ecc08b41bd88261e9207dc74701f506d61f881d88367108450b41ab883207720bac657043900060008dee82cb11ec21441578f3207920aac709090905262028392828f153c1384103828606d2080c70112c103be15c8d5e81c3007cbed4045808a2d1a06fc87927d1027634181df0379026e3f4875f0f6222ac45c834a812762d49f6408788420fd4311404582ae0114576808716c24d5c0b180350eee026c5924087820e021c5aa8521008a2bb40ab87110b4e4cc4592867301262824a238ac10c12425454097c51479024e5b581570e2214842d39331164a4af446088370ce61cfc59b8ea90a166164982852f042215bc7268a5f0acd011659b8093147a055c5b58711008a2c9495e9357118222e44618b61108242843d1816f268201f45c04045810e2d540ab949f16c2301433a8a090076024c51e81570e224cd44b483ef080a10845b98c2d008a2e02049c15701262d849ab8b25166e307c9fc8b7308922822049cb37010e2d542908b6b02ae1c4435180bb269e2c9495692bc810f021c5b5857102ae2e040498b6126ae432c592885326ea2b040448aed02c600d43bb809bb1722a04504866d198a2dca049c08702ae2dac5c085710e22024c3b988c1117e230c3f3884b10aa1e8ca1198dd26f216d40868443158213b40448aed013a12c4b3084d909ae282404d86630d06090c1398b731e3e072c8fd8a80813b2dac2b881570e221dcc46187a31d5216d2049cb6b010e055c5c085710e22024c59292bd320622fc5b9884b10aa63749bc844315820224576811f26ba117a049c3e302ae2dac3888cbd15da047c22f8cc52cc20ffc5b9408796d615c428c81570e221dfc997872b29e64c8c3f490d516c221542768543033e4ec433a867314124d44232403582c600d41f3830d0c6618c41e491f12d2101f62108086809f05bc14c403187ea100a002c73f0f2a01f400880050eaa1d6439f879500fa0df4027803106f25a04ad18406809f1abc32a864506fa1fe499a8c63272e1f64ad18d85009e3624705404f957a53bc5604031800a1d543ac873f0f2a01f43b487f906fa1abc32a86450dda00c4b4083d90fb2568c3848d790a6238346c2804f1956089c01694391b72121c0478959157a2b043038a66811f06cc8964031800a1da439f86ed0ea2047c71840119e72376c0d09026800b1fe41be873f0f2a1abc329865502ba488c018850b0fe62d040478093224e00140be8ea9050d00161be873f0f2a1abc32a86530062) (q (ReplayFast.packedGroup 6 0x10fcaa287f32032040c7fc40c382d600641938215053a31dc1e5876d0186055408e946c818700648d6816f04960b640be8215053a05ac085876d27f6217c061874f17a2047407a94c90e0e156483e8f630fe640648448e470b163fe2061d1ad064e31dc39c876d295245040f58df5004e030c17588330741030e25c83008033085412582fd02de0f2c085876d073600c407b80190186143c180825505060a740aa9883046a0494093807b2d62325425141558dea055214ec10b03f50a0e67d947084ab08540b7829c846b030c180850f006208540b5810b0eda4fecc418b8f06f62f7c15f8255050608d214ec03123fe042c2d78dfc842b092c17e810b010e579c0bb927702f243d4bb5803101ee29bc14e97313106049c10a439780620204120830f22490a460d9803108ae492c1994045a51212e4022843b0521010e0218e1f1e650e564a689b88727316ca4d87110a3614da1c8c5b114390a96a4d88bf10960a921c4cacf03290e0638f89710aad04fe3c981068087050c09c8003027e31d473b80431c3906a682a8dfb03523b2a1b2c42b08520e2c022403f807e0d920cfcf93033e39fa1b8cae1124e2b8a1b3cae10e5a4c721a9c6671222227c3d083f9317a2cfa07dc711317a4c3ca1140e18df203842d584b3095e263411d8cd1171e03ea160c6af1995043e21682c1021d0d2e5b28ae5247a2ae21a4c2b701a20194c73822c808b60ac02240058d620012003c6b1000d049e0938044868f147402243439a52011219ed91d00890bf617e804483f307e4022403980720112041c08300890cce2d4804481f303e402243318a260112197ccf100890a7614e8044865310540224117822e0112193ca9500890c3e2818044810302040224301989e0112080c101008901b6358806c85f7324402242f598920112115c22b00890bae70c804485d3305c02242dd981a011216cd7d700890b56740804485a71ac46c342cf9c720112163ce3500890afe5c38044857b2b5402242b990120112158cbdb00890abeacf804485531f6c022429b903e011214cc985008902c6058804484eb09d40224293a2220112148c9af00890a2e3588cea85131ac4a9e42878bd60112033c067008909e64ba804484e732bc0224269abd20112132c46b0089098e676804484bf304c0224259ac6e0112127d78700890906c17804484733384022421d88a2011210dc8fd008908664778044841f254402241edaef201120f3d7850089076e358969683a3202c02241b38fee01120d8d13900890696358832e8317178c0224175a4b601120b8d207008904be35891f882531864022411d8c420112083c6b1020d044630e804482171e6402240f78d9e011207ac6cd008903ce365804481b71b2402240cb8d8e0112061c6c30089029e360804481171afc02240898d520112043c67f008901f633e8044809f19e402240498c520112020c6b1060100de358909080630bd4022401d8da6011200cc2fb0089005e36a8044800b005c0028048802f108400b83f50062424421091ed003200142d5821c800b00c400e87350eda01140028421043a5eac0ba87e3002e004c68b828901124244079812f0e3a450475d87c92b0a075a002c005006e05bc018856d060100c60188ccf000a00c402089e5006e01140028041146e0a3400e8a2d00620c545108713300a22fc42a8089144e05bc6388a3113aa4de451c87bb146500de51b85a7006d0106018816f00f900c602080312efa1abc21080a7002e0fd4a8b81b3003a512c10e8265008a3aa46b18fa104ce27ec5018a0105ce4ad44f540418062087400e81b304ca3aa47f84031806201041fa8017080a001400e8045322e351c52282128083001400e803107ea02240d78c7b146a0a34516815d317628c2018c005003a01140188a370082290c7f84041803a142a018c62322a20cbc9ab8a30805304ec23882f70392034438c8de8803b00c402786af0a1e022410e801d0ab200a493f806f21224b140d9402981124e640228421002e386c39a876d28221bd419487fd00520634a2f81b2803b00c4210804f0d5e143cbbe8089008a005c70d84410e6a0104a0884cf23de0072020c50f07c609440ae817f030205ac0bd96890362545cb1192c509b23cac02088ed0ad21d7428b8605010e09c409d81c909ea21fa043c66712ca230445c8881234e163454f8b5a809f00c410e84410b5500c60188049800a0a3400280450cce28d45178c05146100c6258804f0f2652ba014d091047247b408e4019a122005c1f18019258e06c4044927e80330c0400b94132e42006200ed9270e6a1bd438487fd0ad21f5ca0f8903014e575cb984019873a1bd4a0840178052006499a8005008a005c3578a2f051a28dc51092b51469005e014801926861c2437a963d04960074a8987350f2a00c400b86652bce05e40ed98cf28a22ef416e875d2bae0442018ce25266a030c8e5945f0535005e0968019002e4d0c194963d025209647548df123c23d62014d9450033544c01886af04a25d9c194966f0092389400e802902de1c2437a95fb043a057439a85ab2d1200644c6808704322a2c2a68cd6810f3894a8987350eda266c3e280570ad21d54abf861f2bce083200cd5170a163aa47d08019086e22cc079806b1a5e57345794019aa2e3e84831808700d60064418408787ca) (ReplayFast.packedGroup 6 0x62f4460888118562c5a025c0df011a2ca405f8add0e6218f458e8011317a45b40254173811a2ca43b48add272e1bac30286f115621a1459181bd058228b206fc08d02162ca205fc08d16520014085408d85ae023405f8c4b145a4fa446587a129362c6205fc08d02e60b5c12880bf13f22ac49f688cb0f42430c538975325d236fc58e40bf82f205cca0981b102ba05bc04682d718962c748d48b22811b05e40b983f504960bf43bf8ccf010e1db406f81b32bf600c49ea808d28e6040c9e090b1017e09bc197818b2249037e3bf8173199e0b5c65b815d163a037c516417985ae05cc0bc8405082e30d4a0c8a7115621c4cafd91cf07c62c8c3948bec82f32c6416b871102e630c45c983e3197a2c720b9cadd082205ca04dc7110e56146404d417382e605e458d818302fa0b5c58c840106320ecc96b871d03160474093844319ba15bc9fe810d18960a920c1c179163605cc16b817d0c122c844bb8b1c82fb0b5c56e891714e105e616b817316326364395878511961e8456e891702f205f4543811f27bd05f658c853d05ae249c01c417985ae2c64395878511961e84625949a82e72ac456e82d702e648f4538417395622b7420583130e5a0b5c58c97cf0e2227e4bff8293164219b49d84051848e021c018829703c24ccc17e8cfb00a20834214824080a31c7c132817502222784028416b82d6095c179416994420a341f589e4827b1c7c0ef8268826b01f426e40cfaff62dba05bc3310eb9029608e8e8481430884163406d8ed21abc37c40518eba0d7c4e840418cba09341248dbc806f0e04a384011859e5e4427682cf002200dc2cb8051008201b43c9831680db13b41678011006e149c37986fb021601a402881d7062201045a084b1000a060c03698ff038d01b627682cf002200dc29386f30df6042c034805103ae0c440c187090a521dac37380410b2e0014a34835d00da0dfc0c9945f08c5017625880a08083042c034805d0de61bec0eb8597000a1e3c3c9801300810286345899680834d440a680a5291201040d388a70141014601b80110b2e042c03484ed059e001427a805100ba1e3c3c980b6818f59144e940b7a6a21bec379814d03ae004c05280411f6a3fd2052d3510a4e1bec38487d504a61a0c8bd81db09b206241ad405d830e136449a98e522f1014608584f5006e14a400885970df61c24379806909da0b3c002876b0f1e1e4c0eb8013062e1b9caf3805129ea4d443e59025019e1f54a98868328be45ec26c40518e12047c028811b030606dc26c893500e645e2028c135259900de0088037021613b41679351219e05e449a805100ba579c0bb817b00d21dac3c58c09060101760858011059e13b49a88037219e05e426c9307126a12c426e95f9184e01a400287930026579c0bb817b1b2a028c0bc80511a0a360c0bb817b2a621134a448d89047a0a2471581731ed90146af387ca806f0b3c867816d02ba13b49a88011021601a425884bb000a1dac01b817f0302137426c8935260e1e2c3c98013027a0534196871f0de22f7400d89c103ae10c4691805100ba4b1c096405d868252241509531016e13b468e8d23027a029402e8d77018e34c41338f2e818f13b47a78d231aee2f4c2be405d814a13b468e8d23027a017424489390fa102961718a0280bb067c55d8a03169e2b9c12e881480a313b4614812d074a4b1c9628ff5051617b402885b3186d014627f84fd1c5e1eb402e87b71a5a02947874037859e1dac008878f0f1605a45ee84ed26a212c4867940300ea3074b22819528be65040858069027a1e4c002811f006e416c710898f03420144063896d1c5a1224af5416980221e4c16790cf02d204b4962945f00de5bbc0ca4169859e13b4867816d02d200443c5876b0036009c671810b0e3e1e4c9a88069000a075c009860532520d540be84d9088604b4963830116ce09c40518c46860313d46cc8d3d13f500461679331059e13b4085806906024d44a8185270df61bcc00281d7062205e4a2f87f31682028c0ae8011080a280c13897b515cd0c4625884dd09361362180d5030a4e12c40c084dd09b2126c00994a885d72b9c4808a36859f139c085429d84be044439b84610a82075a133ca49075a099c4078f11311a3c3a144c47d09123faa030c1c905ae01841464165811200c40b28170850756e418894a884ab199c27a88ba846b108c3b488d505123162119c6830e3a115439a87690d5e108cbdf9607002611d454d852712e5084eaed8212845316ac3b495d9095903860709094842b13d434a88411102139498d985483ff058c39e833a81ab0f9c06a41eb806260920aad37b23a24af2092d6b10586168a06dc06504c2072445e82d6816b053c38f83810aae0e3c57b402b81b60ca2012c813192e10ac21482cb09a100060a595c528421d64a1d8c27025600941d98757000100963b489088003052c0959421064a0094b228a6f296206dc4908073018a00040838342800311bc00080b5024a4fec0ea8fe51c2e3bd482c8e451ab6414c1678225028200aa092c107058e0f840ea814d0706409a081c0190187001408340798b5a01e200cc3f5003101e61ca8a1c8033042c125816b02de0bf410a80190b5e07fa00cc76d00321d2c11494710a961d4437f40198496006416c8327235a08540b7810b04b6030c03c82330b5e)))) (q (q (ReplayFast.packedGroup 6 0xfa44fd83e301c22cc4004866729360044084801313961f1cafb410581c22b7c070803500121de40088105080a2cc4bf68108820b038401a80090ef222e4872801116620424082815d0c164dc41b18a728213230c3d190d5165904160048779117243944608881106e199c47a97b114e612943058c512c96591c263863b1b8e1adc112892481c3014401a80c30ed603ec00483ed0cce526c4608881236e089441b8937088613c425384c70c0a45bc0828b6f16ce2b9c39a871d287a03840eb80a31c36334a082c00907da199ca4d88c1110246dc1128837126e13c425384c7078e21048b78ad7020a0384578937b0555041611286950b82184c446882d0866537207dc4a70d2a0024333875f16822d2c0028ae101f60c1c61586d90e1e3b1444e8893100a2d0c1218a31058227f207dcae10012199c30281051182220407d91b6820b4af45f987751d8a2d0c9cb80d281f7089427884a70012199c41b8937098e121c07085bf0b82170c227886f1051038625386950cce1d7cc1989a1010a10f2028c77f020d00a61bb90e680130024083400f845a04ec08f92de8013003c138856f01a200241368c6f0391003e138800f0d5e0014116813f05ce090c070802902761c7c068800904da1dfc02887350ed203ec87e82b707662f8cb9c82350846425446e810502121a0c2ee827711b653b45d78d96801f001409f82e70cd60024007413f81c200a409d80d1001209b43bf800500a2331417b83750e2a0d24b9c8157001d03860048271005204ec068826d000a08b40b193c910d221b4435888123ce230c07082e70cd62c4410297390c0a060a070c009000a1dfc02887350ed202cc34583fb198a383c1ba800f0d5e5da4683823b067e272a014c029000a08b418680d10e320024136827103921a5427a84ab01a24964434884109ca118443691e711021dfc00280510166146c116820b02c60a3412380e1174e3854b7683e30c6631a416f86bb0c0a17bcbb2826081c31abc3b4840501c205b2014c005045a0b9c068800918e609b2004c2710efe0014028979100d212c4008822d0e6a1da407d8009051a00a409f87912662332484086f305920b4c0d28ff680530d140e44009800a08b43bf80512f2201a413880fb0012019406885191086072411982f71eaa0984a3a88d50c0a00a2004d79102da5d7c0048d3a830761540e4417d82fa042c0338af1150a2834a8b86750486430c0ba82e5118105f62c3810b066d05ce08580bf00c5027e99c8b77023a027c9cb83d727122a1204fc09f2852283205fc17d246a02fc0c193ed02e606c45544183919645940c8803507c607b41c1417d95e21ddc506803102c605e41f183d72eee0a4c24f417982c621341514173a46a6552081c145080a105c0b9817902ba040c8ba886b11860fdc1f195fb01c905e6b5f941307c6346c5594173919621e40c8815d07c65afa0a2c251011262a48758035119621e403e836d03220574c6640bf817e0944a0c814525d102fe91a8173017e0d9c55440bf93e606c405f8aeb0e524c74069417387f600c4bbb803526ae1ea4c54406382162d941368173119a232c40187a102f229e40be8ae50822018c4c38b5f140205d40d8804b03e22ae49be8b4c82fb042c5b2817311961e840bc8a7904da09449748103140219d4a4d8b3e82f309b43898c7f15ca430c95e8a01006a0fd40f64173a7da473455c81b116bd018e34c841100c631fc8ca8a0114f2232c14987a12331037e0d880df2f3e020ca0980db04da00d40ae84cc81bf06c4130822d01be10448ca40df919642fcbfa40dba39a098205fcaeb060608b2046c19b269901460dd8271045a037c00880bf0e82023401a81732bb6014415080650392129c06d887731360342028c669039201441464173802201a401a866908460a34aed81c90c8603ec67c40df806a023405f86690b56425400740bf84e208b4aed80bf0022023406f816d00d203ec824416d88120ada06fc0bf0022023403482b70f2601940908ec3233e50842de80de81f701942b880d081bf3bfc7ad8199151102fe136808d00ca00d405f84a9011a1cd413892b110d2036e42080350cd20a340e480db0d5e085205fc035256221b48f3834f02c608b2046c08d051a08b413895db06a2023401a86690392003c32185a71a01023601a808d0b4e072434a84a72bb60d44357873d0ed219a413691d503fe21a441b84c1088600d4253826d23aa21a40688cfd1dfa1c84bfc8e2305ee4ebc173408d86a21abc39f8795080a084a028c40d19b2190a01ac03505ad012e1fd8050806b02fc56e808d1652037c02589f9163200d43888b1f317a1ddca2388c3163a2ac43d180110c1205b2025c04b006b29c406f808d165202fc56e8b19006a2c7458f80112bea025c4618a2d0f4603ec55897bf02db435458d40fb817e2b7453880df163e57d445c90e51182210438980d50cce10248f1930b0c76190458b82550332087a025c71f01be02fc0b9804b0e1205b45588b1907f62b749fe810d01f62c740b18667317103ee58c808d165226a458d80fb163d05b658c80df011a2ca40be8b1d13522c6c1178b1e80972c8406f8b19011a2ca4378817d163a1da438f87350c6a0c7418f8ab100962c8c0bc8b1f0c0a08bcbb28b1b1bce05b447a417d81be199c05f8add02c662e20bcc0df163e) (q (ReplayFast.packedGroup 6 0xb451b8b6f00da01fc18a860915ce2aec12280a521762cc2052c06d00fe182455d8a37000a02360f881f702ea2da203fc02d16de28dc1388a7b00fe2b9c0e68c0080ff00b453d806d16de28dc1388ccf2c9e280a03cd363140501de3d0877880e3182401c406d800a0006038806d0032008c000406d80da2d6c573841102c62d3c5d58a99305a2aec53d929f0072028a038cb4100da09c4038807900120eec03b407986f201de9cd8b5a80e301c45ad851b2f4a2b9a038c73900121efc27c851702ba2d6c3888a032fa61632036c02d16dd01a65958b3f14ea27f407f8a3080a326fc2d88812808f19cc54993b0808b10ac214814d00b607a45e3403f84e22074032401b807e1d6400d803f008700b4214403f997a008a00dc005003600b401f804313da0e0c05993772dce0a9c118861e8087001400d803f005a00f419a8159032a02cc1c189ec807f00b400284b1023e00f419a8159029e054a00dc9cb2492006c9668355063a263401e8159032a02cc05580a500e100f692485850536126419e401ba49201f408d8a510b0a0a6cb59957b09ae0874c1081010cb61d2c00d402d800a042a000d5e70b560074008802d21ea038c06e8001000a3fe46b48dfb11e206a40bd82732076242c03f837b1f9900460748010803b03ac00e402d800a16ac085803f036e031406e802d2c8a1114478402d800a422472890191ff242146fd802d0282088c244803d055a010c897403f800a16ac0858133029605444de90891d96394480c8ff9210a00b411180d909124aac01f8043a5b60d845e08db28023001400c81b70296579c00496d701120b749448011005705ec47840118032001401181b702a243d4004807702160074b6b95e701ee5cc40a58be901120b7494481b525c2043c15d847500210076002801d003200140db80770eda23840a8814b036a04cc87a80f5001206a480c8ecb1ca223c41c283cf053e40ea00cc5ab000a008c015810b003207ec7b18043069a031c3814043800a0f3c82a80ad019e020c96e4019806a07ec1f183f1003100ae0118005021607ec2d580231ec600143f9802b0a8e0f3c056402794ba09b2011c0090eda0014085874b0ea21d543ac89bf0b56492487495e30046010c6c9810b0b56008c4de876d02ce0f4c1ea92c50c6a3614b468cdb0a560aa40c58db9004e032408a81e90ded008e64b92c500f100661388b4f14f643b45ad4009800a042c004401183fa0da4cac8a60801300142d780190022002418d80050dfa1bd40c7824b07ea0bf4043876d196e00c410d8259064e079494480a91026011465f4009800a0022008c0050642002600c92ea800f146c6e940058186041c00380470022001459f8b2f00120a84388896312ce01440118a0100da12945ad8711300a230444088410d2a0d4c6159897043e08942bb857901724b8a011c00907d2601445c90e5000a2cbca238ab9212a2d6c1148255010a29e2008c009000a001c008995d16b60d4c5974011808e00140038a3500122cfc38886672f8a103453c8b5b002215bcc4b8b2e8023001459f8b5b30a20024c5e88c30f46230444088b900a202cc1fd8005146a1a5c33386b70d7a435430282df169a5ce47018210800f1da40238051001212c4008808d01c203ec0118a31081a01a44fe93512cc202cc66283fb092e116c8bc8007025e0a5439a8bf7032901a634b866705c2261c315402380120144bc880691656210c4fe871f167a1cd40eb86051856008c44f8b45217e1e8446a9387040903ee0468957001201440238667023e3b1453a992d2f8a22e451890e5108627f41f99387168608cc55a40e19682023602380e1118222e4461808d110243943d180512f222d3c034801100121cd407d8a33108627fc1f49387156e16e459680850ae630aa07dc0090cce1a5c04b86b714ee181438f81d681c362f4004408d8a32002438880510022011c3af88c1117e22e4461888121ca1e8c86a808d15760c4ca2381ad2de6280c5b38b691086618a046c0512f22011c004875f011a047c53d830d05d65bcc4218b69140659a40ae934c811b0144bc880690022002433397390c0a1adc348869716d2235451b4047800a00245728ae1008e2b8c046801115ce6344c5e408d808e00241b88af0808f2b84028800515ca002433399570b4e0e9c5788401317e0ff42029593039e056a002c0c3000a011c56f40058012011c3338107180a00145704047801205e400483bf01aa014402380d3198a2d0c04688c1267102361df800901aa011c02880d3198a2d0c2df83e30d1602cc7078b2b020e1cd438f87690cce303c51886af1a0e04643bd8192808f0024333949b180a22e48d38047094a058cb48404780120fa44fd8051020e01b40238a2e810b0234b23405180a203ec59f800916b662f44608881106e22e401a84fb01c2001457286670ebe576c5978cfd0d2a0d4c86f8c2b2ff25ff4042984a81f703ec01a80093196041207dc0e10ed21dfc01a80fb16550416070800500a200d41558ae115ca489c56f40e181c201441d040e1806a00249ab80090cce526c45c90a100a22d940709899169903860048667293601445b2869311724284460888100a2002433398d5237e4734202872d16be2ae42fe8c3a80a301440708105000a2cea082c0e100a22cec0708b2b01c2041408f800915be) (ReplayFast.packedGroup 6 0x7546888030804b00dc001c02d0b5e344401680050856079c04485af07661cec18c807d0e3e00045f189070006016c1cc8025058a0b2c10083b90c6e25ec4c695e30232272c0938044800700b4002842b01120a841d9807d016a0e2cb9c811701ee26dc00183b92b82115c09a400386c20cb4182800301ae0bb43594037805a16bc18c80050e3e529c66f8031006e0fec07e8c630e0e097a01bc02d000a16bc66f8031294e0ecc39d871f0076025449d8037016d00ee66f94a7000200ec1be83c11a1a4ae443e403b99be1c7c39d94a70e0a0ecc00296d70772052ca7680af01623372018cbe3294e51dc1d9873b00fa1c7c04481e70bba2a6c3d388db0a462ebc4d883c0801b00b405f400b805a002c1f586750002001400680352186230445c88c31082428487287a3006200ec02c8abf010a2bc202cc02d167500ee3898c7f2ca247349a08aeb03622aaa018c00b001a00d400090c311861e8c45c90a1118221041f586750e2600c4b2891cd26822acc8e78b348063002c00690c3118220dc33a802d000200d40028b3b30b2110c0c58b7730be2d2a006c02d000a002c1f586750e26430c45c90a1001a00c463f9651239a2bac0d8959323462aaa018c02d00160cb412d800d000a1c4c578817d061a111c0dc8b64801b00b400590c31172469c00283eb0cea22d413c8083094a00345b290a716950036389965115724624559400b8e260cb4000800b000a028c03f803501060032005c02d048e0cb40028089010e0164120806b0016517c01d82b10b5e02b401898a3070d00c60168005048e0ac42d78241007600c48ab806b010e0224056806f1b264b14aae8df680df0014043806f010102b606e8d1101dd02060028b1305a20c3a037d45f2c460a1a02cc02d000a00c4123832d00b205c4005803b23560ac40b285af005700ac6fe4059805a517c16580590ed616bc6884059800a022417a8396801700d40008713015a091c0028031065a02e416c80810396101402c80c100d6002c1f18087011201bc0c680dd251203bc3018d1080df00b4339871300021dc445c91a7117e1ffc056832d021a0ce4374830d255e01bc57e87cd161901be002806b010e02243b5829101de01bc39d874f1b49002e339871300020f8c3b888b921ca469c4608883000a021c0188089048e05740bd962324824b7c19986050eaa0c3cb3387f300162c2a060c02d000a021c04482470402081c10182cb2b1a35cc060817b1bfa002c2d740c1800a00c4044875b0ad60c3a05cc02d000a00c40448059048e517cbde817102ca0e341bd80b9030203b205cc005010e00c40448247052e449418786b52a8901660168005085200c41a381710482517c0408d7321e6093c094805905ea0be437740ad80fe02ae667800880ff00b44fd87cd14190036016800d00fe00ec054800513e228045068417028901fe006807f014700b44f98c7f141901fe0168247000a10a4ac982b11b650036016800d167600b400680a300fe1c4c0008155006a00ec506407f805a1c4c00085d300fe00d495e8989118261bc582407f805a174c03f8989160901fe016842f0ba602ec03f85af1bca4b74060941f00de319a03fc02d00fd028e0068054811b066493e4055805a2902006c71318fe003402a93ed11961e8495e8035011a28ac01d80a913d102363898c7f001a01549f688cb0f424af401a808d01462804054c02d1169028e016871327da232c3d092bd006a105c63f89f713ea10bc03f408d805a1c4c95e803500764e2408f834a80ab00b400089f100aa10649f288cb0f424af401a803b155e10bc555807f994602ec03cd2dd1bc500360008c7f0e2600344f8805508321a84c4a98a9006a00ec556405593e228ac514803b0f9a00d2006c71329e631fc396841717f20c2cc7e93ed02264e349d8862f26461fa463c803511961624316851f100606441f1800d145600ec4f3400d82c2057c0ae811300f200342dc81af18f500369f688cf0fde105c00680d9019a0aca006d3ed119e1fbc18584170e5a003402a82b3056a07cc1774055861606640d185b706de12241d1885c801b60ec3fa87fb108e140402a8489001a16dc0fa819706e501e620b86e323d61cb464590bb18464edc0f981f709e613dc233882705dd01de221844b2cc200d2038c51732024bcc30288bf21ae52a2036c02d0b620e449628e6280d702240f54001800a00040168b6f00d61044299816f15cd01ae016827100e229ec3898b6f00da2d0403c8077199e22d4625814700d6465c5b44079805a2dbc03680050e5a1ca455d81b116d101de016807114f62b9c186837904e21c4c98a8b6e80e300b4036975315ce2dbc138800500e2182455d804b14064e1c8f388d3273a2cc2038c02d168201b4ba98ae716de10443b58271000a022403c873b17c601c40d8852701462da4129919503a2232c03b803480f300b45a08b4f0a322dbc39582710e2201b4ba98ae708221c7c3b5875f000a2aec214812106264e7c5b48737053a32fc4298c3f115101b6016807f14f628dc5b7827100da00140468abb062a01c403c8ae680ff00b451b8b6f00fe2d3c0d588cb0f4242fc20c827100da4f9c5738ccf2186280a052c02d062a54ca046ca37000a02340168361085a28dc5b7807f169e06ac4668803083201b48e3937d06162b9cbc98a7a80ff))) (q (ReplayFast.packedGroup 6 0x4f7c0148064805b00ec016934f00d600d2026c40504f900fe3a587510c6900b6016803b808603240579054805b05bc01680af18e100b69a7803502de007c00592eb005a0f8c01d825107c21014019c0330126011c55e89f10e5603b2019c0010016014c019403b82de4bac000934f006a007c00580fb00a602fc019c785119e23344418855006611c49e2403798d60722016c16f0169007e00280130ed6016400f8be3005a0c6c1f89753002a32145e880f9014100ce55e937901e100b6002876b003e2f8c02c8033006a1c7c009800b006e097c39b8175022233a431a8075038a075c18482090ade43a402681b30d720f8c01d8053005a017201dc00125e6017c04d88b9158e4e5457d403780761dac00f8be300b200cc01a871f00161d8456880370e2a19bc22580910396026431a8309007e075c2b787b30a3201e201fc059006600d43b5801f17c6112c3028c7d007d026601a844b0ed62f8c00080130dfa1d2c3a494b506b606140c4817f0d56353c09280e724f2065c77c403b8ed6007c5f18059006600d4bb98037089600ea048cb8d0bb201bc93383b68077032402180af2085007e002801f00b200cc293803500260a0c12f803b006f000400580370ae203c45ce87110f9900ee00f8059006600d40098715089601c401f403780162af43968b33005b1a24000401f80b2001437d871f00261dac000803b003e045c01691fb27ae5c3c0c287f307be02dc0e180a4805b001408b85290df61c7c3b581bf04d602dca7683df0fe5007e01d80370a521bec009801f04d653b4a38884e803f43a401d801f0ed647ec9eb970f2bc605fc05e802c8077001401b80cf06c21bec03a80330586149c3848035065a004c6648099196a0b3401d8ba923f64f5c4bf818501221d548748585009a347c23c849d11c62a740a183a9101e027c07982b905fd027e68e912b188624e2048c0050e3e004c3b59739022e02dc07b809104c501d60028049249234aa01dd92903d24924a544037862a033c29486fb0e1200cc00980e3222651dc1cc803703d201d40954037800a1bec38483992896007c0df96d501b100ce00280130ed601f42588315006600ec39d8be30a4e08ac04c809701c60af401b403b8076027605793308077001403e8033062a004c38486fb0a4e026415e80970076031c0614097a2f65abca544059800a004c0c5811d00ce04f40f1805900d600d422a8453087232d429494a9013a134c99d80e080d700140c58443001612ecae7825f00d601e2040c005023a062c29396e9295101e6032883f16a501ae0058ad1000215c401f87110f1a4d1a02ec285046e226c091405b8a4e14a49948cb509a6063202cc00500ce078c08e813d0316013c009876b0e762f8c09385270a521264b748099196a4cec26980e13041015638f83b32e7233742b7970527c501160029351014e017201dc00500fa1dac00984b106b60b5401bc29903a5002e00580cd012e01ac01b8009008a036c9d14037800a002c066806b001a020404f8055215e22e2005c00500d60164005805b062a020403c8097006e00d40018219015a511c0224037800a01ac0008673257a230441b9859006e110c225818b0075025e0358711006d01e6005805b062a020402c806b0002015403c80350ce6055436c864280f3016402a80bb0016016c18a8095017201e4061400b80b200040358713001601540aa80350152025c04040fb818a22e485093e9144228e451889d513c903be9f68abd13e2085c076cacd13aa2992075cec527ca232c3d087730ede03543188ae5000e2b82020c00507f6010417e40e3959206245e340b181620334002806b023a00ec99c80db9172469c01b925900b102c60028111023a1d5430280e301da03ac05880db119646141d840b1800a044408e80b1063203bc99c88b92142032487540b18eae0014088811d016203be5b8828f168502c600281110c0a4ce4c3f88b90396428405891cd006a4d5c5a240ed800a018c1368b5d16be28d49ad8ab90b964ce2058c00512fe02c2075c00501c61d243ab8049023a002418d83f10f7e0d5c28b99292cae0d64a8940e3800a044408e860501d6038c00480ed06560bdc09d826101b608b438b872911960c34b3e80d081db0014004817301da473446587a103224ce406a8ae881db2dc453f8aeb11ee28ea071c0e310222a4c3b788b9214247345b88a7f1366281a075c00500c609b45ae8a79146a19b44638ae5001226cc50040e385ee0b9c09d88eb01b50386002829b02360632029c72d00a5031e3558177018e010c06490e900d90316549847280df0c8c0b6806e80a3021482a403f81a2072413080c5007d00b60168050813f00b404f404b805a012a06ec02d02d50366016836481af00b421340cf805a03f200ac02d002903360168b64819300b4ac940c7805a1112062c02d0789030e0168ca2818300b40a440bf805a0e7a05cc02d03a902d6016933c815f00b42d840ad805a2b12051c02d08590256016842a810b00b42d64083805a16ba040c02d15e101be01681c080d700b40dd405b805a2a12022c02d141900ee0168b76806f00b45a54031805a44840f7802d224205bc2149054804b265408f4003800a000c1f8831503f1000e001802d0632001438f8a4f0b62332415e842b014a4534adb4003805a00142d78003004a) (q (ReplayFast.packedGroup 6 0x1c3419087bb062a5e7ca4f80350156031403f804718f2230445c86df133e42849f48a4b1446275452340078012000ca4f8035062a002c0038673001a3b14a16400d800e002c0048003293e00d418a80ab01ca2acca0287f12345001e15b80050002002c0048003293e00d418a872d27da233c46688d1110620dc42088030f46001c33b813b03920c2c34f84ef081e49f4230825f04c2582c2dc8443033a062c1b982f70be24fba003c00301560b9a001c0050006001c006871f00121ce400580c9002200541f183fb19ba109430280cb011602c408e811123ce1dac290891919d2204431b8309047e004c1e187290d322c2200ac0050022000c064800d0e3e002439c800b002a181404580b10eaa047402481110ed6148467480b7047e004c8d085c528b20d541c486b88027002439c800d0e3e2464184800b000603240038aeb00266434212401387d22d145b88a0700ee31f2008c0130021005600280010006010c064800d0e3e0cb400487390eba272c91680150e12004467480310a9a097c00c84c52012415c75690451272089c09c8481053e023c72188071e7d0066001804301924092008c0030086032400840158006010c064800d0e3e00242e3801181064152001c007001a1c7c004860907660c6405887cf19ba4b342b785830b0204340088003006a19cc041903b0726034a003c005001a002439c80070a4218246748043002a01f4a4e9957300200bc00c83fb0166015c09640198012001c00a949d02ba0034304800b045a072415b82e70d3e554a00ac005006a0024003800d0c1200540258017806a002c00081c909de018200ac00100160024003800d0c1201bc11681c9056e0b9c121869f094e13bc39688c9285606643c4401180820ebc03d40078016003413681c909560044037800701a100460e4826d01620024005801501a2219c28d918710960152007c6e310d60052006c00d0022003c08f8ae4801f0014008800f00162b8404993df155222e485091cd27d22bac0d88a2a8023003c006800b0012104406a90b5122e1b440ae88b9280a00d4a4e8a78801f0034007811f04d9003e006826d000a0004005822d076a3714420801102760724186869f12b60b6c1b588cb051a0b9c85f8219001e023401a40118012002c116801102ba52740e480350002002c368887121b500461da81c912b6232c85f800e801b00142c3800b0022003491a80b901d628aa008c00b03b208b2004c0050016002401a802500223c1c8b29357257642cc8e6870d0e1e2d145a18737041d0046002801b004a002401a800b167e2d340318a3525e61caca5240098036002c01080110012006c0028172802b0ec413640118036002405c809500a10026002807d003602c4042800901120064008801d002d0026002801b004602c4004831b07e25ce407c8015058e24c475a80e90031002600d8009003e009400d800b004e2cbcc6c8b2c804f1c4400d800b0d3e00a45a68a01004e11a2014d8d9231219d44ff40258036002c010c46d00c9007e00d800900d2034200dc01f006a02a4002801f006a027401084b1007a053c0ac90e90a4e006c00580c305e232d403682bd0129008600284b100261dac37986fb0a4e52a406b80b701ea5754abd401f800a008400f86730036002c1788025023e034c01c8293156a28545a14025a80a22e485086d124222c1a010c01f0976004c0b780210e760c54bcf832125d6009407d800a804b1dac0164021800a05bc00f84bb062a333c0108025009e062c38e9683043602bc09896a12d7a00ac0399288804b000400580c5117e22e442590a101dd008605180af2375007e068801b8026006c00f8029004a00cc01a80210076002c01b80008077002c000872b0e2219cc04d93b10fd20c2420288551a6653d2019c04501520532010c0130976008404080650e22014c5a84021800a000425d802500361cec009876b001600cc027818b00ce1c748a080d7041e07746b885db0dfe14ec2b790e92dd2362c24c81b304f6008426d80bd23221a3c0a780c10f0e232c46887a10f464bcc85b827e8067016c5a84025805200cc01d803500b2112c01280010ed6002c3b0805d0e5615c428c92cf0f6621244258309105e21d401f91930b6e065c77b405d805200ec01a805900b7112c000806512462cb202cc0af000a000401480330316009400d801f0ed60a04b5e803f023e40e42b88b5080a7112c0384025800a00a4019818b007600d400f80252056112c00285270026002c14182f704be4f7c45c90a1239a2dc201dc0af2a0500ce00d873b0052004c057876b0502163ca81845d005b02048a04029803e05bc08f8029015e40ea014c02d00361cec00f8029015e1dac99881372cc6450422e402d80361dac016803302fe02bc09b803f106500ce057801f02de047c81d402d803e05bc08f801b0b2e40ec014c0050a4e32d42cd870902de004c3b5814d05d2060404381b315ea0254a29401b805a006c01485970192010c82a4029803600b40218c83015e398a00dc013005a149c00d80970e12007c005816f11fe4bac2028029006a02d41f18032805300140b7876b09620abc19e89a504e9006e002802d0df61bcc00f80130ed6002c000818b00ce020406b84b108aa006c924899d26760f8c02d82bf0bbe0bec3478ad1135a233446588550f42) (ReplayFast.packedGroup 3 0x5000202c4004800301561db439c800f00c6001c1f8896f09f21efc05180dd02ce148cb9c83b3100207e411c8458800f00140058001001e018c51a800d000602ac500800714f2430c45c90a127c9003e00680070012000c055800b21d6232c43c90cb032205744fe83eb09f229d2006c0070002002c007800104d9001e002800b00060024055800705ce1ce4202896f027610641de80df0519001e00280090e72000c202896f001600040558419000e040c0b4939b1461001e002806318750006001804d0012000ca4f80072f3e005c000800b0006002400385210cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35975 : (runProg 6 (evenMask 217) (s35975,get4 s35975 0) p35975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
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
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h47 h64 h78 h79 h96 h103 h106 h110 h112 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35975 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3568,(R (R Z7693 u46 46) u110 110),(R u1 Z8 1)⟩,⟨Z948,(R (R Z5119 u32 32) u96 96),Z948,Z948⟩,⟨(R u78 Z1546 78),Z6046,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2663,Z7038,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R Z7834 u47 47),(R u1 Z180 1)⟩,⟨Z1113,(R (R Z5348 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u4 Z1828 4),Z6366,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2784 117),(R Z7212 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4214 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1230 u96 96),(R Z5538 u103 103),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2053,(R Z6661 u47 47),Z2053,Z2053⟩,⟨(R u121 Z2940 121),(R Z7389 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4454 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1375,(R (R Z5649 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u124 Z2276 124),Z6908,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7518 u46 46) u110 110),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3606,Z7735,(R u65 Z30 65)⟩,⟨(R u4 Z986 4),(R (R Z5195 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1594,Z6126,Z1594,Z1594⟩,⟨(R u124 Z2703 124),Z7085,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z251,Z3828,Z251,Z251⟩,⟨Z1129,Z5410,Z1129,Z1129⟩,⟨(R u68 Z1864 68),Z6430,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),Z7252,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z512 15),Z4309,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u121 Z1274 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z6733,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),Z7423,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4532 u103 103),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1396,(R Z5723 u103 103),Z1396,Z1396⟩,⟨(R Z2345 u110 110),Z6935,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3331,(R (R Z7553 u46 46) u110 110),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R (R Z7772 u46 46) u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1706,Z6198,Z1706,Z1706⟩,⟨(R u53 Z2735 53),Z7135,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3877,(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨Z1164,(R (R Z5439 u32 32) u96 96),Z1164,Z1164⟩,⟨(R Z1945 u46 46),Z6510,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u128 Z2893 128),(R (R Z7279 u46 46) u110 110),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4419,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1317,Z1317⟩,⟨(R Z2210 u47 47),(R Z6815 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3038 121),(R Z7458 u47 47),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4658 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1450,(R Z5788 u106 106),Z1450,Z1450⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6971,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R (R Z7601 u46 46) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3730,Z7803,(R u68 Z161 68)⟩,⟨Z1079,(R Z5316 u103 103),Z1079,Z1079⟩,⟨Z1765,Z6298,Z1765,Z1765⟩,⟨(R u117 Z2752 117),(R (R Z7184 u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4134,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1186,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1186,Z1186⟩,⟨(R Z1976 u110 110),Z6594,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2921 57),Z7334,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4436 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1341,(R (R Z5628 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2235,(R Z6866 u47 47),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7480 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z901,Z4730,Z901,Z901⟩,⟨Z1499,Z5966,Z1499,Z1499⟩,⟨Z2606,Z7004,Z2606,Z2606⟩,⟨Z3505,(R Z7649 u47 47),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,(R (R Z7701 u46 46) u110 110),(R u1 Z12 1)⟩,⟨Z964,(R (R Z5123 u32 32) u96 96),Z964,Z964⟩,⟨(R u15 Z1565 15),Z6062,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2669,Z7047,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z206 65),Z3789,(R (R (R Z7843 u46 46) u47 47) u110 110),(R u65 Z206 65)⟩,⟨Z1117,Z5362,Z1117,Z1117⟩,⟨(R u4 Z1836 4),Z6378,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2788 117),Z7227,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R Z5545 u106 106),Z1235,Z1235⟩,⟨Z2072,(R Z6678 u47 47),Z2072,Z2072⟩,⟨(R u121 Z2944 121),Z7399,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4462 u32 32) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1381,(R Z5662 u103 103),Z1381,Z1381⟩,⟨Z2313,(R Z6914 u47 47),Z2313,Z2313⟩,⟨(R Z3237 u47 47),Z7526,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7739,(R u65 Z34 65)⟩,⟨(R u68 Z999 68),(R Z5211 u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6145,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u124 Z2710 124),(R Z7104 u47 47),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3835,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1134,(R (R Z5418 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u53 Z1879 53),Z6442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2836 117),Z7259,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4318 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1280 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R (R Z6760 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3010 57),(R Z7431 u47 47),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4550 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1418 u60 60),(R (R Z5733 u103 103) u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z6942 u46 46) u110 110),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3351,(R (R Z7562 u46 46) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3707,Z7782,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5261 u103 103) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1726,(R (R Z6218 u46 46) u110 110),Z1726,Z1726⟩,⟨(R u117 Z2739 117),(R Z7155 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1169,(R Z5460 u103 103),Z1169,Z1169⟩,⟨(R Z1949 u46 46),Z6534,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u128 Z2899 128),(R Z7284 u47 47),(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4424 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1325,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1325,Z1325⟩,⟨Z2217,Z6823,Z2217,Z2217⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7465 u47 47),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z859,(R Z4668 u112 112),Z859,Z859⟩,⟨Z1472,(R Z5817 u112 112),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6978 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3462,(R Z7620 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3738,(R Z7809 u47 47),(R u68 Z165 68)⟩,⟨Z1090,Z5323,Z1090,Z1090⟩,⟨Z1793,Z6314,Z1793,Z1793⟩,⟨(R u53 Z2756 53),Z7191,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4139 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1204 u32 32),(R (R Z5515 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2001 u47 47),(R (R Z6614 u46 46) u110 110),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),Z7353,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1349,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨Z2239,(R (R (R Z6878 u46 46) u47 47) u110 110),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7498 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z913,Z5065,Z913,Z913⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨Z2610,(R Z7013 u47 47),Z2610,Z2610⟩,⟨Z3534,(R (R Z7663 u46 46) u110 110),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,(R Z7715 u47 47),(R u65 Z21 65)⟩,⟨Z969,(R Z5131 u112 112),Z969,Z969⟩,⟨(R u15 Z1569 15),Z6078,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2679,Z7070,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1121,(R Z5372 u103 103),Z1121,Z1121⟩,⟨(R u68 Z1851 68),Z6402,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R (R Z7234 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4264 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1245 57),(R Z5568 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2080 u103 103) u112 112),(R (R (R Z6692 u46 46) u47 47) u110 110),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u57 Z2952 57),Z7406,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4466 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1387,(R Z5692 u112 112),Z1387,Z1387⟩,⟨(R Z2320 u46 46),Z6923,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3246 128),Z7533,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,(R Z7751 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1008 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1659,Z6162,Z1659,Z1659⟩,⟨(R u53 Z2724 53),Z7123,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3854,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1151,(R (R Z5431 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u117 Z1905 117),Z6470,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2859,Z7263,Z2859,Z2859⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4370 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1300,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1300,Z1300⟩,⟨Z2156,Z6788,Z2156,Z2156⟩,⟨(R u57 Z3014 57),(R (R Z7440 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4567 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1423,(R Z5745 u103 103),Z1423,Z1423⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6949,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3357,(R Z7575 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3716,(R (R Z7787 u46 46) u110 110),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R Z5266 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1739,Z6238,Z1739,Z1739⟩,⟨(R u117 Z2743 117),(R (R (R Z7167 u46 46) u47 47) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3885,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,Z5476,Z1175,Z1175⟩,⟨Z1957,Z6550,Z1957,Z1957⟩,⟨Z2904,Z7297,Z2904,Z2904⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1330,(R (R Z5619 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2222,(R (R Z6835 u46 46) u110 110),Z2222,Z2222⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7470 u46 46) u110 110),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z882,(R Z4672 u112 112),Z882,Z882⟩,⟨Z1479,(R Z5848 u112 112),Z1479,Z1479⟩,⟨Z2576,Z6986,Z2576,Z2576⟩,⟨Z3471,Z7634,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3758,(R (R Z7819 u46 46) u110 110),(R u68 Z169 68)⟩,⟨Z1098,(R (R Z5340 u32 32) u96 96),Z1098,Z1098⟩,⟨(R Z1814 u103 103),Z6330,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2760 53),Z7196,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,Z4176,Z387,Z387⟩,⟨Z1209,(R (R Z5520 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2033,(R (R Z6638 u46 46) u110 110),Z2033,Z2033⟩,⟨(R u121 Z2932 121),Z7365,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R (R Z4445 u32 32) u96 96),Z644,Z644⟩,⟨Z1366,(R (R Z5638 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2243,Z6895,Z2243,Z2243⟩,⟨(R Z3180 u64 64),Z7504,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z917,(R (R Z5089 u32 32) u96 96),Z917,Z917⟩,⟨(R u78 Z1532 78),Z6002,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2623,(R (R Z7023 u46 46) u110 110),Z2623,Z2623⟩,⟨Z3543,(R (R Z7674 u46 46) u110 110),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R (R (R Z7727 u46 46) u47 47) u110 110),(R u65 Z26 65)⟩,⟨(R u4 Z978 4),(R Z5146 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u15 Z1573 15),Z6094,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2693,Z7077,Z2693,Z2693⟩⟩,⟨⟨Z225,Z3808,Z225,Z225⟩,⟨Z1125,Z5395,Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R Z7245 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4292,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1265 121),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6721,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2956 57),Z7414,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4487 u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1391,(R (R Z5713 u103 103) u106 106),Z1391,Z1391⟩,⟨Z2336,(R (R Z6928 u46 46) u110 110),Z2336,Z2336⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7540,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7760 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5241 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1694 65),Z6182,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),Z7131,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3873,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1158,(R (R Z5435 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1919 u103 103),Z6498,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R Z2881 u64 64),(R Z7269 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4384 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z6797,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7450 u47 47),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z811,(R Z4652 u112 112),Z811,Z811⟩,⟨(R u124 Z1435 124),(R (R Z5770 u106 106) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6962,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,(R Z7794 u47 47),(R u4 Z153 4)⟩,⟨Z1070,(R Z5278 u112 112),Z1070,Z1070⟩,⟨Z1761,(R (R Z6278 u46 46) u110 110),Z1761,Z1761⟩,⟨(R u117 Z2748 117),Z7179,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4124,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,Z5505,Z1179,Z1179⟩,⟨(R Z1972 u110 110),Z6577,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2916 57),(R (R Z7303 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1337,(R (R Z5624 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2228,Z6850,Z2228,Z2228⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7475 u46 46) u110 110),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z892,Z4690,Z892,Z892⟩,⟨Z1495,Z5871,Z1495,Z1495⟩,⟨Z2585,(R (R Z6997 u46 46) u110 110),Z2585,Z2585⟩,⟨Z3491,Z7645,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,(R Z7824 u47 47),(R u68 Z173 68)⟩,⟨Z1104,(R (R Z5344 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1818,Z6350,Z1818,Z1818⟩,⟨(R u117 Z2780 117),Z7200,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4202 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1218,Z5530,Z1218,Z1218⟩,⟨Z2042,Z6653,Z2042,Z2042⟩,⟨(R u121 Z2936 121),(R (R Z7373 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4449 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1370,(R (R Z5643 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2255,Z6904,Z2255,Z2255⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7509 u47 47),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z938,(R (R Z5115 u32 32) u96 96),Z938,Z938⟩,⟨(R u78 Z1536 78),Z6022,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2649,(R Z7028 u47 47),Z2649,Z2649⟩,⟨Z3550,(R (R (R Z7682 u46 46) u47 47) u110 110),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R Z7694 u47 47),(R u1 Z9 1)⟩,⟨Z954,(R (R (R Z5120 u32 32) u96 96) u112 112),Z954,Z954⟩,⟨(R Z1548 u96 96),Z6050,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2665,Z7042,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z181 1),Z3780,Z7835,(R u1 Z181 1)⟩,⟨Z1114,(R (R Z5350 u32 32) u96 96),Z1114,Z1114⟩,⟨(R u4 Z1831 4),Z6370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2785 117),Z7217,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4222,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1232 u96 96),(R Z5540 u103 103),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2055,(R Z6662 u47 47),Z2055,Z2055⟩,⟨(R u121 Z2941 121),(R (R (R Z7392 u46 46) u47 47) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4455 u32 32) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1377,(R (R Z5652 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u124 Z2278 124),Z6910,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3233 u64 64),Z7520,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,Z7736,(R u65 Z31 65)⟩,⟨(R u4 Z987 4),(R Z5197 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1597,Z6130,Z1597,Z1597⟩,⟨(R u124 Z2706 124),Z7089,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z253 u14 14),Z3829,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1130,Z5411,Z1130,Z1130⟩,⟨Z1865,(R (R Z6434 u46 46) u110 110),Z1865,Z1865⟩,⟨(R u53 Z2822 53),(R (R Z7253 u46 46) u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z517,Z4310,Z517,Z517⟩,⟨(R u121 Z1276 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z6734,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2979 121),Z7425,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4536 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1397,(R (R Z5725 u103 103) u112 112),Z1397,Z1397⟩,⟨(R Z2346 u110 110),Z6937,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3337,(R Z7554 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3686,(R Z7773 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5247 u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1712,Z6206,Z1712,Z1712⟩,⟨(R u53 Z2736 53),(R (R Z7141 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3878,(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1165,(R (R Z5441 u32 32) u96 96),Z1165,Z1165⟩,⟨(R Z1946 u46 46),(R (R Z6518 u46 46) u110 110),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u128 Z2894 128),(R Z7280 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4421 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1319,Z1319⟩,⟨(R Z2212 u47 47),Z6819,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),Z7459,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4659 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1469,Z5802,Z1469,Z1469⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6972,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3418,(R Z7602 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R (R Z7804 u46 46) u110 110),(R u68 Z162 68)⟩,⟨Z1082,(R Z5317 u106 106),Z1082,Z1082⟩,⟨Z1782,Z6302,Z1782,Z1782⟩,⟨Z2753,(R Z7185 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z4136,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1195,(R (R Z5512 u32 32) u96 96),Z1195,Z1195⟩,⟨Z1984,Z6602,Z1984,Z1984⟩,⟨(R u57 Z2922 57),(R (R Z7339 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4437 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1346,(R (R Z5630 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2236,(R (R Z6870 u46 46) u110 110),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7483 u46 46) u47 47) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z905,Z4731,Z905,Z905⟩,⟨Z1500,Z5970,Z1500,Z1500⟩,⟨Z2607,(R (R Z7005 u46 46) u110 110),Z2607,Z2607⟩,⟨Z3527,(R (R Z7656 u46 46) u110 110),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R Z7702 u47 47),(R u1 Z15 1)⟩,⟨Z966,(R (R Z5125 u32 32) u96 96),Z966,Z966⟩,⟨Z1566,Z6066,Z1566,Z1566⟩,⟨Z2670,Z7048,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z207 65),Z3792,(R (R Z7844 u46 46) u110 110),(R u65 Z207 65)⟩,⟨Z1118,(R Z5367 u103 103),Z1118,Z1118⟩,⟨(R u4 Z1837 4),Z6382,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2789 117),Z7228,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,(R (R Z4261 u32 32) u96 96),Z436,Z436⟩,⟨(R u57 Z1239 57),Z5560,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6680 u47 47),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2945 121),Z7400,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4463 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1384,(R Z5666 u106 106),Z1384,Z1384⟩,⟨(R (R Z2316 u46 46) u47 47),Z6915,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3243 128),(R (R Z7527 u46 46) u110 110),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,(R (R Z7744 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6146,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2715,Z7108,Z2715,Z2715⟩⟩,⟨⟨(R u78 Z263 78),Z3837,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1135,(R Z5420 u103 103),Z1135,Z1135⟩,⟨(R u53 Z1885 53),Z6454,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),Z7260,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4319 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1282,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z6781,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3011 57),Z7434,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4551 u103 103),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5734 u103 103) u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6943 u47 47),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3352,Z7567,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3710,(R (R Z7783 u46 46) u110 110),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5262 u103 103),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1729,(R Z6224 u47 47),Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R (R Z7159 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3882,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1172,(R Z5462 u103 103),Z1172,Z1172⟩,⟨(R Z1950 u46 46),Z6538,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u128 Z2900 128),(R (R (R Z7287 u46 46) u47 47) u110 110),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1326,Z1326⟩,⟨Z2219,Z6824,Z2219,Z2219⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7466,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z864,(R Z4669 u112 112),Z864,Z864⟩,⟨Z1473,(R Z5819 u112 112),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6979 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3465,(R Z7624 u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3739,Z7810,(R u68 Z166 68)⟩,⟨Z1093,(R (R Z5327 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1799,Z6318,Z1799,Z1799⟩,⟨(R u53 Z2757 53),Z7192,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4148 u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1205,(R (R Z5516 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2003 u47 47),Z6622,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2929 57),(R (R Z7358 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1358,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2240,Z6884,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7501,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z914,(R (R Z5075 u32 32) u96 96),Z914,Z914⟩,⟨Z1518,Z5990,Z1518,Z1518⟩,⟨Z2611,Z7014,Z2611,Z2611⟩,⟨Z3536,Z7668,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7719 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z970,Z5134,Z970,Z970⟩,⟨(R u15 Z1570 15),Z6082,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2690 u60 60),Z7071,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1122,(R Z5376 u106 106),Z1122,Z1122⟩,⟨(R u68 Z1853 68),Z6406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7235 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z462 u14 14),Z4268,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1248 57),Z5583,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2081 u103 103) u112 112),(R (R Z6694 u46 46) u110 110),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u57 Z2953 57),(R (R Z7407 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4467 u32 32) u96 96),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨(R Z2321 u47 47),Z6924,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3247 128),Z7534,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,(R (R Z7755 u46 46) u110 110),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1663 1),Z6170,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R (R Z7124 u46 46) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3861,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1153,(R (R (R Z5432 u32 32) u96 96) u103 103),Z1153,Z1153⟩,⟨(R u117 Z1907 117),(R (R Z6478 u46 46) u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2866,Z7266,Z2866,Z2866⟩⟩,⟨⟨Z546,(R (R Z4371 u32 32) u96 96),Z546,Z546⟩,⟨Z1302,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1302,Z1302⟩,⟨(R Z2157 u46 46),(R (R Z6789 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3015 57),(R Z7441 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4586 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u124 Z1424 124),(R Z5746 u103 103),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2472,Z6953,Z2472,Z2472⟩,⟨Z3359,Z7576,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3718,(R Z7788 u47 47),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R Z5268 u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1744,Z6250,Z1744,Z1744⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3886,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,Z5479,Z1176,Z1176⟩,⟨Z1963,(R (R Z6553 u46 46) u110 110),Z1963,Z1963⟩,⟨(R u128 Z2905 128),Z7298,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1331,(R (R Z5620 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2223,Z6839,Z2223,Z2223⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7471 u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z885,Z4674,Z885,Z885⟩,⟨Z1485,(R Z5849 u112 112),Z1485,Z1485⟩,⟨Z2581,(R Z6989 u47 47),Z2581,Z2581⟩,⟨Z3472,(R (R Z7639 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3759,(R Z7820 u47 47),(R u68 Z170 68)⟩,⟨Z1101,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1101,Z1101⟩,⟨Z1815,(R (R Z6334 u46 46) u110 110),Z1815,Z1815⟩,⟨(R u53 Z2761 53),Z7197,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4186,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1211,(R Z5521 u103 103),Z1211,Z1211⟩,⟨Z2035,(R Z6642 u47 47),Z2035,Z2035⟩,⟨(R u121 Z2933 121),(R (R Z7366 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z645,(R (R Z4446 u32 32) u96 96),Z645,Z645⟩,⟨Z1367,(R (R Z5639 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2247,(R Z6898 u47 47),Z2247,Z2247⟩,⟨(R (R Z3181 u46 46) u64 64),Z7506,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z922,(R (R Z5102 u32 32) u96 96),Z922,Z922⟩,⟨Z1533,Z6006,Z1533,Z1533⟩,⟨Z2634,(R Z7024 u47 47),Z2634,Z2634⟩,⟨Z3546,(R Z7675 u47 47),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7728 u46 46) u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z980 4),(R Z5147 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1575 u32 32),Z6106,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u124 Z2694 124),(R (R Z7078 u46 46) u110 110),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z228,Z3823,Z228,Z228⟩,⟨Z1126,(R Z5399 u112 112),Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2818 53),Z7246,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4296,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6722,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7417,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4488 u112 112),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1392,(R (R Z5716 u103 103) u106 106),Z1392,Z1392⟩,⟨Z2339,(R Z6929 u47 47),Z2339,Z2339⟩,⟨(R u128 (R u124 Z3301 124) 128),(R (R Z7542 u46 46) u110 110),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R (R Z7763 u46 46) u47 47) u110 110),Z88⟩,⟨(R u68 Z1016 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1698 65),Z6190,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),Z7132,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3874,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1160,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1160,Z1160⟩,⟨Z1924,Z6502,Z1924,Z1924⟩,⟨Z2882,Z7272,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z555 4),Z4398,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1314,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1314,Z1314⟩,⟨(R Z2162 u46 46),Z6800,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7455,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4655 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u124 Z1436 124),(R (R Z5773 u106 106) u112 112),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6964,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3380,Z7588,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3726,Z7797,(R u4 Z154 4)⟩,⟨Z1076,(R Z5293 u112 112),Z1076,Z1076⟩,⟨(R Z1762 u106 106),(R Z6284 u47 47),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2749 117),Z7180,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4126,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,Z5508,Z1180,Z1180⟩,⟨Z1973,Z6578,Z1973,Z1973⟩,⟨(R u57 Z2917 57),(R Z7304 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4433 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1338,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1338,Z1338⟩,⟨Z2230,(R Z6853 u47 47),Z2230,Z2230⟩,⟨(R u124 Z3098 124),(R Z7476 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z895,Z4707,Z895,Z895⟩,⟨Z1496,Z5954,Z1496,Z1496⟩,⟨Z2598,(R Z6998 u47 47),Z2598,Z2598⟩,⟨Z3493,Z7646,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,Z7825,(R u68 Z174 68)⟩,⟨Z1107,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1107,Z1107⟩,⟨(R u4 Z1822 4),Z6354,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2781 117),Z7205,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4203 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1221,(R Z5533 u103 103),Z1221,Z1221⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨(R u121 Z2937 121),(R Z7380 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4450 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1372,(R (R Z5645 u32 32) u96 96),Z1372,Z1372⟩,⟨(R Z2266 u60 60),Z6905,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u128 Z3199 128),Z7510,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z940,(R (R (R Z5116 u32 32) u96 96) u103 103),Z940,Z940⟩,⟨(R u78 Z1543 78),Z6034,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2658,(R (R (R Z7031 u46 46) u47 47) u110 110),Z2658,Z2658⟩,⟨Z3551,(R (R Z7683 u46 46) u110 110),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3577,Z7695,(R u1 Z10 1)⟩,⟨Z956,(R (R Z5121 u32 32) u96 96),Z956,Z956⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨Z2666,Z7043,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z182 1),Z3782,(R (R (R Z7837 u46 46) u47 47) u110 110),(R u1 Z182 1)⟩,⟨Z1115,(R (R Z5351 u32 32) u96 96),Z1115,Z1115⟩,⟨(R u4 Z1833 4),Z6374,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2786 117),Z7220,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4228 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1233 u96 96),(R Z5541 u103 103),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2056,Z6666,Z2056,Z2056⟩,⟨(R u121 Z2942 121),(R (R Z7393 u46 46) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4456 u32 32) u96 96),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1378,(R (R Z5656 u103 103) u112 112),Z1378,Z1378⟩,⟨(R (R Z2290 u106 106) u112 112),Z6911,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7522,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R (R Z7737 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u4 Z989 4),(R Z5201 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6134,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u124 Z2707 124),(R (R Z7091 u46 46) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3830,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1131,Z5414,Z1131,Z1131⟩,⟨Z1871,(R Z6437 u47 47),Z1871,Z1871⟩,⟨(R u117 Z2833 117),(R Z7254 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z529,Z4312,Z529,Z529⟩,⟨(R u121 Z1277 121),(R (R Z5594 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z6740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2981 121),Z7428,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4548 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1415 u32 32),(R Z5728 u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2347,Z6940,Z2347,Z2347⟩,⟨Z3339,(R Z7558 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R (R Z7778 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5251 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1720,Z6210,Z1720,Z1720⟩,⟨(R u117 Z2737 117),(R Z7142 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3879,Z334,Z334⟩,⟨Z1166,(R (R Z5442 u32 32) u96 96),Z1166,Z1166⟩,⟨Z1947,(R Z6522 u47 47),Z1947,Z1947⟩,⟨Z2895,Z7281,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4422 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1320,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1320,Z1320⟩,⟨(R Z2215 u47 47),Z6820,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3040 121),Z7462,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4660 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1470,Z5805,Z1470,Z1470⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6973,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3422,(R Z7609 u47 47),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3735,(R Z7805 u47 47),(R u68 Z163 68)⟩,⟨Z1087,Z5318,Z1087,Z1087⟩,⟨Z1788,Z6306,Z1788,Z1788⟩,⟨(R u53 Z2754 53),Z7189,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1198,(R (R Z5513 u32 32) u96 96),Z1198,Z1198⟩,⟨(R Z1998 u47 47),Z6606,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2926 57),(R Z7340 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z619,(R (R Z4438 u32 32) u96 96),Z619,Z619⟩,⟨Z1347,(R (R Z5631 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2237,(R Z6871 u47 47),Z2237,Z2237⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7484 u46 46) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z908,(R (R Z5060 u32 32) u96 96),Z908,Z908⟩,⟨Z1505,Z5974,Z1505,Z1505⟩,⟨Z2608,(R Z7006 u47 47),Z2608,Z2608⟩,⟨Z3530,(R Z7657 u47 47),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R (R Z7708 u46 46) u110 110),(R u1 Z18 1)⟩,⟨Z967,(R (R Z5126 u32 32) u96 96),Z967,Z967⟩,⟨(R u15 Z1567 15),Z6074,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2672,(R Z7050 u47 47),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z208 65),Z3793,(R Z7846 u47 47),(R u65 Z208 65)⟩,⟨Z1119,(R Z5369 u103 103),Z1119,Z1119⟩,⟨(R u4 Z1838 4),(R (R Z6386 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2805,Z7229,Z2805,Z2805⟩⟩,⟨⟨Z440,(R (R Z4262 u32 32) u96 96),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5565,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6682,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z2946,Z7401,Z2946,Z2946⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4464 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1385,(R Z5671 u106 106),Z1385,Z1385⟩,⟨(R (R Z2318 u46 46) u47 47),Z6917,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 Z3244 128),(R Z7528 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R Z7745 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z6150,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2721 53),Z7109,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z264,Z3840,Z264,Z264⟩,⟨Z1137,(R Z5421 u106 106),Z1137,Z1137⟩,⟨(R u53 Z1891 53),Z6462,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2845 117),(R (R Z7261 u46 46) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z543,(R Z4328 u103 103),Z543,Z543⟩,⟨Z1288,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1288,Z1288⟩,⟨Z2145,Z6786,Z2145,Z2145⟩,⟨(R u57 Z3012 57),Z7435,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4564 u106 106) u112 112),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5736 u103 103) u112 112),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6944,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3353,Z7568,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3712,(R Z7784 u47 47),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z5263 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨(R u117 Z2741 117),(R Z7160 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3883,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1173,(R Z5464 u106 106),Z1173,Z1173⟩,⟨Z1951,Z6542,Z1951,Z1951⟩,⟨(R u128 Z2902 128),(R Z7290 u47 47),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,(R (R Z5617 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2220,(R (R Z6825 u46 46) u110 110),Z2220,Z2220⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7468,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z869,(R Z4670 u112 112),Z869,Z869⟩,⟨Z1474,(R Z5839 u112 112),Z1474,Z1474⟩,⟨Z2560,Z6980,Z2560,Z2560⟩,⟨Z3467,(R (R (R Z7627 u46 46) u47 47) u110 110),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3741,(R (R (R Z7812 u46 46) u47 47) u110 110),(R u68 Z167 68)⟩,⟨Z1095,Z5336,Z1095,Z1095⟩,⟨Z1805,Z6322,Z1805,Z1805⟩,⟨(R u53 Z2758 53),Z7193,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4152 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R Z5517 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2030,Z6630,Z2030,Z2030⟩,⟨(R u121 Z2930 121),(R Z7359 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1363,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1363,Z1363⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7502,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z915,Z5076,Z915,Z915⟩,⟨(R (R Z1521 u14 14) u32 32),Z5994,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2613,(R (R Z7018 u46 46) u110 110),Z2613,Z2613⟩,⟨Z3538,(R (R Z7669 u46 46) u110 110),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7720 u47 47),(R u65 Z24 65)⟩,⟨(R u4 Z973 4),(R (R Z5141 u103 103) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1571,(R (R Z6085 u46 46) u110 110),Z1571,Z1571⟩,⟨(R Z2691 u60 60),Z7072,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1123,(R Z5381 u106 106),Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z6410,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),Z7239,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z464,(R Z4272 u103 103),Z464,Z464⟩,⟨(R u57 Z1250 57),Z5586,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2082 u112 112),Z6716,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2954 57),(R Z7408 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4468 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1389,Z5704,Z1389,Z1389⟩,⟨Z2332,Z6926,Z2332,Z2332⟩,⟨Z3263,(R (R Z7535 u46 46) u110 110),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3671,(R Z7756 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1689 65),Z6174,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),Z7126,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z277,Z3866,Z277,Z277⟩,⟨Z1155,(R (R (R Z5433 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨(R u117 Z1914 117),Z6486,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2878,Z7267,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4372 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1305,Z1305⟩,⟨(R Z2158 u46 46),(R Z6790 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7444,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4647,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u124 Z1429 124),(R Z5749 u103 103),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6956 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3373,Z7582,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3719,(R (R (R Z7791 u46 46) u47 47) u110 110),(R u4 Z151 4)⟩,⟨(R u117 Z1067 117),(R Z5272 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1750,Z6254,Z1750,Z1750⟩,⟨(R u117 Z2745 117),Z7176,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z3922 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R Z5490 u112 112),Z1177,Z1177⟩,⟨Z1969,(R (R Z6554 u46 46) u110 110),Z1969,Z1969⟩,⟨Z2908,Z7301,Z2908,Z2908⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1335,(R (R Z5621 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7472,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z887,Z4676,Z887,Z887⟩,⟨Z1487,Z5855,Z1487,Z1487⟩,⟨Z2582,Z6992,Z2582,Z2582⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3760,Z7821,(R u68 Z171 68)⟩,⟨Z1102,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1102,Z1102⟩,⟨(R Z1816 u103 103),(R Z6340 u47 47),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2762 53),(R (R Z7198 u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4194,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R Z5525 u112 112),Z1212,Z1212⟩,⟨Z2038,(R Z6644 u47 47),Z2038,Z2038⟩,⟨(R u121 Z2934 121),(R Z7367 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4447 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1368,(R (R Z5641 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2249,Z6901,Z2249,Z2249⟩,⟨(R (R Z3182 u46 46) u64 64),Z7507,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z928,(R Z5104 u103 103),Z928,Z928⟩,⟨(R u78 Z1534 78),Z6010,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2635,Z7025,Z2635,Z2635⟩,⟨Z3547,(R (R Z7678 u46 46) u110 110),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,Z7733,(R u65 Z28 65)⟩,⟨(R u4 Z982 4),(R Z5174 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1590,Z6110,Z1590,Z1590⟩,⟨(R u124 Z2697 124),(R Z7079 u47 47),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3826,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1127,(R Z5402 u112 112),Z1127,Z1127⟩,⟨(R u68 Z1862 68),Z6425,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2819 53),Z7248,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4299,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z5590 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7420 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u15 Z710 15),Z4510,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1393,(R Z5719 u103 103),Z1393,Z1393⟩,⟨(R Z2342 u110 110),Z6930,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),(R (R Z7548 u46 46) u110 110),(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R Z7766 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,(R (R Z5243 u32 32) u96 96),Z1018,Z1018⟩,⟨(R u65 Z1700 65),Z6194,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),(R (R Z7133 u46 46) u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3875,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1161,(R (R Z5437 u32 32) u96 96),Z1161,Z1161⟩,⟨Z1931,Z6506,Z1931,Z1931⟩,⟨(R Z2883 u64 64),Z7273,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4406,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1315,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1315,Z1315⟩,⟨Z2189,Z6801,Z2189,Z2189⟩,⟨(R u121 Z3036 121),Z7456,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4656 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1441 u96 96),(R Z5782 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2507,Z6965,Z2507,Z2507⟩,⟨Z3413,(R Z7594 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3727,(R (R Z7799 u46 46) u110 110),(R u4 Z158 4)⟩,⟨Z1077,(R Z5294 u112 112),Z1077,Z1077⟩,⟨(R Z1763 u106 106),Z6286,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2750 117),Z7182,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4128,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R (R Z5509 u32 32) u96 96),Z1181,Z1181⟩,⟨(R Z1974 u110 110),(R (R Z6586 u46 46) u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2918 57),Z7310,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z599,(R (R Z4434 u32 32) u96 96),Z599,Z599⟩,⟨Z1339,(R (R Z5626 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2233,Z6857,Z2233,Z2233⟩,⟨(R u124 Z3102 124),Z7477,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z897,Z4714,Z897,Z897⟩,⟨Z1497,Z5958,Z1497,Z1497⟩,⟨Z2602,Z7001,Z2602,Z2602⟩,⟨Z3495,Z7647,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3775,(R (R (R Z7827 u46 46) u47 47) u110 110),Z175⟩,⟨Z1108,(R (R Z5346 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u4 Z1825 4),Z6358,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2782 117),Z7209,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4204 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1224,(R Z5534 u103 103),Z1224,Z1224⟩,⟨Z2047,(R (R Z6657 u46 46) u110 110),Z2047,Z2047⟩,⟨(R u121 Z2938 121),(R (R Z7384 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4452 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1373,(R (R Z5646 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2267 u60 60),Z6906,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3209 u110 110),Z7512,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z941,(R (R (R Z5117 u32 32) u96 96) u106 106),Z941,Z941⟩,⟨Z1544,Z6038,Z1544,Z1544⟩,⟨Z2660,(R (R Z7032 u46 46) u110 110),Z2660,Z2660⟩,⟨Z3563,Z7691,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3579,Z7699,(R u1 Z11 1)⟩,⟨Z961,(R (R Z5122 u32 32) u96 96),Z961,Z961⟩,⟨Z1564,Z6058,Z1564,Z1564⟩,⟨Z2667,Z7044,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3787,(R (R Z7838 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z1116,Z5355,Z1116,Z1116⟩,⟨(R u4 Z1834 4),Z6377,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2787 117),Z7221,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4256,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1234 u96 96),(R Z5542 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2068,(R (R Z6674 u46 46) u110 110),Z2068,Z2068⟩,⟨(R u121 Z2943 121),(R Z7395 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4461 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1379,(R Z5657 u103 103),Z1379,Z1379⟩,⟨Z2295,(R (R Z6913 u46 46) u110 110),Z2295,Z2295⟩,⟨(R (R Z3235 u47 47) u64 64),Z7525,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R Z7738 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z990 4),(R (R Z5209 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1601 u96 96),Z6138,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u124 Z2709 124),Z7093,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z257,Z3833,Z257,Z257⟩,⟨Z1132,Z5417,Z1132,Z1132⟩,⟨(R u53 Z1874 53),(R Z6440 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),Z7257,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z535,Z4314,Z535,Z535⟩,⟨(R u121 Z1279 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6755,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2999,(R (R Z7430 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z719 15),(R Z4549 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1416 u32 32) u60 60),(R (R Z5732 u103 103) u112 112),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨Z2439,Z6941,Z2439,Z2439⟩,⟨Z3341,(R (R (R Z7561 u46 46) u47 47) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3696,(R Z7779 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5258 u103 103) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1723,Z6213,Z1723,Z1723⟩,⟨(R u117 Z2738 117),(R Z7149 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1167,(R Z5455 u103 103),Z1167,Z1167⟩,⟨(R Z1948 u46 46),Z6526,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u128 Z2896 128),(R (R Z7283 u46 46) u110 110),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4423 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1322,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1322,Z1322⟩,⟨Z2216,Z6821,Z2216,Z2216⟩,⟨(R u121 Z3041 121),(R (R Z7464 u46 46) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4667 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1471,Z5809,Z1471,Z1471⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,(R Z7615 u47 47),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3737,Z7806,(R u68 Z164 68)⟩,⟨Z1088,Z5322,Z1088,Z1088⟩,⟨Z1789,Z6310,Z1789,Z1789⟩,⟨(R u53 Z2755 53),Z7190,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4138 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R (R Z5514 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2000,Z6610,Z2000,Z2000⟩,⟨(R u57 Z2927 57),(R Z7350 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4439 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1348,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1348,Z1348⟩,⟨Z2238,(R Z6875 u47 47),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7486 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z911,(R Z5063 u106 106),Z911,Z911⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨Z2609,(R (R Z7012 u46 46) u110 110),Z2609,Z2609⟩,⟨Z3531,Z7658,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7712,(R u65 Z20 65)⟩,⟨Z968,(R Z5127 u103 103),Z968,Z968⟩,⟨Z1568,Z6077,Z1568,Z1568⟩,⟨Z2678,Z7068,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z212 65),Z3794,(R (R (R Z7849 u46 46) u47 47) u110 110),(R u65 Z212 65)⟩,⟨Z1120,(R Z5371 u103 103),Z1120,Z1120⟩,⟨(R u68 Z1848 68),Z6394,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨Z456,(R (R Z4263 u32 32) u96 96),Z456,Z456⟩,⟨(R u57 Z1244 57),(R Z5566 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u103 103),(R (R (R Z6690 u46 46) u47 47) u110 110),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u57 Z2951 57),Z7404,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4465 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1386,Z5685,Z1386,Z1386⟩,⟨(R (R Z2319 u46 46) u47 47),Z6920,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 Z3245 128),Z7529,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3645,(R (R Z7750 u46 46) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1006 68),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1605 u79 79),(R (R Z6154 u46 46) u110 110),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u53 Z2722 53),Z7122,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3841,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1146,Z5423,Z1146,Z1146⟩,⟨(R u117 Z1903 117),Z6466,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),(R Z7262 u47 47),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4369 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1299,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1299,Z1299⟩,⟨Z2151,Z6787,Z2151,Z2151⟩,⟨(R u57 Z3013 57),Z7439,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R Z4566 u106 106),Z758,Z758⟩,⟨Z1422,(R (R Z5737 u103 103) u112 112),Z1422,Z1422⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6947,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3355,(R (R Z7574 u46 46) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3713,Z7785,(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z5264 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1736,Z6234,Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R Z7164 u47 47),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3884,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,(R Z5472 u106 106),Z1174,Z1174⟩,⟨Z1954,Z6546,Z1954,Z1954⟩,⟨(R u128 Z2903 128),Z7295,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4427 u32 32) u96 96) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1329,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1329,Z1329⟩,⟨Z2221,(R Z6826 u47 47),Z2221,Z2221⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7469,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z879,(R Z4671 u112 112),Z879,Z879⟩,⟨Z1476,(R Z5843 u112 112),Z1476,Z1476⟩,⟨Z2573,Z6983,Z2573,Z2573⟩,⟨Z3470,Z7633,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3756,Z7818,(R u68 Z168 68)⟩,⟨Z1097,Z5339,Z1097,Z1097⟩,⟨(R Z1813 u103 103),Z6326,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2759 53),Z7195,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z384,Z4175,Z384,Z384⟩,⟨(R Z1208 u32 32),(R (R Z5519 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2032,Z6634,Z2032,Z2032⟩,⟨(R u121 Z2931 121),Z7364,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1364,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨Z2242,Z6892,Z2242,Z2242⟩,⟨(R (R Z3179 u46 46) u64 64),Z7503,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z916,Z5087,Z916,Z916⟩,⟨Z1531,Z5998,Z1531,Z1531⟩,⟨Z2621,(R Z7019 u47 47),Z2621,Z2621⟩,⟨Z3540,(R Z7670 u47 47),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7724 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z976 4),(R Z5144 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u15 Z1572 15),(R (R Z6086 u46 46) u110 110),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2692 u60 60),Z7076,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1124,Z5388,Z1124,Z1124⟩,⟨(R u68 Z1857 68),Z6414,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),Z7242,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4276 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1254 57),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R u57 Z2955 57),Z7412,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4472 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨Z2334,Z6927,Z2334,Z2334⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7536 u47 47),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R (R Z7759 u46 46) u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1692 65),Z6178,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2727 53),Z7128,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨Z1157,(R (R Z5434 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u117 Z1917 117),Z6494,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2880 u64 64),(R (R Z7268 u46 46) u110 110),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4380 u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1310,Z1310⟩,⟨(R Z2159 u46 46),Z6794,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7449 u46 46) u110 110),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4651 u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u124 Z1430 124),(R Z5752 u103 103),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6961,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3375,(R Z7585 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3721,(R (R Z7792 u46 46) u110 110),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z5276 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1760 u106 106),Z6270,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2747 117),Z7178,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4122,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,Z5494,Z1178,Z1178⟩,⟨(R Z1971 u110 110),Z6562,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2914 57),Z7302,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1336,(R (R Z5623 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2225,(R Z6845 u47 47),Z2225,Z2225⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7474,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z891,Z4680,Z891,Z891⟩,⟨Z1490,Z5868,Z1490,Z1490⟩,⟨Z2583,Z6995,Z2583,Z2583⟩,⟨Z3489,Z7643,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3761,(R (R Z7823 u46 46) u110 110),(R u68 Z172 68)⟩,⟨Z1103,(R (R Z5343 u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z1817 u103 103),Z6342,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2763 53),(R Z7199 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4198,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1215,Z5528,Z1215,Z1215⟩,⟨Z2039,Z6646,Z2039,Z2039⟩,⟨(R u121 Z2935 121),Z7372,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4448 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1369,(R (R Z5642 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2253,Z6902,Z2253,Z2253⟩,⟨(R Z3183 u46 46),(R (R Z7508 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z935,Z5107,Z935,Z935⟩,⟨Z1535,(R (R Z6014 u46 46) u110 110),Z1535,Z1535⟩,⟨Z2639,(R (R Z7027 u46 46) u110 110),Z2639,Z2639⟩,⟨Z3548,(R Z7679 u47 47),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3599,Z7734,(R u65 Z29 65)⟩,⟨(R u4 Z984 4),Z5179,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1592,Z6114,Z1592,Z1592⟩,⟨Z2698,Z7080,Z2698,Z2698⟩⟩,⟨⟨(R Z250 u14 14),Z3827,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1128,Z5407,Z1128,Z1128⟩,⟨(R u68 Z1863 68),Z6426,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2820 53),Z7251,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z493,Z4300,Z493,Z493⟩,⟨(R u121 Z1271 121),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R Z6728 u47 47),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7421,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4516 u103 103) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1394,(R Z5721 u103 103),Z1394,Z1394⟩,⟨(R Z2344 u110 110),Z6934,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3321,(R Z7549 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7770,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,(R (R Z5245 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u65 Z1703 65),Z6197,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R Z7134 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3876,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1163,(R (R Z5438 u32 32) u96 96),Z1163,Z1163⟩,⟨Z1937,Z6509,Z1937,Z1937⟩,⟨(R u128 Z2890 128),(R (R Z7274 u46 46) u110 110),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4408,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1316,Z1316⟩,⟨Z2198,(R Z6803 u47 47),Z2198,Z2198⟩,⟨(R u121 Z3037 121),(R (R Z7457 u46 46) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4657 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1447,(R Z5785 u106 106),Z1447,Z1447⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6967 u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z7599,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3729,(R Z7800 u47 47),(R u68 Z160 68)⟩,⟨Z1078,(R (R Z5314 u32 32) u96 96),Z1078,Z1078⟩,⟨(R Z1764 u106 106),Z6294,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),Z7183,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4132,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R (R (R Z5510 u32 32) u96 96) u103 103),Z1182,Z1182⟩,⟨(R Z1975 u110 110),(R Z6592 u47 47),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7329 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z612 15),(R (R Z4435 u32 32) u96 96),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1340,(R (R Z5627 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2234,Z6861,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7479 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z899,Z4716,Z899,Z899⟩,⟨Z1498,Z5962,Z1498,Z1498⟩,⟨Z2605,Z7003,Z2605,Z2605⟩,⟨Z3498,(R (R Z7648 u46 46) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3776,(R (R Z7833 u46 46) u110 110),(R u1 Z176 1)⟩,⟨Z1110,(R (R Z5347 u32 32) u96 96),Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z6362,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2783 117),Z7210,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4212 u103 103),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),(R (R Z5535 u103 103) u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2050,(R (R Z6658 u46 46) u110 110),Z2050,Z2050⟩,⟨(R u121 Z2939 121),(R Z7385 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4453 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1374,(R (R Z5648 u32 32) u96 96),Z1374,Z1374⟩,⟨(R Z2268 u60 60),Z6907,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨Z944,(R (R Z5118 u32 32) u96 96),Z944,Z944⟩,⟨(R u78 Z1545 78),Z6042,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2661,(R Z7034 u47 47),Z2661,Z2661⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35975 ok35975)
