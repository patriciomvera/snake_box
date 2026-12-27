import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38560 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440955) (lf 6051252710184853962766) (lf 90119)) (node (lf 15503515811) (lf 113258623828046) (lf 120959433932868) (lf 15503515811)) (node (lf 5302231115) (lf 1144052852273938476) (lf 5302231115) (lf 5302231115)) (node (lf 909421) (lf 1144050653250650196) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3359079) (lf 990883187419037716) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1035953267547095140) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 837768492777685044) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723297968) (lf 1022431474018287628) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 14161207443) (lf 8926167068) (lf 7010483408616565243930) (lf 14161207443)) (node (lf 1107989974287270038) (lf 918836583665713180) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 53332287348821) (lf 963872580610719802) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023655) (lf 15235055652) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 1026916381478387758) (lf 846773497975144484) (lf 15944730714125)) (node (lf 1441185969377509408) (lf 1144050653250650140) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123709890961569) (lf 9150593979034708475980) (lf 123709890961569) (lf 123709890961569)) (node (lf 3416479) (lf 81373255860236) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3342661) (lf 999895883829346318) (lf 1597579)) (node (lf 12416524455) (lf 123154228576340) (lf 999913479236878398) (lf 12416524455)) (node (lf 12249124497688531386436) (lf 9297996778346138517550) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941675) (lf 9371981935014948159574) (lf 1941675) (lf 1941675))) (node (node (lf 112159649513604) (lf 3424627) (lf 999913476418306068) (lf 112159649513604)) (node (lf 11289668610479358230546) (lf 1144040758115811430) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 15101206733) (lf 8486430114392524308532) (lf 15101206733) (lf 15101206733)) (node (lf 111830139851395718072385586) (lf 1022405086275698708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 98966046916740) (lf 136348368306204) (lf 7674701303260138422298) (lf 98966046916740)) (node (lf 136901614280857) (lf 1026932871938015260) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930391) (lf 1035930175722438714) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641107641) (lf 124807187726392) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551816850932691550222) (lf 1008905281503756340) (lf 118758262374436) (lf 10551816850932691550222)) (node (lf 55531042021443) (lf 102260219002924) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 1144027563506171982) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 999887087601975308) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3375445) (lf 999917874062229518) (lf 319495)) (node (lf 11745452171) (lf 1026938369496236037) (lf 14765654096) (lf 11745452171)) (node (lf 121509793800333) (lf 963865983540953134) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 1144050653250650202) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 3441021) (lf 7969714098252183502870) (lf 1187857)) (node (lf 103916265447603) (lf 6040158236) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623812) (lf 1116991671688183860) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389599349) (lf 1022425977131155478) (lf 8389599349) (lf 8389599349))) (node (node (lf 5972893717) (lf 112159112134700) (lf 846766900636844064) (lf 5972893717)) (node (lf 105015911211163) (lf 123151745450012) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 9298276008120105762874) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065756268) (lf 13154345028) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123156108083344) (lf 102263641767994) (lf 120958896963632) (lf 123156108083344)) (node (lf 98531217821732469624815622) (lf 1026933971449659436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 9371954909019137376334) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473695) (lf 107761535320076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1253509) (lf 3440987) (lf 6789122476433113088020) (lf 1253509)) (node (lf 25841409253391) (lf 126452897726554) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 1135002771931217966) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958095) (lf 9298276032309361573990) (lf 1958095) (lf 1958095))) (node (node (lf 11879456909) (lf 8925839388) (lf 12617695254) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1035923578652311580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 918836584605384762) (lf 122610110881943) (lf 122610110881943)) (node (lf 1135043461982748852) (lf 1022418281220735008) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3959660571) (lf 138546786959365) (lf 7969849211738563002400) (lf 3959660571)) (node (lf 516143) (lf 136347495645212) (lf 516143) (lf 516143)) (node (lf 1144037465621446862) (lf 1135019264605585484) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1720444884832141422) (lf 127558584352872) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88253503491431971867082756) (lf 112156226453509) (lf 127555160834096) (lf 88253503491431971867082756)) (node (lf 7047028805) (lf 123151745499180) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 136347495645268) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457325) (lf 5903633721598635327502) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7231844330904412749838) (lf 286739)) (node (lf 2751782949) (lf 1117005965339246597) (lf 120960239239248) (lf 2751782949)) (node (lf 6107521035) (lf 810743596478529582) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 1035945568885227606) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3506535) (lf 855787293226024980) (lf 11476885643)) (node (lf 3288719405) (lf 1135032458745249797) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412305) (lf 7600977391653600460852) (lf 53331750412305) (lf 53331750412305)) (node (lf 129757943038128) (lf 1044959917515800588) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1220629) (lf 6040027141) (lf 7969714100451206758426) (lf 1220629)) (node (lf 1515577) (lf 102260621656092) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 1035930175722389562) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440295481) (lf 1044959919260631078) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1279038238836817932) (lf 1116988373152940039) (lf 846777896021721124) (lf 1279038238836817932)) (node (lf 1441185969377509408) (lf 95663551791148) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8302034753247350751392) (lf 9298185946023162839116) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3383707) (lf 846761401736445964) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 122058408312846) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 126452763508820) (lf 14899724350) (lf 15637749925)) (node (lf 12249124497688531337228) (lf 7896125293534955274286) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 1035951066443415642) (lf 1859787) (lf 1859787))) (node (node (lf 5301739535) (lf 3252619) (lf 14899380244) (lf 5301739535)) (node (lf 1466531) (lf 1135043453861691399) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 98962086985780) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 1022424877485293588) (lf 2007251) (lf 2007251))) (node (node (lf 5838659603) (lf 138547391594524) (lf 104463939911706) (lf 5838659603)) (node (lf 11585104751532957909034) (lf 1144026463994478620) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 136904298930377) (lf 8412724206189379584058) (lf 136904298930377) (lf 136904298930377)) (node (lf 1121531563521802424) (lf 124809066807384) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1288063580033433614) (lf 1116991671687872517) (lf 96768163708966) (lf 1288063580033433614)) (node (lf 97926090784102505085681668) (lf 1116994970222805036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678058756990325784612) (lf 9298122896727891165262) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3227925) (lf 90169349013516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3490133) (lf 14899331086) (lf 1368199)) (node (lf 24741897609229) (lf 1117010364258517078) (lf 1818844) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 1116988373153251374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484325) (lf 9371972933313251541088) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 3359103) (lf 999889287296352278) (lf 5435957263)) (node (lf 103916265447589) (lf 136347495268380) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308434414017740820) (lf 9150593965840568942644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566565) (lf 1044959918186889238) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 8926167084) (lf 846773497706709024) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 138546787287068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913268957) (lf 7896134317226884448332) (lf 16913268957) (lf 16913268957)) (node (lf 1711436586065756268) (lf 1044959921408114758) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2885984291) (lf 1008908580172857402) (lf 104465416306736) (lf 2885984291)) (node (lf 127008023109831) (lf 6040485932) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 9371972923417646891086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424547) (lf 118756651761676) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1384593) (lf 3318163) (lf 7674566191972782178324) (lf 1384593)) (node (lf 91277957943850287122137102) (lf 138546787336197) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439695047) (lf 9371954891426951331886) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 1022395190134030348) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 95660598853639) (lf 104463671476246) (lf 14027202705)) (node (lf 12819308711) (lf 837768490630152220) (lf 12819308711) (lf 12819308711)) (node (lf 118211661586583) (lf 9150503897146556252218) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 1022431475360464928) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107127819) (lf 810743599364210734) (lf 7305793446681575456800) (lf 6107127819)) (node (lf 69823216705583) (lf 1035951066443415580) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556769360) (lf 8412679180088710447180) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 15571116136) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 810740302977712260) (lf 1026932874152804428) (lf 12617973816) (lf 810740302977712260)) (node (lf 13490512069) (lf 138546787336236) (lf 13490512069) (lf 13490512069)) (node (lf 15638257893) (lf 1035951066443415636) (lf 15638257893) (lf 15638257893)) (node (lf 3408175) (lf 7305586271203111387150) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 999887087736193038) (lf 1204357)) (node (lf 3288670245) (lf 1135020364855738446) (lf 122060287737944) (lf 3288670245)) (node (lf 13893198019) (lf 7600896323561772761134) (lf 13893198019) (lf 13893198019)) (node (lf 811083) (lf 8486511197877514797142) (lf 811083) (lf 811083))) (node (node (lf 42333143932939) (lf 3441003) (lf 990896381558767636) (lf 42333143932939)) (node (lf 11215841098488869093392) (lf 1144039658134208519) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396644407632502259728) (lf 8265060178308352278580) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958515) (lf 1022405085873045518) (lf 958515) (lf 958515))) (node (node (lf 46732801155093) (lf 123154362794012) (lf 990883187821690906) (lf 46732801155093)) (node (lf 8120639529) (lf 1116994970222805020) (lf 8120639529) (lf 8120639529)) (node (lf 66526426865689) (lf 963872580879171642) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164280) (lf 1022425978875985968) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4228128795) (lf 1144009971790233646) (lf 122058408493092) (lf 4228128795)) (node (lf 13624713411) (lf 1144009971319816236) (lf 13624713411) (lf 13624713411)) (node (lf 1013430876934635680) (lf 9298276018015710412876) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3260681) (lf 999883789067042828) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3490125) (lf 990896381156114446) (lf 303109)) (node (lf 1400875) (lf 138546787287045) (lf 999917877686108228) (lf 1400875)) (node (lf 112713566560397) (lf 927837186387722286) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 1035953265466703962) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 3449251) (lf 7231817313704694988822) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 1144052852743716988) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 1144013269855010868) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 124809469132820) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 139646903238684) (lf 7969930273233320935450) (lf 14429642899)) (node (lf 94905178124557991190806554) (lf 1008919572671741980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1117015867454570648) (lf 9371954898024021098554) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1024123) (lf 127558584074344) (lf 1024123) (lf 1024123))) (node (node (lf 270353) (lf 1144013269854748677) (lf 12617826342) (lf 270353)) (node (lf 1026930679425286276) (lf 963882476215304236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705812644005) (lf 1035941170838716494) (lf 134705812644005) (lf 134705812644005)) (node (lf 3375389) (lf 101164465455116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598033) (lf 3490135) (lf 5903651739295679725588) (lf 598033)) (node (lf 11068532859376786292772) (lf 1135024762902249558) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 8265105211006091182126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 9372063005305799114848) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 3473791) (lf 990888685111476246) (lf 3288604689)) (node (lf 103915996881045) (lf 837765192095219740) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 9150620987438333214772) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 124807187480602) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 123154228576300) (lf 7010591498306157215776) (lf 10805780629)) (node (lf 138551150198964) (lf 1026938369496236060) (lf 138551150198964) (lf 138551150198964)) (node (lf 123710025162959) (lf 9298086866831360507980) (lf 123710025162959) (lf 123710025162959)) (node (lf 139104664395965) (lf 15235416144) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12013838499) (lf 1135009369605242938) (lf 108863462883376) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 136347495596076) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394310) (lf 117653784674388) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309861) (lf 5534689832924518449166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646761) (lf 3490145) (lf 87970862596116) (lf 1646761)) (node (lf 105015240155303) (lf 139647037456474) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405532684431) (lf 9150620984139798331438) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040927441) (lf 1022405085738827788) (lf 16040927441) (lf 16040927441))) (node (node (lf 3422724115) (lf 102263507337244) (lf 990906277297782806) (lf 3422724115)) (node (lf 16577405079) (lf 963869282075574300) (lf 16577405079) (lf 16577405079)) (node (lf 135804116066455) (lf 7896134307331279798330) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114800375) (lf 1044959918857977888) (lf 17114800375) (lf 17114800375))) (node (node (lf 102264984453258) (lf 918829990421299246) (lf 990906277968871456) (lf 102264984453258)) (node (lf 17114325179) (lf 1035953265466703900) (lf 17114325179) (lf 17114325179)) (node (lf 1585320401054597152) (lf 9371909871923351961676) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1148555360443678942) (lf 5903624713299868942348) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026919682362613892) (lf 1117004865827602437) (lf 108863999754296) (lf 1026919682362613892)) (node (lf 14027399365) (lf 1144037459110920236) (lf 14027399365) (lf 14027399365)) (node (lf 15638257833) (lf 1035953265466703956) (lf 15638257833) (lf 15638257833)) (node (lf 3309873) (lf 5903651735997144842254) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 990883187016384526) (lf 1204359)) (node (lf 7046832169) (lf 6040485893) (lf 15570796648) (lf 7046832169)) (node (lf 44535388921925) (lf 8264979110216524578862) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958125) (lf 9150611998930776129622) (lf 1958125) (lf 1958125))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 107762072190996) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1135033558256893957) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 9298077846437966217268) (lf 114912858316945) (lf 114912858316945)) (node (lf 974899) (lf 1022431474152505358) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 126450682527749) (lf 120958896783386) (lf 83418980840616371656237060)) (node (lf 16711622837) (lf 112155823800348) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 9150548933142830039098) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775456441) (lf 1044959919931719728) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812127759) (lf 927840488210939956) (lf 8560172045895129923620) (lf 1812127759)) (node (lf 14161633475) (lf 1026919677798285356) (lf 14161633475) (lf 14161633475)) (node (lf 1876195) (lf 113255738146894) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 846764700271378444) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1351813) (lf 3457359) (lf 999906878945787918) (lf 1351813)) (node (lf 3959808043) (lf 139646903238740) (lf 999913479773749318) (lf 3959808043)) (node (lf 130306960662733) (lf 8486430111093989425198) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 1117019159478976602) (lf 7315693645) (lf 7315693645))) (node (node (lf 927820697673220230) (lf 3219847) (lf 84672461881366) (lf 927820697673220230)) (node (lf 11363716797751741530148) (lf 112155286667292) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 117661905731730) (lf 9150548929844295155764) (lf 117661905731730) (lf 117661905731730)) (node (lf 1859763) (lf 1022405086409916438) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 98964972404780) (lf 118757591285786) (lf 2214797335)) (node (lf 103916399648939) (lf 1135020364117164060) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547387064394) (lf 9371972912422530613306) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2072827) (lf 124809469476926) (lf 2072827) (lf 2072827))) (node (node (lf 10805772432) (lf 918836587491065914) (lf 999913477626265638) (lf 10805772432)) (node (lf 56630151012419) (lf 1135019264605519916) (lf 56630151012419) (lf 56630151012419)) (node (lf 8707908163813707907236) (lf 8412724217184495861838) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 12617613324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253511) (lf 3277145) (lf 7969687075554907602964) (lf 1253511)) (node (lf 1433647) (lf 125353251864666) (lf 1433647) (lf 1433647)) (node (lf 12322785372643846045710) (lf 1008901980485795886) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8523735087) (lf 9371981942711529554020) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715087) (lf 117656670355463) (lf 101165136543766) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 963865983540641820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110882003) (lf 9372080995515052818484) (lf 122610110882003) (lf 122610110882003)) (node (lf 16712114357) (lf 15234973722) (lf 16712114357) (lf 16712114357))) (node (node (lf 14563942553) (lf 125353386082348) (lf 855787294031331360) (lf 14563942553)) (node (lf 1564735) (lf 1144031961552699420) (lf 1564735) (lf 1564735)) (node (lf 1144037465621446862) (lf 1008918473160163404) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1139548161054572732) (lf 15235481688) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 55528357404707) (lf 112155823800325) (lf 999917876343930928) (lf 55528357404707)) (node (lf 5973286983) (lf 1026938369496236076) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 1144031961552699476) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309863) (lf 999880490666328078) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033287691) (lf 3424613) (lf 7305649324896429572116) (lf 5033287691)) (node (lf 96218744414351) (lf 1135030260326170720) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 9372062977818008420398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906709681) (lf 124807187365900) (lf 15906709681) (lf 15906709681))) (node (node (lf 12013707411) (lf 112159246352412) (lf 1044957169407819798) (lf 12013707411)) (node (lf 12819161239) (lf 1035926877187244060) (lf 12819161239) (lf 12819161239)) (node (lf 9076770979996205891734) (lf 8486430117691059191866) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783975) (lf 124807187562532) (lf 17114783975) (lf 17114783975))) (node (node (lf 102264984453258) (lf 95663551791109) (lf 122060555943968) (lf 102264984453258)) (node (lf 4228325425) (lf 1117019159478976540) (lf 4228325425) (lf 4228325425)) (node (lf 123710025179345) (lf 1117004865827717196) (lf 123710025179345) (lf 123710025179345)) (node (lf 9408965512754617893054) (lf 7969660049559096819724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144907794660253702) (lf 1144026463994478597) (lf 14899675192) (lf 10847144907794660253702)) (node (lf 15638077641) (lf 1144039658134208556) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 1117019159478976596) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473717) (lf 7305604285601620901902) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 548871) (lf 3473723) (lf 6493974567954688507918) (lf 548871)) (node (lf 15503581351) (lf 1008919575289135182) (lf 13154877508) (lf 15503581351)) (node (lf 6107537483) (lf 6862999539014284247086) (lf 6107537483) (lf 6107537483)) (node (lf 893027) (lf 1144052852273938516) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3408231) (lf 990888684977258516) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 1035953267681312868) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412365) (lf 8486340042399976734772) (lf 53331750412365) (lf 53331750412365)) (node (lf 1071986469257216176) (lf 1022435872064864268) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12013756563) (lf 5637373959) (lf 7231844337501482516506) (lf 12013756563)) (node (lf 1107986675349635222) (lf 927843783054671900) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526426882133) (lf 102260621869114) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023639) (lf 1022424878693253158) (lf 2023639) (lf 2023639))) (node (node (lf 18143888187405) (lf 1035923580733145134) (lf 7010555471708161441828) (lf 18143888187405)) (node (lf 175926021652528) (lf 1144052852273938460) (lf 175926021652528) (lf 175926021652528)) (node (lf 123709890896033) (lf 9298167931624653324364) (lf 123709890896033) (lf 123709890896033)) (node (lf 3449251) (lf 990874390789013516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 3162439) (lf 96766553096206) (lf 1335443)) (node (lf 15637749927) (lf 123154362794068) (lf 990910678028714046) (lf 15637749927)) (node (lf 100344827885064449117683724) (lf 9371783754641110941742) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958115) (lf 9298276023513268551766) (lf 1958115) (lf 1958115))) (node (node (lf 112159850864772) (lf 3473779) (lf 8560226080294565445652) (lf 112159850864772)) (node (lf 1482931) (lf 1144040757645852679) (lf 1482931) (lf 1482931)) (node (lf 14027432081) (lf 9150512901047276126260) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 1022407285298987028) (lf 2023669) (lf 2023669))) (node (node (lf 98966248267908) (lf 136347495137287) (lf 7969849208440028119066) (lf 98966248267908)) (node (lf 1116994424494424216) (lf 1035940071326973980) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509721) (lf 1116994970223067194) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 15235219512) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1288063580436119574) (lf 1026919680013271092) (lf 14765293604) (lf 1288063580436119574)) (node (lf 55530505183301) (lf 963872580610506796) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139018789) (lf 8412679181188222074958) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 87970325725196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3391829) (lf 118756785979406) (lf 581639)) (node (lf 12550758563) (lf 1026938371710943318) (lf 14899871824) (lf 12550758563)) (node (lf 130305886822541) (lf 95663552102446) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941733) (lf 1144052852273938522) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 3473789) (lf 990879889018322966) (lf 1140973581)) (node (lf 101716973740181) (lf 123151745122332) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544182333624451366932) (lf 1135006070466101300) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121131109) (lf 124809334931478) (lf 8121131109) (lf 8121131109))) (node (node (lf 3825475609) (lf 112155286667271) (lf 999889287967440928) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 125351037141020) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218701) (lf 9372062984415078187066) (lf 139103322218701) (lf 139103322218701)) (node (lf 1711436586065756268) (lf 1022431477910601798) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 123156108083344) (lf 963872583899070522) (lf 122058408591408) (lf 123156108083344)) (node (lf 118211393167559) (lf 1035941170838618156) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 8486529207877977800782) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 990900779068473356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384581) (lf 3473755) (lf 846764700808249364) (lf 1384581)) (node (lf 34637770711055) (lf 136347495645189) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 1144009971320176686) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958063) (lf 9372063008604333998182) (lf 1958063) (lf 1958063))) (node (node (lf 14026940557) (lf 2953019399) (lf 7969849206241004863510) (lf 14026940557)) (node (lf 12819308723) (lf 1116988373152940060) (lf 12819308723) (lf 12819308723)) (node (lf 119311441649815) (lf 8265060181606887161914) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 124807187529760) (lf 2023543) (lf 2023543))) (node (node (lf 6107144219) (lf 138547391594540) (lf 990896382364074016) (lf 6107144219)) (node (lf 8523341871) (lf 138546787336220) (lf 8523341871) (lf 8523341871)) (node (lf 139652943757518) (lf 1144026463994544204) (lf 139652943757518) (lf 139652943757518)) (node (lf 14093884496544902529086) (lf 1818723) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 112159246467148) (lf 855787295641944120) (lf 88255274414891845003001860)) (node (lf 5973352521) (lf 125351037190188) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 138546787336276) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506477) (lf 846759202847375374) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 7674566188674247294990) (lf 548883)) (node (lf 3288670247) (lf 1117005966212005966) (lf 122059750867024) (lf 3288670247)) (node (lf 13893214411) (lf 9150395804158429397038) (lf 13893214411) (lf 13893214411)) (node (lf 1007727) (lf 1117010363385856086) (lf 1007727) (lf 1007727))) (node (node (lf 13624369291) (lf 3309929) (lf 120958896734228) (lf 13624369291)) (node (lf 3288719401) (lf 1135032459349426276) (lf 3288719401) (lf 3288719401)) (node (lf 53331750395921) (lf 918833285667848244) (lf 53331750395921) (lf 53331750395921)) (node (lf 974965) (lf 15234859020) (lf 974965) (lf 974965))) (node (node (lf 29139004465171) (lf 8926216220) (lf 990879889286758426) (lf 29139004465171)) (node (lf 3825639465) (lf 1008908577555300380) (lf 3825639465) (lf 3825639465)) (node (lf 66526963769429) (lf 1116994970223018042) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440164409) (lf 15235072038) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1279039888305586188) (lf 1135002771930857477) (lf 990893084097576996) (lf 1279039888305586188)) (node (lf 175925618933792) (lf 1008901980485435436) (lf 175925618933792) (lf 175925618933792)) (node (lf 1013431976714764448) (lf 9371972922318135263308) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3375437) (lf 12617629710) (lf 1089541)) (node (lf 12416589993) (lf 126452897726548) (lf 7674737355146901635140) (lf 12416589993)) (node (lf 121510062301387) (lf 918829987535618094) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859755) (lf 1117015860944044122) (lf 1859755) (lf 1859755))) (node (node (lf 3154239499) (lf 3375481) (lf 5903651740395191353366) (lf 3154239499)) (node (lf 1466515) (lf 1144050653250650117) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1008905279020630068) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 1022431474555158548) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 138546786828295) (lf 990899680496353306) (lf 10256777027746147745798)) (node (lf 11585104751532957909018) (lf 113255335444508) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930329) (lf 8486511182484352008250) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 15235514556) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1318945) (lf 1116991672560844852) (lf 101166210285606) (lf 1318945)) (node (lf 97926681115941660810297348) (lf 1144016568389681196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 9371909873022863589454) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277077) (lf 990883186882166796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3359063) (lf 5682272796012252938260) (lf 1630343)) (node (lf 26941055082509) (lf 1117010364392734806) (lf 15571058792) (lf 26941055082509)) (node (lf 8707800064226900869260) (lf 1135002771931168814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 9150621011627589025888) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 3383707) (lf 90170020102166) (lf 2214731789)) (node (lf 103916265447573) (lf 138546786959388) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308436063486509076) (lf 9371954894725486215220) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566549) (lf 15234940950) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 6040158213) (lf 990888685782564896) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 139646433132572) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295948) (lf 927853679464792140) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598835820) (lf 15235334214) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3422855203) (lf 1026922978548154426) (lf 990899681972748336) (lf 3422855203)) (node (lf 7896134315035445444742) (lf 123151745450028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288199) (lf 9371981930616901648462) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178789) (lf 122060555780108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646737) (lf 3375457) (lf 7969714097152671875092) (lf 1646737)) (node (lf 91277957943849737030778894) (lf 138547391594586) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 9150611976940543574062) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 1022398488668962828) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 95666571690012) (lf 999906879482658838) (lf 1204243)) (node (lf 12819308695) (lf 918833285130780700) (lf 12819308695) (lf 12819308695)) (node (lf 135804653068487) (lf 9298077849736501100602) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 1022435873407041568) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107389979) (lf 837765192095219717) (lf 107762877497376) (lf 6107389979)) (node (lf 8523341883) (lf 1117015860944044060) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401054597152) (lf 8486466156383682871372) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 140204310388959) (lf 5903597691702104670220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1026913085091496068) (lf 1026932871938015239) (lf 990896383974686776) (lf 1026913085091496068)) (node (lf 14027399367) (lf 139646433181740) (lf 14027399367) (lf 14027399367)) (node (lf 136904835916005) (lf 1117015860944044116) (lf 136904835916005) (lf 136904835916005)) (node (lf 3440943) (lf 990874390923231246) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 87970459942926) (lf 1335429)) (node (lf 3825541157) (lf 1144027563976278094) (lf 14497054808) (lf 3825541157)) (node (lf 13893197963) (lf 837765193840148526) (lf 13893197963) (lf 13893197963)) (node (lf 811051) (lf 9150593984532266614870) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 3457387) (lf 999903580813508628) (lf 42333143965709)) (node (lf 11879702697) (lf 1144039658738401380) (lf 11879702697) (lf 11879702697)) (node (lf 12396644407632368042000) (lf 8412634130898297126964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1007735) (lf 1022408384407977998) (lf 1007735) (lf 1007735))) (node (node (lf 46732801187861) (lf 125351036682245) (lf 990888685379911706) (lf 46732801187861)) (node (lf 8120639513) (lf 1135009369000722460) (lf 8120639513) (lf 8120639513)) (node (lf 66526963769417) (lf 8265105217603160948794) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466033208) (lf 1022431476434206768) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214780943) (lf 1144009971924451374) (lf 12617809956) (lf 2214780943)) (node (lf 14161584323) (lf 918833285130780716) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 9372062994310682837068) (lf 827491) (lf 827491)) (node (lf 3293449) (lf 84671790792716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3539277) (lf 999903580410855438) (lf 565253)) (node (lf 3154485291) (lf 138547391594580) (lf 14765555780) (lf 3154485291)) (node (lf 121509793849485) (lf 7896134300734210031662) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023323630321834) (lf 1117018059967332442) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 96216999387275) (lf 3473785) (lf 7969687076654419230742) (lf 96216999387275)) (node (lf 31339638579221) (lf 1144052852877934716) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107586579) (lf 963869282344288308) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 1044959918052671508) (lf 2056419) (lf 2056419))) (node (node (lf 963853893275631750) (lf 139646432673799) (lf 990906277566218266) (lf 963853893275631750)) (node (lf 105016045559987) (lf 1026933971449659420) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 8486529196882861523002) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040507) (lf 1540195) (lf 1040507) (lf 1040507))) (node (node (lf 794657) (lf 1144013270325116980) (lf 990896382766727206) (lf 794657)) (node (lf 1026932878448541828) (lf 112156226453548) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474179749) (lf 1117005965339344974) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391773) (lf 855787292689154060) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869320014184452) (lf 3178841) (lf 6789095454835348815892) (lf 79791760605869320014184452)) (node (lf 11068532859376786292748) (lf 123154228576346) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 8486466139891008454702) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 9372081019704308629600) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 3506559) (lf 999895884366217238) (lf 5436088337)) (node (lf 134702859460773) (lf 918829986595848220) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788998) (lf 9371981916323250487348) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852433461) (lf 138001327013914) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 125351036813317) (lf 7969822190140798730272) (lf 12416393365)) (node (lf 138551150198964) (lf 1035945568885194780) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202833862871) (lf 9371873843126332932172) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104127525053) (lf 124809335472216) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476983971) (lf 1144016568860000314) (lf 990906279042613296) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 138546787287084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394278) (lf 1008923970718318676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162407) (lf 5682263785514463297550) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7379454317793767374980) (lf 3514795) (lf 6125057704176870785044) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1026943869269082208) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491791) (lf 9298194936729743179822) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040927409) (lf 1022407284762116108) (lf 16040927409) (lf 16040927409))) (node (node (lf 3422773267) (lf 102263641554972) (lf 999913476552523798) (lf 3422773267)) (node (lf 12819259559) (lf 98962086723612) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061571270) (lf 927843783860142138) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130791) (lf 15235022880) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403070090) (lf 927837189676056622) (lf 114359947362336) (lf 10403070090)) (node (lf 140200551866543) (lf 1117018059967332380) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025212121) (lf 1008918473160212556) (lf 123710025212121) (lf 123710025212121)) (node (lf 1148555360443678910) (lf 6051198665889813790732) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368103) (lf 1117004866700378188) (lf 114361557975096) (lf 1368103)) (node (lf 14564270277) (lf 1035953265466703916) (lf 14564270277) (lf 14564270277)) (node (lf 16712016101) (lf 1117018059967332436) (lf 16712016101) (lf 16712016101)) (node (lf 3195187) (lf 846761401870663694) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 999890386271125518) (lf 1597575)) (node (lf 7046897705) (lf 8926216276) (lf 999906882167013438) (lf 7046897705)) (node (lf 42336231399437) (lf 8412553062806469427246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941731) (lf 9298185951520720978006) (lf 1941731) (lf 1941731))) (node (node (lf 81000834017453136398098436) (lf 3482023) (lf 990900779605344276) (lf 81000834017453136398098436)) (node (lf 3959857203) (lf 1135033558861054054) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 9371864822732938641460) (lf 14027448521) (lf 14027448521)) (node (lf 811091) (lf 124809469083662) (lf 811091) (lf 811091))) (node (node (lf 810731505810817156) (lf 126452763508764) (lf 122058408411162) (lf 810731505810817156)) (node (lf 16711622825) (lf 963882476215304220) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 9298122885732774887482) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905775325369) (lf 11811971120) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228079639) (lf 98964972666932) (lf 107763145932836) (lf 4228079639)) (node (lf 8338874188302428700867) (lf 1035926877187244076) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 1008919572671791182) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 7010483400919983849484) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1613957) (lf 3490127) (lf 990900779202691086) (lf 1613957)) (node (lf 3959775243) (lf 139646433132551) (lf 999917877820325958) (lf 3959775243)) (node (lf 121510062301325) (lf 9150512897748741242926) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 1135033558256894042) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 846764700942467094) (lf 7600842263877932630150)) (node (lf 11363716797751741530132) (lf 113254932512796) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48933972369477) (lf 9371909858729212428340) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 1022408384944848918) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 102258474057733) (lf 122060555894810) (lf 5972893719)) (node (lf 103916399648923) (lf 1144027563506122780) (lf 103916399648923) (lf 103916399648923)) (node (lf 1558312547387064346) (lf 9150620990736868098106) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2089211) (lf 15235268670) (lf 2089211) (lf 2089211))) (node (node (lf 123156108083344) (lf 927843786745823290) (lf 14899527718) (lf 123156108083344)) (node (lf 56630687948871) (lf 1144026463994478636) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 8486511193479468286030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522845) (lf 104463000387596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384583) (lf 3293529) (lf 999883789603913748) (lf 1384583)) (node (lf 34637904994343) (lf 125353386082394) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551566) (lf 1026916379263713326) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 9298276031209849946212) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456911) (lf 138547525812229) (lf 855787293360242710) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 95663551791132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 7600977394952135344186) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1022407286104293408) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 126452763508780) (lf 120958896832544) (lf 14564139161)) (node (lf 4228341807) (lf 123151745499164) (lf 4228341807) (lf 4228341807)) (node (lf 123160269340878) (lf 1026932871938080844) (lf 123160269340878) (lf 123160269340878)) (node (lf 1139548160517701820) (lf 15235530972) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 55528894275619) (lf 112159112200268) (lf 118759067680816) (lf 55528894275619)) (node (lf 7047028807) (lf 1035945568885194796) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498697) (lf 123151745499220) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375405) (lf 8559955861018387841038) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597722763) (lf 3457381) (lf 990882087907393556) (lf 9597722763)) (node (lf 105015105904783) (lf 1135030260460388448) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125265038) (lf 9372080992216517935150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906513073) (lf 1022421578413490188) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161191059) (lf 113254932381701) (lf 14899396630) (lf 14161191059)) (node (lf 16577454231) (lf 1116991671687872540) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061472918) (lf 9150512904345811009594) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783959) (lf 1022424878559035428) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 95666437832750) (lf 14765260832) (lf 102264984453258)) (node (lf 4228325409) (lf 1135033558256893980) (lf 4228325409) (lf 4228325409)) (node (lf 123710025179297) (lf 1135019264605634636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162371) (lf 990873291277369356) (lf 3162371) (lf 3162371))) (node (node (lf 15503532199) (lf 1144026464464650316) (lf 127555697705016) (lf 15503532199)) (node (lf 15638143177) (lf 1144040757645852716) (lf 15638143177) (lf 15638143177)) (node (lf 16712016073) (lf 1135033558256894036) (lf 16712016073) (lf 16712016073)) (node (lf 3277113) (lf 990876589946519566) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155659) (lf 3506491) (lf 846764700405596174) (lf 155659)) (node (lf 8486285992611741450374) (lf 1026933971449659397) (lf 122059079778374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 7527082325669036064814) (lf 6107553867) (lf 6107553867)) (node (lf 893003) (lf 1008923970718351446) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3424615) (lf 96766955749396) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1117018059967332357) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523155985) (lf 9150422829054728552500) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723101360) (lf 124809334849548) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 14161240211) (lf 9060384796) (lf 7305631313796454940698) (lf 14161240211)) (node (lf 1107989974287171734) (lf 102260219002908) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 66526963769431) (lf 1008908577555513402) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 1022425978204897318) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305635348) (lf 1116988373152940037) (lf 990888686051000356) (lf 1279039888305635348)) (node (lf 175926021652512) (lf 837765192095219756) (lf 175926021652512) (lf 175926021652512)) (node (lf 123709622460577) (lf 9371954907919625748556) (lf 123709622460577) (lf 123709622460577)) (node (lf 3514795) (lf 999881590043754508) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3211591) (lf 101164599672846) (lf 1597587)) (node (lf 11879653541) (lf 125353251864660) (lf 999917877283455038) (lf 11879653541)) (node (lf 12249124497688531386380) (lf 7600977388355065577518) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1958091) (lf 9372062999808240975958) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 3506547) (lf 122060555845652) (lf 1171471)) (node (lf 12550840499) (lf 1135043453861691397) (lf 12550840499) (lf 12550840499)) (node (lf 15101206729) (lf 9298086853637220974644) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 1022413882368851988) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 136348502523932) (lf 990896381961420826) (lf 1237015)) (node (lf 1531963) (lf 1117004865827602460) (lf 1531963) (lf 1531963)) (node (lf 136903762043081) (lf 1135009369000984634) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121531563521933528) (lf 124807724630084) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1288063580436119566) (lf 1035926877187244037) (lf 14899511332) (lf 1288063580436119566)) (node (lf 55531042054213) (lf 102260621656108) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280644) (lf 8486466157483194499150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244303) (lf 846766899294666764) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3424597) (lf 122060555796494) (lf 1171591)) (node (lf 12550758539) (lf 1026938371845161046) (lf 14765719640) (lf 12550758539)) (node (lf 130306960629901) (lf 1008901980485746734) (lf 130306960629901) (lf 130306960629901)) (node (lf 2072813) (lf 8486529217773582450784) (lf 2072813) (lf 2072813))) (node (node (lf 2214731791) (lf 3506557) (lf 999887088273063958) (lf 2214731791)) (node (lf 103915996995749) (lf 125351036813340) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308436063486623764) (lf 1144013269855060020) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131093) (lf 124809469149206) (lf 8121131093) (lf 8121131093))) (node (node (lf 5972959257) (lf 113258623778860) (lf 90170691190816) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 126450682986524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553499295948) (lf 9372080998813587701818) (lf 138553499295948) (lf 138553499295948)) (node (lf 208915598884980) (lf 1022435875957178438) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1335331) (lf 102263641817146) (lf 12617908272) (lf 1335331)) (node (lf 127008023060679) (lf 1117005965339246636) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 9150611994532729618510) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522847) (lf 990906276626694156) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646725) (lf 3490139) (lf 7010483405318030360596) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 136348368306266) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858267791) (lf 9150593962542034059310) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 9372081023002843512934) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 95660598853637) (lf 990896381692985366) (lf 11879587985)) (node (lf 12416606375) (lf 1135002771930857500) (lf 12416606375) (lf 12416606375)) (node (lf 122609976631495) (lf 8412634134196832010298) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 1022424878290599968) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 139646903238700) (lf 999903581618815008) (lf 50031738724379)) (node (lf 1040447) (lf 139646433181724) (lf 1040447) (lf 1040447)) (node (lf 1843297) (lf 963882476483821644) (lf 1843297) (lf 1843297)) (node (lf 1720444884832141374) (lf 1859806) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 125906229436579) (lf 1008918475777507404) (lf 120958897029176) (lf 125906229436579)) (node (lf 7047094345) (lf 126450683035692) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 139646433181780) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522861) (lf 7010438366023221690382) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7969714093854136991758) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1135020364117164037) (lf 13960183888) (lf 3825541159)) (node (lf 13758980291) (lf 9371756733043346669614) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 1135024762163773526) (lf 909387) (lf 909387))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 122058408362004) (lf 7453250302387237781643)) (node (lf 3288703017) (lf 1144039658134208517) (lf 3288703017) (lf 3288703017)) (node (lf 101553310987325458780586000) (lf 7896125296833490157620) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 1022399588314824718) (lf 958563) (lf 958563))) (node (node (lf 46732801122323) (lf 9060433948) (lf 999887088541499418) (lf 46732801122323)) (node (lf 3825639449) (lf 1026922976333217820) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 1135009369000935482) (lf 53332287332377) (lf 53332287332377)) (node (lf 66527500640313) (lf 124807187660848) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813719) (lf 1135002772535476270) (lf 8560118002699601379364) (lf 2214813719)) (node (lf 4765294659) (lf 1026916379263352876) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714698912) (lf 9298194953222417596492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211529) (lf 7674539165976971395084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3440973) (lf 7231979438893234110478) (lf 106501)) (node (lf 15637815465) (lf 136347495596037) (lf 999907982081310788) (lf 15637815465)) (node (lf 114912724082829) (lf 9150503890549486485550) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056395) (lf 1135030259721961562) (lf 2056395) (lf 2056395))) (node (node (lf 43433863536651) (lf 3408249) (lf 846761402407534614) (lf 43433863536651)) (node (lf 12550824099) (lf 1144050653720461432) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 1026919677798547508) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1022435872601735188) (lf 2023651) (lf 2023651))) (node (node (lf 118207768879251) (lf 138547525812252) (lf 107762474844186) (lf 118207768879251)) (node (lf 11585104751532957843482) (lf 963883575726948380) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117015867454570696) (lf 9150593969139103825978) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1121531562716496056) (lf 16846127292) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 270365) (lf 1135006070465789957) (lf 120958896881702) (lf 270365)) (node (lf 918844288368394372) (lf 927853678659469356) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132901) (lf 1008919572671840334) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 990888684440387596) (lf 3162391) (lf 3162391)))) (node (node (node (lf 204817) (lf 3424599) (lf 5903633724897170210836) (lf 204817)) (node (lf 59926403915789) (lf 1135024762163740677) (lf 15571075176) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1144009971320127534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 9298194964217533874272) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 3408255) (lf 990883187553255446) (lf 3288473613)) (node (lf 134702859493557) (lf 139646432804892) (lf 134702859493557) (lf 134702859493557)) (node (lf 1761367) (lf 9150611980239078457396) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 1022405086678351898) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416393367) (lf 8926216236) (lf 999895885037305888) (lf 12416393367)) (node (lf 139100906021045) (lf 117653784674332) (lf 139100906021045) (lf 139100906021045)) (node (lf 16913244364) (lf 8265069198701746569292) (lf 16913244364) (lf 16913244364)) (node (lf 139104664527069) (lf 124809335406672) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87650737709102135901454371) (lf 1116994970222804997) (lf 107763951239216) (lf 87650737709102135901454371)) (node (lf 8486430125394151096454) (lf 125351037141036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 9298276019115222040654) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195173) (lf 14765096972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384601) (lf 3408225) (lf 999887088138846228) (lf 1384601)) (node (lf 105015240155307) (lf 138546787336199) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439694991) (lf 9298185929530488422446) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 1022399588180606988) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 98964972404764) (lf 990900779739562006) (lf 1543675923)) (node (lf 16577454265) (lf 927840484519739420) (lf 16577454265) (lf 16577454265)) (node (lf 122609976533143) (lf 9371864826031473524794) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800663) (lf 124809335013408) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738707987) (lf 837765197128482862) (lf 990900780410650656) (lf 50031738707987)) (node (lf 8523341871) (lf 1135030259721961500) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769312) (lf 9150548943038434689100) (lf 193520556769312) (lf 193520556769312)) (node (lf 140204310257855) (lf 7674485122781442850828) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8412526037914533249156) (lf 1035940073407561804) (lf 104465953177656) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1026943867054456876) (lf 14564270279) (lf 14564270279)) (node (lf 16712016103) (lf 1135030259721961556) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 999881590177972238) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 6493992582353198022670) (lf 1597573)) (node (lf 7046766629) (lf 117653516222469) (lf 1802428) (lf 7046766629)) (node (lf 927853687049044106) (lf 7896044228741662457902) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 614443) (lf 9371954913417183887446) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 3506539) (lf 104463537258516) (lf 42334217805837)) (node (lf 11879702673) (lf 1117019159478976517) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 8486421107193269551156) (lf 123709085573325) (lf 123709085573325)) (node (lf 974947) (lf 1022413881966198798) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 125353251864604) (lf 96767358402586) (lf 83417800140907063963435012)) (node (lf 11511308765289616048152) (lf 1144016568389681180) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 8412679170193105797178) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496542763149099064) (lf 1022435874480783408) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228128791) (lf 837768495663366196) (lf 7231979450987862016036) (lf 4228128791)) (node (lf 13624729795) (lf 98961684070444) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 9372081008709192351820) (lf 843875) (lf 843875)) (node (lf 3326217) (lf 6051252709085342334988) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3408207) (lf 104463134605326) (lf 1155205)) (node (lf 3959791659) (lf 138546787287047) (lf 14899773508) (lf 3959791659)) (node (lf 121510062301381) (lf 927837186790375470) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1135032458745249882) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3506553) (lf 990876590483390486) (lf 113811198697611)) (node (lf 29140480991253) (lf 95660598984732) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 8265105214304626065460) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 15234924564) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 139647037456412) (lf 114359544709146) (lf 1253401)) (node (lf 105016045559979) (lf 1035941170838618140) (lf 105016045559979) (lf 105016045559979)) (node (lf 9150593986187843141784) (lf 9150611983537613340730) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007707) (lf 1859772) (lf 1007707) (lf 1007707))) (node (node (lf 6509830173) (lf 1144013269854748679) (lf 104464745218086) (lf 6509830173)) (node (lf 1026932878649892996) (lf 1008918473160097836) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229124) (lf 1135020364117262414) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3440925) (lf 120958896668684) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1106053) (lf 3211609) (lf 846761402273316884) (lf 1106053)) (node (lf 11068532857727317475340) (lf 123154362794074) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535523106831) (lf 9150548926545760272430) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 9150621013826612281444) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 3539327) (lf 96767089967126) (lf 5436219409)) (node (lf 134702859460757) (lf 927837185984806940) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419557713788950) (lf 9298276004821570879540) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980582645) (lf 124809334964250) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877013) (lf 125353251864620) (lf 990893083829141536) (lf 14563877013)) (node (lf 16912982202) (lf 1117010363385823260) (lf 16912982202) (lf 16912982202)) (node (lf 140202833862863) (lf 963882476215369804) (lf 140202833862863) (lf 140202833862863)) (node (lf 1139548161054703836) (lf 124809469689944) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8338730055520019054755) (lf 1144016568994218042) (lf 999913478297354288) (lf 8338730055520019054755)) (node (lf 4899528773) (lf 139646433132588) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 1117010363385823316) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211559) (lf 5903624714399380570126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3375461) (lf 846766899831537684) (lf 1006739467)) (node (lf 105015240155279) (lf 1026943869403299936) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092566125297862) (lf 9371981913024715604014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 1022408384273760268) (lf 16040730801) (lf 16040730801))) (node (node (lf 10134659219) (lf 112155286536197) (lf 122060555862038) (lf 10134659219)) (node (lf 12819259543) (lf 1008905279020367900) (lf 12819259543) (lf 12819259543)) (node (lf 8191327264458147414166) (lf 8265069188806141919290) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130775) (lf 16845635616) (lf 16712130775) (lf 16712130775))) (node (node (lf 12483518610) (lf 95666437783598) (lf 999917875270189088) (lf 12483518610)) (node (lf 17114325167) (lf 1135032458745249820) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212113) (lf 1026932871938129996) (lf 123710025212113) (lf 123710025212113)) (node (lf 1148555360443547838) (lf 846758103201513484) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10846892702916925472774) (lf 1135019264605519877) (lf 118759604551736) (lf 10846892702916925472774)) (node (lf 15638012101) (lf 1117018059967332396) (lf 15638012101) (lf 15638012101)) (node (lf 15638241481) (lf 1135032458745249876) (lf 15638241481) (lf 15638241481)) (node (lf 3375413) (lf 7010456380421731205134) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 91268994875406) (lf 1204363)) (node (lf 11342766245) (lf 6040485895) (lf 107764890763326) (lf 11342766245)) (node (lf 44535388872717) (lf 8486340039101441851438) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056429) (lf 9371972927815693402198) (lf 2056429) (lf 2056429))) (node (node (lf 79174300680324) (lf 3359091) (lf 999907978860085268) (lf 79174300680324)) (node (lf 3959840803) (lf 1135033558995271782) (lf 3959840803) (lf 3959840803)) (node (lf 15101206735) (lf 927840485325258804) (lf 15101206735) (lf 15101206735)) (node (lf 811059) (lf 1044959917650018318) (lf 811059) (lf 811059))) (node (node (lf 83572884127876) (lf 126452897726492) (lf 12617728026) (lf 83572884127876)) (node (lf 16711622809) (lf 112156226453532) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 1008908577555562554) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 136905641238745) (lf 15235153968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 4228079631) (lf 963869285229969460) (lf 108862657576996) (lf 4228079631)) (node (lf 1613893) (lf 1116991671687872556) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1117005965339295822) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 7674566187574735667212) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3244369) (lf 999907978457432078) (lf 122887)) (node (lf 11745452195) (lf 139647037456468) (lf 14899789894) (lf 11745452195)) (node (lf 130306155323533) (lf 9298086850338686091310) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 1144040757645852762) (lf 8389501005) (lf 8389501005))) (node (node (lf 927837190414786694) (lf 3391869) (lf 7010483406417541988374) (lf 927837190414786694)) (node (lf 11363716796102272647188) (lf 5637505052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972369429) (lf 1008905279020679220) (lf 48933972369429) (lf 48933972369429)) (node (lf 9224480056518695862450) (lf 1022413882503069718) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 102263507337260) (lf 14765211674) (lf 2214797333)) (node (lf 103916399583387) (lf 117653516222492) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558312547386998810) (lf 9298194943326812946490) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2056379) (lf 1022425980218163268) (lf 2056379) (lf 2056379))) (node (node (lf 15033704600) (lf 927843786880041018) (lf 990893084902883376) (lf 15033704600)) (node (lf 98530627489893313900199942) (lf 963883575726948396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 9150593980134220103758) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 990899679556829196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1646727) (lf 3359067) (lf 6051252713483388846100) (lf 1646727)) (node (lf 26941189316623) (lf 126450683035653) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 1035923578652672046) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958119) (lf 9372063007504822370404) (lf 1958119) (lf 1958119))) (node (node (lf 14026940559) (lf 138547391594503) (lf 120958896750614) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1008901980485435420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 918836584202731578) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549813) (lf 1022408385615937568) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 136347495268357) (lf 122058408460320) (lf 7969822190145161576596)) (node (lf 516155) (lf 125351037190172) (lf 516155) (lf 516155)) (node (lf 139653010940118) (lf 1035940071327039564) (lf 139653010940118) (lf 139653010940118)) (node (lf 9335178535360133824700) (lf 1859804) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 55528894308389) (lf 112155823800327) (lf 14765391920) (lf 55528894308389)) (node (lf 5436416069) (lf 1117010363385823276) (lf 5436416069) (lf 5436416069)) (node (lf 57731273498665) (lf 125351037190228) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391789) (lf 81373390077966) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403029131) (lf 3506533) (lf 8560027921910960783380) (lf 10403029131)) (node (lf 131403384938639) (lf 1144037459580928096) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092016033906830) (lf 7527109350565335220276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15638077617) (lf 1022424876948422668) (lf 15638077617) (lf 15638077617))) (node (node (lf 10403111059) (lf 113258757996572) (lf 6493974574551758274586) (lf 10403111059)) (node (lf 855785096216887446) (lf 1135006070465789980) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9076798001593970114710) (lf 9298086856935755857978) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2089207) (lf 1022431475628900388) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236565) (lf 95663551791111) (lf 14899478560) (lf 18143888236565)) (node (lf 4228259873) (lf 1144040757645852700) (lf 4228259873) (lf 4228259873)) (node (lf 123710025113761) (lf 1144026463994593356) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 999880490532110348) (lf 3195139) (lf 3195139))) (node (node (lf 11745419427) (lf 1144026463994478599) (lf 122058542907454) (lf 11745419427)) (node (lf 8560262142083443769540) (lf 1135043453861691436) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16712016041) (lf 1144040757645852756) (lf 16712016041) (lf 16712016041)) (node (lf 3359035) (lf 999883789201260558) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548875) (lf 3522875) (lf 7010483402019495477262) (lf 548875)) (node (lf 1384489) (lf 1026933973664432206) (lf 13289095238) (lf 1384489)) (node (lf 6107521091) (lf 810743596075876398) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 1026938369496268886) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3457383) (lf 101165002326036) (lf 13624270987)) (node (lf 1450033) (lf 1117018060839911524) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 9371783757939645825076) (lf 53331750412361) (lf 53331750412361)) (node (lf 130857454665904) (lf 124809469067276) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 7748434236364146507923) (lf 117656804573212) (lf 7674566195271317061658) (lf 7748434236364146507923)) (node (lf 1107989973884518550) (lf 963872580610506780) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426882121) (lf 1026922976333430842) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295513) (lf 1022435873809694758) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1279039888305635340) (lf 1116988374025961518) (lf 96768029491236) (lf 1279039888305635340)) (node (lf 175926021586976) (lf 95663149137964) (lf 175926021586976) (lf 175926021586976)) (node (lf 1013431976714764496) (lf 9150611993433217990732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3547567) (lf 5903651734897633214476) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3293511) (lf 120958896685070) (lf 1597603)) (node (lf 12416524453) (lf 126450682986501) (lf 14765506622) (lf 12416524453)) (node (lf 12249124496039062568972) (lf 918829987132964910) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 9372081014206750490710) (lf 1958059) (lf 1958059))) (node (node (lf 3154255887) (lf 3539315) (lf 14765162516) (lf 3154255887)) (node (lf 1532083) (lf 1135043454465704056) (lf 1532083) (lf 1532083)) (node (lf 15101206673) (lf 9371873829932193398836) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 124807187431444) (lf 2007267) (lf 2007267))) (node (node (lf 5838675991) (lf 138546786828293) (lf 999903581216161818) (lf 5838675991)) (node (lf 32439015923739) (lf 1135019264605519900) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043033) (lf 1144016568389943354) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933496) (lf 124807858847814) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1288063580436086798) (lf 1035926879268028468) (lf 990888686185218086) (lf 1288063580436086798)) (node (lf 55531042086981) (lf 1026922976333217836) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 9150548944137946316878) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 7231862344203410636812) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3473749) (lf 14765113358) (lf 1237127)) (node (lf 837765199679471754) (lf 1035945571099918422) (lf 14899937368) (lf 837765199679471754)) (node (lf 8707854109071898132676) (lf 1026916379263664174) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941709) (lf 9298185957018279116896) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 3539325) (lf 87970996813846) (lf 3288473615)) (node (lf 103915996995733) (lf 126450682658844) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974708232082422267924) (lf 8486511179185817124916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8121131061) (lf 138003608682518) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 5637505029) (lf 91270202834976) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 136347495596060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15034196172) (lf 927853679062138956) (lf 15034196172) (lf 15034196172)) (node (lf 208915598884972) (lf 124809469542470) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2617548835) (lf 1008908580038639674) (lf 990896383437815856) (lf 2617548835)) (node (lf 127008023044291) (lf 1144027563506122796) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 9298185947122674466894) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359011) (lf 990910674673270796) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1253521) (lf 3539291) (lf 7231844334202947633172) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 136347495645191) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 9298167915131978907694) (lf 122609573945487) (lf 122609573945487)) (node (lf 16040911055) (lf 9372081032898448162936) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 95666437472284) (lf 999903580947726358) (lf 14027071633)) (node (lf 12416606359) (lf 1144009971319816220) (lf 12416606359) (lf 12416606359)) (node (lf 122609976631447) (lf 8486421110491804434490) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 1022425977802244128) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107127827) (lf 139647037456428) (lf 104464342564896) (lf 6107127827)) (node (lf 4228341807) (lf 1026943867054456860) (lf 4228341807) (lf 4228341807)) (node (lf 53332287299617) (lf 8265105227498765598796) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832075838) (lf 2056414) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 125906229469349) (lf 1026932871938015237) (lf 122058408656952) (lf 125906229469349)) (node (lf 7047159881) (lf 136347495645228) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757367775272) (lf 1026943867054456916) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359023) (lf 7231799294908138962958) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 990879888481452046) (lf 1138821)) (node (lf 7046766631) (lf 1135020364721520718) (lf 120960776110168) (lf 7046766631)) (node (lf 13758980235) (lf 7527109347266800336942) (lf 13758980235) (lf 13758980235)) (node (lf 909355) (lf 1144031961552732246) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3391851) (lf 12617678868) (lf 1155085)) (node (lf 3288702993) (lf 1144039658604183652) (lf 3288702993) (lf 3288702993)) (node (lf 12396576851988690042896) (lf 918833286070501428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958547) (lf 1022401787338113038) (lf 958547) (lf 958547))) (node (node (lf 29139004497941) (lf 123154228576284) (lf 87971265249306) (lf 29139004497941)) (node (lf 8120639541) (lf 1035930175722176540) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 1144016568389894202) (lf 66526426865737) (lf 66526426865737)) (node (lf 13872496543863466164312) (lf 1022424879364341808) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214813711) (lf 1135002772669693998) (lf 101166076067876) (lf 2214813711)) (node (lf 13356277955) (lf 1116988373152940076) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976446263456) (lf 9371981929517390020684) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227913) (lf 7969687071156861091852) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3457357) (lf 7969849201842958352398) (lf 172037)) (node (lf 15637881001) (lf 136348368306260) (lf 999913479639531588) (lf 15637881001)) (node (lf 121509793849541) (lf 9371864819434403758126) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056363) (lf 1144037459110920282) (lf 2056363) (lf 2056363))) (node (node (lf 5301985295) (lf 3424633) (lf 7010456384819777716246) (lf 5301985295)) (node (lf 12550824083) (lf 1144052852273938437) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 1116991671688134708) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 124809334915092) (lf 2023635) (lf 2023635))) (node (node (lf 14429659287) (lf 139646432673797) (lf 990900780007997466) (lf 14429659287)) (node (lf 11585104749883086422042) (lf 113255738097692) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1008925627905540248) (lf 9298167921729048674362) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121530463204868280) (lf 15235530940) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 6509830173) (lf 1135006071070359604) (lf 122058408509478) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 112155823800364) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705812644037) (lf 1026933971449757774) (lf 134705812644037) (lf 134705812644037)) (node (lf 3326231) (lf 96766418878476) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335889) (lf 3473751) (lf 7969669061156398088212) (lf 335889)) (node (lf 11068262641749675245580) (lf 1135024762768031830) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 963865983809404974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 9371981940512506298464) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 3441023) (lf 999890386807996438) (lf 5435957261)) (node (lf 134702591025301) (lf 810743593928343580) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106587207) (lf 9371972909123995729972) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852564565) (lf 1022413882771505178) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 6040158215) (lf 96767761055776) (lf 14563877015)) (node (lf 12685099188) (lf 1008923970718318620) (lf 12685099188) (lf 12685099188)) (node (lf 138553499295948) (lf 8486430127586663841868) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104664527037) (lf 124809469624400) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11208532131) (lf 1116994971095728186) (lf 999907980739133488) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 126450682986540) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 9372081009808703979598) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 14899314700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646745) (lf 3440993) (lf 8560009907512451268628) (lf 1646745)) (node (lf 97318524510351) (lf 139646903238746) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439662223) (lf 9371972905825460846638) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040714415) (lf 1022401787203895308) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 98965106622492) (lf 999907978994302998) (lf 1812111379)) (node (lf 12416508055) (lf 98961684070428) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068439) (lf 927843783457488954) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 124809469231136) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 837765192095219719) (lf 108862389141536) (lf 50031738707979)) (node (lf 12819325103) (lf 1144037459110920220) (lf 12819325103) (lf 12819325103)) (node (lf 193520556703776) (lf 9298122895628379537484) (lf 193520556703776) (lf 193520556703776)) (node (lf 140203773386943) (lf 990869992742436876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1026919682161262724) (lf 1035940073541779532) (lf 107764488110136) (lf 1026919682161262724)) (node (lf 15638012103) (lf 1117015860944044076) (lf 15638012103) (lf 15638012103)) (node (lf 15638257865) (lf 1144037459110920276) (lf 15638257865) (lf 15638257865)) (node (lf 3522863) (lf 82472901722126) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 90169483231246) (lf 1138823)) (node (lf 3825606697) (lf 117656670355540) (lf 1818812) (lf 3825606697)) (node (lf 1679437) (lf 837765194242801710) (lf 1679437) (lf 1679437)) (node (lf 109412288176133264657432618) (lf 8486529212276024311894) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 990899680093700116) (lf 80999653353768227677749252)) (node (lf 97318457376912) (lf 1117019160351539302) (lf 97318457376912) (lf 97318457376912)) (node (lf 14027448525) (lf 9150503893848021368884) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 1022425976594284558) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 125353386082332) (lf 855787293628678170) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 927853678659469340) (lf 12416622761) (lf 12416622761)) (node (lf 103971162662587912732344344) (lf 8486466146488078221370) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 136905775456473) (lf 124809469362224) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4228128783) (lf 918833288956182580) (lf 990899681167441956) (lf 4228128783)) (node (lf 14161600707) (lf 98962086723628) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 963883575726997582) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 6493974566855176880140) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1220741) (lf 3440975) (lf 990899679691046926) (lf 1220741)) (node (lf 3020251147) (lf 139646433132549) (lf 127556503011396) (lf 3020251147)) (node (lf 114912724033677) (lf 8412643134799017001006) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 1144039658134208602) (lf 8389501029) (lf 8389501029))) (node (node (lf 783705509597364358) (lf 3187075) (lf 999883789738131478) (lf 783705509597364358)) (node (lf 31339638464533) (lf 102258474057756) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8412679166894570913844) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 1022401787874983958) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 95666437472300) (lf 999917874867535898) (lf 1677910037)) (node (lf 105016045559963) (lf 1117005965339246620) (lf 105016045559963) (lf 105016045559963)) (node (lf 1117015867454455960) (lf 9298185936127558189114) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1007675) (lf 2056380) (lf 1007675) (lf 1007675))) (node (node (lf 6509830161) (lf 1144013270459334708) (lf 999907980068044838) (lf 6509830161)) (node (lf 1630279) (lf 1026932871938015276) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 1144027563506221134) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3473693) (lf 122058408296460) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187975) (lf 3227993) (lf 7674539170375017906196) (lf 1187975)) (node (lf 11068532859376786243596) (lf 125351037190149) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12322920481182758551622) (lf 9298122879135705120814) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735119) (lf 9298194966416557129828) (lf 8523735119) (lf 8523735119))) (node (node (lf 9731956877) (lf 9060384773) (lf 999900282412793878) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 95663149137948) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 9372062981116543303732) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 124809469181978) (lf 16712114405) (lf 16712114405))) (node (node (lf 12416458905) (lf 125351036813319) (lf 101165807632416) (lf 12416458905)) (node (lf 16912982196) (lf 1135024762163740700) (lf 16912982196) (lf 16912982196)) (node (lf 140202699579599) (lf 112156226519116) (lf 140202699579599) (lf 140202699579599)) (node (lf 1139548161054703804) (lf 1044959922616074328) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1351717) (lf 927853682484691020) (lf 114361021104176) (lf 1351717)) (node (lf 5436416071) (lf 117653784674348) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1135024762163740756) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 990873291411587086) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1812045835) (lf 3391845) (lf 7231862348601457147924) (lf 1812045835)) (node (lf 131403519221903) (lf 1117015861816655968) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 9298276001523035996206) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 15906709713) (lf 1022413881831981068) (lf 15906709713) (lf 15906709713))) (node (node (lf 10403094675) (lf 112155286536199) (lf 14765178902) (lf 10403094675)) (node (lf 12013854871) (lf 1026919677798285340) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061571222) (lf 8412643141396086767674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2040055) (lf 1022413883442593828) (lf 2040055) (lf 2040055))) (node (node (lf 12483518602) (lf 963865986695086126) (lf 118757993938976) (lf 12483518602)) (node (lf 139650796044462) (lf 1144039658134208540) (lf 139650796044462) (lf 139650796044462)) (node (lf 123710025212065) (lf 1035940071327088716) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555359906676926) (lf 7674512144379207122956) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10847144904496058220550) (lf 1135019265209892940) (lf 14765457464) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 1135032458745249836) (lf 14564335817) (lf 14564335817)) (node (lf 15638241449) (lf 1144039658134208596) (lf 15638241449) (lf 15638241449)) (node (lf 3424565) (lf 7231817309306648477710) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3260741) (lf 990888684574605326) (lf 1335435)) (node (lf 11879653543) (lf 9060434004) (lf 999907981678657598) (lf 11879653543)) (node (lf 59928820162573) (lf 9150422825756193669166) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941707) (lf 9150621006130030886998) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 3391859) (lf 990906277163565076) (lf 918813498284261508)) (node (lf 3959840787) (lf 1144040757645852677) (lf 3959840787) (lf 3959840787)) (node (lf 14027448465) (lf 8265069185507607035956) (lf 14027448465) (lf 14027448465)) (node (lf 679987) (lf 15234875406) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 136347495137285) (lf 7231979445490303877146) (lf 810731505810817156)) (node (lf 136901614280873) (lf 1008918473160097820) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622509769) (lf 1026922976333479994) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641238713) (lf 16845766704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 4228046863) (lf 98964972716084) (lf 8560262117887677497380) (lf 4228046863)) (node (lf 55530505150531) (lf 1144013269854748716) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859747) (lf 1135020364117213262) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 7969714092754625363980) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3260753) (lf 990910674807488526) (lf 188423)) (node (lf 12550791339) (lf 117653784674309) (lf 999917878491414608) (lf 12550791339)) (node (lf 130306960629957) (lf 9371873826633658515502) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389500973) (lf 1135043453861691482) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190347636870) (lf 3416479) (lf 7231844335302459260950) (lf 927837190347636870)) (node (lf 11363716797751741415444) (lf 117653515894812) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 48933972254741) (lf 1035926877187555380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 124807187447830) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 112155286667269) (lf 14899429402) (lf 3825410069)) (node (lf 105015911276699) (lf 6040485916) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 9371981919621785370682) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 15235317828) (lf 2072701) (lf 2072701))) (node (node (lf 15033704592) (lf 102263507550266) (lf 101166881374256) (lf 15033704592)) (node (lf 98531217785703672605851654) (lf 113255738097708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427989127207) (lf 9298167932724164952142) (lf 65427989127207) (lf 65427989127207)) (node (lf 3408159) (lf 999906878811570188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187973) (lf 3391835) (lf 6493974571253223391252) (lf 1187973)) (node (lf 34637904994319) (lf 126452763508826) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300615) (lf 1116988373153300526) (lf 114912858300615) (lf 114912858300615)) (node (lf 2089199) (lf 9372081021903331885156) (lf 2089199) (lf 2089199))) (node (node (lf 10805715085) (lf 2953019397) (lf 122058408378390) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1026916379263352860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 7896125300132025040954) (lf 135804653084887) (lf 135804653084887)) (node (lf 16443547829) (lf 1022413883174158368) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 136348368306220) (lf 12617777184) (lf 1269787)) (node (lf 8523341883) (lf 126450683035676) (lf 8523341883) (lf 8523341883)) (node (lf 139653010940110) (lf 1117004865827668044) (lf 139653010940110) (lf 139653010940110)) (node (lf 2089087) (lf 2056412) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 963882476215304197) (lf 14899609648) (lf 55528894341157)) (node (lf 5973286981) (lf 1144031961552699436) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 126450683035732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440941) (lf 5682272792713718054926) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11476770955) (lf 3539301) (lf 90169885884436) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1144037459715145824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 7600896326860307644468) (lf 1712209) (lf 1712209)) (node (lf 130857723298000) (lf 1022425976460066828) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 5637373957) (lf 846764701210902554) (lf 12013723795)) (node (lf 1107989974287270054) (lf 1144013269854748700) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1777753) (lf 9371873833230728282170) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 1044959919126413348) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1008901982968873006) (lf 6789194542823244169252) (lf 18143888236557)) (node (lf 3825606689) (lf 1135043453861691420) (lf 3825606689) (lf 3825606689)) (node (lf 123709890961617) (lf 8486511192379956658252) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227907) (lf 8559955859918876213260) (lf 3227907) (lf 3227907))) (node (node (lf 127005338427555) (lf 1144026464598868044) (lf 12752224318) (lf 127005338427555)) (node (lf 1663051) (lf 1144050653250650156) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 1135043453861691476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 84671925010446) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p38560 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1437684b1050e1da4306860f0ca21504668885d0b361e249b787db192e0254129531fa706302c3af87331992328c2b1931f0cae1da437186eb19a20a9c1b781bf271713b41835389892e11da9c3ccc90a7a14ec20284b11946154465c538585120e1a9c1c3630cb21ccc3b388cd0f02217c984ccc126124c8a9c0c5d70cfd4d463c88052911f223c45f8834a6474c8c29d47778e7a0dcc3bb4cc99992333666a8cc10e6a4d4445d878910ba4c8c666537f8f121f6a9b8c6470cfd4c1e9888760a4db1ac41a14ccd8e6a49b2664ccc1199249242a1937115f6325c657885d08061e244159307257e333431c83a7084e02545ce530799923304924937110ba1e2441587db195e12bc2a18c9708062bec39a87510ea62e7404a8641260e109c23f839d074e33342cc85bb03ae095c143828918164df633186849127224c30b537b8cbe1dc29bcc66304fd4dde37d8770a6eb1cc43768764a6e71e0445e53118e6a232446687890f0222ec42f93110c0a1d1a9b8c7350a86325c657840324bd4c8639a84030c7a4c829b7c73d0c9e195c32c8ca31816102c9b6c23f0c651d2639a8871265621743b087890d161d229b5c8cb10b94cae39a853d0a76183499553698e661d9a9b3c3c9037d4d9632b8766a6c706cc9b04cc999924d860de917ca617197c3bb4cc9a61633229afc7310c7e0a243a38387259b22f445f880c90e31cc446488cd0f121e0445d885f25991e163c28870a4ef1cf493b526da61214ea298c36324d914b6296806f0a614d761168296a6b71cf41b8924ea6b31cf41b8877889f71c0c18344f589f61abc27a53578826104401447418e661d043f793558e661bac32887628b9316542e453538b36199c1e486ff0ba94d463a286cb195d4d3e31e874b8d961d2a9a6c3730ee54d2e1ba8772a693088c10e85b6a68f190431d8c97199a102c2cc8632a68b166c2cf8204a68749a43b0488d8f12223430b53418c2e22ec465888c90cb1e14432531fa63e330299fc63d26754c7e32b933f263e217a99fcafb267b101439981630a794cee39993390e824a7645d878910ba232494e5339880a195c399868b0d1e1d849558538a66f22fc42f5335881e103401453338ec24aae955885ea66300940b9532f81160e640828028a63f4aac98f532da632233a995c6970ec14ca62ce859f00514c7e39987610ece1bac1b1931f19a14c9e3768760905f226c41753258a8619343ad532382c62bea990c8cd0f02217c464878911761d043478538a63f080c605531d8e661d8a98dc5990db619242db47efa5fa23223c3c7870fdd4c563999314a63322c44425267a4ce185a98bc3bb0b91213e443889b109d4c56119836305121da497d8264a627226c44953118e6a14e43478744a61f12b426947618e661d82986d261195d4c2e0d78afaa61312bc65753078a721094982c85d119620aa981c15b06454c0625884050a814bfe42e92fd919622ea3f6c89b0fd94bee3f6889b11a11e4644c8790a5f30e3c1e642e1807208740e781ec85af0b5c35582e081f703940e140f981f603e435e52f7854a0d0a97ac7030265027633180a3013a191c04082410c654bce1518300a5e300dc36c8122837f1c040df52ef8afa1a1226fc4d909be1af2976c03702a601ca2e7c59b0b9e18ca975c1cf03d54ba6025839508160f2a928c1d3048d11a6234925107a20f3c231838f088d49461f483eb088d11a62349250a5cf199c972c40b0c654b8e024822100e5046e07b811aa5c303dc0a9811a89d713ac27286bca5bf055c0dc52dd80960fbc03952db8b361cec37c86bca5b3037c0dc52d7806a02723e6c8b90f994b560ab81c0904722dc41147ff8ffe22fc3df52d38e624b3c29e832b10ba1a44968c7890e9322ec3a452cf8e621ff440287890f0a22ec43292cd8a7614f434792cb8c0a1d22964c367258f02bc0d252c5865e4b0e34f853ea583077c3c152bf8e72192436d8756a57b0fe403952bb914222c440052b981ea048295bc73306d64a6c94087688f070e9c36780950b2616ac43c8783256b1f7c416927b0c2a109a959c0670a5d4ac641886170f0a2252957c8cb0ff94ab6465886aa5571e0446652558512495293dc64124f54aa639983690cb208e43b39281065949ce2c986d10c7649ca953c2a505bd4a9642e84af074e1e2442084c0a54716642da52a18e061af294fc1d7050e094294ec7330cae10143b086970a714a6e399836b02c24a6611a832ca52f23541c388158f0e205294ac3f30e494a4e0b58330a5230a9c35e528fa4ae21aa946c7470c0e0ca2945c6cd0c7e1d0a944c73d054e0d0a943c36f22cd4a163999284a4fb1ccc93e52858eca1d9c34586010e854a0e399816124fb49f43c488bb0e8a1a2c348876506564a06466927f917e1ffa93ec7330ffa232419586990ec949ee04a8254a4f30a6c1945277854e08fc1a152758b2649ce0ef85aaa4e31ccc42e885f0f121e0445d88cd0e8218043b0526f835e15b2936c7330eca23343c0885f08061904935869b0a7149ae399865904661d8c934c617119a499e45f888ea4cb1b0431e8742a4c71b1c1878712a4c31cd492fc4af0a71497639a816b0659496e144865906c60e0c3b192599016495e46588c8a4ab06d41c35253812a061a0dfc59b0cd2080c2ea41bd837a019c0df5251872a0f4a927c6fd0ef1) (ReplayFast.packedGroup 6 0x405e36c8798a02b0a2492f48dd8c4e1a12426c98d00764fb4545803514660e9c4fb884d11ba112a426c40b10993e9e3f688028f474aec350478f8f1e1e644d7803b27da1e8c5454f958aa2163a46ec497109b02bc5074799806e00e415187988fcf06b449447a591961f9a3ccc31905b91e3e01d93ed0f4a2a2a056c0ad00723c04056803b27da2a2c79f85a31ed10c2e1378275069502b605880ac8137014c3cc809a846f198424e867e8163018402f81b8815b02b446e830b0162213451986bf0d4600ec9f68a8b0b264edc33186810cfe0a1c4b1863b046e09443ef88b110f216ac1d389f709424fac9a58ab0815b237418580b1146600ec9f68a8b006a00e44c6878f015a01d45078fa70cc20e9c33f849713ed1e3e4c688dd0f1e258a7b9c0390076466a46ec03b27da2a2c42687a58db226bc3d1c1df12c50c2e8168a9b109a1b644d78a3300764fb45458037007217740ee907d233212fc8cf8721061646323cbc05f00c60a5a3c7c25900be003c02a803900c60a2414b8681202a198405d40b1816240b454d884d0db226bc519803b27da2a2c01b8055002a00e4032892902261e3c83b9073074e0f344fb8661092e19fa3c7c929006e00ec0d690670b4641ba2edc65f0ee502c68168a9b109a1b644d78a330d4600ec9f68a8b006a0154009803900c64edc10282590cc61a0433f93d504e61dcc4b18ab103be176c3cb9017016203140618f9481631b644d78a3300764fb454588dd0f1e02c23cbc0370072044c1ab9074816300ec9f68a8b11ba00e4058845306ca4fbc8ca84a1074e27da3c7c037006a00ac01c803b0f4a1e8c45488b70f1e1e5c02981111ee641dc1d380988bb700e401d85db074a4662816c84d14661a8c01d93ed15160184032865d0ba219fc8168463092e12741e489f714f2293c29783a70a0248c2816c84d0d464fc4101865d0cfe1744519803b27da2a2c02f800f00aa005403293b7141e02ec1e5902d09524fcc9f58ab0a7e74dec65c84dd05d21cb2816c203131a00ec250852113ee1cb41d382e919722ac41b180af20594fc632e85d2a3f747ec8c785a323dd21369db884d15621bc49bd865f0e4a1c9c340867f0ee615e41438a7903660d64184837106ea0c644e8898d135e1cdc11c829b07020ca4982d2af1015497e1198264909b00ec9f68a8b109a283c330867f08fe125c4fb86390e6628cc1d38a6b0806497c9828420a0f31bd42908724909b41e453c86570e664fcc32e86631536263437583630ed2233c458884d0dee1c9429093f127e94fce83c8a790cae19fc23f84a113ee10049f98457106e22c442693f50dee1c929fac4ff0a42293c51986ed261d4fce1db93f50e4a174429093f2a7eb1bcc37a93f395364fc61dd8a4ea0f3114c2b290790cc619fc9f7c05f00ca4fac254507980be018c4b190791536197414b8680a0f3263437587330dee1c9c184925aa0e700dc01c907d20f2170483953ed8b324fb2442c885116220da9f5c4970ebe4faa9f6c6d70be616d29f5ca7900c2017c0e0855f27d306cc8be53e7913621ea9f2c73b0e7a09d41bb53e38ca2170a9f0c5630b194f7e454878f00a54f7624893ada75a014a9edc6c90c6e164c16e81d70b4e1d0c9ecc879116223029ebc14d00e54f561388204a7a74f0c9e08728a7a3214c3d6c8b70f594f3e2958072a783055c9e0489f917e227c35053cd863a01ca28ec51d022e215642a87a791721e9a28ec3df0a391e663cc878ca797129c03953c9808e012418353c78da2228645888a10d41215e4548856a65b1bac3288477076e1da499685c2909f1bbc269884f0b851e6645c8798a78b0ddc17f53c382b24f060728072a77f0d6417f53bd808e012418153bb87ee1c929dcc0e700e54ede9d58f36a76b296c52c8072a76714743c8c0530f222162249c05309264eb69d6878ea763124c9d7c857275b22a441e53ab8e7a0d523e7c8a90f9d4ea65478a9300e54e9e06e8072a74b49641c153a382b601ca0bbc73d02eb05dc00e8174a72315441e4852309ea052c2c752cba4c21b2c9654541865a33242a0534d860e0bfc07e814d02654c8e0da915aa61b18fc3a352ad855e0ab499a4cd58e7619b49a64cc9900e205c4334cb98e761be4332877290bb4ab442e47678e6a1d9a3c0ccd519821cd49c88c850f02335c66486350e8e22ec465885d261a10146518557197212c4991530da61a3302936d26d0ee54e86458884ca7234e4466ac64519a920ee439883aa73f056c11580e900e54b1639b816525894e6e40b8806a7234e445ce48879136221a9c8d39b119622ec9c853138c2e4c4c401539ba73633029cec28904cd4e6e3fe82350c3a186492e939b06b2335c37e8772a7370dac92e476786be1d9a9ccc3c90ba14e5e46487fd0ec71ccc3b1869906514e56436856ca7274abc45d52c38e6e0d740b593170656185496153918e6e18d43a3538f8e6e05ac29e531786ba4972984c8bf10d91e262ca93168f034c2442f8781119a21743c488bb19a233541b29284a71b1bac3288760a70f036c05c5383850e0e1a9b7c3bb0b854d1e0de917aa65721c49954cd199a22bea984c733261133461b28b9d268e3304322873302c63344466878110be4e1a9a3c1ad06ca4e0c60581bd250d4c7e115832299a34e0c6058663047e1ccc664873d263e15449a3849d1972)) (q (ReplayFast.packedGroup 6 0x508222fc45f284b0e541e654238d4e1ab43925421810e02e2a0fc23f06de0a0aa0ec04500920a02980c59b04064c02a0dc7350e6e3492a0cc6d70be61c92a0bc63b03be0942a0ac7350e66390a9ccc6f50cc2166c2f693988e5f1cbca09c04b09e91da632a86eb0ed111ee03992dd008a11ea72bc5930b2a395aa08c4010906116aa07d1f906fe45f28dad03504ba46d290fc31d243d16d636b92950b69503632c865118e51cbe37a84f509ee0e5c1e6472d8e5a1a8c397540ba79e1642a04c15903850e6e1f683f307354f3e29493cea80f053c0a68728a80b149c27c54038cc211eaa00c661081611e2910d3c9004603f41028306a43f0c6c03950a5a14a060c7e550a18dee17f418d8726a13b42847ec8455213942fe819922108aa487a804d009217e066488153ffa216430c0cc900ea7ef005c00c8172a257425c89581811f794fbe0d681b316d94dfe33084970d094c26330849f0d09126e33085fb093619fa83ac73120e94aee92b8874a33f0da48cf48bda61222f28cfc65923331cc48cc5193850e1a223fed37f0ff941ce2c988750fea169c15c85d706121c9a837c6c9119318dc3a1c7310e851d062cd930081631bc42ed40ad8e8200ec9f680ad202e268a056c0ad0e6218dc36487431176232c80b88c9232602c48378741132a0d441af91ff0dee41ca8c9c0b10e824edc80b866313661bc49a5506fa02e1bdc05693b701621d047fc9193047e1cc401d93ed13461b2431b87431176232c4649073054e41ba839c35926aa269c2cd9072a327405c4d94ff98de233523a0c2b10e823fe48c4c3511e691d0605682b101624edc7fc83510cc600ec9f686f726961d048c48a8f13960d7c8ff5189807246248c991ff03be0d7c49e51478ff21f8644d87e08e831b3401d93ed06b241cc8a386cd007218dc8c487412326077c4ad518980724fbc4b25147951e4fdc4aa50738cc617b42e9827125f93fe60588f25847e0ac49db9072934300d401d84a108a102c6056803b27da4edc8a380b11e4a1ab42cd806100be003c02a9017134625a44ca919f0c6e1b241ad89b326f602dc4d08ff903813c9605686cd0162451c356859b00764fb4030805f276e3c944c0896d130618dc8c4899126f6176c1ac92bb038225fc9f9c1b31de54aee2aa897b12e605ac20292d29e4b451c05882b106a2188c02f80370076018c7928ea725760a5c3408f0d0e460a2479484bf1291497e20292608163451c356859b015a4edc058925ea72f06b47508e7103023b3292fc03b27da405c92f89a312d2269c4d986370d924e5a95dc03700723a9c77c82b71e4102c605686cd228e1ab42cd803b27da4edc92f80b125760d8c4c089830c6e41f295dc0391e0200dc75a82b71e463cd402f800f00aa3cec19b82eb016e3b6476581991d3d02c649880b1035a3bca8a3c0ad276e4aec8a3519fa2821cc44d18969132a18dc3648659233d451e02f8063202e451c4d3829725f9451e8a3901712d20d8c01d93ed134643f636486370e81417e87e905f03023e5a8a3c03b27da1bdc80b89a3136618dc364937b0bb6497c1ac9147016226828a3c65f0dee4dec02a801500ca17b42e985d10cfe4fcc23183ca9343003c02f8055016e25a4398801300c608147fc89a103661d0c80988bd117e20348a3825d070d3fe64d389950022003c02a801500ca154c2aa899f02f60f3c4ce899902d602bc1dd8ff8a7fb198424e847aa7f749641c247458e621d1293cc23924f14fe683881811f454c062f686f327e14aee05886f7015a1b3401d93ed00be018c9db92bb13024c045478363052e255497e93f78c7e1d0454053eb83e60a1c1325313835a41c47d18181221d4c06398803700724dec2ed925f06b2272c11c829b06521ff440388cb102e202c433930114e606cc8388385056e4512980c06100be018c03285530aaa4ed45218a0702d64c0295dc6f7015a1b34158805f00c64edc31b829725fa4aec1a893eb0c6e164c01c931327df077c8c953138026003c123873112ca24f449b895b0cbe08e414d835b0caa18cc19483ff26254aee02f8063052e18dc366925f25764fae9f581df27dd4fd6330849d0d094fbe01c9145230e0a241be874113054fae366893712b64e5e1b18740a5fb17b4968c65d0d014aee02f8063052e00e44c889650512077c8c3525f86e2176a918c4b10a75467e11c91998e86465697e93969073226c41c51898e8245061b1835f12d941f61b28740a0ef06cc8af4f899f123e640c090fe9f1305f40c18f88a0eb4b443fe4799918e20541c1451d897e1472056c0ad00764fb454589630d4e00e43cc89af03be0d5c77c4f7383be3dca833c29b057121ee2c080fa815b02c405647e785721e3e43d889b0ff102b63c787e70cc602b42f68a9b00764fb4545805f001e01549db9067050e1a1483a823f06de18cc1418461017141d601c90750f320d448c950758db21c7c1a8914106fe4622833c9630c76175c2c990670f3226bc36885a710f222c43ef8251046208d44e89073854e0dbc837c3570685419e37b863b0bae164c35586bf0e3e169c43a8879119622c444087df04a2183c11a89d119aa0dbc55882ff0dd607cc2e2500186aa0b7a7b9c6d10b2618ec14482330b4e0944426c87911621f7a3f3c78f0fce21347b947e780be003c02a8039016e1f9c800502d935e) (q (ReplayFast.packedGroup 6 0x63487451739992511a8b7d17322de115480954b1897e42a2a57d3370a7152b61d4880900a552ae28184d2a953192436d8754a94f212c45545f990f2175c38745b58bf216d244fc73306d60a6c98e889f119951f6324947ca94b0e9ca0254a3810602daa50c6d5287a0fec394549fa6e622b2a4ec15b0a6d526e36185d90e215266280939591724e52444c4050962220c44493371076214429f845d0332135aa4bc4b10a064984a4ac4d327422182a49c153023d524611f8342a91f517c29e480786d6201ca23548d82c64422a45c083017d52262ec936f8c724dbaa02d4052531521e466933725315216965924ca90718fc3a15473835e058ca3948b9a66e4dcc45c54818db20b6a3d6c12b0f5a1dfaa3fc1b30ad951f636d92a2a8f7100422e54798c9a1d52a3bc083017151d62c0872ca8e714eca38c85d0ad951be2d284c128db212443e546b8a8e1d52a34c63d0e85519e97f8744a8cb06b48bb545d84725172a31c6c128c318f4a27945fa5fe1d0aa2ec74328b74e4c196545981ba02f2a2bc64d0ead51563359376a8a7142c2b4545181ce06eaa27c4b1289b100c29c544b8cd615543b85449a02606547f7543f844a07c2a1ec6d50e4d509e2028538a80b13044228860a7c71b149edc50b0e1d4f56201853ca783175c2d2536f874e16929a6c23906614d2e378932d8cd61dc298ac0db01794c36119888aa59747e4386924682530e3c1e74127824e04a43bd877ea58b140c387529988064982839c6d120e54a4e399932ca51b010ca1f409b805a026a93cc73127b5150639b8540a4db1cc4946525b846a5102918c045287948861559220909f165442748cb88064b1245fd3c9269922e639892ca813b00d404e48b78e66496a2dac5990b6922c6377936e915f1cec93648a98cb24c52234c04b08d11e0e3208782914f1cdc94948a58b2a509a3b4c7330ed1228e39d934a86171cf4185489d8e6e49e244dc59527c5226602493d4912f08ac9e048958e6648c2449c6f52809220639b929890ef1cc498645c78b2a171a196c737065916962c985a4822b00bc08a45c38b2a170a0f1c03103c5078601881e0875300cc1d443ab80660eaa04bc02d012d02660168098825700fc09541f7808207da0fac04103e90466017811883f301040fc4117805e045a1dfc043077d0f0602183c0877b010c1de47658e661d922e2c5950b891f7645f87dc8f6722fc3d94843917e210a439c8bf10ed1f2646587c88f27232c3c9484b9196220241fc8cb10951ef646587bc903f226440f479d91321e7240ec899107d0036454800c902f22a440e47d791521f5a3d4c8a90f511f9640b87e48f8b205c3e247bb902e1eea428c87310a121264398848906321cc41847c390e61f0a3dcc8730f71222e44d8892839b22c40e64879916222ba3fbc8b10fed21164588844904322c443c480990122082414c809105121a6434888a8fe321a43f847d990d21f623e8c8690fa10a8645c82a08efb22e43be481b9172206a3bdc8b70ef51f4e45b87d28d43229c3504891914a1a823f9c8a30d411f2644e86a08c2f225c30b47c7912a185a3cac8910c2d0a863f982a0839b1f240e647938f8e0732029c79500a51e363c980528f171e34029477f8f16014a006c77f00191df63be800c900f201c40b88d52639511e1b5816b06561a7c399832d0c2a1a64307931d10bf233445f885f0a7d4d96399936486531cdc19443318e6e0cc2195c73706550cbe39b832e8e8f1cc43a352658e62499229ec7350a7914e639a85388a771cd429d453f8e6a14fa2d3c5930b4d16a62c985a88b57164c2d552c18c824b02a12c04b2849117e025845ea8430114a10439b8b3a0e6a058c73b0161176e39d85daa70f01149c353f18b364fc2a00c49728014dfe323937e9343191c4d053b78e724eda985c73b26154dee39d937a8eef19b43bb53778e764dda97ac04725e9511607092d6a69316649a452f980964be2992c73926494bde39e92f6a5d7087497552e1806e4b8208dc0370235510e03e92d6840b012410243cf80960f3a1e9c04b07a50f3602583cc8797012c1e543d180960f423bac73b0ee91dce39d87728ee31cec3b847798e761de2927c73b249d07ae01c81ea86971cf41a547598e721d62050c035014107562cf81d4824300dc090411d806e047205dc045017502fe02280be8bab166c2ea52b9806e4ae2099c047026502f602280bc816f011405b40b9808a02e204fc035013d028e01a80a2823f00dc08f4123806e048a2dbc5990b6d174e2cd85d28ba3166c2e841e9807207a20f8c03903e107b601c81ec83df00e40f743af80760eba1d6c03b07590ece01d83b2876300ec1d843b580760ed21a1c73d06850d1639e8344868f1cf41a343498e7a0d22945c731251516e62cc85b88b7716642dd475d8e721d723adc7390eb51d5e39c87568eab1ce43aa4461808a1182a0dc731283550563989414a7db190c9f6534580924d12447c88f0c2d51060b592cf24b91dee3bd800ca87f0f5c9ee543d816e0214a1dc0870c6550e602981150f4e1e32a1bc3cf0b3a0e5c35e542f8d7a041ca1754358c56091412186bd286712d425b8028a863457c9068567242550be315942e8a3b0504019851ca85f18a40469328a85b457c8f4837f238950ae1cc84152853007425c54278ca21712230c0dd08c2) (ReplayFast.packedGroup 6 0x1cec37e9624aceb2b7c3678ad6ace70d7c3b25671846a0ca2b37c6cb15ad59b62858ad6acd706b41b29297263959a615292a705b2054c08e55ffabfe233ab33c5a70e22599643988aca8a30564a285663a4ae4c72b30c1250601597e09292f2acbb1bdc18c92f2acb7055429755478e7a551ab2bd657029e04cc26d82f52ca959662fe80ad00e5595e07f81012cab1c7438b86bc825b008c00e812d2bcd4ba61e783cb25d2571ab29c10101fe1af2b28c07b01ae4b5ab27c66904fd593606c81b888a31864312844a8893114430f8448888b11142198632ac970ab41218348ac93054408e52e587620eb432592e4ac8f032c016803f01da1e2c3d39640ac8b1884318844cac8719dc3388632ac83060c08b563f8c8617fab1ec57f0d0920a636f85ba8f5f20a43d7563b808600fc87747f18cca1de2148c78d0fe20a42b1cd62d27d11e861d488090f4158de0368534ac6b019c29a563380e201b4297563187de0f42b17c6190c4a1132b16c565037958ae957962990160e12b13c0f5023910f61519604885b1c0433482030ba50c16216843d0c650bf618286b105f91fce44387f28207040c35e562585461af2b11c0f70239588617882e70d790bde17b86bcac3f16cc1d8561d81de060408b561b80fa027ab0cc08902e5585e03d80d701711d8e92b92af0ec55856406880b24fe495c3b156138d721ab418156118e6e583c445880311a21d8ab07c6950d3a583698e960ba5020ca2b04c22503d9581e11381eaac0b1bdc17f560381ca4b52b00c1c703c607dc2d085bd0bfd57fe43c8710abfb12c42568de2abf71ba428284d2abf3180498e47dd8fba0e0aafbd3d90b4957d634c8328abe7054c1658322a7cb036c13a93e5246157c63e8878cabdf06b45b755ed84ea02daaf5c1b516ed57a672885d91c91579ea1984f6a97b1b34a5e55e58472099aaf1c07b016d04a61f48128abc31bac9aa949b10f2233aaefc27501b60a5aaeec6370c7e2f62aedc03b006a112a3ffc36704724b243ff832cabb30edc26b52a18e7a0a9c95055d782aa048aaeac6ab0691574e04a818aab5f0a9cad755d186ca4d92ae7c7ef0e89573606f80a2ab97036405e55c98cce08042ea55c78cce18caae2c07d02e5570e0418172ab83196498e55bf8332401aadec6dd069a0a943ab862106911f763ee880cab771e142b655b986e608fc66a86b1069556de3608744ab6b1b2ca41557d854e0dc4abe957eab6714042b655498c725522ad8c29b065556be1b795ad847e0d2aad5c403084d568e9a895a2a7a34f4428c55a9a6d61ec2ad3c6e50ec9569608284b9004205ca457c373115d568e42c8518ab431b54392559fa86a0d0aaacc6f72ab156763768764ab37080c183551782c606b4a8b558782d6561aaccc3652509565e1aa90feab2b22e494288cd10ca4da43069260ab2703f40995221a442081400f8172ab231a5c3068538ab1f0d849af558d86c208cca90548186325202942c8d3118a4a12ac5c68b0e85562611c9316ab0f0d74a8c5585837a560e0ba910eab0319acabfc6fd06e21dcaabec6270695545e1b09516aaf70d343ab54c989fe5322aacc6d92ab155e637b9558aadb219c432939b11a655b2abbc067023955d633386ff07921742ab9c1df0da2169aab8c36d0ec955be0b5956d86d64da4ab5c7650c1e1a64198556986da559e32c9368a9030a8ca4055658d961d12ab1c6dd0ead228e37e866d1145558636a8728aabf1b9c450555d85520812aadc3670472229aaacc3190e51555e3038742aaab1b7c35e555381fa0c02aa8c1df0571553e0b1954d895e14eaaa5c66d06e61de2aa4c3a70b55551e152943525ed5516202865b08b9550e19d86bcaa7f54fc8b35541a2ce443c19b915eaa7f0cdc8875513aa26068aa9ed3570c6554ee3c38616aa731d0c3f78764aa6f50d41a45535892a102ca6dc66729b554ce3088538aa6301ec014552f8d9a1d0aa96d2cf288d54ae28184d4aa53140c260552790e21d92986c65b261954960b583310c2a4e3aa91c6cd0e895486057865b04cd438e0c6819121c5547e3e488baaa3b332429e551b880a02bc32d845aaa334b3c1955517880a02bc29e9515834a544e3e28866aa23192c0f548af8cda08fc457550f82b214dc03581c0aa1b185429f550b85120e0aa84d2ff0a79541e3c288b4aa0b0a9416d5503a2ba45948869501866e05d2a55c4ad295553fe365946925fe4a62a7ec34d0eb953ee3378632a9f312b426054f78eca4a3e947856ca5070dac94154f5854a1af2a79c74529e322f42b642b3908a21e445084c505661c4aa77c3e504364eb69d6848ea9db0d943b254eb90ca234c3b254e98dca1b04a6a54e7810a02faa72c07f25ad538e25794cca9c3055c03954df918a53763dc8186a9b70f2423a54d987260eb2a6bc6f90cca1dc2a6ad2710a72181430694d38e861fbc3b054cd8d9622e49388539119a5332a68c5050ad9533e92b8539299b18343b054cb837a459aa64c5d70e49531e1d386390d9e12b4260884710824f9c41f85a509a653162eb83b70ba1530e432853aa98347c426890d8a97f1fbc3a141d183a207a2a5ec11309921d0ca5dc849118952e60c684d4a92f1d0c9c9832aa8bb0584a2e5025815e40922fcc6c10dd2525c2819261076e21842fc85d0a96f1b0c2588503294952d62a19478a967)))) (q (q (ReplayFast.packedGroup 6 0x533456c4ab581ca5022474c4b10a7d11ee32f935a836f2ad456e8adf15aa127433081b715ca55e4473873d294e2b4c9ed863d11d22b849c89575079217bc2f8940301b211eaa53c6610c8e50049bf80db1eca48c2474c8e915ce06dcb458ae4a7b715342c64adf91d22b9c56f8ae10dd606dcb5a4adf956a2b744748ae7036e2b9456d933f26762b4c31a863709425a6456f53599176495cae84acf8816125ca6d4ab591d22b9c0db8ae5156a2b8c56b8acf11764dac92b938d15c24e64b558ad4956b23a457381b715ca2ad49b994a6959f5a6c3a54ab58dca59bc45688cd0ec24e3432b8ae115aa55d456b85d727b523a6abc865f0df64d620dbd5792d4a1914abc81b715c61bd436a8757069a4f04570938d119e21143fb8ab52d0223a456b4ab5959e2ad42f9968315be55ee0ef91a491d32b3c55a966f23f223a49f685f328320e74b5084ff09821a7c15c48e9959e2ad456f81df234a22ce11381f0836f191437281b7159e55ec18788e90d461b6c3a888b291d306dc567830f0dca1d3c56e88e915c25b549c648e9836e2b3c18786e50e9e2b742cd8adb2542571c56b88610a1621e4474557b8dca1c143a786452af255ec9c6876115c2195c56a95750bde1d5c1e486ff0d525aec27e814f0a6d55ee4678879036e2b3c372874f15ba0c3cb3641b78e9e2b74322834d0dba1d7456b850b2af606dc20b8546aaf7239c475938d2b4e2b841ac86ff2a8d06de372874f15ba59bc46788d310f21e14474870f0ada0dec0db5579ad862b9cb6b957915c65604b4f8ae50c8a55eab4fd6c315ce55e45718ad70dca5adaac0c6e50dba5ad2abcc73d11d6239cac08ad92dae0a9436c96cf15c25b0c5739579069a5a7c57256d981d219fab67c6f52d9d55e639e82a50dea1b64a1a83492af252042939622adaf2b3cb618ae72b022b64b37873d2dae2b8c37a96d915be2ad40ef863b2dba2b9432286d527822b849c688d124ae4f9c83985a70532175c39290a109be07c478053c18e824bf4b6d821f27815b7631d81df0dea59bc94588c3118222ec9f387f724ae169c9c685d715c219749cc85d115aa137432b872d29a60c2434c82b8adb719742f6867eadb31bd42cc86d72832136495056d7ad862b9c37296d72d6b5ad457256d78e9e2b74b618ae70dca0c3cb6896d5919e21e4b36d66d11d15b4e92b96d186ca569ab67c59b0cba17b427585d0ad9b142c9ca56cb8c8a558e1a69562ad9322ac38956c78dee0c02344c6ed09625352343c6890c321a1aac0d5810e9e2b9456d94cd89625b0c57386ed29995b1632384a10cfd22c62ca88b0ab0313342ad95810ab95b0e32f957ead832b94a53d66f294d5afe3a192ff284d51562ab9454ad7b4bfc29c56bb87921bfc27954cda99a2b5ab5cc6f725215adea718adaad6b2b6ca718ad6ad670d949b456b18e265abe45596ada4ae53b2ae3c6ff11ce23ac39e84ab0d765134a1a8ad30c9a571a973c59b25cd571e2cd94270a722b541ff95c6a96348d4a589246ad57497c56d56a982d644f2948c73d25215a9e92b938cad3f5a2cb4dc63f15695a3e10282fead030c24b40568bacde41f2b33c63b061e077cb3354d1844a0a5aa53d483156923a6b37871291cb1d3c57241b78dca1d3c56e966f11d2239456b8adb0a1612bcad388cf119a234c4228879266e1e142608713284e514c2b683e106260c440db93aca64b06cca6851938e1e529c2e148b5acf222d23a7d1930db62b7c56b874f264a2b4c1d386390dba2b3cb378adb2d1e5a2c2d55691a6d64a62b47c1df15691d3e8c986d515c65a443a787510db61b7456786a3061e22ce56f8ab503be18ecb3788e72d1e22cc9f385a70bae176457091a325d64fc2b47d66f0e22526c2eb8ae127e219740fd86810cfe4f060748296a6174c743078328897b1fdc43c88a1057612f43895275861e419a8c9c6452d3e175c11b8ad5296a2b4c3aa8adb08062b5c25793c115c65a6c93a8ad1156a190411a930b23262b7c2ec8ae129ae2b9c32b9610a327100c25792a30b6e0e740eb91932d1d5a969bb8ae6a6170d641af930b15cd464e320882f0fc21084128847f23255a8e210847f0cfd49d63228757069a49d455a56a183ae077c2db8adea4eb2b4c2018ad7095e49d4965c8610a7149d65698641159e175c56b966f1042211496592a315be0e9c93a52cb95ae12bc571966f073a130427f850315b21c0cb46806f00e20c8c965569b8aea14e433f88650cba197c469969b15c15a7ea5a8ad30c8a2b6c2018ad7095e1d5c9e08ae32d2259bc29c886110ce21e49cd969f15a20d34567830f0e215a7e55a969d846a4c5ab4dd38d15cd5a662f496978cba19fab4ac6fd26f54dde32f9376ad231b9cb488ae0ad2722343ed56918dd21b9456c8ae70aa6535ab47c8630a7150162aa94d6a78352d45698ad727820e741d393ed15bd4f06a5a8ad32782190455a53c195b62b5ca5a8ad3080612bcb378539280a218c27f93e70dee59bca0c872527822b7a9a5c55526955a36a6c83ad071e13cab45c403095e21d4b44d36b0a715a1e9f38862ad0b16942108831906221f294ac3b507ea4a52b41c22903e159d61fa83b4acdf59d435f966f15ca192495f8ad70d8a1b4c5718acf0be616dc16496818dee50f2b3fd42710ca23143a3567da5fe14eab3dc16b221d59e60d995baacef) (q (ReplayFast.packedGroup 6 0x1a5cbedc80510ca14fa93ac6c724e95cae0a0972aafb34e6c4638744afaf1bc49bd57d5a55e0ca2be9c1650a795f46b138302abff0dc40584769aed61742301c1ad070910be2178def0cbe2f2c31d8de70c7e37b46ed92bf11463114301957f1a09180e5a08bcb0c76379c2cc863f1bda1ce43028607064a05941ad834f065a2014432853f09561bf4aaa442f8c6a2f2c3208d590c76379c31f8ded0db652a421a8de91682376c95f85990e721804be88d05069a32ac3018d9b0dd61da46228663047e18cc215842f0cfe4fb42eb8deb0d8e0c3caff8760886b17a4b4c843525451da61b182890c0e1da446887ed2a41180e5e586411ab218ec6f3863f1bda376c5a097d11a0a166439c86030c6a19849bf849708165ea433f9699047e175c2fb8de9188a0a5c1b180db25255f46302860706be0594a8e832caf9f0d64be6c6fd0ee55f2e955931caf931804303960caf8f10ec34257c587f614da9c5c1bf04064e2a9d1c22b27455f0e11281e8903f04ec1c684d10756207c28c4ec982a63b22bbdc3ad2ef60ec2be0c0e301451d76326875c9d933b24ba757bfa8ee5ef633794a2af7701c40358663052d50ee36b85b684fb090413e943aaf7317341e657b781ba119ca3b57b58cc21a0c40bc61f08f10ea63378476800700cc40b93df00060ea2bd9c0e128855ec606d94a2af5f038c21d961aaf5b09ec319561f83d6009cb0f57ab87220eb221bc03b01c610dc039801b075d4af611692bc8113022c0448632af53198420597a78c8e18cabd2c63d080610829dcc14b27715e8e37d85daa9eb1cf4a7a57a18c8e102ca00979f84ee5e7606d9230af37100421057998daa52d2bcbc6a90d5e1ca2bcac3eb07995e4e0a881b8ac6b01acb1a46938d2a1a4c30b57918bd610b2a66c64929995e3e0578fed2082134481e578d91865e2e9f385aaaf0f5e1c0d2578981b251dabc3c7c311a55e163558300a47f037ca21523ba08248fc22a923aaf0719742e8578187761764427577fa6a2216428d577d875a5dac1c8847482070414081577b8c9616da0e3c1c703e95de61fb8072aeef0fb4039485588de585a08bc11710aa1462b88c57703791ebe0719710837716040dd412b82561ebc1e05775803a4b5abb9c15b2ead5d9e0c09766aee30fd41d8576f87de0f3a97ac15b0e460fec2994825a5ea2092bb6c0df25ad55561519554aed70e3c1f483acaed3033c20e8098aecf01dc04c57658df6155c3bc5763845e01cabb0c5f30c861a02bafd65302655d761f683caaeb703d4099575985da0b8c35e5757845e0c8abaac0f72e495d4e008801900e55d46007801700e54bc6978811cae9f03e408e574d80ce01ac29b574b823e4bc697880f8859f08bc2ff42c3823e0b0c16786bcae930b2c970574780fe0204319574589c25d02b0fc3f52c3d4f6e10e93daabc700bcaf15743805e05041f195e2ae83053cac9573f806a037c039573d87aa0e341de83a9103620923bcc66b0ef15cee1ad889cae731b043a157378aae552ab9ac35f046a1d8ab99c39307655cc6321823688d711ac238863284ef09bc13b863284af03bc15b8114849f093c30382568b6315dc0dd42e18b620b82b97c14f09c204cab96c7d903ed07b603580690762009c0f6572b822e215428b572989ce0404099572788da5082b92c15502394ace03592b283c708240e381e2ae4711bca3b52bd81d24af2b90c273040a007c05d4ec9859e5ad2441c4d11d9121ce4398882ae3f0c64b5a571d81064ca2b8dc0c51d3159be18c966eae333a840a08eeaae2f051409e8eacabc74d443d581169da3035caf14e799da205fc73c56098b32167cb045715823a0b6ab89c0d5018e3a62b13c1492c4d1fee0a881c2862b4d443fd8314ae2310ec04f570f86920ddab86cea702fa3b42b85c1532c455c2606580d31d015c1e73c81831d4d5c1600b8057013d3a4e020803d1d255c0e03d80baad9f0fb4b67570182fa03bc28e56ff80d2019c19156fd80de01c419156fb8b061d52b7cc14b03715bde0a88122adeb0cac0c287b910095bce07b8120ade315cc7b256ef87e25b52b76c5990b3608bc2ff806f064559be2cc859f2cdd5bae95787f4add3168c7724ec1808600fc76056e7829a118e35686b70b36167427c84f708c60f32b72cf590e1a3c8ab71c3fb0bfd5436a86832ea8df18e41d3946eadc33cfc25f8f58adbf3b9425f8eeaadbb119cb0b56d7896214eab6ac5990b3a0ec2434c8690f195b3e2cd859d09ba0f3a477c1b51de523b647688ef00e523ae47388eb00e55ade7ac8f510ace3bca9dec6ad0d724ef2ae3c0372b8d5ad60a98122ad57233493f832aad4b3a140c18eaead4316642ce83f307615a7e1748726ad3717ec33f53bb8d5a1a9c1fc93baad171f4c3bf566f844e07b2770cee11db60adc750566d9de63c8c1bf8f1c9eab3d1c7aa84d11d8957ee0b18d1cab8f03dc03e9328ab03219c9cd832aaaf3101429e54cd8db61d72982d305070d4f46191870527a204aa3c8c7910a2d0a0e30c86210505529e1c783b0903f207c42c44f189d213c435e52f58f4e045217bd2f505ed4f6e0e781e8a72312c4afd5363854e1c04180535b855a090c1a151c38b7608a49514ae182aa046a56fcfb72322092c8e14ad381c203a422546758cf619d431941b7aaf206dc572874f26c62b720dbcadb036e) (ReplayFast.packedGroup 6 0x5242c7dc6650ba163e6a3f816b10da4cdcaa652b1a5625e6ac7bc35b061e58acb9d5859846a0d74c2c58f5807600e42dd5821b042614ac79c6fb09e52176a3f885d2531529625794a4a93b5bf4a4e58f182c26242c30c4ad30c154ae256952ab1af0254c6b58ef883a3ed2c36c63f29060a24119986d118563b609884b7020d557e2f4842ca53f1654aaf45b7a53e16dac60c503258a630426058eb8bb2363a383c8450d961cc42c9936f074e228438384c0b1d31ad435b97a8b1cf1c0ca1a58e5aca211dac71c6a70b32581ac70c14d263d637e119828930856376ba380a0b0cf22ec9b59833095e230442288c3105e619cad558dba5fe41bac6cc16131af06b40c358d582266292c69c6130d3a0ca2c68c16b02c22d92395c6f70db20c6439558cf86960d1c1528356b19b452c8de5553aaa605cac65c6d7238563260d68accb18f458c19b915ab18b0e9cbcd58c3822626cac60c5d7073a4a8ac5fc6f30ba109a6020803d04d162f6200888ab1771b2cc5a8744b173196c44558b78e8662d696188bab16705f426258b18092012c2ea58af80e20812c56c8c10e8962ae0af95aeb1530d84a90514ba296471ac53c1ad16c162960d681630309628e1b08382839f073c10258a186f20dfc8b1589f81de0452c4ec02f00661322c4cc1613131626e0b5954cb0cb1654c32589986ba56c2c4bc0f902415fee15497fab12b05acc198cc92b61624ea3685aab08b2034c22514b86f6452ac48c35b04720cb29f5c70127d5623e31d85a4b11b08d4c21809511020df40c3588b906256aac42c35b04726212c44c4c110922242c43c5950ca6222ac42c16530ea620e664832cb0af08e41ad9856a58b1b149625881846a09448a39274b0ff0d64bff587d8a7e61ee30a832cb0331b14c0c5529895a54a2961d36b255e4b0ac3cc3b1089161de10182feb0eb0594c1958738e02080c181550da6d64abca8658718f760612962c6e9258961be1ac8382b0db1f84129586b82c661aa176c2ed1d9161aec1995a9031161a63dc87e2b0cf060426458658dde2282c31c1f306120bfa3cac8210f29174e33286f90ba5618628184c4897b1b1425e585f87e60eb2444c3bb111222c23bcc5550ef1420e2059082af5b102cbd69082b0bb19b41ba924eb0af0584c2b585b82c205ac5b15859895e05ac2018540b0a720a4c2985b6b0af0cb4957880b308d61561c99852aa571ba4a95585387ea0eb2c28c40b0899613e081817ab09b1ecc406584baed616e2c24d6ff25bd611e1b09845835a0e1ac21c0950c82094ac20c06d00ce0a5a963c4af080a14fc43387c520cb06b49634f9b835a440483281811f3560fe8458fb50306456ac1ec5031c4d60eea90954d266e1fa2c1cc22b052d60de86f81932051420e24a84788887420c88981811f5910c621884430c6556b61b995acb06b01f422558298d9e0e9cc149833895e60b2c18c163035a4142830c1ad20c160be0d68b76b05b100c29f582bae8e027ac14d6870b55609e07080a2b04b1864312844687230e441d950dda04e456c0c990dcb047044c844582183ca00a293bc36f24ed601e8e1980707594cc60109330b03f0094090581d87fe18cac0dc06b00de06e2c0cc6e90a061c4ac0bc155023d0f1e02583c7005108861108204b02b038ca215813ac4e0b72c08c14f0265603e07281b8ac9f080cb27559b8e02566a0ffc66903fe0754b4185d2b01b040c0b9580b895e14fac04c27f270e0a12156c2ad2fc60d2ac03d1c300e20fd4c035349a6920812c03c1e90b6d470e2dd91c303d1601637286ed1ba94dd61b29374b007191c330840b280211d4b2894a708955c5620586472802594422646178806185c445939b10c6232aa57d327096252bc466566980fa02823aec5430eb9581e152966901ee4a9cb0382daacd30a94b3481eb00da089cb8a53eb8cba1a0c9f593f0b003053409957ff84061c0421682ff0bae0c2438857fd8cb60a24119953aaff708f40fe81d4aff30a1c34357f78c6e1b242d355f98dca1b04406880b26e6495cafc8742afeb08040ea57f388065424837532b82c64caaa9dc4052a765482bf8d7e32c955fbe32285db0d461d5abf6c1df2ce25bac93a57eb851208cca0b527b8c72164c0ef8233111a1f6c93d57e9aafe189c94457e78de21dcabeac8bb0c1e5f52beec16b26d21d94307860d2fb95e1e32c80af2f0e4c72bf2c2a706915f8e00f802302e5523e201948eafc318e431d8bae9f4b02547d254bfa97e4c729e5c4a527955c86a979393113959c614d9670ac030824b004127807e049ab2cc5fb2cb154de39e9536ab3f1cf4acf52938b2a4a4a934c73324d1045e0a081168587054c16156678da2599aa1ac73d286950de0259436886b192c21a481f87b2207aa7cc6cb29f104b6030812cac8f04e4b23560f8c12583aa52c6cf294910de1f88436a773011c9dc4257827e095aaaac5992aa9590606d9720a93704f4b2045978dce526a0e6c59703991e4e2cb8792afbf119ca2c57b987de5ee2badc1492eb55cde37d9736887b0c6421e48b18ca622c2b4cc6432d31572638095c8ae0708940f548a58dd6229244dc6eb1135226610f889895a306dc568562382a2588aa53c3e9294d035e06b97028fe31be43f8445f87d6117a97cc3e925f14bae01c92eaa4d316549349354a5130dc494457dd865a))) (q (ReplayFast.packedGroup 6 0x17228cfc2350c7e467aca6d4c510c12246a6288c08e170a6c362886110ce219442287f72736131415d832f0e16184c44854c58dd2140c25693a110f2134ca6292c4b2974bfcaa65641843e5902ca4c3672e41651e06c80b8b2870d7c93e593fa426486438691e8b12b5f04c138684b0431bec35e565f8c361d52af4c6450ea9563618786e5116d54ce3208bb4a3cb63d4c1042c5858a1af27afd2570fb535ce01c803705bd2ed632b84012c212e2e36e962487872e2c3728bb518b20f0c5da8b8b0dca64f458f4c59a90e53b25dacb8b0dca3d7c1e18be1176a32f418788b718b2151c65e8be11ae62d6c04a81132b5e5bccb348f7a976b2ed47af83c319230d34a994bb5976a2e2c3728c91327a2db2648cbb5095e53a45c54bb5976a0f0c2a28f5f0d8a38b4a3488c30fc22d6c5f0809531be3f3462c96692b5d2ed6c4a8b8b976a3d7c6488b8b1c5e47941a68b6f19962fc404a811330d547965da8b8b1c5e1b14729946911764dacc19816316dd3856144958c8ed319743b44c91992264fc70a83c30a8e332c18783c30e0a4792648ce150dba57a25dad94307863614ca38c9106b20f0c6b98f5f0d8a0d345da8d832906230445d936b095e1bf492f8d4d2eca597c6b359478786651c6c24c9199220c3c2a3992b163d651e1e18f5f0a8e2c7c1b881bd035a458aca1c3c31b0a64febf48f5eaa671b74a995333a6664a623e5c5e92ae91da62f4876925450a7e3228756853b0a7c14e877b0f960782ab6c16b2ada14eac4ac3c30dca360ca718d72a99b0d74c4a51e59b0a53348f28e492dfa0e9c1da9200a8d71b74a3556a38c720e9c201865f0c8a4a6443193e7105e5a8c9b75901acea0ed4c33c3f10cfd5a8e2eb96a2ad53219494c55e9878654ce2a38758a4230e9cc334e4fa14e491425f92329c2b0f0c2a292149c23228499b95328d431ccc3504e05a9d6225265ad5e91c9d314638093f087870f0c3628e053286314428181bd0dca1c1429683650eca233c43c9819061e519457a4c518dca32d45a7830f06ca06b41c2880f101621e492b871126aa4c742eb8e110cb210b46284e059c2a1c141e1852d1716650c37296a9069a15747028503242138165a7993d1c09639624b98e530a15aa6372993f14a6640270ad6a907860d9470a56a9ad522e2c38283c30a5a38540de99473292140c8bb93ef26ea1b14ae75949837a1cf45a781ad1de6459c8af83352f5138565c587051c295aa6ca186e52d51651e0de86e50d8a15843b2917d119a4fbc9b98744ad535aa4c9f594397161c141e18e158a5a385428181bd28ca2dbac71c5990db64a42c26c2a706de4db49e49328aa8306b4aa05547861e0e121e1d54706ca0f0c3728f5f309a638c18799432b5e057cc99c6e5326653b2ca1d93d036e22dc56158e3b27a2bd2c26ccbd16b60c3c0d692c7870a202c92b95a687873d7c96383c2aa8f3d7c1e18b8b2a8e332c1878b6f022661345b781bd328606b4ad796f320e16136717954716de332c0898b6f035a6294c2683848fbb5fac14487dcaa8f38bc53e8a7f054e1ce438186dd069a50d4a9b92772a8e5f8c634835902be2fc4c71828904665ea4c1d8dc0b28b4aaca1344bd86be1b9439984bcac1f2004ca246a1ac1e1a84450939b328b233c98544bd861e0a6cbec84bd2c1f184cb0757d986be233cad34f5f97163d7c372993f06ba5f62c9fcd1d161664f6a76816332674aacaa657d994a62d6c0b08be111024e6c46a95a69ebf05d40de8d31324a2dba529c16b2ada626a2d7d7d911390f0e5c58a5307861c1438185492d5264cc153993f0a923d747af864726da64f424b866126fe191c33f822d052e01ac02b8ad32daa16baca1c36106ca31a22d7c73d0c8e18cc33f8685286a08b414b86e10b5e2b4a1e1cb8b2d520f0aca0c65906c6573c98e43c38e0a1524c9983c3327f102cc9ec55f24910f0e7af8f5d0c8e4db41e19248a6db198c9b6593ba426480c25f908eb27318fca5f59339a3a34bcc998d30b26f13dc27a84b5079964d61bf91dcaaab087c14b44e5af424dfa1e1c6470e06157c24b866126fe19fcbce822d08ee13941e183c92aaa17fa529ca7d14f2294cc99c6e529c564c639d866d26d964be40a9846b25b140ca32592b822664a68fb96b5214d649e0ba81ad02c6443aa46d17b214e060c7e652c78c9a558a689d45f24bd2e2e9638b8b324e5b0c0de87050a5a344c58581750a0606b4a464b8ba58e64040b5835d11462e2ac80c32502ea06f4382852d16b638140d681610a064422963d4552f460d64c80992711465b0c5858cf51832058c9635927ad8634725c5d54d10ce4e6c440989117151ffe0b087feb203228cc805925835a648e0b0910eb20306f4192817528aa6404257816b221e06b45988add324308e4c88590198b22f84c828b5aad531524192990102ea5aa45ad565f8dd2597ac8fc33d0c655c5624b9714b23b17a4341565f90f24e84281965eb2370d74196565facbe6062c28c647092e6142b2fc3092cbe1352c8cccc92a99645e81890e50326458ac8ac4973227102c2255911880a05ac1ae8540b21f0fc41da4d29874e34a2c86c4af28e5642e1019808b2131eecc52590782c243faa38d47124bd640619281ad320164161449856b2070b6476482deb09f0224c275901837a05d40b0910ab1ff51c4aa658fd86e6) (q (ReplayFast.packedGroup 6 0x142c89c4d2186de0d94bee4d1781b202da636c6dd0dbe37d436c8e5b16ea31b472f8e350dca64f244ad7cb112933e6b3081a298db1b7436f8b751bea1a8ca258dc719f234dc66a8c6d1c6a058caa688670f8a34261b0906499f31b7436f8df5114631b4351944b1b8e4dec11c85531c3638d4256991090d31b5c4344c838be61a1a124c249084d21a632f86f1273d179e43485e6961f675469e94f71a56320ca548b0f1a4205d40b1913f0aee339e0d6910e9907675469e94f71a5634246998c831a765e6436a8ce7074e2c3c69081752532058c432912d11a64a543718d169907342469986cf33aa34f432294f71a5633e469f86e506ca569c46788d510f22054cf887550dba320c18792630e224b1c1c184ff0bae06ac14385910d0212843278d212666339acf8d4f71a5633e469f99d51a7a34242a18ce718b23482a7bc5651a4205d45878163035e06f4887513983660d94a7b4d1799f253b469f4cf99a4233e468b8d09227234ac28084ad33e1678e94c96872a9144e6cea8d3d1a4233e468b8d09161e05d40b1913f227a15cc2a1913919ce140c69d86f10c8a197ccf19419320244b267cccf90aa63484cf68b0e99f334ac690945519f21beccea8d3d1a12497c433881533fa13fc2858d3b0daa1ca418481b32f460d641c259fd9a1267ee92f936b33f321aca3f59f1a8e62c3aceac6350e7e152431a93470c6a67546954c1dab9e4dd231ac6351a7e307468b8d090dda538c69046359a42342460e8d17095a67e467386cb117222b4bd68cf92d7e18d431b8d330942197c33f85d70be64b1469d57ad8aaa5a5260ecc1d335234fa60ed9f919ce348468488b9119a55a460e83652ba2191cb5999f1245233e43278f671eca5eb2cfccd09269e22ec9b592991a4167de1f683ce84ff07f411e827eb3eb0c3c96359f3a6e651a2a2fc63d0d2e1a2ca2f944caec34c84942876510ca1a5ca26539f8c8617ccbb094190b6a19fc9cf8726a58f0d9496359f18aa2154c67c95d11a7d67be0b1817522795d8e1fc9762b3db05d4cf5c163227d67a6824819321f5679e18786c70e21679632b94aeb3c70e741d393ed1a6567860da9176b3bf1bb4ab859dda6e641ba3b0c6e50ec1676e2eb9572b3b315bc1c3847f050e1a12cebc8b91199074e0e98302b3ab06d458759d38c8a191c67559d186ca2c52ce7c0db2f3a198405e59cd8daa1d52ce5d1db210a12fc8e6516ba2d645dc25f9070a3db0df48f659c9a6de0e9cc4552b5812a190495a59c78816125c22359c5814259a41228348b3870074033811eb383125c3309370a9f708fca7d59bf8962509acded7f727b241bacacc1652af116de32199590bd216dacdbc647336d4db6201888aa5030dac9404b8b8e7a4db2156c7391715090e12182ac825b0164096591d8c866472aa4c6cf2a91172637585c8b22b191cc8a536f8d9e4dbabfac2a92fe955ce31d9572a7a304ec9e842b38d8e0aca2e8c5d70bb217447324425880610923f3c63b2ae6077c3f359bb8c8e1a02b32c63b0bb255ccb328596a14b42948bc59b98d464deac7dc6f931f558be250844d089258bc20697712d8966de25086848c27218443388a12736184c197433186b20cc2a3cc6dd28f166d60579042b367197cb6259b18dba52d2cd7c57529ad66b625784ad1c1d5e6ebcd906eb1eb1924c7a4483874e120acd5c5e90b715e6e2ec99aaa5631004958448389065e6a447c401111d66aea4f93e2b353154c9bb59a784720ca2cc7c6ff331d1d6e322875ab34b376c2828dd0871f0e3c1d759a38cc211dacd0c5d727c5647632e991caa7b1984a9e58bd8c7a62f2ccfc8792c1d521ea43931cb28b6514cc6599d8d8618e42d3599b8aa2161abeed3ef29954a06a2392812fb966669cd88d5100a2194258931d0c1a14faccbc0a50501665632293f4b3270594c165991864a0d3acc7c3c909f9663632b931cb3131964cc4598b8c3e189434054dda9ba2012cc4c6571879661e2508686878b17bc37f865d078a1742c44c593074e6222a9ac5512a6966160579032b1831b14c60545b8e8a0584a2d5983815e5512cc0c64323cb1b7c8f2597faf9252facb3c40b32cd391608482d69aff39141d38d7eb2fb19842725075a0ea0ca2cacc65d32b165ee32e94c4878f0f1c2ea5979ab6a65de0b1994ab0c31b14c30551f8b26547c83759758c8a1b6c3b459598c866562cb9c23932ad0abeb798121055e0d12cb8c34d25ee1884ab154898d8a5222cb7c249049a222acb6c659112a4aac9934e118e6a1d844678e11119944de2819136b007125cc01596b909a505ac60c4ad318165a60ef95730f1e0af2cb3c661092e6394a538446add70a6c11a81df065e5bac15e4429812a0e9c31d8428aff30dacb384429a7ce20bc3f0936f0852610c2eb847f2ff1659632e870129894d269a48302ac1b0da432c82392c1905c60448170ad5705841b596ab2639658e32c9332a59722849655961a5d60bf2cafc0a5050965769578874b2b75e7423b59598bd21a02cabc65b080222323d1c16b24ba20149cd8865118e1e8ac5cc405317165560b18188b2a71bf4c05c7730eea19ac2ad47a38e861814c05470b8dfa176a308c4af02261b1414d81650e1614fc30a86110f460cba951c64325454c2e92b92af2615654617f81f31149653e32b8760914b176445245c98ca2) (ReplayFast.packedGroup 6 0x2ff43e088a70db22fbc6d18bdc9bff34b46d18d1897fb1b645fe8bd09b2305acc6d853a97fb1b646ce88a70d7e1a9c3528bfd06ba0d846858c491b2208fcbd44bfd914e496c36c87c1114e1afc3538bfd1b3a342c6f581b31b224d7c323840b171631225fec8a70db265e45fe8b109b4706cca4c4bfd914e65e436c87c10a5a1b746d1837316d615245fe8b549b47229ccbc87c10db222e44368d4196d606ccad98da28f831afc36c81a1114e1a8ca2587c1314e35040d68b369a8318dc0d68d409b233754a308d5e9a83344c5a347c191461a8ca2581a1114e18dc36c86bf1a821f046248d1318bd1f0635185db06b2068445386370b261b6435f80af1b2237fc3e081a502d6058c5884dff96c2517469147c18f7e4cdc3e0873124be62e411c8d0a9a8336746d98aa9966e65e45e248a78db21b744538d411c7e2aa463b8dff02d612bc29d886727365622453c6dd0db2229c7338d918d460dc42ed4bfd8a02488a554c6dd0db2229c4518e66914f1b6436e95cf18ee0d8c36e86d917fa1b6436e88a71b9a38fcae78c770e6606842c9863b2ff9229e36c86dd0d7e06845528aa91bfe555c71f85e71b22229c6a095cf18ee1a9c35297a9048a2ff4c3b9915288a4dfac3bc4970816198432381a10dbe1afc35386a5073a529c23b979d0d06175cab492bb311d5f761ce9914914f1b7436c95572b9e31dc6ff8b7f1c7e0584aa6886710ca4e6c46988a70d3255c2be5c4af074e1322b00c7d90fa25802ae7c6d90dba573c6a08dff14a638faaeec8652a99573e36e86d92aae068435f95cf1c7e37fc6c88aa9154a179e20184af0c720e9c399859333c64a64a52886310c24f9c417888b108a4dbc21384210ca2132410a83e5019e05042f355cf847e555c39986dd0db237fc0d085930d4e1a94bd48dcd1c7e195c202925f10c62ff431d888aaaaf0d9436c86dd17fa08cc63b82351a8208c430786151c7e37fc25786ab06de0d2c0af853f10ca53de4699368a46f0e9cc4595489cab02547e04e19b3ba2332703d4a7246d37ce37694e29be32f446368c489b4731b462a4d3789625afa69ac6ef111134ce36c8e010dba399c7208b8132f22ffa683d36f27b21d0a623c7310b2662e4461906e906b49fc9b995570659068636c81a10dbe20d472e8c47114631aa636c1b32b1d311e36f81a10db22dcc36f81a10db22fd41448da31a6d20d636f86d9034231b435f883518d6573cab448358db2068436f8c471a6a31b435f8b331caa1bac328883517e9311e36f81a10db237cc636835f232a31ac6fa95d126ea4d546e28e1926ce39520d0c1a10dbe341c6238c6d1a662f345a197390512368ec9788c69a7f62449c997389a671b7c0d08c6d0c7e2f32683c1a10dbe341c4518df69a2b230443c88c3110e1b9c35f86ab0d461714c3187109a0f1b7c0d08ddd03421b7c68a92811a0d345637286df18da068435f8b331be219445e6883586ca64e20d0c1a10dca31b4a718d371176495c41a81a10dca1b7cab88c5a906b31b441a8d3296670dbc93b82cd29ed20d659981a10dca20d435f86ab118221e41b797fe99ef61fc3b24b338dbe31b441a81a11a6610b42eb86e50d7e1aac46088bb10f2495cbff92c506b24c74307865716664d9c68a945b16a12cce67b945b166506860d0883529ae068469f83c30aa61a8c41a866518da1b7c35f8da31c0e5314c564da39a7e0f0c0d085550aa620d43328c6d0dbe1afc25785f91b465774b5f45f98d7e1a8c2fc94c50c0a55164608742a9e706cca7941a18dbe551441a81a116ed59e6c1992ff269d068636f835918da1afc3558745035a22ec46387bd102a0e1c3018287061259e4334820330e60dbc0928d3902c2516c0d08231332d59e60d69678aa8b20d463686df0d7e2ddc3a281ad118e2054aa2830929ee59e6637958f17f155160d6860307160d841ae828718de34e411f964ea9ef1aac3519876a92319e43194e5b90c620e4aa248359cb620d43728c6d0d7e65028cac65904720da48ca9564906b20d436f8e5b16ee31b436f8361035a4d7c5fc45c9808601042e44dc3b2961d2a41ac8351a7e0f0a41acc6d1cb61b7c35f86a328960d846e1949133525b0c45c883529ee08e43d154f79a2a33dc1dd9982a923396c36f94912d86347aa48c36118da1b7c35f823928b62d726e1c6a328961afc6e18e3128ce497a72dc6df1a7e0f0c72d949118de1b7c63686a3289630dc35f874511764dac92f8c5aa923228c36f94f71cb62a345488e5918da1afc5bb8745118a1ee4a488d3929e31d144638815118a1ee445d92af118221e41ae81ad31b20584301838711020c4418980cd29e1524636f8b77151e1a8c35593c90dba1a9c11f9491319e2fe416682d302be0c04bfd80fd035a494c6c593352cc3191c5c554f78d7e1b7c6368e5b06de0d641ba8a91151a34e45bb8745035a0584a2d88c1118a231c11a88790f722054c6c81850c060e1c09f8311019a3964a78c6e70522177c287870e9cb731b436f86bf06ca396c3a288bb24ae4d547184e5b8dca538c6364e1ba63a37d63f795649b8f06cca7895649a7f142c69b8d3dacf2231269bcc6d1a671afc3a24c6d8dbe1b746998e5f0db2396c6fa8c6d07861a8c2ed8e351bea06cc28598ff02d60dc469b4d3b91020a249824d338dbe1b6436e8df518da396c1e18d2b8dca))))) (q (q (q (ReplayFast.packedGroup 6 0x141e95d948888335e0c58744078a160f0a11dd3e726dd02ae28380ab2382233499b954d02be08ec36e930d02c60c5420c83c32532497cad784af0a7218341ff86150d7e233c422989d10f223443f693e7034224ac0db8b2716722b2c1b68407273a12843308b7b014a1764949423b8a0e4c3411d80ab0dba470446693372a9a058c5894507a61a0c540d086dd0d561a8c28991c111a2233c44388790a2a38ec2cb88a5061207cc17f850706de318228ac51323824c3436e850716663182289d30d04761b746924507a61a1b745f4836d0cb2233c43c88d1110e1fb49f3930d062a106405583c30dca06842c986dd0c7608cc93583ff14da29a42038289273a38eca9080a50bb2170c6da83b70cc2127423b43b99c324e3214ec6570cb2304211dc3150dca068428a83150dca02ac36e97d90ebe0c942838377053a20840d0842d0bae21e41af82b10d7e569c38888cd06224cdc93f985b065a0cac30386150d3e169429f8033074229b411d429d8a260c5405586a90dba10641e197d910f21afc37281a10bb21c3c27f93190ca2170c1db92c510420d7c3b288cd24fe1a8c14e84f30aa222942cb820d0ca2176437285c30b920ac4a238a691b6a0ee4c2d823bb236220411d832a853b511c706423b8c0e08ec14e85a68a270c5437286dd06be1d94466927f288e38ea283c3152fb2141c28983150dca1b742f788071c7517be43c9319062a068435586a3114a618c2cb4513862a141cbec88790a260c5436e86e5100e616c9548c608a270c5437286bf0d565ffa283c3152fb221e41af860f2b4e233493f832d0ca20c5437286dd0d7e1aac0b085072ffe2dea283c65915c902ae18a86e50342141c28a8507015610642898d048a2b41bc45d92572ce5144e18a81a10c6e1b9435f86ab20de534c46088bb0ca2196443c92570c6a33dc609450781561b7468686dd062a0dac5e986e50eca233493f929b1691101e1b28315034218ec37286d905621afc3518659046622a49ce81f3014e4fc42eb85f10bde1c44387988f0b4e58040a3831107be1e32093c287336d02ae36e930d146210646f683150dca06842c986bf0d460d948e088d1119e4f9c3f68887274221e42898c4b0cb214546fd865d17a618ec935823311520a249ce81f32a4202ac05393f10baa367c2eb83b70792378c388870f0b4e375c20383110a0e0764258812709ad145636e83150342144c62586e50bb22f4c32c83650b2618ec935823305120ffc9ce9521014a367c330849d2525144e18a81a10dba1aac351927716660dbc16699511bf5106692d85650dba4c3469083151a564c3436e8c4b2ad2235440a88d30f0a23443f693e706da19645188a350dca06842c986bf036644e42b785130a2a2f4c31d8233273a0a2493580af014e0e2438683110b4a10649d6530d862a1b940d086bf0c6e0d94a9c525b8342470470c8d2b2382234c3e188cd24fe233c43c88d10dba343492d86dd2b12378a92dc36b0dba221c18a81a10d561a8c92d8dfb114a165c0f98309060604940d981a302c22d2292dc6dd189628c451a83150dca1afc35585bd085a06fc10185d70e221c3c0d9831306120c44289850530e6375c09284ed26ce069c8dd8d9f01525a2c0fc5223885a315a695cd2b06294706b688314a35b1b740de90278a9245ea7ded2af24ae37fe1af84869a671bb45aa48a78c6e1d2a418c83109051f068e0902704ba46b2244c54d0b0d092630a8248862b06844538e190f82229c18a84890db234cc68583652d6618346364db38792663ca6d95c902624d5a699c8a7062a4e343e086d906ca55a4b59860d18da31245998df898db498443292848f83229c18a84890db21afc69187c1155336cc9ac87448f831b646f088a703421afc35386a50e8a230c45d93e724ae55a462f823f2f5235e49b785d70f81299e04a8fbc8f830d949ba93551c1655d471c4315862a34ca244c3150342229c31b86d90d7e1224c5b8e408913229c0d0835f20de22ec92b92af090f4da43b2860f2be90c5636c87c1062a2aa471543158db22aa46f088a7034241bc4628785118620bc55486370db206ccad98e0b062a35e424194551b650c5645381a118da41bc4628785036656cc36c8aa91c16298c53386df05621afc18a8db30aae600a18ac35d20de231c40a81b3070a0e1c10b88c50f0a15bca7984870912143418a4da3874e4ac2636caa90db231b46d18d23114e2aa40d086370db237846d9874b118a1e140d995b31c1637c61b897649b472aa43e086d91c5531b655487c10db238ac6d18aa90db2348c0d088a70c6e41bc461882f09062aa436c8df118da2f9a6f8caa90db235e43238aa90cbe1b6435586a70d4a1a8c62f837331fa56b416680892aa5368e55486d91bc12aa60d088a70c6e1cc42c986d9155210146d18df120de230c9868bd09be32aa445381a10c6e1afc6894da39b462aa40d088a70c6e1b6435f86ab1a2610146248d0b2b5a41bc0af95089b47229c0d086370d7e62da5fec23931712aa645381a117fa2aa26a0c53b0d3e561a5fed8b520dd2aa65fe86d9114e1f045548d9d1bd6342cb9b8df095532ff445386df0db22aa41b88cfb0aae53fcc018ce895535d945544bfd8db2229c3e086bf0d562ff49118da332f2520c45c88bb10da4dacaa6815f1bfe56b46a05223895e229c6c881a09b47) (ReplayFast.packedGroup 6 0x218c43393e70f76169425f839a85a702ac36e8ab115660b5416982cd0c8e0c5435586a70d4a1b9c732865d188e18ca1cdce43314a2e0a0eac2d50d4e1a94bd4864701e602ac18a81a10d7e18dc83788c3118222ec46293e710f24dac3dc85a5073a15c4250839b03aa18cc225865d0cc6023cb0b88bd0dce1c3c25f84931b6e318c0578fdc8927497ccaa8b3a873729bc6898a1283ab124c219840d0ae21afc0d08315015603cc31b906f11864f9c2d284a10aca0e94bfb8031118221e496288bb26d6221c16a82d3059a1a9c35297a90d561aa4351839b0e1e1c4427f8511097e17246e58db714e2383c6238e3d19ee194c27c8d1502620be40ea93349b971afc0d0831501e618dc83788c327ce169435386a52f520e6c46088790e1e12ec1ff96bc99ef0edc45e83cd0b8e170c03583ef0082194ca108fdb1efe428c06193dc89271afc0d080f30c8e18dc83788c327ce16941ce85710942159435386a52f52268422381a10c6e03cc35f906f11864f9c2d2839d0892585c460887905aa105c18a839b0c6e16941d297f700621c3c3888511097e172484f8fd7007a0324249439b8c4a0c5407981a120de230443c92c511764dac31b82d505a60b3405586ab0d461a5c37388bd31620e6c1ff8dab1b6e5fd429f933502be63b21cdc6a30c4a62c435f86ab0736311ebfa933531da03f40ba833726c522f66e5925f1c7915c60798315034241bc4608879080e0f0c9f186970dce18dc35386a52f5202ac45e86a50c8e1a9c32e8633081e068418a906f11864f9c07986bf118221e438a86370b4a0e7446287850dba1524623868508fe15c2623d445089219f492548bd9b9659fc71e4571b26a15c203fc6270c8e01fca2297c68c6b1a9c35297a9322a4dfc03f9444890712bca3743918c6a4dba079c0ab0d7e068418a8483072222f407985f929fe100c83788bb26d6311a383c77b01261dfa079c5e50bb2178c1588d8f15462a7c6fe83a7095e18dc9a796791186230490893e7105e211438397a52b565f2c26080f3019e0504a1c439183420c542ec80ab1c7a395445e85f90906175c055831503420e44aba8cf71c1d0e4672a8483117a17e405583911b6d4aae1b3945c9cab02ac6f248bd8342120c31b83150bb2175c0558e55117a379471e865d25561d2a623c53d02c62d2a45ec1a1062a02ac2eb84831caa311c2ec8dfd0cba191cb62867f1bde11fc45e856e988f068424183150bb202ac98686610cba198c6e58c750c6e311c1198bfaa61b0c542eb8e550906068483792ab918a1e1432396c50cfe0f0c203847f0ae14aa656991929cab175c72a81a1090618dc18a80ab0d7e670495583c3255206d45b252ab9bde06d45a552a9878606d46898b3aa52747342d191869cab39542eb865d2d89464e35386a508963d06ba392d69cab120c0d083150bb202ac71e8dfd095e636c72a94271b9539562eb99c09c33403c2bd903e9a571ba4a5545d19a1e34fc6264483862a02ac36e8e030906101c1e181a10bb2399432e85d71c8617446e7925f294a4dac2fc886b0c8e19fc23f94528ba355d4ce08e27296e3652241c0ab0dba0c540d085d91cca19742eb8e032d8a36543518d2b1c32373c36f8483294e174270cd5751c4e140c37494c69a57068405586dd062a12846ca8639093a373c23f86df0d46120ca5385d70bb2399470185931a5663144158e19085a31ec11999569c330e9c7a04d2b81561b7460045d18342175c1d3841701561b741c88b830d0e3004c138e5489071764732865d0ba10e4618a81a10c6e41bc461882f09060f0cc62847f074e1b7420b86df0d520e421cdcd131c1d0e462a6923307220ecc1da806b00de0e6c0dc8590878f527cb9c40b3885a17c40df83ef04061974097813100e60f1c14a80b304820a022fcc0ab066235f419880ab0bf233b436e8d95034241bc0b588bb26d63862198c1a11a5618dc35183150662464c1e192930cca4aac6b288912e714a4e18a833123260f0c69585f903421a8c83788bb26d6497c961944b19b5464e6ab92931176464c1ac8cb8a52706848378d2aa32717e466e81a11a5618dc35f92af26d605ac92e86150a7e1a7ca4b43319a5617e40d0929319ba355c837816b11764dac957853b271e464c34f861506614a4e69583150a16068469ecd3d114d34ae2fc83150dba1a8c6b08ceb1a560f0c20398f91af534ae33292ab1ade35ecca6989a8bf302ac36e85f91b2a1994abf45f9815617e46954e19815655346b14d2b97762ca405585f91c3206b49af8d2a8bf3068431b83150d7e1994954929306e241bc2fc8d1311764dacaa68163162e5d9458d52ab8aa61dc2949c3712552199418a81a10d461fc483788c1118a53143c29292917b22f483752a983420dc49544e19815606841ac8e191ac64aa683788bb26d6355c8c981631631464e29d853d096210146aa97651a8d38661ac831503421aac3518e190cca1fc483788c111762314a62936b0f0a464c0af954d252735942a9925b87864706203947ea32756b48c983611855464eaa6819102c65b3458d8553163d386605583611a572ccc6174d21829613da283c50726a933de2818a6c97a71aa424e8db294db0e9c9a794bb29f128d62ec9192914b0d6468a4635a7b24d3a2f7c255019a09422e4c5e504265fda28ad36b299d144e92f92ab329d)) (q (ReplayFast.packedGroup 6 0x12169b592af30f91206054807f0d461204a258cee890306840b38637062a05ac69f445b82c62c1222cc881272641ba0e3c16b080a2ff44018863038e556a0b3c6dd08b2312c0548d0d0472059c03f86a33352378c6eb944b2bfa64446cf4459914601fa212c55530b9059e36e807f02ce1a8c212932d1b3d10960b386dd0152343403f842530ba312a212cded1bc60d9c0d98168859b164c31c888f2821071e34f853e82cf1b746f680a91a1a01fc6f181670aae367c1ae81b302d2228c625416982d6101496487bf266e49fc29f869f2699059e36e8de3062a37b46eb95fd0a0a51cc5a440f38dd20eec3298a348167520c9669384815741bc4628785264902a6b61807f815601fc6f280ab00fe2f5436e8e03034202a46b180f30d7e059c0b48c4d046602ca0b4c0ab00fe03cc18a86dd1c06068483788c327ce5fdc0eb80a91ac628f451c86ab0d4e1a943519277166656bcbfd836f047e0b346fe83011a2a03f432793352f4d059e05586dd00fe380c5a58bd501e61afc18a81a120de230443c88bb255e4dac31b86ab1a1e08d40b2832d065e17441ac869f0d325ffc29f8dfd0c1a3452059c6370e62164ca41986d1186023c9f398b90b4a5f746d040a981561b7403f8e030d7e02a4cf988ac815302ac03f80a91bb205a445d936b289e3792054c167034202ac36e807f1c0618dc51e8a3901e60c542c986bf02d2230c45d93e70fc2221ccce85a503ae0e8c0e38da101521c3c38a86e7061237f40598c4d04de109468740b38d561a8cbfd80b330e502a6055807f02ce05a44618887062a03cc0d093e7333a1b7470186370d7e16941d181c71b4210041cf88bb26d620e4240856501521c4434b94271bc902a626680ab00fe28ec51b831506220c4c3c885170152214c411845908b6194c1e041c781e61afc18a84cd0aca01fc05581a10d521a8c2a885111bfa1b9c2cb870f06220c4c27f851709e6216c1db87d9038d120626681670aca01fc07980ab062a068435f86a90d4612046d085510a2237f437385970e1e13fc1f1814709e6145c1db885b10b21f6440e8491009e05a446193e7110e66740e3c5c705aa071a240c07f015613340b38565147628dc07983150d7e1204242848b0e1e1c440a383110f21122e0d080ab0dba01fc701863701e61afc0b488c3118a4f9c3f087b90b4a10742128d0f31b22d2a212c07f01560c543738dfd16662d2c5ea98df189905a605586dd00fe380c35f946882cf068405586dd00fe380c07983150d7e37bc212848b1bca18dca3488c327ce16941cf83a3333a230443c8a3b146e517cbf9870f0e22059c0b481470b921e2c5ea81d90ef910960d086bf01561b7403f8e0328d2230c41786370ae210946f245718dba03cc20b85710a9e4774925867d248115c618a80f303421afc05586dd00fe380ca3488c327ce66741258bd48a2302ac03f8a3d147215445e94493815e396c92f439b87de0f3216ac6550b850a8631c883126dd09be39b997283ab06bc96295072b65072e373979a80ff0754398807f01e602ac18a81a105621afc35486a320de230c46088bb27ce221c43c936b26de5fdc96285f91afa35c46c784af24be1b9c2cb929f1aa65e6c38785c903960f0c27f855109e60edc2e185c70c1a19540fa853f0faa05ac0b382a083ab01fc07980ab03421b746ca936f10ea4dac721983302c62e0a03fc0f30156068436e86bf04de390c31b82d501561b7413781d5062a06841ce8e4320de23143c2925b0c62191c250807e84df0754318864701e6068436e86bf04de0b4c250839b09260e7403fc44700fe112a1cdc0ab0dba0e6c6e744938c6e0b56afb906e85a7157c2a4924884df09bc0ea86310c4e0b4c24b86470dbe1a9c35286350d0a529ccad42d38dba08fc1aa426f89260b4c24b81d50c62191c07980ab062a068435f826f0c6e144483788b9118622ec45693e726d64b142d2954d073a112cb2894010aa2058c5ac426f89260b4c24b84af03aa18c4313864701e602ac18a86dd0d4e1a9416a868509ca154471385030dd24b14455883f09a60edc23b826f339d0b5605586dd095e0b5418a4493895e1b740ea80ab062a068435f82d705aa0e6e05586dd0342124c32384a10c4e1b7434294150c6208c41cd886324bd0e6e250864701e602ac0d085930dba1afc9f398b90b4a31ec1ce829523250b5e31b8d1285a702ac0d086dd1b9e41bc45d936b2a9e2cea0eac0ab03421aac35386a52f5207541cd82d31b6e41bc45d936b2a9a057c0b5834919fd0b4e0d0839b0156075435582d3069241bc45d936b24be2d94693816122390b4e0d0839b0c6e1afc36e8315015603cc0ea82d30942191c355817520de0d0c46188bb118e0d649f3936b102a5fdc2d2925f03ae0e745378b650ae203dc16b83090c0515c69fb97e302e64cd4c1a439b8ae2057c36e80ab0d4e1a94bd48dcf0736219c3e281d50d562e0c0ba834306b241941b78c7a8ae31b740558e4303aa1aac1a48d4502d64472169c3c3080e144472184af05a5144620383c30c6e1d2c46188c127ce211443c97f727c61c540eb86970612391426242d58786101c169d4731705075636e80ab03aa1a9c35297a91b9e0e6c430887901e6068435f82d305aa124e31d8c008737497c72142d383aa03cc05583150dba1afc962870f05a6389a16ace4324be) (q (ReplayFast.packedGroup 6 0x16642ff45c9a7ce55ca2e3c23506be46642e386912c15171e98e868b233115c631f8235100a23140b287430d220cba2abc5930c7210043e3448f97de20140788d2d091e3194c48816116d5123e40280f11a5a228c728929b16d5120643288d310ce4e6c6ff445b845207aa1b9d74728890b3632c93850166202c345966281e30b345b581ad037a0dcc0788bef0e7a38ac0b191011d9a0cd41b8910d0abe5ea46c0831588060c52166cb6b035a2fbc0de83732b5e319414482a70e7a0d2477190ff229218843138245288a5e747c49005059a0664b1390ba86e70dcc7154459a9be4a2a212c40d2cc10efe870819320550dce1df8e5117de1cf45b5842506820cdc1b981bd18ca06b4771828922925eccbd88f99200a02540578d812f5236f2212c3bf1ca21bf41df85db1ca10efe07883bf119a4cdc0af8126877f4d949b48765271a36f432c86ed1c9631949b38e1286634dac92b853d0a76183434b931c862b14f4ad4925285ab194c3c440f186ca39441b080f0859b06b40de9062839701f401441a1a9d614f2093d54d1bd5045634f86970d1e0d7c079d7c932fe5f543a140f191463192055c07f007200dc16e40a9b20601fe15886bf03420c5405580a90dd212b428180f30e6a01fc31b906f2a3e230c46088bb27ce21149d0887926d60b5426084c50e261c3c1d080f1027e176492f84ad09a655341df8163104901fe03f865f01e60c5405480ab0a0612b436c81a10dba1afc35386a326f6176ca5b81152896072c6a881270599072e03f86a30d4e1afc36e86d9062a02ac05480f30cbe4dec2ed81150a0612b437496c50bae1c3c45693371086072c0eac3ff0a71072e32f99b70942191c35f92a9073a130208ac503099a1ba41e1852d0ab649142a2864733824dfc20584970bae4f94387847711560edc41f939081e701fc08a866501e60c5405480ab0dba1a8c0e58db5280a0f0ca62886f06622d8a0e5c6a300fe045418a80a9015606843328891114d045618a80a90156140c0d086dd022a0f0c0e58d3d1c75072e0558115062a02a41e181a10dba17640e581d516c50456079807f0dba1a8c08a8425289636d2212c31501561ba435f80a90a0606842ec870f115a4dcc4644115a89636c2079c315015202ac28186e900fe068435f842508b20f0c0798a6d08b621e438785d73366045222dc425034218dc35f954488b3140c69e4425884a1b749f791ac884b01fc35f81a1062a02a4055850301e61b743518e3b32f61fac41b85db06b2197cb6183751a4a318411c865b015e5484135828703e666dc2ea8d7b076e51ea198c1af2b650b3636e85f91b19049e3299780822b01fc1988d76815702a403f831503421afc05583c3022a0dc41ba8425059a049c16b8c4f182e25f44bc855329ae3174a788ada824f109405482cd03421afc16b8315015202ac1e1807f33520c5421280a901560f0c166807f022a0dc41ac81a10cb61cc42c98d110472197c057906f11861fb4c5e95e5024e3592166c315015202ac1e1811500fe0dc41ba8425059a068431b86bf0d46512c6198cf125562cb2212c07f022a0dd41b88315015202ac1e186dd0d46512c2128459335236a222cd9a9095e346cc908c56884b0c5405480ab07861b7470682cdb35201fa0e3c737038d045635185db00fd02ae0558115059a0c54054807f034210940e58cb91c11109636e8e0c859b0c54054850b03421b7416684251c761b9c2ec88b527c51096166807f2eca0c54054850b0aca1b6436e86ab0d461fc49c58c611b6a02bc0d98361084a02f406c974d22c11096817950f200d0b360d082cd06290b561d285e30b4904560d08315022a0b3605488a7118a1e14285947e82cf197c9b8411580fe0dd41b880ab022a114c18a80a90a16159403f81a10db21b74a0d8c611a4a08e432d80af03660b346bd96390ede191c0b39459262a1a120b3d0432a1e404a08ac07f01561b746da94551c1902ae054807f062a068436e82b10d7e02ac0b3863720de344c08a88c082cf0dc4285816705aa10942ab9638884b63e468d42d5b1f233f20b3c50b0aca4fbca3840ab81520c5428599fb05aa02a418a81a105621afc05581158a1612bc42284c1074a1314a52906f2d9a22e445d813d10da4daca29954d01a662cc07781150f56207424740ab862a02a428584af0dba059c18a80a90a1612bc03f86dd01550b5605484af062a142c03f81a10dba2184460925f114e02ac0b3d473167102aebb2947316ad02a624084250342059c05480ab1a0a05ac1ae8459179502ae0b381a1062a120483788c50f0a22ec9b588c3110e02a428880ab28fe340427f82d519de101422d853c85ab02a403f831503421aa42ab97652d7663cc58783b70dce176416a8375182514460b58d4089031204288842501521b740d98175167e06f40b08549221514462128dda89171a7c29d44258152122c681848b062a059c21281a10c6e01fc2c99739118622ec3f688a3188608e4137865f1aae049cc54448b80fe228c05481a1062a01fc0b38425091618dc35f99a91a6e3402245c4050c6e1cc42c99739118622ec5fe936b33523104258816b0a7d1096212807f0d46512c6cc44818152340a212c07f090210940b5848b114630c2245c16700fe068435185550ef20d6422c8b8730ba01fa212c481015201fc609842519dd) (ReplayFast.packedGroup 6 0xd5c16492df1b0339c476f824b1db52a8696f8ee2878f2a7c55083c71803055cc0743c78c46186c1e381bd25de3cba550cee3078f2a7c18481d90b32166c1ab8bf917f6300418c86370d922ffc37383c70e212a7e5508a9f2cd92ace75b8e8f03263b32551c22304092a7e79a8fb3153e1ae4353981306ad2a865508fb30296603a550d3bd0d5a188c35c861b0d0a039c55096f906052a8630d86230d021a141fc86ad0b32166c3538aa10446056439485fe9543188c2cc861b0b361a1434083f901ce088cb2c85fe953f188c2cc861b0b3e382422d868095230fe434247d18b0a5142386c6ad0d4e1ca20ecc6ad0d4e175c79d872703b10e2e77b85a31e1d07de2cd859d09c60f3a0ecc5d720862acc2cc81d91cba1b042cd8e590bc2177c79d86ad0d720a1c5fc9483118e20541c5821f03ee0bfc386986e871716640ec8f3b1cba167c0f58d8106ae2acc79d859903b239742cf81eb0b3639642ef85e10fa21b045fc948315223ecc35c86a705ba0e2c0a4870d1fba06e477547d18d5a1ae43e84a918b32076472e859b0bae3cec7d98e590bc2177c55986ad0d7213fc0a781f715224ea43e8c295268a4efc3e84a918c46186c1fb867e8fa3166c2cc8e5918de195414386c115222a345fc82970c7e520c11980c11fb6230c189830f0fc21fb43c68251202a1f440f141f7850e166c2cc8e590dce1b045488a8d0d5a1ae4149821f17f231bc17f863f290661b4119865506b2230c46080b30fc21fb443c80cb04a24054389926303c60c4caf841d99e762acc35686b90b3618dc3649065050e3be454f8aa31cc6178c2f297391186231c3f0881515420a4c10f902f18ea0bfcc36823306b209443cc83870b460764386831301961e343ec81f71e065a847834aa18b363be473185d71e762a8483293bd1f663824311861b0cfe3864b7280e902925de26c0c6b90b32166c35382d91b020c3c7904ef9a0ca16642cf9703228a3be479d906521e20d5a8a2cf3b20ca17640eb90f10b3616646c081df17fd43c67d986b90d4e604a550caa10bb22ab2876d8eb1b25428e1258e7ca0cb175c821c61b0c461a0279dc5d70c46186c79d8680a05f2ffc2ec8bfaa00f06ccaf74f3b9e76175c30d86230cfe382478085a32dde3cfa79dc5d70c36188c33f822b0b32166c2cf8e59200e3d2c2e08f0b05d20bbc10282731e763b2c0cf8e9ea00f16645498a8f01d208ac35686b90d66166c35383eb27524e8cb73943687170a1c463881507163f762cc982e9fb71664143829518de2fe4a4188c7102a628a732cdfd0bb238023ccc79920dd397e311861b0cfe4eec074921e9567175c35686230b32186c2cd86a71cbe2acc5588e650bb2399c33f868121421c9c9dd80e927993ece35686b90b36167c18088992c253e66b748eda9e873bfc1258e889e7b3d0c79e841d1cfd3dfebcc8bd5074e2eea78ecea5097e3c3a72dc1df1dfd39567808f1d04963a2a728cf011e460adc75a4e4b8b321674bb8439b8b3616741cd4e45abd63922715c1b51db5389e06f97929c331ae435382dd0b32166c7b48f011e463ad415b8d809c271ab435c827504e60bfa704c5990b3e5c0a683c5810379026e14d86d1046a077ca0b91470571025e31b813d01964f7c9a8809b0f361eac6838097000a526a6f5c0fd2e3934b669680f08eeb1c0c1b887749b9716642ce8ef10e465dc4b6f4dbdb18624c26d4c3f90ba1363e5c08cd7022638026c0ccd7199e17646694d4197022ddc2ec8b7c9a7f1484ad04d3d99b22e0c0898e029a6f198ca0f4d2d878637ba68ac0e5307134061fb93a699ef45147d1824b229d33c61e180f098cb18fcb9c4c5786c61bacca24c4f822606d40c24c4ba2f649142b39240988f0d5c1a24bfd804e08041e648178c32205a5f7ce8b1d6a060c7794bd3806e00d401c907f1f52060c8a24b87806e00e44a68a591436267c5b5c1df1667044c83f4a2187862882536c3f52ef9272637286c5080e1454b6449c38a9248524dec4b129d123ce2fd85fd00e505ee4e1817b11e62724022804b27fa26f451ad243247a115482449c382f623cc4e4857f249127069c68b0e92fb1984025804508164e220bdc17b139223ce27f89c1138a12bca3988f28ec3195c3b0417b8af615cc02c805d09fe05ec4de855113862714258897d161e199cc5886f30a6505ee2bc8573146a15ec0258019002e011427f8a671c3206340bd8ffa94cf064c8b6845522e128d60258045008e43b487884551fd525f63778019002e0114023855502f627144ea93ff0ca225f498e8895119e4e84a5c497d832a064485a49798bda62fa464c2330c7e0d8c32c8733080621dc46188bb1116495c34a95c0917b08cc9ce48b58c7e0d8cae088cd26e61d1a456c6d52d71229e023804b09f922461878602911f0e9c533485b86da5e1a42cc4d121f5210e0259776907f0254a6e8880906306cc8ba482583e6657a40ed6ff25a91ff60a695928fe3480484584bf241d1fae466927f2ff11f56b9d87fd2fd51efe32882350c8249a23bac5530ee91e260c18fb28efb063c81940f181e238aa3bcc7f72c1d1d2e11d88d08dbb0fac1e7448f8dda4c7216ac6ef05a9049e25686ed0d4103c60788d2d16d605942478865024d1b661af86ed0962059429f999930f518d611c95211f4e49722fcc5930c6e4d0483745d18b36)))) (q (q (ReplayFast.packedGroup 6 0x5ad2167cf1d1e290a8675a97011db107de20e8e7483b355cccae9670823f167c2cc81d9059e1a9c85081eb0c361ab431186290d720e2c4b393bd1f6652843938729029e07dcb6a867d132623cc9e98ad301c2036c14a84773026076435694a12daa1a9c39481f7029e167c2cc90a103d6166c1508e59199e37246c58f3d077638742908131023e391477042a18d5a1a9c39385d70e5216642cd89b7062e334c64d8ca71e7a0eec65d852119620a841d749b78d5a1a9c39385d70e522eec5e38bdf0a422f541508bf0862f3dcc0ef8317185d264e31486b90b32186c01a80ab151e25944d995db03be0c5c4fd49678716167c2cc81d9059e1a9c85081eb0c361d5435686230c521acc18c831d12ce31a433f9423277603a42bf93a92ea25d4c14b80fb18f2264cc2689b31262077c7154993863a186c311867f2776166435390a101d24ea44b3831906120a1c4c98e5f13a6026c4d94993932626da63cc1d90c36188c33f86a70eaa508c2bf8a7d14fe397a634c2cf07160c64b5a82cf0bf65b5433e86a721420c745fd87231c312fee0708a9faea24b5a4b3c31d06321a9c0ec90a10d5a16644b2896717f2397c33e85fb0e460ecc9e996d52d6e03845f88f7f02462b3473e8ea903063b921c5c1d9059e186c31186810d0a167c2cc86a7214207ac3aa86ad071652d4253963d01461ca418e8e55076725944b388f287170764167861b0c461a042eb86850b321a9c3ab838b01ce0374b368319069e34dc9f983af97e239246658f7318d10e2e167861b0c461a042fd86a7214206f4b368319063a5d44ba992d729260e2c53e8a7f11e50e2e30d86230d0259b435385d70b3e166485081eb1d6a06cc6e58d8117a90b3e1c581d90c361a9c1d78755153e0b3c33e85751ec10b3e0ec83af153e186c353859d0b3252d41d982cf01461d5c311867f045a0f1c1fd8e192be6589c7d94bdf8b362fec5dd8bdf178e0eec79e4a9f8c46186c3538a9f2df61a121d7c1bd075e2a7e311861b0d021a14b3688ef845e36a21d7c38b075e19f47b443af8c46186c1d7867f078f08b42e843af837a188c30d867f07f631e21c5c5990b3641947048d41153e23bc1c581bd075e06d4b778f98871707641e3859b0b3235042ce86a7296a3994c1383b307160e9c04a8e7c91df186c0ec86a720ca2a7c3aa83c70b3616646a086ad0d6e167472c88ef296a127425285750afe609c1c583cd1b9213cc04a8e7f07763872477c59b0b3235040de88ef075d2a7e2eb8a918c46186c33f43c78b32166c8178bf8875f16642cd8cb4871716642cd90ed1b150b3e31185990c36166c2cf806b00d207ac2ff82cf078e1a0c07184a70946039c1c58bf91c8a36021c5c5990b3a01ac1d7859f00d207ac2cd902f21da0e2c5488e73012a3502548c5a321450f1e035859b0b3201a42ff86230c365b6218bcefd1ce6107477d42cf80d6166c2cc80690bfe188c30d96d900d6166c2cc80690bfe188c30d86831e32129c07382cf1de22fc40da8acc859f16642cf806901c607ac7a141d9953e0764167971f062e08bc74743178c46186c18b822b0d010c5eaf98f30859f2a7c18b82cf078e2a44311861b30cd2a46b6a8316886f0d649e443c78b32166c1178e5a859f0c5c1678a9f0b32167418d8319063a10dc5508a912ee20f1a550c6230c361a12548c0e12f662a441a84317862e0f1c1678a9f20860384bd989d5b07256bc1aa43c783b23cc218bc317153e0b3c311861b078e17ec39189d50d0a0384bd98a91ab5e60e24eaca9f059e00d4071921f18de28f21e3c317153e08bc16786230b32186c2cd85ff1b5201aca2195af30721a1218bc355153e08bc16780350612166418b8319063a17ec1e3828701c2487c9d489b712ce264e04d89d4878f2a7c16780350c4618ac30d868501c63c3490f83c7051250744c94317845e188c35c85990c36167c35396ed1b520b7cb818684859f167c2cc8a9f059e2a44550831703d62a7c1678a9115420c5c7318e8fabe63cd2731c2cf15222a8435c86a72001396e1fa85fe9c3318a430d844b1ea23a2c79f8c6f1cc531e6b5b8d2c98df5b8475a4aa1953e0764b7683511e612a461678a9f063246221e3ca9f0632076430d896706a2386479842cf953e07641e38e8f15220b3c18c8edb1d6d0b3e03585990b365bfc1678e89319201a49a28f09061216642cf81eb1dfe092c78c8f3101b60b2c74e8eb303062e0c5bb81b704c61e62548ce8f153e0c240ec85990b363adcc1c8e5b15220a245508c6e9523188c2cc861b0b363c641178a910bfd2a8631d8c7b18ea2a8463c4e5b953e60e40ec85992cde0c6418e8ef71322264c6378c0d11e6396a77bca9f063a0c6c0ec859905123bdc78c85fb27513bde54f831903b2186c7b98289136e386478c4edb8c561ae42cc835706924b84b838b77036e3dcc57f4eb7b1920f1a747c3c7319249dc54f83090b360d5c18c8fdd0c7606b45c18b7d17022a86b9c949f0b2d0f1e54f86ad0d720f1c1b795af24ee4f24ba48aa125be2a7c0ec86290b32186c2cd8ef11ce23a841178e190bfe0fd41fd83f91dca112cb6f8ee91cc710746b14e19863a5962550c6230c360a5469b80dd0d090f1e54f81d90b32166c1e38aa100d63864167831906ae3b8c311861b1a2a039c3424e198c46186c7788d1501ce1a0a550d8391542) (q (ReplayFast.packedGroup 6 0x21cb1d864304fa0e3c8798041219e021c32192eb21920fa47c2841d128627ac12585a321a619e487c438f8082433c043864325d643241f48f852c760fac33d8677071e434c87c90eb0496168c4ab43e9807a59447f6427da1d60fa41c74087807a3fb404380d9218a036c8698041219e09f4174837f21ad09f601e8fed010e036486280db21a60df48734087807a3fb402090cf2c763b1c762827d010e11c491840878176008400f8085010e173cc5783cc84fb00f47f68041219e58ec7638ec504f209f423580b888cb0d941ae8c22889f575c03f974e859f1ce439e8352856733c45a0405180a20acc58a844f162201fc5748b05161212bc18789c885672c14028807f0566014458586bf0daa1b6c5888b0d080e2c2416796a31601113e02886d500fe0ace1a989c280a301fc57486bf05662c4418780510dca113c58986db160a2c345848c592d5e2c042cb87110c9a128458785d72d2d113e1598b1100a22c1437294e316110ace03f86d506a61b545898b0505662c542278b03242e15445838df31611113e36b8b0d0daa2c4c1598b1526b241ba159c6d7161a1b545898637160a1afc351944b1612344c5814051962a1a8c9bd99a90cbe2c242aa8b0716060acc5828b0d0e0a01fc35386a5296e1b8458080510c8a113a159c6e909621cd403f8ae90db60d4c582925f0a063ccc1598860889f66dc1b9962e80a3014436a8b110db62c345848b05080e2c2c2a382cf895e1cd42c9807f15d20b3c58a844f160e1ba4159886f28fd113ea2a99fb16050b3e25786e50a26145458188ab33426702028c6d516222c1436d8b0d0a862c245808051296e4a6458388650aa2154c4698b030ec22c52028cb050db62c342a18b01074e1d3436a8b110d521a8c167805108ca113c70384f288cb2c145868b01074e1764587865d320248d2028c2cf0e9a1b545888b050db62c3435f84ff08ca15fc02885d92d2e2c3a232c2cf0daa2c4458286db161a14b49bb8b150dca49342ec8b0f2aea2c0c2898b08859f1b545888b050db62c3435f86a90d46175c2279377162a1b9416784ff07f60144be2806d029e1c3c2ff84fd11560f2492b994f16050b3e36d85d7089e2c1403f86a90d4613cc27b94a7059d113e36a8b11160a1b6c58686bf160e12b4281946f1602150c2969246859f4ae4a5840518a862c242418b00809f48bc22a922c8013013c0048e19037a013a004c04f0012030496f40099f660024b2897131d2a0324789404f88ca030402780511dd2032406a8e911dbe391476d40518012013c23297af1dd9013e00484651d9a013c0268c78809f013c2328009003a1ebc776404f88ca002477480c92ca23a42026c0350b3e167473540099d16033422785171b52118c36e80091e223af40668f1509a2119476f80c10ff603340618e950182392c1ce8ea5059e2cf40c080931d9e5cf4229947680133ecc2278e8b0186119406080091cb64b5474840099f6636a433e851708c61b742278465009a014402780c11c9637ac96a8eeb1dba2f1c773838d09a20f04095882700125cb26f5cfb3089e119406092d51d71118e35686b708c613e26d4c44f1d160334067846501823ba478992d51f65145e22780c128121194779444f9d16119422785170b0a15fc7764517819e3d42227ce8b019e1ab435b844f09f213dc2a88eab1ea1113e74584651b5237ac2278e170a2e3ae42c18ec29c2f3bac2c18f52889f392c1ce86290c36113c2c18ef28a2f159406680c308ca01340288e4b0b32166c70c8e911dbe3b9c33e8e5b071a13445e383c11ad6385c41183a710a6145a70cc5831eb937ae74580cf08ca3ba47a685771e9d36a674580c3019e166c2ce86dd07a63a642378f4e88c70fac23145b182a216c2232c0cb018a3864b848e6908ca39b46d4818d1cdd36a6bdb8e8688cb032c70c8da92e1219f474480c51cd2396c73a84651cfe170473980451bd639da739ce4b0b32166c01c8a810b4639ca73bc0cb1c3236a40628e692e1239bc0c88e7b04ea5f7c7434e199b5239dc70c8ee09cef031473b8e9e88cb11947554e779cee5ebcbdb8f5a9cef01ec6d48e77270d3aae2cd859d2f2939de03d84671b52030476b8191016e09d479c43bd871a0ef26d4c0d11b5239dc0698f132dba3c5a751c3d726a13a0e75681831d053a0674081831d552f7e7048bdf1d453b0677282ef1d813bc607795e29d5f3b540be8eae9ccb011c7324e7781a2032c73b4ee5808601047824ee181a65c6a441cf5711063d2276dce5b0d5a1ae41834eb7845e4bb21e3c6230c360f1c3424eb3875e291a725cf3f0c46186c72596ef0cfd3aa606f815903713a767a784551e8d3a3e0a595928397011c07e81ca9d1b1ab435b8e7d808e012c27c4e6b808a54c2732c0f52651398e30d86a7062e1d5a72fc43b2f811b762cd859d0db9072e2cf859d006a072a72dc21f04e64d1272cc6392d09391613a94a29c57036496f4e1d81da50e270cc07b2889372e94b93549b5303140688e949b03088c6d44c7998f206340c78e8c997701b40dc4cb581b25e4a63cceb903323a42634c16b2a3130be11a907490f7056443d4bdf830639ca5e3cee71dba170477843af875e3da24dbc6370d925e34837499389a25dfa4b3ce7d1d0612fc73543af9e1617047a5438b8c561ae42cc859f0d4e581c1a443178596) (ReplayFast.packedGroup 6 0xd408980951f01240612584710c21228694588bb24ae092c288803b27da4c0473447fba5164f6493947eb8d9e179a3b3c7670496405c288899b1466252494588c311764f9c92b938d14525e4421699db14491d9e4a488a10496405c4cd81df0ece276c01a8039120202547d44767849614444908a1712921d9c32b865114024e6451447678ff626fc1258a1b202e266c28887eb0ecd2486266824b2f32405c450899b0a221d7c01a8039007664544a485592af522862388a24905307cc3a0461180764fb454544bb8496004c01d8621047e632c4e543e98de617b4392424b8c2220a4288824b07d21b941dc94e30976175c2168a5e8977144412583e90dca26ec45d92570eca0d64460887911864f9c41486c10772164c490873f0e66623c388870f061212ec45082992ffe02ac73749bb8496248431f973907d120a6490851104960fa436086e52906230445d887924ae4e34ad3876106b20d7c4dd85d70e220c3c4f68643105127b64e58a811cd6281a414c0390076557c41489a6937700e401d842d1502250e32185b892432524288824b07d21b94a71894c87d3092c51786cb12be520c45d936b0c7e0fa44f9929914c90fa63658035007664545058d1314c9092e125895f04960fa449c806300c20c8c187824b1ae625221f4c92108e2092c1f4838f069a24f44a4894113da2552490c963049714441258aa7146624844e884bd13d626ba490c51104962a9c519803b124226bc152836f01560c244dd894306ca48724ddc03706ca42524a1c6e50d8a12fcb5849219e4a092e1f4824b1242018c030894305620c8c0ef8039061e463a490c94303be00dc01c8a2f166624824a1c511128628bc4d5838f069a24844e7835f14ca255e0b299191101250e4a1838f12ae49dc4ca49578a221b94030805f00c601941af8765119a49fc440899f02ca23b24a1c6c30a221b944a18997069a26e41af82a30eca02ac467830910f21c442cb89569287018402f806300ca250c53589bb11da268429b8deb144126ee1a686c30a221b9401a803b0546293c05583090e26645445589bb24ae1d82535c99b069a26fa4a1d991128627b615180ab061214441af89ec949f66c420349ed8d8614443728765119e21e438984071343150c4d0424b88e20fa42888a25150e27a436286e513da268c1c7834d122a272c151835f01561d9418488cf119a235443c927f102a1c4c44083850706101c0be8543049527b62388a87144a018403182b1061e0c8c2388037122a044c84349578bae10b44f643e9949e0fa4308c611145d250e36185110dca250c1af8765119e21e438885970bae255a308c9010a22250c0d692c687d311c4288873314d639d437286c51cf614445358e7508e20fa44cf8a59258225321f4c5110dca11c43998011001e39fc4d1861107d2272a73fd29910c2211443193e70d8a0e9c31c94890b4a5f2c2eb8113085a269a73dc06100be018c0328915121623b42c983a7095e4a64cf18861108a228473bc2b5099139d62388a871356299436783a7095e4a6443088450992044c4904a6b871e0d34008800f02f211c4030805f00c601945358e75276a25544e584af0806059411a835f0a8139d61d38037006a00ec84c8fc1030244b2535c90b11e2299e2409298911f018402f80350076018c0328a671272268c44788ec94cf00dc01c803b14ce0e9c8cb909703be044c4704a67806e00d44aa8915012a044c7bd427184e20c0a527ca4f1cea258a527c06100ca2a9c5198417006a293c29b84070a9e3f1a527caa7146600dc01a803b14ce140c5278a6b1efa12fc7df4a6b8a222a9c3728a330aa2283c53586572665299e73b806100be00d400780651f963f1c299857b0af2154426e84e1141e02e47c18a671edd39de01a8fc9006a15cc7e74e75812a24a2739c3571f4921be184886e8f5b00fc3d64e6f9536256c4d38e6d83be66f2735d5af054e4d9c1018701117d39a69c68a809c8b190c2dd4e198b264f1a70bd06b1f3e06048844e078c7a523a6dec199218936a62b98770951f404c8638199221d29f60d9915693a74404adf90bc921f06cc0d6890e8a23228c28846e1ab0214ea336c66d06ea5f9a33dc4bf1f3d1446288867b0dc2259451c8dbd126211c454789b300c2017c01b803903be4b044fd979914fa070c0da905c8e9b0594b7546e18dc224c2125c037006a00e47bd824b20f51b8633d8a39156226ccab288bb26d6044c01b908f06a656bc0af86e08cf7405c288c74d114628e44e9867b1b522ac4ab288bb26d614445374da99b5224c45568a3900c2017c0328a7d0a6e37ae20381c333c136a64b2893113a600d4008800f336227ec5378179012a05947c9467b80c601844518aad0cf628e26b9c061006e00ec032908723de47e425f91f723ea15cc29b4cf19eea418c0bf9054985f06cc8874bc7a21212fc82849eb86aa0e3a4abc42d1451250e184830f133621be15180aa8e9b1d34413c66d2afd1feead78011001e05ca3a6d5af24ee057c51c86dd069a259455895b511764dac370d54d14dd1b765568a3900c2018c33dc9b3064636f4187893100c2017c01b81b920c1173e31f8c2e8b47164c44687db282d145e367946e89fb65acab94483874e49ca238c6db31e90fa60b995ae871f01fc1518d7284fb012402386bb0d5e0c1a043c0870c8e))) (q (ReplayFast.packedGroup 6 0x936322865f0d01046633294d70aea191434240ab88e2018c03280ab0a8604640f1c6450256197c3408685335e17fa095c05513f60e9c51c411980764732055c0610076018c32289a10eaa01fc19191cb237a0c3c4cb83a7133501e603f92a680eb0a6cb064055815604ac02a859700ea1b9403c89af10de22da03cc12b015601d4372957111aa2054144847100f2611c48a407982560d8c32c80ab00ea1b94ab888d10fda22f42c9863b24d601e4119828904ca235440a87e10e0a165c0938797070e094c12880c5006e00e401d806300ca04648e692930836478404c96010f3d04660c1908480eb04ac2cb8363015608cc32c82890b4655c446887ed04ca09a445e88d5102a049c3cb8037006a00ac01c803b230e42148e68faf1e3622dc1c38213049a030c03a813f030649ac20d80990f361ea43e793df02320e940f145a38b2e01542d1902d154d168e3758597024e19142d193c1202e269a2d1c64508e21ce42cb812b06c602ac1198659024e003c0098a87152e26ac31d859b0cba0e3c1a689cf048e6074b0845978156049c3cb812b05120d8c119865900aa1ccc01c958d0b2e1bac2dc873908e219143088a87152e18ec3ea81df0b3619742d189cf2302460c1ff83350c6518463228471024e1e5c01c93c1230e077c54045b9954e2a6c30887412fd607cc3ed87a52029165e09580ab2b1a049c3cb828906c6015445b957111a223543f088152fd60e1c2cb8611154d165e23885b9122902ae0558055025622744b1838f0c8a049c125893912be1b0c37287970b2d2276055805512c61e6632287678daa1d5a055c0550156258a2dcc03703560dfc5e982b7210902ae05589390c8a11c409581270f2e0d8c2dc895f2782256c9aa88cd266e49fc44e893d11c21d9ccca8949170e497c4a2476791c2018402f8037006a25440e181b527f254fa2dcc12b024e1e5c02a824b015624e436886450dca165e1879571119e21e42cb40ab8c8a04ac32c8055024e0d343cb824b228224f411c876311560a8c80b80ab12be0c2437286c30b2f1c442cb85d725a2256a095c12702560e3c49b8055024e2634095879700c2017c0318065069a23ac4b691410b720154093898d006a00ec32b8973332a64544bf8971036a20fc0b2897a8b73049c09582a301560c2402a898d069a25b411a914100be0194031806111d65854301412b824e25a402a898d00c2017c0318065126e23ac4ba812708e222844c041158226618202ac12b0c7a04540938039007601544bc879927da190c2dc8767133628bc4ba89490b76175c514928b0dca196445294be8f33015409581270f3225a449b898103be049c49b873f006a00e473988e68f3304544a48055022a2894119865902561ccc030805f00c6019483785f911864f9c3cc8095083649cc4764799a0de230c3f0812b046618f408a825503be266a02ac12b082e01543cc873f13d5015602a8011001e0054cc04799822a049c4ba82a501560c24095879912aa245445b80950d1661b23ccc363054a02ac18481150f320a244a449798d9a266a4bbc65d12f104ae0958115129104ae08a897700fe276c0958a250d92049c4ba828906c6467c3cc89bf06120a940554977822a049c4ba899b0d9a520c45d92572ad124863658d128ff7190c3b341159242045480b87fb118622ec3f092af024e45044bb896d12d259c449b4977824e450432c897704721d8a4bbc03b27da272c4ca97eb127904560938115130e46544e741158dca049c8a086cb2bf225dc4b684bd022a1a844b4829901560c2430188e692ef1b9409391411bea5702490c921054e049c4c180ab0612559445d88c724ae20544bb898712be0d8ca8549778dca049cab889772ba225ca4c1c0350076260c1b19565118622ec9f392572b824d543728a972ba21bb45058a49322a55d43e589f30bae4dbc5434983824e261c4b4830f12ee25cc6fa95d092ef1b943658127006a00ecc8a89710c7a4d3c46088790e2260642eb89772aea41f44c14921824e00d401d93ed202e1fec45d92572ad226044b495d112e664544b8891b8a2224da3fdd34f0d961cfca41864b01591d9e01c803b3355192e32389408a230e9c3fd424b92c611c44aa41278496405c093412b807200ec32585ba824f092c095812712c61b543b385110c8a23343ab9337332224f4ad7815f2a9a2532480d3a526d1049e095812720de22ec92b851184961444980938d12b510a632299cc8257049c125863b0852077c48086f7025624a412593010a224a2c45d9257271a246a095c767049614440308037007200ec03287390daa1914ce6919b20fe3c048d283a5074212fc088810d234215cc29784cd09ba138426f919d21960a6409596a720e524063b388a1806e00e45b544bb847e0dbcb274429824e18ec3b386cf00c2017c03180650976234446693e7105e4cdc4508997074e5524124842911d922863b38035007664544cf925f133112ee125851126024e344d34127849600ec09393ed1345049e0938955049600ec9f6412791421444030805f00c601944808a8b0c8a1ce449089e9276a049c25d89bb10ca234c9c68a8125ce574450349bb80c20194031805f276a1d9c01a803b24be645450341278a221d9c25786d306be0a6c24081270d42497c52186eb140e4d9c5404921914224043b38915006e) (q (ReplayFast.packedGroup 6 0x407c80c825b2061031e6fb81df0da218ec14d8235018e55cccb4887510fe4abc3f2832f04aa06045a540c7846a37dc0ef863b0bae031c3ea8c4d024e1fe43f08251050e19143318680824f0a6c6fb86d124ea0ae4b408e00818f37dc31d8e03147654bc05ac2350536077c368863b1186230445d93e70fc21fdc957927304a217bc12a9067057a0cbc1f08217030204fc77840ad8da208d427e87e706f20762055d08f03063ee204bc09722ce0de48ab409786fe47b2032c0c7019a3dba031c241016a0232030c4cb0d1e130a02fc00f00e64e8c116872680ab003c07492bd27461c9a01dc6430be650ea01cc3952edd00de1808899060500d6007804727ad004e0c08256802300cc20e83dd2959003e0078011015627aa007c01300aa5b0c4b2863f1262049c4c8800f13f6637c3f0802b91861d1a007c00f006a00ecc8a400f80aa5b0c509800f00be049c05d899112ca0a24498879700c206e40d680af2005004e055801313ee258c4948095024e2634144803700c2017c01a81b9035a3e5a009c0ab005600d401d9915141e003c02f8127017626340098037824e1e5a015c0ab024e26341448962802b18c42254013815e408a008c015015600444d78731024e25a401d801313564fb42f689a3015a269c36486470cf219544cb893904660a24c3685f908364732009c011015626bc360899b0e8a02ac00889af0d82004c4608879024e25a4015899506b622ec95799a70d321c3c02a89b3258a101ccd4899c8057004402a96c3136500560088013024e25a43cb893905124782009c011024e25a401c803b0bae004c4d1879712720a24949401180aa0e3c00886dc802700e401d894280230e3c093806300c20c8c1e58011130e004c543906f11764abcb9d96c3139d004e09389870d9a004c01c803b00c6190c3fd85bb040a1a8c35582ff06b20dc42d789ce80231b340318065061e00442d0863720de230c46093e70fee21e400a85d70bfe1c44ab997f70b4a1c5434c86e903ba0f7c15d84bf20de231c40a803500563ec4a6b8cb906b20e140c19647012e436402188d909da47c200ac011061e00e401d91fa802300e401d801112860044187801514e6049c4c0806100be07041b081b322a20e14406927f2e760dc44e54015861e197c01a803b2d8a47bc7d889e9083a47cc8fb857f0aea5212008c30f024e017c007806300ca070ccd48011130217fca0280bb204a281a008c037210e00ec8f780610022005403287fb0a660f3c8fa84bf0266530450b41c383860c3c030805f038229f21e5c06300c20e3c19180ab024e017c0088013007200ec0328aa7061e0f2c54586430ff628cc2dd82050d461aac1818133335229e40e08537080e06cc8a943cb871e02ac553830f024e263403180610646258c09380390512077c3cb917e871f02ac02a812700764fb41c78ab1131a2a2c05889630faa0dc44e8438f815601541c78a39079627ec32380ac87970154031806100be019401d93ed275214444b2438f80764fb41c783cb144a53fc52c43cb871e049c1e5891b12e90f2e05883cb129253fc4a643cb8faa14441b889be871f02ac0568647016200ec9f681270c9627a44b887d506e226e2125d67103be4abc839411f8e8217b437b969f016102ae0938797023e02ac030805f00c61e641c78323038250b208fc3cb023d070e5108a76823f02ac030805f023e070c0938797069a0044007896d138e24f447881b5051205e412543cb8156047c008834d001e05e402f80610386243c887816b02c2242a08fc11f069d0ece0b582f389621b8208fc06300c20bcc191811f024e004c37e957f054e0dc4332968e85e70d3c08f83710162047a129c2a7060d092e01b803520bd04ae3689550823f01544b280ab024e2644030805f006e00d401c8797051242147d789310386060c67b40ab8e720154093800f002a02ac36a97990496164c32299cd05e60f2c08f899113f604ac53786390e6a0ecc11b8a13082a196c238847f256208c4119867504a511c6b6d84708767092c055979900aa0f2c4fd863914de24c4179806100be175cce48095076511c602a812700be003c00a803b00ca02ec50983cd009e1bdc11d404f809e40e211dc57325321c9443185d704750f2e0558645339a049cbeb865f0aea1e5c34242f381561914ce686d500aa049c4ba8a3914361bc4beb865f3352512c17985750cfe285c5008a290bae1bbc32d888885e7512c008801500ca1994a6b8cb90aa612e41e592db05e61752125c47100aa018c030805f00ca4ea405586f12896281c5128a59024e260436a97d70c8a66a4af4857514865b6c24983bb150102ae238873f00aa018402f8011002a018c03280ab27522a1c48a89a1335227a45128a43097214cc2818597012a092a2cbc471144a0154031806100be01949d48037006a00ec4b38f790226268c134c07f2ced02ae09380ab130e049c02a899112f61b0c4d089712d4625d2055c05501562ab453289a113e628bc08cc6cf2d4502ae093879701560a2408c894883c71cd430b411981560a2408c86450eaa01fc4d08471111e250208cc1e31c96150c2c984710e720154007801500c601943229995082a094c2eb85ff023219744fd8a39142629bc319863926de196c200873504621e52129c0550d02197c4b241e38a8611c4031806503c5) (ReplayFast.packedGroup 6 0x298c016803100660c744f8864111e256ac542882b257e5cd421189cc863b150ccd894a913522a1418e863b13a2273443a85af26d6497c5044423806200cc017834d1352247c36989b925690c764d299b113510186030831d2f3200b401884230c9224fc4a988f11295108ebcc86d50066392c0168031127e237c4a588f10312254c49d86f72d724fb42da94d8831300b40178165139626bc0c4431d928e01860309799063a5e640188033084627842578a0113ce1b3c31d85ab28da6272211c031084624243c18a0114ad108e320802d006656acb48882a863b00b4019802f13b223fc50c86412b5664244194061af3200b4019852100c228544ec86411432100c25895ab2d1220aa030c52109fe00c4019802f00c21b3c31d85ab10fa212426384ad095e28fa030d799063a13fc0188033005e279c0308913108a4ad218ec4ff005a00c4019802f295215fc03088470fc2093c1438c828637246446d8aa5063613fc2908a31149a1bbc4b0831d08462a244f6864310d2283455783bb261e214446985f30cfe55c4331898a884728c401880330d9e18ec2d5946d13b50c762908a4d0dde28c427f802d006611fc250849d13ea283420086410776108c41693a1261d0c6e552891906360c7451845a990e6226a18ecaa5063a23449f385a8935b589c16e45a9806200cc4f6866115121b3caa485a913ea1cae2eb96c4863b4d2c9c68aae863724645058a4d13f61bdc18d86d70e490c6e39589ad0dde236c016803115121cb45188309063a0c6c4cc8a07141e27d44788a68941f5b140b38663155e55c44c54a0795121b44018802f140d282e4fd8919141a194c018802f33521cb483c8aaf06121afc03f86eb135a0d9498e8a07919e1fdc15f4a018dee50624fdc919141a175c2f98a8913f6194c019803133522abc3758365263a23449f385a90d9e28c24fdca4d121629a2427c6510776213a4fbc0f9302d27ce50299a91482242c52b49ed8be65cc24f5c3090e5927a601680332b55276e019802f09fe148426384ad1499246648c8a5c934b08d414d802d006200bcbfc835f100620043f087f704aa0af434597c89233269448c49d1806200cc36885aa939f1a7c19749c98f6623324d7c7b5095e2114c4e49a5935e2a644e48a270d8a2a544e58b0f0da626941a6879893971a44347802d005e05940c4950d0f612726016802f02c606243da8845144e271e257989c937f1bb4ca249bb857a451c12a49b9908a1fdcc4e869f057926ce31b906f27b2269a015c82f005526be52e8a2713571b2c257989d108a62b24d3c03100661b242d5400f801e39924d1c00f1a0123ce00788f29087003c42149a1801e36ca434c00f10d1267e007939e933b003ca9e499b801e639a4ccc00f2795265e00793b8932b003c9d14991801e54da4c6c00f2bcd261e007959e9307003ca194981801e50d24bfc00f285d25ee007932e92f3003ca054975801e487a4b9c00f279d25c600793d292db003c9e14897801e225a4b4c00f2559259e007935692cb003c9714029801e00a2039c00f00e5258e32c889492a3588c4a8495f9f5a474c20e91ca92b72aec563890b15812556614828917612546a809480929b0cdc1a94949811610524a2c73b3041250e29085869283519c29d493da892067c0cb90c6927315944e449378d96516a3d2c0430f491d36368874c8c6b0d9c31a416986ce05a216bc6cf05ad09263038248912b1bb444a493186b634ea444c661111124a635a81c292371cf4a7d49158d8a54a2487c6cf2f95242e3298d3491e318e491b48ed8c7260a21dec3d50779018e209806291d7036caf648e786de39aa212c59d08490aae15598ec91c301fca8246a580fe53d216cc07f05b10b7e03f82de85b701fc16d4087807e021a161c6a50d4e1aa435182c291b3054c0aa872c917b1cd4a9d48a58d9e6222450c07f2c0d22760448172911f191cb174889881663923d1c64732cd08f636587a283ff08f40ff48858cc25e82437d6d525c91fee03f92788fcf101ccd247cf86da66123b4c6d12dd51b7e32187688023058c68440078dbe614a001d8a12295000620e80030f360264000800700211ea61c9977085c301fc17047a581a63a8a3cfd17d2452065c8244329a6e649fc14d952f0c0e0ca23cbc30705fe0404c004795869a49da38ad0f70332411a36ec18f1fd5199630c861f08ed192e35186a909f1185e0a281430e251846877845521e517e60cb81951fd9175694c968726dd16eece08497081619842ce859b1c965dbc1ce84772ca264522dcc6471c960e7456985b9078e01bc1fd80fb2d6d16e600786ad0d4e08b4b4d88f327a6149cb5b44e5801e67049bf822d092e1984205940108ea139406d83ef25ba1a9c35b86ad0ba2149ca0384f68b5f67049bf822d092e191c2059851088e03841ce8e4b17160a5a288c73d0816125c32386610b362b3c1e48b8b0a2211da239c47308da18ca2d1c35506ae0cec16ec07f05b9165e0a697292c41144698a84732f3912a623080bd017212a404286632f4d13f6007976287570e341ea83aa89970f7401980d302861e2a261c31b2c0911c6ca9855c889f170c44284568837003c35787252f2e08bca7043cb85fa5574180438f8dca1bac71c42bb8d821b2c6f041c382aa113a0e0c31900fe0a9c97582dc827f097c12e91b2824f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b12420d569271a2e343d08bf29067058c0d7957910ce1f140588359034a02bc4518b8c8dd31b54a2b438b80fe16e45d3834d07160a9439c86e90d7a02a441981eb004e008c25c4833815201fc03682272e9e0b6a2dcc4af06be05942dc8bed0e1e52d45db470f82ca45ccc1946e98dd20d3438746e98dd21c3e5cc833186ca63540b183310f611ba64ac807f054a2644bf888a08b870a8c18c82dc815b0a6c05644cf8dd24c6443c929f0b86133c38742d983ae0c2416c482da11a0adc8c847a18cd208fc1b782032b5e239cc0480830509199633286848d6b1fbc43b469385363862164c2c903d11a2e322865f0cfd199e06c97228c13034c389870f0c2e53ba2f8c60d0c124b2a2f5d769083a1e822f3c5990dae1af22dcd4c301a91446119840331be19043f28692890f5aa406a447d8d161a5c4a0443581aa1d949b488652b21104e92c925483ff1754a6494a4828f1bcc2f586d70e4d035694281ff028e0354469841283ff07fc21a80d511a64d544098c73161e1d949b486970dc61834ad7836f054e057c0d9853f070a219c18487c519f1104e3b293690dda104a21ac8d3100a55ba0ffc8d32acd051e06a88d32b4e23142dc40d591a6201424393690cb21d94376936503fe10a4ad393550aca10d406a8667161e06d4ad781bd318d035646987650d2e4da4306853926d621ac40284870cb21bb49b281ff0852569c40981b524de15bc1c28387028e0f8c23f80d5050e085cc8e86870bae11f425d85e688fb234cad3887d189226144c48c6b26de4eb20ffc47d0d6a1d4c28881ff11a64d54409876526d21a5c371860d0c9e14e49b5886b0be22d143f1c6d50bda4bf4b6d98b1287a1c941fb815b00a91ad6288879908f9144628881ff11a6569c9aa8dd51bf24d949b48d9d0cb24d9c6244667ab4e4d54ab38c708be306d4cec4435886a2de22dcc7650dda16e223ec8d32b3a234cad3847d118a16e69aa93650eca4da434586010cb21d0c111447d91a6231423e85110eca4da434586010e86104a288c8d32b39134e37989770bda0edc39284ff09a511f6469936911a62314300847d2b161d9223ec8d326aa37ec0ffc56503fe1522209c6590bda488c9cc9301331107fe25788d30eca1a2c9b4860d0a722184422989d0cb21bb4371936503fe104cad387990a22569c0b5847c8a23144435a8165086b2cdc5aa936715c5088e3338e6083ff07fc46295650826057c46995a726aa2014243876526d21b8c3768223161e20b498088328447569c2b295af0a8e191c111940d0ea22122111c54712fa191c39e86590a924b9c3a883392782260462a41ff918a5594209815f11a6569c9aa8805090e4d949b48659086a16e40ff95af187107fead381ff044630ea2dccb0f19f64c0414e44358aca1522209c5650a92234c2f888c52aca104c42085b90aca151c39e87510ea6213421a92e7066a0cf489444358be2104c42085650a8e234c46295650b721d443a9884d069a569c3f18223086a4d946e28ca3178a5fac61d484d91a64d544099365109230e459a92551785212639e86610816125cce0937f045a0a5c03580db15a60c74a0084772daa5ea419c84ea8b7315942a3873d047e198c424897d2f52102c24b99c126fe16e42dd484983fe0cc43d893550aca15241a693651942313c59a41ffa602569c2b286690b3608fc12c873d26ca1d9437186ed3162199c3a8834d0402151c2078969081a5ea421a86bd03fe00a425b8da69083234cad39355161e4d943b293690dda20b498085e690674d9c68c482d8cb20a7460a9399183d17c620988d32b4e17c41988841095e569c9b2876526d21a2c37186ed0c021964c4e8dc30a221ad468d8c2126ce33f235ac6b50f32307a35ac7990bcf34649b38cfa8a23193c32c860f0aca152493b85110f3230ea288c5e70c9a1e6424b8c550a221a122f3c79932ea262461685e718d5199e7118c7726ce37322f8c4130aca17c43cc85488be3234cab3847da6aa2c3c93b8c708827234c402956b29ed0876c41954c839f08740e742238c8a4f02100c7390cba191431941fb83f617c462841318e02199cc589353079255d410081310d6a260c20994db08fa0214b214131aaea4d4c111820107921c0433398b1134213cccc78131029e259c4d1847c863b102c56980db025211da18dc73526d9062605080a3003a55da030c5f30cfd00ae030831b00560c72018c6f50a425062015c919031220cc329882d0bae00acb62865f00621bac9834833906600c43758651260d00c60188033136e2a32419c031006600bc9a588fb140a18dc36485ab314a1ee443e482d88a620b44d989f3151920b63759311329d00ae01589e70c6e1b244d3887d1092271c4ec482b8ca24c9a0c4c02b031217cc41589ab11ad20ae36b88692d8a41e432789ab142a28dc3779306831327640c4893e8f071bc439444c786be4c74466927f26e61d14348926c884700c401789b8863b24240308a19005a00bc18e81ad03150c763dd88c72ac90c6e030891f005e298cc5287b5108a28b436589c6849f175c48541898d96271ca5d95b4805718f401589e880c30c6c0308a2d12320c6c030895d14c60c74555802d006200cc32f818913e2150ca5a96c5336e52a435f85d7050e2a14c47884d049d0626016803111e22a1495f8423123e06244e6431d8ca2) (ReplayFast.packedGroup 6 0x45f253cca4f229d29de355830287170e2c91840ab8156457a370c4af0dc129ce13a851d8a3a44fa51fd13d214e06047e64a139426415c51f91069427284c51f817f1eed284e50990688edf3e9caf2433f8e761dbc19f43bf877e457a19fc6bd067e613a537d1f706f645ea535d0d5032a4722534c15b0a5d29960c18fae94b3296485343a988160ea2531d14f06f646fa52fc6a70d721adc4bf4a5d98f22aca52cd17b02fa44f252bd01f21a2066488947158e2a44f213ac27526292906520915a9463038402f4a299452443c863819b22cd28a65149129032a42e2514c191296514d602e80590a6927ee80489fb031e06347f349e9951e27a47ff8193217127a60c7818d1fdd250606d805e8dbb27a488a413f9452250436e93fe824f04fc0938a31238d293e842817d2229293684f8fc5030244ca4fbd13b031a43d24b3c6a513ed1dc6bf193f702e6259c3b84247a186067c80741d3848e0aa40e940158c420052524d6a11471290e207808c94833ed40bf9118947f05f40c18f8c941f283c7eb4a398c3618a42234a33866e0d52518c263234d28b615182da93a300fc4e8407180e228b2517c06b00ce14ca516c06d0a6528a64a090b487e70fcc1c9977a944f0df48f54a2580e258da510c22d1275286e73c8eec827f04fc0934a19ad9e26220b8c103066e05c250bc1330dfa594a50ac3ed07a1284e0c08f9c941f060c7b74a0d85460b72505c26906a528264b3847683a3582411281d10d79281e32491c293a3010c4e84771810611e22f5c7710bd528160cd90fe93f73fdc0c990b093a711e4208d40308220f3a2f5c9d30bd63fc40cf90aa93eb06340ca9126843f012410f807293d3453c0c690d4927b24f481a9167032643a20fac9e903e927ce8598195224527c631187728f3b1eac3ce97669277011449d49eb81822784022807293d327a40c7818d1fa127a682681991fa91dc62f58771032e06547ef49e78ee615724f0c9e113ce033c0648f6a93cf3e74061900a93c3032c06980c51ed90da637b836893b7089411582dc939f04f44e741f59fa641440c9904a838b07140fa49d1807a3fa24e7c141026e43023d3c139028a413a265c7a70995273632399c69397134452349c78c3618a42254211938e46f4108918a938f084c10b9184937346ac10591be93370a9c4cd4939895e24e24dbd00521fe066485d495b9f1233c23b8d0af2202064c7fa45eb8bd606740c8819b1fc117ae4e9818f031a3f9228ec51d12b606347f6451da21a256c808400b836606b457a40058a3a12fc002800b0bd51d66c2a86bc8c3306f437886190aee4dea30cc1bd0de21b543aa87590c325f9c3b8857b0e520c644db49b3a48226cc7e649b786e20d3a4d9c41d246526be1098217230d00061ee8000935712c4a4a99be890b05ac242499f8dae267a4d4c5211f29269e03f859b0e0258923f1c6f30fc526962c585871347055c07384fc858b01fc16249a18276134428d498b808a268a4c4c6290c4611da4c2c01d016d045e26880ed022d25a60ac852e92c301fca7e495d874e08f24adc18f1b7925664ad8abe92a71bb495b494b96d252d45914947a2c642440be9124928304949ff818d03263fea49fd11f224210747c5493b81b601ca48cc9192bf62c2a48cc16102d62d6a489c9131eee034c7b84913819e032c83449098dd6201a47dc86b0ad923c6854817d22f9236e0d7954f02c661c443348a18d9e4a94c19484d8daa1d64a2b854690831b3c3698cce901f3edc846818322b91e3e095878f24e51d365d28163156d031e6588bd5018e343a30ac5d713d5078e11a864103c516ee04a986a871709ec2308632868b044c3a642afa4fe4cdc0b297d30a7618544e7423d979a2f8c1578345174e2b140b1836f171a16ec5fb8359047a2fe41988b9912c60e2c3818bd88e1f181434785388b772f8c1a28ba710822f32272c4e50b7665f2301c1ad33e90d1611e834517f10abe11e8bf9055e2e9c1a2d28117c50abe157860317ea1b043638bf717320d341a246038e1e0abc5fb86cb17990abe407860317ea0abc5fb870f847a1c3c5fc42af8c062fd4562873f109a2e641ab8bcd055e608a426d65d2c4e10f2301c23d17f2180c4268bf6901f08f41b28bf88c0708f45fc836511422e341a2834d17320c3c11e8bf90dca0a9c301880f101621e492b97ff11b5180e3018ac491430d141a68b99061e08f45fc86e5158a1e261b1957111aa20543014345847a2fe437282a724ee4d6c1a28b8d06c655c446a881511421c145628b99061e478c1c296ff25c2510c3c49088908308f45fc99d7108110f621e92eb0b85236e9aa8bf291af14b48ec4873ac5656c2419d8b50e8d08f611e96c3174d08f64518b8d2d2a08f45f697ad0aa62f045f18bd90b7312c4c90423d847a2fd44398be2847b5b0c5d385b917ee02c41ac88a3171a08e45e6823d17c50da603f83190e4d0cb611c836906591c3e3cc85b9174e2b141a68b9917c60cc45e645b986ba0c943cc86d50e722f8c0ba816b158a0d3c0d6870f33622fb40de8bcd1d9a12bc2dc954f0dc22fe443382990de220cc9cd86bd1782497411898e88e1f2b145e68bb717c61c3cc428bf90cda2e32439c873095e2f32439c8730a76058c56248738aca4dac435947f080e2f32426c841119a4cdc426485184321e42426cbe32656)) (q (ReplayFast.packedGroup 6 0x41140c7913a867f05ec55a81b3204d08760b2821c864f05ec1aa842910f6149c37a85250daa25040ba834f152e27a2149c4030f7d0936149829500e505ee37a817b0e76093432f85db2fae51547fc8333066e136427084df2caa1b54348424d82f6149c37a865f0bb65f5c26c84e1064e1b5430c8645049a0cfc34285fd10d90c9e193817a90db262c4f4485d9242181cc88470f8666137a348c68733765144a2c8545027d124e99b93730e1d0c9ebeb84d91415079e30f86250d0905ee29386f509fe05ec0f38493064e1914214854725fa4dfc2af86911142376a348c64525fa06f49f48a23168237a46cd85c902c606b4375866310b63112193c4ff064e376c0d98691271a55a4370cddf0f42310a348d28f1bb50c9e3708ded0ada366c9cc937f1bd20c9c6ac456d97c637b2249c6f50a4e05ec0f3873d092610a40e1834d0a8e06f49bf855f0d224fa45ad8cbd035a15b2348d37f0abe191497e81bd27d21a4464f833116611a461b284af284e651443386eb0f762da4c6a8cc689271bd4293817b03ce124c34888479c5a0d94ab288bb24ae57449aa8dad273238a2348c4ff03660d943488a7f09fe36d49cc88471c75124e37a852702f6079c37083650926565442e460d8c1a5aca42ecdbf27324dfc7268d8309771944375948689271bd4293817b03ce1b841b2840518da12bcca286eb1c9a12ec4bb8c67076e124a370c4ff17a5079e27f81e7147a37bc0d986e11c0610a42a381bd17aa4dfc2e4855f0cc645341448c4c8dc351fc5ea886d0ad74dcc43b41e78e7a079c21481c3069a151c0de937f0abe1b842b58b65198a06cc2b646e18abe06f45b78ccb200e15b6089906c8ad715ac59d8bc5194d15ae27f925f26d606cc435856b229a11fca0787230d0d079e27f81e71c86371c71741e789fe12bc0f38e530d960abc6e0937f17e50abe36584af284e24844308637108a3924260839d27d9079e27f81b328e24e546e7937f10ba36520bdc2af02f6079c32292fd0dc234146ed856d1bd11b8632292fd09fe1b84450cddf108f1bac89c46e18c8a4bf427f928117f244e234cd2811bb5079e0f38d0305a7378c9418b3e83cf4a046868be3108d05ee157852703ce1914169817b14aa1a644508dac8d3305d4229855f037a24645ad81ad221905ee97e84af06ca1a64ca2956d02f6228467a46998d321bac3708b0e8adb194448442d3855e079c32292fd09fe06cc89c856d0dd621ac7de8b0e83cf0b4c0f38d1d1c5a0d7c48c927c83cf1ccc293852509fe229461681e6914b10141b28c6d14a634ba169c4ff05a606cc1b288a514ff15b43c29284914b13fc6928fbd11f51a460d9928f2ba10b4e27f82d303660d94c7c9395090e33aa169d37f05a50abe27f88a51a1e37bc6f286911c06191421481750a8e2d2c1578c708d230d74634869129e522962938c4f0c8a31ac6398a7f114931ce635842902ea151c638d37f0abe33fc0de81b318e131ae6358d311c5e0d740b584af080a150411a8bf098d7114c2af8175037a06cc6358d2718e363448864c6b89fe51c2628c66306ed313e6278e531a6262ec7174c4f89fe313c27f8dc709fe63e46a24c4f9b8e390a387c7470e1e1d1261dc6cd195530e60da8b3e8b9319142e442af82ca06d4cac82af10ce21b49cd856b312211fc9be8c4c914b3704450c66118721a02215c42b0d09211e6818cef27324dfc5878cdd064f4c849c641e7895e079c3659565118222ec422925709820e749f6832706be4d5442393991afd211e6a683a71b710c9e6948ce283cf360c6978a7b1b7e19849cc8e4d0b2a194437583271c8e00ec32185f303ce1a0c24f8072864f12bc36783a70c72228445284c1064e0c6c4234c2d8c8e4dfc6df8cf52aca0d7c45d925726aa30b46dd4c39a61223ca616c9770cba17b40fd884309461a0a5fcc6eb161d2fde1ad99a697eb11443424bf39b0a18f43a188c1108a13041ce83a727da39225f6c31f00e52f8e99c929d0e892f4e1b28bd328fd2f6628a886a97a71e1406a4bcd919a10d25e2c11311b51726cdd8685094623ca05ac8c3016a17225e1c2dd06ad2f061b1835b16292edea108276881b10342264941808a250205dc40f017529be5379226881b1034c3c4ba7832248a202ac6f50a4e015212fd1b504b6097c80e4b99a12a3eec0c091288c5b1874316844a878303c41e18d58871b0e341ea83c094cb29948424b8daca227a25c3c40b28411b860b586e096d705dcc06443988720e2a599d9e922f92b8eb13948c959f03f4ae24ac5a44e43dc0cf90468003033c00047978d761e5a559d83722b926861ec89a08fc719143f144238da6108a166c363059909e60428278943328645474ab18e465dca3d3c13d0f4d08062cd82008593089c16449298d5e24a2557c6f51a7d01561fb8054917b196c45e4aad82aa4bc2227c653089d2aae823917b031e44f2553d40f23bd2a960bf8e8495372a340ba446586c2119254cc37708792a5e37a84db05592a561ae99d094c71a9cb2f4351a136298c89741e783ce0d42531c1811f850ade85482b723f1025e04b8a6323912a3e314862308f12a3639e9542856f0adc8d2479d819e1e7213cc27924a12a2e845915b02fa4462544d7b3307d2a1e7eb8f6f03023fea4fbc9f722f12a168be913f031a43ea540d17b1f9a05fc89e4a7d835a) (q (ReplayFast.packedGroup 6 0x237631088dc9b7b198440b86849b7717345514db98246048403397749b6739142ff4dada6360ec26d1c7030795273e39e991e938f271c546862c8f4f1e9c4e7498d89ea012c4c64d458d461aa427b4bf19f6a351488c47ad82721eb24e7c9cf17e204ec8264d9d9b3a3de40bf90589b3b060c0be8f8e81774be405d844b00d6509205dd9130176112a6c2d2592639360e1ec83df245512361f1848d275e146a098c59b026135fe01f803d1fc5090673c8ee283fb07f41208982825b048c09095d70259146e1f1851a9ae714b48bb4d59a23642340c08fb69a9b0384a7284449a8b06048454d3f82a25d2a569c65f0c8e1cec545895b08661104ba387af02ce1a142fe8ad3052d34ee0ef863b04a91d863b0925e8c1b0c3c372860c9a6b1b94187829b06be4c2cb144cf986c633e492c95c091f7145447d4d3197ae02546b247e38cba1f8a697c7330cb208cc9a14d2987ae4eb2030c64300c133fe67f8bea9a3b05f47eb4d1b9c664b046bc4d13a71a35aa686d8070bfd0c9e19391de9a1312743228661332a4d7433f4cf58c821654119865519e9340633096512802221267fc0951af933f62ca865506350f3e01383ce98d314a44ca4825854e31a2226c4a10c8e113216ac3bb1072221c22e882505a933e61b19384919708d4c2187db26d64abc46541e38806184c0f1476190ca234c3b04cf786d20d3a67ad69331bd1a362c98da28c271a343094cf18dda521a677d15f1f7205fc88e4cc780fe331a671d6272625331e484872898d306fc634959a8d2b0594a9646138d361a5434e8612997b1d843f7c7ef2b6d32b6376994099431bac2634c9f8dee55640e1948098f3194470d426fa55e0d6cc69826e872b0e544a44c738d621ca2309c6130a7d31c62a3842898d717cc01d8ba70e59212632286d50f324f044244c69824a5762110c221060d319eac680f0987707ccbe846138e6e184a3f9c4ad0fe510c63658c3a8103028c96b8305088a10c43238081088d313e11f829692cf1cf44b34c2d9d5e3bb25fcd70d1dc514c6847915f02fa4472288c5110a612fd6ab88f5f31bd294e7778eb103063a1a416c82d23cd23c6478913e8c4b0a9cb63461f8c3e189433f428385064df24faca5313ea45925f9c64527c92fc63d389cf20d52fb610682172351271e725839d138d2e9e11381e896d72dac6aa850b1ad91496292903121ca066489245258a4a3fec0cd8fea93e727cc8849161033643022fbc5f70bea01ca208cba722f90abe20882af2f69104633084792f6a17b42084a43832e067488542418482290a5e9c043007a40f2529c9f514a509c6b6386f704e12da623a97bd280529de37b8a770e511df65b481910ef92da689381971ff927d65b489f5216d2f1638f87190d791a0e31086270d052dae28285011abd2da60c8818d21cd2ad60c7818d1fc527ce87189f2952f48a40ca90fa94ff40cc873819322c90abe1f79402848f0abc123991694f7009c01b4a7580da564a531c50116a929565a3850516790c1607197c129ca0c12529d10d03364312513c6a32f0916b62d681e52691283e071961a85530aa437b85e694171bdc1e54a0380fe58924f2c6cb0d921b3465649cda4ee06da4c5c6c30e211a4e39b869292cb1ad49ba45c78c7e171a484c32117d922f64798724914b513c43280d4914340440cf90c487e7198424b83f326fd2216b2880a12f82020423c487ba1523f3c0c1917c8c5b18b4228984e908f09d4a2c86848f7f44fc7e7818121511c3e507900e8c1b0d8c9fd957086730ce48368fa10302443219cc33920b605fc7be4339830605f47c8400380060ce48aa45c98c46186c1e3867e8adb1b941af829b333e498a0adc2a702b60c02254c0dd0951056e0ad96ff2dfa25941294527a47a49342e091ba8a4b06740cf90b48673000c51398cc864f48a41bc91f8855f0abc0ca819320610abe87281971fd505ee96199f880bf191c5fa405580be015c02a9409055d017e0bd805514c605ec29280552daa188c314861b0d4e149c37a854700be17220bdc0551c9616640bd832714f6288c53a8637074e27944be8a0312422952193c3271eba0152193c54f00aa1494b6a85270dea18a430d86a7064e017e569805e864f188c30d86810d0a128cb2c42af808e01149fb8a5c82f701542a481bd03663bb202ac17b0a4e1bd429283270e7a015436a8ab50f7e10a44a0854706720abc2ed870f2fad0abe2af8b3280ab0c9c02a817b050e1bd41578ddb144610bc5e5856d1bde176c4348ff928aa0d646f38c451b36164c11988bc8adb37b42178ddb0dea0d942b68d9b273237a483e93550d7e4c8419c8d58855f0c9caff805509fe0abc42384ff00aa0abc43d956511764dac92b860d24c121ee0bd8055064e13fc1578ab50e7a0d9443d855f0a924fbc8bc487b8cc24e6472686eb0ca2521c6c18647110a125c20584dd07e75e7c23b42af9c5e394c1578bf1095e1b2c6e095b511822114260839d27da39241d38d850a92273219fd3f70bd5015637a833f0daa0c9c214873d0a8e0ce402a84df0666176c2af4055864e0cfc214854702f61bd436a8645069a1cf443d97b32fc64fdc5468b6b12f65f0c02a8089089619cc1f9487b864e0cfc36a86f502f62ad4293852512821efc28e486d83660d948b243398e7a5ea44be833913011efe26d96b88d23) (ReplayFast.packedGroup 6 0x12447388ee91dce3bac75c841d091912460048e4b00663a045ef83dd09224f7441e820910ae3c1c75d89a11e0910ce182862b0d720c5c1a4407d80fa15cc7ae407d8c46186c03e9799312901f603e843306091a0e1758a5c886718ac35c83492ab20d5a03ec183086601f43d785d18c46186c2e5d7b30d091236268848c860b1a9c7ae86ad0ae61ca4182854baab25ad2182c175060a060c5fc85cb01c2152c1aa45cb9eba15d4550454baf32028a21cd55906a510ce35686230d4e1c942c8867d336e283a182c18302ea0a142b993970d4e1ab439482ff862e0902142c4391dd909e673582278d5a1a9cbaa970b0e51060e2bd86a70d5a1ca40ab857d030506260ab81838c46186cc07868480f3003c79b800f00f20cec03f96270b2e28b203cc0790306197c39d818901c2028c32383728313060c03c8227067601fc007865f04f20624323868483130a7c2a78189151509e60c1873b00f2197c1824227ad8605d20e9c01900b204720c1c079171a01e40ba873d2ca20cec152807f03065ebc2ae855f0a8e13ac21999a2820b101c6094079801e33bc007807903060414bf78548820b01e4007833b00fe074c0ba855d020a4a820e9c1752c324bda03cc07901ee060c0bb8e17113a1914323854a8307003c90a4079801e0cec0ba8e172fe2238403c822702ee0cec03f81eb0c8622740829758801f06f40c181d30c4618ac35c833b0b9609e4704800f2ca20384b1389db05ba0a5c17582ef0509003e1a686ad0c5218ac35c8175272e0b2c007808d1cb6036c70982ff052e5f7c1bb822d0d1509e60e981830676188c35c85990c36167c13c868108b626b22e5c1d3030615242e581cb2c4e30b22e5d6271cd509e6311861b04f21a021d4c05d00b617420c1c1d306760ea42e582cb02fb3bcc75a817d03063b64bd98e8a8b97074c7d983a888732a9476a43a983a6188c30d86810d0a3604477961284f323bc34241d3837a074c39c93aa83fb668c2e5976f0d05074e51982792ca2338c19d8dc104f259441a681fd146629bca3c864d26260b2c1d4855b08e628a4042876d04f6074a1d4c65f2f4610e49f2868484f30cec6e081fd00fe29bc32682790752285c2738268942f156c3358f4100ce285a1d4ca3313d10b1e22a8d2884f328cc989962713d105fe894916702fe3eea0feca33067601fc6e0834d0aba29bc326855f1cc20b2c163962709d607f423982791bf107f6a3c87030606280c979804906ee0ea472f81fc9cc30cec2ae8e6109de139c5014e6194663982732c1e7334529be2a38a6e88db11b47324a6f946629ba732c66108ce5e7c3424e61971a4c4a6fac4ef09ce1a926e0c54914662fb652c8dc1150129be5f68a5894670cec729854914660cec6fa82cb14dd394e1a681749c330d542d19363039e0bf26facdf5067605d41a685489beb540419d807f291a5944bd980970b2e24f221cc0dd08713706b138b8c9b0719cca484bed83122a02215c647085618ca222c3e31b050cee222833b1e692826725839d2cd2605451c433b9ca61114311957f067611141ab861b0d4e1d5472f96510c46167c342867f0b92511402e83ef003a28242af444597da1114730833a97db370419d8db91b46394c0de8445067659445f687510aba4a8427389e897db06f42228a5893732fb44dc4dc1888a55f47294da3888a06f419d96511b4611140de8df49b474ae44f4476b8c8e19841b9937e888b394c19d8e191b8211140de97b328865bfca164445ab8a041407e873d067a0cdc3a88a9b2cd2510c22280692dfe1dac2af855d0cde368a70cc5491b8348540de833b00fa394cb288337127a03f40b9433b867637040de8e8b1de605fc76c4dc18676386495c81bd145206f419d8cef1c320cec72983571cca39bc3a88dc09cdf06f45404e6586ae394c19a81bd1c324ae419d873d150227a43a984730abd386619d8e649b831cf43b6989695c3190c8e1433b8676186c3538dc115c21d5a5f7d7071dc52b86729833b0d5a0cdc2ed855d17de4ae408d8ae100de118c2e44bef837a2fbc19d4dc186763cd472981bd067639bc725839d0a96645419b8e1886770cec0de8dc0867739ccbf18e5306760cdc73a87511cf2157c2ad8cb90df6251466a84e7044308841804e799ca639d473987510ea60cdc19e81bd0e7a11cc73c840b139e19ac2ae893d09ce13bc5464e798a8e39ca73ac5491ce5022e04581729ce706f47344e6fade639aeb528eec9b474d8c6d14e69ade65232729ce53069e05d4730c1bd1b7214c2729c34f1cd128167298e61140a42ea734c1bd02ea33ba732c1bd2625064e85681931fe539860ca81912159394e8ac90db031a445a726c0bf338602f2724c6872c7e1a121eac3d507be3d12723d31b28fa07a401383ac9c6748241f1920e9c5b1a143438e298cba17fa2e5c6830b96668a70cc55b2f46157a094d915081604a41f94e178cbe19842af4df98e060c0a4f8c6fb13e225126fac54914b137ae27689890b2d146e1f193b10a35271e3a88753138e151a6f3c3530a6137566588df717aa313493d8d629a3733046f08d1b17cd3736331824d2c79371e19b834e9b8b1bd429095609b871bd436a876700aa1ca26e0d6f30155367695c81212bae048c012872d1b7e01bc2f683cc84c7367470b425f84be47248d48263204536fe37a979709f1)))) (q (q (ReplayFast.packedGroup 6 0x3d545258a45148e17647b0403d80120004002800f27ee090201ace8d000a0ea402580470b32166c4838925122e24742ec88828013001400083a90096012402386ad0d6e166c00488a7006a15fc7aa8eb2806b000400486b70d5a229c02c805d000a14cc2c740098aea0014000805d0b9100067b280010c361a9c004403381d200d2000c001037a00ca01ac3f7132900ce0008005001e00149f982b280131d5c2a48001800215d47b24001ade20004550980f000a01bc2e4400180120004731803c8003002430d86a70eae150c0198001154238240be8e53022e3944311861b031219fa000c04d272e186c35387571542382408d86b9006a0d3c16e81f71c960e746378000806b4e5c5508e09000a18ac35c859b0b3e56f41a5803511323a4cc708212809b1a9c55086ad0d6e1ae4359897f0c361a9c3ab804d006a0d3a026ce5b0d5a1ae44ed95df060d00d606d862b0d720d2c1858d0904e900ce2a19827154100260c1800901be15dc71396f90ba21adc35684f70d72166c2ce8107009a2a3c1e98f5500fa392c1ce8c6f1b2d00260c180092c4e0024ae3965114b9002601980090d72072c5fc80050b32167c550970305be2a441e383ef006a062410940098ba200220c4c0052dd900ce01981828003392c7a88e8b044e0002019c033062e00f6b138fb3154100ce311861b0a9a172c3118aa101c25b144ea803280131adc35c8107009a2972002c00903120012004c2791d1a012c02380050012392c1ce89071eaa08bc2bb857d147200f213cc00504f206263e8818905420a1411742a18312341c0024285800a15ec7ad4279a84600140c486ad0d4e268c394422f837a00120c4c6ad0d4e1ca40c48004822f392c2cc8af715de0e9c5754005800a3cd201ece4b0b320a82002cf5d000a015435686a7022e055418b803d045d01562908054845f14bc1fd8726822f1ab43538117050a09e4117428585920a141178e4b073a18a430d97b3089600f42a342c98c46186c7048684850b002408b8005045e166c2ce803d00aa67dc01a82139c963bcc7a88f011d6a3b6479182130996095a117d66d022f001408b857f00aa0fdc5344117800a1c8c548403dade2001201ac03d1cb63b92002c70d2e3e3d7430d8005006a1d9a002c0050a9100d608b8e5f00121ab42cf86a705921c9433e8034822f5adc00280091c960e746378b40800b1c3417f80051c960e7418280090e0a1ab430d86a70e4a08bcce6867d029a0c841ab93f51d560a147938f291d4e3afc3f88116860b002472586ad0b32186c35385750e4a08bc33e814d27ea12842318eab1eaa2c6c5a883a716790bfe0028153045f11fc00486ad0c36166c35387250bae19f411793f50942266448e8e8d120e23f447c86ef07760b2e200844e8543245c48283a711f10a161ea8e4a800b1ab435380050e51089e78082091e1500162a58565000a188c30d85cb0e0a15947798e4b05423d6201ec043007a3a5a0fbc6ad0d66012472d82ef14bd046eb8b9718800b392c7ac83df00121c147258f591ea23ad40028e8a81c7378c6cf8dfb1216375a01ace4b073a31bc72a8abc8013046c01a80e30012089c00481f71cbe3caa004c03501c605540fb83f70012015429740e383ee038c5f78bf92f5e3caa13cc67d0e4d038e0fb82791cd6038ca218c2c84f309e45298279272e540401a800900aa1ab431189e684f3397c0fb4227aeaa09020fbc22703ee0da416542279eca00d4004861b044e01543b389c2844f00243568623044e2fbc1429396844f1ab435381f70e4e00d40048227006a00240ba855b0aba3fe47688a18844f594450c86ad0c461584b0b86830ee507de7b281f7006a1c8c0048e4b073a18a430d827908960bfc6e180550a9e089c50d42ff806a07dc0aa83fb001214ba13cc03502aa0fec35686230c361a9c0e982788597575c01a41f7806a0024356862303ee2fbc9cb8055050b54044f341f7806a5b3c39180090d6e186c0fb84e11b86224c142854914910a1601a83fb0d5a188c30d86a72e0a09e65188684806b046c35686a70e5200d413c831925c109e6386803505fe00d413c83171e5509e601a81530d5a1a9c39282cb050a09e2165c43b01c65c1427e42858c361a9c6dc82cb0ead09e635686a70e4a00d40a9861b03a62a840709658806b00d408dc009037900d608d80351cd62824616403580121ab431186a704f2397c5f793972a02151c392872927761dcc33e84a3045e00d49bf84630ab109e60048e4b073a1ab431186b70c361a9c13c85490eae172c4e342798d5a1a9c392872904f2002435b86b9050a0e6c2af84f905d627c2142c6ad0d4e1c943948279272e59443598deb14b909e69cb81f7aca200242cd859d2ede26242ad41839c960e74314861b0896153208dc1ad1ddd01f674e8e9a801300247b240338d7216642cf845b178500260c1807d001215cc13c828480131ab435387290012054c0199559023500ce35386ad0e5210cc004c6ad0d4e1c9403e830503061594311861b0b3616745f78e6b272e0cdc2ba97e715425a6c004839b13525dba004d3970d4e1ab43948725045e1c147258ec10012501c3fe82ef13d613340198e711dd23a84775841d0282146a019ce812e2e2f7c7418e4b07ba00ccbbf851b041207da004ce4b0d5a1adc00487a709f2158c22989891cb6) (q (ReplayFast.packedGroup 6 0x62445d925706ca57449aa9375165e2d7ca9a8b4c831321dc5604185802206140c48b49095e163c2aa8b39011e118c58941898022061415d82ed0b1e154c0c4822324be2194462956485db15542c742bb811e0612111cb0302d6228c967989115a906265958b3d160a0d7420284b102d6644430392d2830b00442a6818517062d2425781892ada2c4a0c4c58f0e7a2d245c1818916fe02ec3b08b3883131cf45a484af1706191cb6d80bb16f62ce4375836532890616008854d0312088c15d858f095e0614a7186eb0c8e4edcb6d80bb161e2cd4240925e8577153400881890446163c25794e9057637cc45c8b55119a15441ef42bb8e7a191cb6d80bb29c61b8c3759419166a0b5c5b840bb8aa202ea111c2230b1d089e37684b10a2a22ec43b8abc8447088c5a389bd167a154465e8b2a8447088c30086050c6e52bc5a180311679088e99d8b2b13522cf43768365089d06260088189162a088c5c098b52b6d088e22d958683131534008858f16961cf405d85511676248431f8acc830b55b4a748b108177000432385630176102cbd4866126fe0fccb4c8d4d294e005205dc0010c8e158c09486611a9a4dfa008c0bb030a00442c78555031234946da81ad0ffe228c63041898a9a00440c280bb0b1e05d42a981a703121b2c37e865f336e176c14383590446058441a98448447348cc968d108313000400886f10a9a02ec0ba873b114655641a98188834f649468141898c8e197cb6d99b715a6589c764812102fa0bfa0c2d92701770044047c37104860a9c1b886fd0eea228cabe8cb9117e088453a82048023089c0478011031206b405d83f72b0502ee0d683651f2a36d4ae888d10fda36d48b3836f18c238545f4408f811e089c008818906ca058c2668f950576219446996d12ba255a49aa8222811f089c04783f7035a05d421c90fe811f00042a68011044e11040c489a91b6a574446987c3119a1ecc0d683650e7a378c38284cd082e1594aac8cc3054e044c0c58185011e057cad78c4718c202bc0d3812501760bb450984fd04c5110611380110312058c4d482bb10ce21943dd88d32ab257446cf98d519490aeeabc954d1b3d089e008822708820aec29b848c83cb01fc0f28e44891b123455445379f2a0622220c27500210a161b286eb18f1089e0c489a9050a5564113962702460484b5a8dbf14ee236401297b8850b06242a680112ab226a401886472db609d41dc85372b5e06b4142916b08824c4a29bc15f06ca55021dccddd0772377a29ac0fd09f10e6e0b1853a802306241cd8e431c06163c2a88dcf02c606b492f88670f761f14c6a8cd92b06000403f8e430aa2373c0088c7b035a1cf415284eb0e0656bc08195c322dd124632396da88ef4b0c687439b88ee06242c78551092239046db81ad2b6e457c46187ed0a6a0d5c00082a70e063bd403f86a509d62fac25b916f1c2a570c1cd453582ea349cc68910e892315440b185352a9a65e443288c5092114d60b18e011b4256dc97f957888ef15340c48477035a26a46db8de50e0a133420b8565006238dc83788bb118a4abc3de87b92ab23314c4c81131a4e06140c5815f011e0a9cad78c4718c60d6405781a7024a02ecb5a906920d613f648987a70a3502ee32396db1b3a36fc05d8fd488ef06244d4955908ed022e04595c5089511de0b1803108ee553443288c520de548c667447788ee18dc6fb447782c63684658957925fe54ba0c4c54d08ee0622251c8ab0c1112363f796d08313163c0c4848d0946378c706992d1c7d128e24685630816058c25184fd3266375a27ed6d70997219446996d0894700040b18e23035a65b463b966102ea565a246c56304ea0aec246937f050e12660d683652bf20e1a246cc1d1c1511f623e9526831312340c49464891b12346f28e0f325a3902246c48d08da21944629483092356dc5ff448d8d821b2c7004477800215342c785630c8e4edc9bf86612db63534094446d82c65534b6b8dd888c764844518ae488b70a6caac8afe889f54e43b286cb119a15ac55e443bab5e06da20dc0010cc21884318841a88671884313867e83c705940f1441b88da11da1fbc16330b63492182c1ad171e0c1462f43dfaba22cda1eec71110a21c4a188c6e70622178438843d5978e440a1e9c1632a050f1e37286c124e24caa1d7c50330c2042413143a9ada622ea1cdd5af18c50c760d68314862f0ddc23285eb2eb63e6a185c3a7077645a2183c1ad060b058c18a42ff804600da0fac1f5097e27ea16fc1632dae55e429e84031a910b260b196d72af214f42018d530aa235c2150d103220e10747c34285ac4e39344f4427981ee570a13ad32b04972194acc424199aa06da117c00101b62eda113c1751bcd084e1aa8ab283ef609c98941cb80021c6476441bb8dca34ca0cec1bb0efa44340ce901083771df48b241899cce60f4701418380025ae20bec6ab18e5046e000871f0b2d045e6e28dc2820f1abc3cb40e98c76092a026c04d1c2101f624c831c809b182c2f8403d8d52106a01aca891515002659283a716e500166ad90fd1ab900067ae800100b2001402b81bb00fa0002002c00100b2017400280090a6e0004004804d00ae005c96b803d006901f674680050752012c02480470b363d6476583af13963d2a026c0050752012c02386ad0d6e16642cd88a70a6a) (ReplayFast.packedGroup 6 0x66a42a181ad06ba44247c386fd2f5a228c9bd857505be0a8488388672ed6107c3e29105038e13440d148358c8a197c2a188512fad0ebe41a86450cbe66a42a18163035a60cc18a8861108a2e8c1d7910d175221462ba886932020a8241ac163035a0c545d047c78cbe62523dbcb01163212bcbd688a3162e1b4ec90874e8c676164bd688a30e9e648455d42c18de21c943c182c10c6516de66e8ce90a06337a0e3cc41038e365a2cfc08f0315109e2a188af2b721ddc3a993310aaa25242cf418b8efa150c0c585b70da62d945848b3f163a191456082350c821edc5b09559084d1ede1b596d1176a233c5978879093a08dc2c785d70aa24b145a646d38efa062c2db85430da605ac3db944706d62014aee8b19157a100ca8e88808f6f229c59446d3962a2c045828a95253221944698615ab4e4d540ea8b108b6f150cc9385b70c2a05840ba8ce68c2b19146708ba506ca06b404a8fa322ce3144c4a45b79a4e63446be8beb060b06b444141d58fc62c3a0c5c77d0c8a150cb65818b060a07545798ac1084e2d84372836509935b44187958d119e23543a78879102a1724cf383830bae0a1ccc5442795822bcc59f8b1d0fc628045af8b5d06ca120c95d935483ab109c25796cb0c8a13245758ab90b6e2c94b68958d119a1d3c99b81d50b9116de55c8aeb0c8a159436a87e31402252c59083650dd64d54ca288d1162e4f9cced823689935b2c94c886310ca4f9c46984c90b6e185424183652da24d545b98b7905931b6c1644615ada22b222dbd6d115f513263f18a01099216dc241938d16e116de9c68ac689934e3457c4427ad962c645778abd080613245a386e506ca563421381a089932c642018abd2d962bbc3f18a01168a2d0c1b2935511a223343f093372fd614f4213d8ab0e9d0c163be818b0a865b2c2db87c7060a323c08986d3084e180c6bc4427991e2ecc3f18a011aee35d41b2935503be234446793e70fee55cc30a82be860b062c2648543084e044cb65867b06ca06b4ae987b70f621f8492b98df26aa5b441828d1b2abe38e233dc60317cd13262a1818b0fc6109c08984c9258228047188365035a4d544e495d289931f8c369811317ca0d949aa88cf108a1abc37b84ab283225742644427ad962e5c2138cc10dca0d940d68bf522ce0dbc60444278c8a1ce43f18cbf06ca06b43758b970c8202549aa8bf511a22334604882f0f66172433195d307fe19d433d84268f8f1df40c585b70a861f1c25796cb07362194469883506625b4464b48358fc60cc49c68c948f8f062c25796cb02c60e6c43387bb31ae12bc1cd886511a61f1c19896d117391f1e257839b10ca234c3f18331271a2e6a2dbc77d0a865b2c2db8d5719160d940d683d30aea1f1ccfa8d5e8f8f058c3f18d5d0ca24d5444a88cd1aaa4cdc4d488348b6f1df4b6585b719522f241b281ad0f8e67d46f047c78fc6377c375935517ea233462187b33156494a2dbc77d0806058c29e886710ca1eec46985b731ae5b445e845b78806058c29e886511a6219c3dd87e331ae4e345e7418b8a865b2c322818b16522d945a58aff159a100c39a864110a21d4494c886310ca4f9c3f0848316ee2364ad78ae704661f1c2db8b7c8f8f165432a87c691b34cc4bf19806860f2b3457f8b6502be5f8cc198c6b10c62ddc9f3848283175b2c322873903150b2638086de831706b41648d7d1bca33145f58cff0226062c3db87e131be318c33195af0cea5bcc7b842c9860e0c7464d98d50f624dac164925f0b1e12746a94307860e358a45fcb0125322c1245cc1ad320d22b658a8b2916ca229e5a5889db0b22b3244cc29b02265bd2441c35d107d215e3728c5890a32bfc5668b65257e2ddc41ec1df33c50c7694c88670f7663540b1831d173d0c1e1838bd4906b4cf46a347ffa66225223f7c0110aea29f22d4c5a926dd1f46a518b328f7b313c27e47af92ea1cb23cbc0dd28ed1df600884a10a9900060008df48eeb0004b2147738002360a3b6c0011b4510ae000842a82530004094476b80021daa03cc00100f11d6600089ce8e27000469f470d8002259a040c00101011af60008c9e8d7300045f946b780022f121f9c00107e518b6000862c8d67000450146af800222b2356c00115351a9e0008a8c8d4b0004baf4683800260aa1c5c001071519d600098dc82e300040b842c580020b12319c0010eb1165e00085968c5700045564473800211ca314c0011235188e000966089530004254461b80025882305c001128918260008928838700040e1437380020dca054c001015117c600099ce8bd70004c2745d1800226722e5c001312d17260008b8a855b00041564089800202222cfc00132611676000979c8b370004764459980025ea22b5c0010d49153e000974684ef000413b41038002040a235c00108d5152e00097588a6f000497844fd800219d2278c00109e113ae000965285ef000417b44df80024a42246c00125d109a6000826889030004b2b44638002595222dc0012541113e00093e48883000491840f9800203e204ec001013910e600084ea87ef000426f42ff80022272176c0010c650aee00086bc84474c4c0c4d6271509061631f863d177500462a68011030a2d8c59f86cb0312163c2aa8b2f011e2c241ae88a315b6196c057865f336e0a1caf287e926e6520c560418996ca))) (q (ReplayFast.packedGroup 6 0x2d040079694855b12ac25882ad0e06374a1d9c48b06ba0a6c2a08d9b28aa374c1d98dda8a8315044028865064a2464abc8dda8a8362645a0448b8d3237ba1ebc42f1066376a052c0a5283d05a6ad3997b119d036e06d8d4907ae35bc6aa81691ae2359492f88672736122c6468bb116365b2c94d8cde862f1bdc16040db862e036c1eb8d6f09161e54646448b963605a46b88d550662359218bc1690b6e35c20d4c34f0f31036e614816907ae35bc0fb8645332a19840d48d091636625407280db02ea0c5a0d4cbb107ae35bcb658c8d03ee191411b85d702d235c40fb958d1ee635b44f68d6882d306a40fb8d6513be228cbd68c2902d235221ebc48b1ae2150439f88a307ad150624596c31ae112660c5859089172c6c2a08cdf0e7a0a9c2458d690ae235b436084991762255431f87a120fa35aa2b8c6f727da179ca0c839330bd122e83788bb26d64cac6b2436783161622196d2cf046a15c41978865091507de1968d6d03ee35c41b3866d185107de6b38b1b1762104c614832d1ada06f40da81f70bee337a209c365082655a22fbc365250d07de94d939b03ee4c0446a8d128b6f337c2a0d2811ac90cb619685411ae10cb619688a3185115066b386e50e0a2dac89c44b3895e23ea196c1bd06590d9e12c8366865b09641968367abfe07dc66f432d8dfa4dec03c8b1a83ef0c940fb83d684d736a40c541f792aa1bdc36a873918520d6c11c87e31ad619541358d712c2a0d9c1968dcb0706057c0d583090e5218ac58d81f7149d09ae3cc826b0c3202c46b39501036659ec6b243d79ade337c614835b04722c6c49b8d5486cf1964401939b0fda23549aa8265105235aa135c8a318524d2c6a489df1aca05a40d4d6c319bd05a6202865b015e562411c836702d618d40b48803100a150406887ed10721f0c259826b3306546c0d4820b07ae1eb216cc8c7102a230c3f0825105b20e0a1fad4b50a861284cdb86db111e6094343865d2ee20fd401085ff00d24b5a0eccb0503b22d0a2d6c6450e7252d42a199b70db60dcc44744bb86d612ea2cfc5950dde1fcc45841d995de076455e41b78b3e2b740db8ad115b606f40ba816b185d167e56b85ad15ce2b44472859f15b212b4bd68ad510ba2b6a2d6c8e50b3e2b643a79375119a4dccb60459f91ca2b4456d816b3352650c5734007804a001a299d8d116290f568368fd9031e416a163c2c70192062c2b988a3145e45f41ea9741302244fc4c2818f2091145ec688b1502c6349a163c2c703150a0646e828087f7575c43d42c787f603240388a2f058e15fc2b98297084b1a1c97a8aa6858f15cc39f854d145e15fc1b795af084a0b1c3cf43fb819201c451785730e7e15340ba85170cc666dcb62835507f614cc0a782132bbe281228bc37713ea06744c298108a0715cc0c54411882244fa23cc66108f10b1e5c394a328ee1e8416343d58fa22a120a3c73d06320a9c37b807f06d20f542e186a5028e16b220fc75f08c90b1ecfb8b688193062c29580c90bda0da429089770ae60b1cb6d868703f614a449d88172eba009439f835702662aca163c57f0413129c25287ae840f19844e940c98dee062c2b997d70a5614a4290857f0e0a00ac9db873f0a6e153420b864709ca373450a8183262a113c15380c90be601842f383690c4e107a064c73f2fae113c5e983d506ae50fcbf891912052482c846915d240a032409e82c7040e082410291ae889f0ddc0ba819c83074edc37b85370d0e237464185fd0e3a1c8c3528a0b06ee0a9c1ea8183083f56941ab834887ab0a9c37b807f063207043528302875f2d9459d8b7d16b20eec4d5430b895a213a160d5a50d59093ea7f824f0c0e18dca208ce4854337946ef8d570ca21bac31e94d2849f1b2ca7f87430347068c45d423b8c8617dc33f41f58c7a18dc6ba41c7a44a486c25f9092834f09bc45d41a3a6d6497c9618cda83171df40c599a90cbe19140d181a7167e2d340e38b610a061bf4bd688a30bb62cbc3a788473369071e3be81a3034e2cfc0c5859f33522d342568543163a191432f81750e721b5437897d7016221a43928783039615d45ae99010bae0bac3428517089e07d20d3c1a303161df42cf99a902ea150c39c81a719c2355c6b2816106ba06b445c910911321d442818c8f1af20b0437887250f06072c1ea41a783461df42a1818b0b3e19143e399a902ea069c0e3816106ba06b441f9109106a2f9c2818bd6838f1df40c5859f02ea150c32287c70346069ccd48d11035a071c69185031f3e02545d241c7b3523444322865f0daa1f8c378934b10d21c94587963119e6347cc80830a8347167c3be818b0a86068c3db877d0316068ccd481c7047612bc319423b967a5eb445184b10da62caa0e3c1a30efa150c0c5859f0c8a1f1c32f99a902ea2c14583929910c221149d0823b1622140ca9581c7024a06340cc97ad114627cc423900c8477014437897d710d208ec58641c78a0644dc48a8f8f0aea107489841a38efa150c0c5859f0c8a1f1c0ba81a30a86058c0d69109038e4b0c3d898a502124c4a0e3d9a919be16dc36a87e30de24d2c3928b0f049e336a0d1c77d0a86062c2cf86450f8e05d41d781a330ea219c9cd87bb10c620bc0b284030c8a197c39c81ad314a4c5c88484bf0462181c881842105da11fcbd583f50d15068e20181650c26) (q (ReplayFast.packedGroup 6 0xc42fd83b5009617f42f699a90dea14849db8729134a015c25b84b500b2268c4b89649007a153406c8645332a1a1439783cd0cc60bac02d8db7009e379202dc05b1b321f3c621405b809e071c1b68c3480b3012c29083f280af1bd429082bb05ce13da025c01b0062175c29083b33352016402386f5009613e435d84ab0aa217b402b89d713de278c37584373289015e290801b335200c42eb8059008e1bd402584f9095617b402b835900b65134431886527ce234c9aa8a2b26de2a0a02dca5b14c2287c3a5935480af015c0238045067d015e29080470096015c6df405993fe28f453885d51525015e02b92de804f052cbcb88928037016400d80d70dee016c2fd85fd0be6175c25084910c8e5e649db802702ce004403384ff0a421c7439181c30252223c35280c90ae6373407183cb006e2e0c5ab8b3906162dea01bc3392a02203a013c0590036035c37b805b0bf617f42f984a109225e649db805d0aee160427295590e26022c0398975007a052c53b817d09ee017c01b8271004e5f8cbb887bf044d017e25099b700be198cbb880271545022e37b93b700ba1604aac87130aee139406b805b0be6175c25084912f32039402f92f92ee21ea40f684f326620d5c56f8d5912b1017606b805b0bf617cc25086470819016606b805b0bf617cc25086472f325f5c02c80110aee103202cc65f01ae1bdc02d85f31b52223a00dc01b0093016402b81b880370164024801b008e035c37b805b0be61284323979901160174181888f2ee2148438e82a70546048c2b9862d28360ce40c1408b808a035c25089e112fa012c00c801b008e1bdc02d85f30c8e5e6420b93b70aca1c14391871f0632163c2e5977101161e9c225821f07fe13342a984f904fa0d6421782630a36284a217c92d121a24146368934830725f402480470dee016c2f985d709421244bcc83030532060a06bc0d700b2015c02d85fb0bfa2a7a10fc71f0032006c25c854b03a702c42b14183925a241c48e8917120a23f4364859e81af016cbcc84a101ae17f40b380110a42019c07099b70cbe198c2488182802300442c84167af3225e44b9801081af1bdc02d85fb0bfa17cc2eb84a109225e649db80df03a6059ccdb937f0cbe035c10f8973007a01cc4ba8cc70e26052c3948a770d7e2a8c0138bfd2ee2224c2b194b101c628d46188d97195a3682027c04f213a12fc91d42278ac60aa4a588b4b167a089c59f421f802e5db20e9c0df276e02720b3c05b01be17f414b405d808e012453b405b8942661c30f81d3089a016c250861f03a61134bcc9987043e0da41ab86f701c2191c33f86630c4e059c02e86ab052e48fcaaa970f09850e4e07094d080bb1c94634872680b7016402d805d17f5087ecc384a10c3e074c22685910a5614a410f805b17f5087ecc384a103a61644294861f089a191c22380e112e60894a1d821387620084a2241d383a612842fb41d38b0215cc294852b0a4213fc25086470cfe198ccc399c102ce1244bcc821301ae038410f81d30726265496b844f003e0074c0886f7054e00da1c9ca51131e28442178a9c83a716042b98521142a03240e9839327ee23c2109c5810942191c33f8663330e084c064805b0b6d0e4e293891c842714ac10983690245084ece084a102ce1484bcc86470cfe198c15485810ae6203c19c95012e82084c70c42a996ae06dc5c18b3916c657f41b189be842715cc294852b0a42661c323867f0cc61504bcc93b70e3608ac390894117f61144154839305760a9c30d821285535dec1d88369174e008c25c82a88bef661c323867f0cc61504bcc80108b6f015c14b45419a2a51d2245d8d11a4d10c6337866925f110be22980af07764c548208a1520790fce0c5858a878703c41e1825087a7501c35243138c2e0c4c1c243c78aee15cc3f743b3808e504a156c35b0ede2fda128c2ad1bde0eccb618d0481532f2c05483b31a0a0ab4aff8dee81530ab46f7865f1bda0f1c622828904660ecc682873d085e03c463288c30fc209440eb82a706e21bf492783d31682003c05443d3855a37bc1d98d0506e2197c927876d16810ab65a08431055a376c0b183c7188a0db40de81ad07e60f4c214833a88630ab46ed8163076634141f9864512c10fce6ed83c7188a196421787491bd90ab615685470a92376c0b183c7076634141f988cd266e55e46cd8849179632ac1e38c6718890ab61e38c4506da376c2a4865926d2233499b82ad07350fce1e38c4506da55c49aa86e51bd21f8c07843c78766341421783c707e637bc2458ded08621e8483e8de8891719141d98d050b922d041e381ad07e637bc1b281bd144656bcbf18ddb12f60f4c357833a87e70ecc68283c7168261747fc833a878f0ecc68282a507e60f1c6f798fd1682003cc2e43c789160fcc6f680f116820f1c6ed448b87661e5468243f3876634143ca8b411bb60fcc6f78ded085e1d1c45d936b26550fce1d98d051bda0a9403f842f31fa56b4378815f0d4e12ac6ed967d0e8d0f5e0e182da87670f5c1d941cf86d25204aac85fb2cb505560aa81cf0b850ece1d98cab1bda191424587e30ece37a45e583f30ca215042c4c0552ab115065a089531ba50fce1d98cab1bda191424587e30e7201fc6f786f12fae0a8c18c8117294251ac2ad943708160fca245c3b3195601fc34c8def053e) (ReplayFast.packedGroup 6 0xd6437888a300ae4d3c46188bb10724abc02e89c519e6305c43484010cb602bc68f845d07220edc1dd85d70831017631e97212ce22e2202bc9e319c230ac43481f52e41012e3658731004e006c9db8e0f335a35f4662863d0e86230c46093e7108a012c71e9865053215c471b83a71cee5522025cd7d0c7a29c4662865d0de6267c71b83a7297a2d92013c521004e1cb402b815700960166c07868680af148401386f520f21aa473e84990097148437a802720f21aa473e82088063009c55780313352006c0258d8b1ac6365402c863700be354c4908d7c8097148437a802720f21aa473e872d00ae017429086f5004e41e43548e7d0e5a2abc00d822b009605344cc809e8097009c83c86a90a421bd4143805d1cfa1cb40398741078a022c02585210dea009c83c86a91cfa1cb4184807f155e00c400d85912db60324ce98d891932026c5dc408b804e41e435486f50a4213e402f86ab0e5a2abc00d93b7013e08ac253808b189e0e54174834a80e7009c83c86a90a421bd427c872d0456017402f807f0d7e2abc018801b276e01cc06b845f0115035e0138521155e006c04fc54d0b21022e25387bc80bb1484013872d18020172039c0731cae35ec6c68d61193233ac25786eb0ca2227a039c08b00e635dc0fa907c81170d94002407383461d1202ec521004e1cb434384a5094e15f41d9897480b3009ccd4801b13fe14843968c01004e148439680578d0e1294025c4a712e9009e013801b335201746be85ed1aee19443758d570096035c6bd404b804e006c02e8d57006217ec1da804b0bda1bd429093b70daa19142148dc50316166c44b92df2df615dccca80d900ae1cbc02c8d4a80bb009c00d80310bf60ed402585ed0dea14849db805d00e61b5432284291b8a062c2cd889725be5bec2bb999501b2015c397955909d20bac0458d47011b0d9485f408b809e2c5c1988c8880e7017401385ed0a42006c2a6805b00e636346b08d510dd6144a039c01b0a9a148402d805d004e17b40398be3050a353a039cbe31a8d017e24e89a880bb006ccd480270062362c02e8d950c6e358c290854d00b624846a9405d803666a40138d63006217ec1da804b0bda1bd429093b70daa19142148dc50316166c44b92df2df615dccca80d900ae1cbc6a9805989d2013a013c01b006217ec1da804b0bfa17b4cd48521276e016401386d50c8a10a46e2818b02ae225cb7d85772e7e2374cca868500ae1cbc32786632ab21aec175805d08061cd4039805f1baa2d2a039c17508ca24fc0b1853280bf0d2c18e830680bb4edc2fd804b004e1b542148dc50a42062c2bb80570bda225ccca872f05d6049435d84ab2ab21914b7d88dd03561e6402c836508060d3c1a5815f2a2614fa013c04b0062148400d854d004e017c2c8854d0bf60ed402e80df1365019631e89e50e85017637a805c80bf148402585fb0dea129c02eccc706ad009e00d854d0a42016c01885fb076a012c38285ed005617f437a84cd0aca0174013805f0b22651c03280e512e2225cc07803d0d56052c27c8a7b0799019603280df240263bc90440658bf617f43828073198e4b7c04f81350296257c0329683042235fc9078e332efd017e02e85210096009c0ba801b0a9a038c02d85fd094e26642be80b9025e04fa013c01d02ea006c2a680e3006217ec1da804b0bae66a437a8521276e009c25386770ce215f466386831482048454a87f103b1009e290805b0bda17ec01083cd0096164402f8157004d017e2fd85fd11e65cfcc0780d903ce2374046405d8036153401885fb076a012c2fe852100ba164402f814902965cfc4d9405f80961484bf8805b0bf617b437a89830116017a0a4c04b00361534290805d0b2206ac02d8059006217ec1da85fd0bda1bd401083cd09f2192c6df84ab0d7600f44b8944d130e264406c886702be1eec93b82e90292061c900841d241105263e081b680bb5fc400d854d0a42016c02585fb0bda1bd49db84a70cee19c4663805d0042091404483cd06920d1c35d817d05d613e2071c52100b617ec2fe85ed1286162c4cb872e80bb148400d854d00b6012c2fd85ed0dea260c045805f0036153402e405f8a42012c2fd85fd0dea164402f80e512e2313caea408ba66205cc1e6853480bf2374bf2405d80be012c290805b0bf617f42f684a7133215f4097897500b9017e2fd85fd0dea14844a1858b132e263202dc49d3335016600d80310bf60ed42f685d733524edc02c855100b615dc214941500be390c71b83911bc9017e2eb808b01c6017c6d783911b69038e71d83911c61017e32b86eb00be38d406bc3651c35022e1dc8de280bf18e437585950cae10042eb86cf26de0e9c43a8e5924ae212c446935511361714118835908aa07cc81b95cb26f219e4117405b8096148424c80590aa2012c2fd85ed0bae00c4cd486f50a42006c9db847f094e15d46638429282a016c02f8dbf076e50943ba82310116035c71e8e431c6e36dc329863d0d19035e06b8daf0b5236c206bc4010cae115c41b883b2632155c44d8e308117377c6f28d990dd60b2a02fc3b51d6e393c6f189e5054101766df815d303e0f3202dc0590aea10a402585fd133214842fd86f5003600c41da85ed3352501c0a486bf1c9e0a846f14059809617ec2fe85210036016436a8d4507e6265c24440598036))))) (q (q (q (ReplayFast.packedGroup 6 0x5b0c68183751886197c16199b7050e615c59f42c38e0a0b0a165c4cd050a1c2c6f242c791463792161c00f167d0a8614d835f0ef2419a14cc32506d605840ba912884fb1b341b2828504fa37745e4863f251641f445d8ddf24ae4d943e58d98850b3744140d375119a4dcc13e8ddd050209fc142428186ca377c9aa88cd26e60a04654928b17910a061b29355119a4dcc14082859bc231945e442818be60da213fcbc904fa3774bc88c43059a06b459f427d8e7e41bc45d925705a655a4681938d0dc109c62a8813084df194432b8b452aea2caa12bc6270c420374220413d858256ba00ac599092e1dac09e8014826b15dc12b4017802e04d2135c01707e503ae00b80ea84c7005c1b3423b802e08ea12cc0171b99095e00b826a849f005c163418b802e062a064c017019100ce00b8032849b005c663422f802e22f2115c0171211089e00b824c843f005c4cf403d802e00f210dc01710d1084600b85d0841f005c8f24209802e266a0fac017133107b600b973e83b3005c4c041c7802e25ea0e2c01712e9068e00b896c830b005c44b4183a9ca5912094c76b025101260b2832c802f012400b417d97b215a20b9d24710b248f20b3c6ed1c090576468808b846633f2023c6630501011637291388033406c22a91b8802f006400b8045008e022a0aad02108aa47520a6c5e90ba505265129635052d050e2038a62827b529c20d41398272321457d8161195e3304c8c8cc102723214a23958919ae228c6054139999a035e57d878119a2335c06b8b9d0272302c66a84270d461d5209cccc102c632bc1b08233051260ecbd68ca281af2bec66880d719ad04d62bb850282670d941ae8cec82430364072849f0cc201a40358e4907921992080c8a3036d03fe32e85ac81eb058c24540638a9e018a04dc09b161603fc57a829b01ea0d745a78b0b16b6246417940ff81ea1ce41598319054601fc37b955906d20f4c0e183030b8617cc975409b81ea03fc04d8b6e81ff03d45a78b5b09621ce43af86ed06ca157407f8b1f328a139459840ff81ea2d6c3af855d08062b0c3208b4f06ca48a43768f631a5e040207ac25116b603fc48c991901e903fe1e186f50daa213402a87250bae0d345618af501fe21fcab9807116cd03fe07f8b6f0786213436a8ac30dea0154394830906ca1e1c090813315ba1964144890082670f0c07f8b6f109a1abc25b86d50dea01543948365037a244439c866f047e04cc2cb836f048656bc4bd95c30eb21d4c12341338e7248a4a8082eb09ea14744fb875308d504865b783651662157c70a922902030dbc56e40ffa8aa1bec598825116b612bc202853910c6219c3f6939b01ea090470a8ac281eb2464585835d11022b0a075c7390c8a1742071c51d2c4e0f5206bc33b08f5034e3f188a3013d01c637b87990c8a17cca0c85b500e250f2062c55f017f102c3118848817306f403c409f80fe1bc439d80b12fae0c6415183692ab217ec24083f706060554297409b86e2654a04bc4f109f5022e0b989e880f75d3402a92b2808359446774013802601048a7407387de36ec2e683ce80e30154534404388ce12a2020c1bd00e6453c009c1ab00261b7453595012389004e8ef81b300e2476c00984cd09da4744b139085005e025c1ec8043008e022c0d580410f225dfc03d8406812f034c06580c523ae3ebcb6e90228083004c273809b1e3e01048df89b9043626bc8f082e1025e0bda03dc18b23b9010600984e71e3e05342cb82ef05ce01fc8d4820f23c200a635b97568027026c78f813300de004c8eb802908ce12a42ba91dc8053026c099814d0081004e04d8133029a01c4009802100520106811818f032e445403d91c88053476c2b380d3029a5d6c842802f00ce022c0d580b908a611bc01482f9012d00a68e889b92519004e04d813300ce011c00991c90322065c88a902301065efca51827f0051004e03891db07c6034c04d8133029a46fcbad9085005e019c036804701160be48d489b900821e349a887d90f56004c811818f222a01ee0d595012859004e842808b013e007c03d80831f5e299488a8013313e461c15881e8813f02dc01482590389026e03891db008e06ac07e9115031e064481191c90136119c8eb856705d60bec24c80f5004a3c7c27582510786672c36b97710e59026e07e9115031e408c0d580f514f2421408080ff01d60074012807123b6011c78f80b9017e01ac06e91d70ace0f8c04d84cd09de5cac8ee99cb03160ec42f383c28137011c45184990ac101c604581ab1e3e053c04d809f23be47248df97452e5e1384b9491150046007407f80f505f60be4359818f210a29e44dc902300e202fc45185610ae64772038c02f1e3e119c23791d723a21e943d58257230e07a40f785e700e1027e04d82eb2391026e0c891152e8a477a045cf1f028a050c09c813d23b646fc86a908501ea5d6c17882e70586136c15d4073a3be15dc8ee40618c223fb202ed9b9053d015e32285c88097012c02b805d0de2176c1ac934b003657fc127405f827e0cdc86e405dafae197c37894190af2018202bc04b004e006c02b805d13da354c0c2892080bb362c83788bb26d611b45944057a9fe012e36580270036012c37885db26960d64aff80571966344414d85cf17ad015e02b8c81193a323c31e934f1176228c1378c0880af) (q (ReplayFast.packedGroup 6 0x696322946a829b0d746b082690956010424288bb2b6d04d60598d5d1abe1b9c05281351ac61944b658d61260e01020a2c0b9163104d615299a90df6552cc7e800f1631029605280b59146358a052cc8b06ca02cc6ae86510dd6133433180b5006209440d9935511a61f0c0528cdd05365aac58c40a586ca56bc0af8dcb034a0a1c05240b586ca1bac4ec89dd1abe1b1c1879355119e235443c881533ce0c4c1c283830bbe06cc0d883dc816702d409a8d6319162ebc0a28d5b0166357c187814d184e1e8414080ad19b905361b087dc828b17a4321814d31f64f6cc254135991602cc6af8603163102d605980b51ac204d40798d62826b02d46b0807f01661974af486f926f60a7c58c8135001d03ce06896cb19b902d60798cdd016a073c6b140b581e6337403f80b50dfe1b7c6ad82a30c1612ac6c8804081e701fc05a86ff0dbe356c31b80b31abe1b042b584ab008203cc6b196bf1be2351a079c6ff008215ac25594e8816b355402080b31abe1b0405a8d4701e61cfc05986f928960944296854516d6491205ac0411aaa02cc6af86c1016a03ce3448d62816b12c445196c3184e648466e40b38bda05146b180b300624d2c0208d551a8e101407980b106b202d4b618cdc816b05ac14d958111d102ce0a28d632fae1f8c6b089772ed64fb46ad80b319ba075c645863713ba54bc05a8bae83af25dc37985ed00fe0fa439384dd2c664acc1908842816709440a28d6301620d643f18d6112ee5dac9f68d5b0d923fe461381b301662eba0a2cbaf0fc635849808c2712ee5dac9f68d5b0c6e1d040f9814501b64e646a3933b0081051637688a881e70da464540d181a203cc6ae40d1828a03446af85d904fa356a079cd5f028a03442eb86e5085a309c11c957081a3357c43c86e533ce322c13e8d5b13160c2436180f30e020a8c4108baf2fc2169c06881d7184e0b7461d88a881e7357c43c86e504fa356c4c583092632357432885c503e61d7c19299e719160a8c06880f30e064f12140c5d70bb210b46ae41459002233c6ff40d193ba276413e8d5b1abe01d464582a30d861b941af88790e220c240688d61000a1fecb13987281a3357c13e8d5b0d861b9443c871106124e841af89dd13b201d464580d10d3e0a8c39c81451aba269c0df9873076e13a409284d71aa905161af9355119a49fca23804081e70d7c9aa88cd266e355458c86d90081034636186e50e6603ccb0786a11ac212ac39c86b3134e1c0c6ae8d550ca2176426740758d861b941af829b061e34d42b697ed00ea4c2c1508145101622ac0ee838333ce03442f1829084fb010413e8d610d2a2c6213ec2c91aba0d7c9aa8239919a49fc11c8b1883b355b434f81d884734a6c5d741d986d654920e7d2810081069e0d9835d070a0ca4406404180ba01040d3835480bb069c681805d1bc2073c6f281d90fc6009c6ef8b3f1ba219444a98bc883b3094459f81b5034e340c0b09584839f228c621805d1bc2073c12881b30c32069c6818b3f02ea648a0e7c05d1bc2069c68197992696355c6cc8bc9080202bc32d82390e6e0a243208e15055a1fa434e926680bb2cfc5e4805d1146069c681990518850326187835d035a58acc4c405d9bca2f240d38d0306be2cfcad388cd24fe4a6a020d2150082378402e8de5039e0b0c06485812ab209f465441cf8082378402e8de5034e340c42682d280bb01046f0805d0f32378c10d8ddd20de2f2410d8ddd2fae069c6818a1d016a32a413481cf09b2556202ec0411bc2069c681805d1bc6186459f81751171017606485772fad01060208c43058e069c681835f2b4e23349b995b71bc62cfc466927f034e340c322875700fe6264654404183b2094402082811bc901060ec8251034e340ccd48dd10082378c02e8b3f02ea15dc45c4281834e340c1ad82390cb21b9426387631bc61f6c2a18b3f1aae637c5e441d983b232a403f856504ff0a7c2a441d9834e340c61c98f6834f2cfc0ec82810f3209fc1528281034e310c6f18bc9051208cc31f96c31bca0d8c45a82d92b1507660d38c431bc207646f286e5050a378c45a8bc8850b37840ec8de50dca069c621957111aa205446887e106c609fc03f828117924954c6f82510eba355a0eccde104fe0a9403f8281050a378c0208dd10df607649444285ad9609fe140827f2fd2379213fc1ad19520a040d38c430c1a378414286eb1bbe09fc161c7991bc50a160d38c43035a33e45e44281834e310c1408de5167e0b0c1428ca91bc21b941878788850b0a14161c2811bca069c621834d1bc62f240d682cc850b0a046f281a718860a146f187e31792377c20986eb04a2006c5fa8d56850b1cfc1ab4281850257fc14286fb167e003c9bd428586e21bf4c058281967e57fc6f082851bc606b41404285808266a46e84281834e310c1b0834d19522f241878289070220443f697ad1c2a36620d3c2c7167e06b41b287a11bbe1bac32895af2fc6069c6f1879500ae32a40e386af1bc23614aa341a78f4256bcbf1873d07720a1432187030b92071c13e86b31951010602082811bc901060d38705099a010429687e72425010637e944b1146366462180af2056522cae58041167d069e26682851bca5b0c68182cb06ea310c37e82e128964dec6cc82c31aae18f40d3926485c3133436082510fce53ca161c2851bca) (ReplayFast.packedGroup 6 0x164c94c85d5294a678c431886110ca175c10a83e7105e211446284212b56243c23f80cf02821e2c3e680b50636193c081906f19b1040e322867e816b072412481e0814b12bc11a829b2fb60cba050caf3158256345b0405d95d62ae4ac68b2480b75b2c01bc13d2d8600dc02d855d016a14b40de8251028620c202dd6c3027a00dc050800504d2601402e80a500b62fd40ff81030f420a72050d4b50a8616b41fa84a10db61e8c331823927c1016e1348365027a00dcc02864515de2d1c2648abc806f04f413484cd006e2bbc48188ff06ca2d1cb68830f0d8e1b9446788d510f22054cf392630bae0f9c137805b0aca2af41c28901062606c4146879080b704f401b8b4704d22bbc187825103664b1a01bc13d016a04f4134805d00b6028401b8017295204b400285ad07ea1284447812faf76084cc12412d82060484052c0a517a1048632c85108207301c3018c488143198c02b95af0b5a1ffa01bd2490e0604b409e805b054e191439c854302061974090818b0afe147c01b99c5304e028c05087510d0e01a4010801f1a1900de3818037101e056c3a884db08b5048639c8645027a016c381812d0a86040c32e85830b0208e43438121037201bc097993682430014381813d04d2017403580692d1a17fc36d8a0731c6090c2558359289a219c43287bb11a64d5414241038cea093419c880f0ffe1d6202dc703054e191439c999500b6198424e855109ca221410781031a12167409096ff27fa062c01b84e30601040e39c92772b5e1d440818770827b1e643f186d504d2017439c827d0036009c002813d02ba07fc43388650f76234c142935506b2090c37b82a707a608820aecabd168a0a040db864102b90a7643388650f76234c9c68284827b1bdc09e4285979e02540d68163030d0a069c68b4484fb5b0c214854704a206f406293e884d35b0c02e8b4b035a058c134879917aa0c546b1801b037a031488695012fc648a41b08c4d00ae071c3574269ad8601747008b4b02c606b46588bd5062a358c13494b50b5a03fc36d86631bfa37dc62685d91ee509a605a8b4a849b160c3428239b082603a117c40b0c5108b6a46801710f5005600a855e841f575cb7b818a83ff058c9ea41f3ab7603520ebc1bd00f261720a2c24d00de08ba018c6450d7200c4342407d8ca6621c11882d480cb305c0db807d182a041460c84b100ca1414a394105982e06dc0ba81ad02c644fc89e8577221d01f603e8c23020a306460b855333da06da082cc1300ca06dc285990d182d01f60a28c2100fa019438281d71822016c08280650e0a051461081d7182201f402d8c1903e6306c3e58b0f271a07fc46941f380fa051461081d71822305c032870500b630644b7896b03e6304a0ffc78524de06da0f9c6c30dca12bc25994a50a2a128c0be405b8c8a665411b822d2952016c13896e280fb051461081f31832150c60781d71822191411b85d7182e304c94c85d510ca306c469807c83e706dc2b2875f00ca1c141bb81bd00f221b20ebcc1718261d840324145982e07cc0eb88c480fb1f2c4e04065983e0194611846500fa0a740ff820f183206cc0de8144841f304cbcc8c0f00ca308c0138c1519e2305a0ffc07d18220194611846526ca23349b98c2103e7304c3659483170901f6032837708ca48a4032807d182a119460b855d18260194611959518425e646078cf10ca2075203ec0651846119403e8551182e306406a81d790ca304caa781b680fb01941bb8465245101960328c1128aa086c60d80651822305c9a58c19182a19ac6098501294a303c323849726fe6704248807d26b9019660b86f103ae306410d801b1836303c609929903fe0464432807f1842231403241d7982e304c92f88670f76159422980b12fae156c0eb89770e8217b426e82e90e59075e6098c170aca027c60198d5036d073e2af81a7a00e44320a6c1bd035a03d60ba80f5221905161bb846522cd050e1e1814314a904d69408b1c822f1b3cc4984c081e7553429e8403000903a667284bd1925034638186b2816b018c12840b3835a0584c8d835d260902965ca86031579018e19d81b526c100c606e838a800b001437e80a504a200c46138361036602cc64596c319ba5cec9cd88c700c6358405a98f71abd02d614d821b0daa356c0748bae80c7069c187906f00c6357a059c005014a1bf401880b326f6027c0a240a5800a00c461380a519ba66a46aa97ad1a8e16e402040a5ad8600160598d5d0062309c32a8d630dd60d8c0528d61039e4c7466e88d50e7a205405a8c8b000a0a9c2b88d5f11222c6205acd63039e33741528baf016600c46138d63014a357432a86eb06c6358498e88cd26e6073c66e873d18ca00142b88d5e814b00c46138d63014a357c05a8c8b2b1a2eba05acd6301e6029639c8031184e358c0598d5d0dd619543cc80a519160d3466e827d0dee55640e18a98814b191405280db022e0c2445b8bae814b0d8c58c848f11a21f843f68baf1c2a5fac2098d471ab627b41284031816635740188d550082228c6b1865116320d940b1889480c7086c6ad4031814a0344020803119ba073c05a4031806206946b086f50e7a15ac25584b7096a018c66a8d6280c7198c0598d5d0dd653549c686c9267221c46ad8d4702be190c031820e81a302946af813519ba03446b199a9029a))) (q (ReplayFast.packedGroup 6 0x2ac23785651e6e036442a8667328e5c9c7dc95cb223a021409e83eb008504f679b920d242a04f421882ed087e5daa09ec185003a43840ae908f026e480cc9d841d027902ae0a0801d02da02ac1df416da42a485c2bb816c828348540a0809b0aee485a0a0c141030b061490b8573242902ae0ae9651015506160de915f02df06b40d9809a82db09fc2a4807f0daa0cea0aec15d003a43840b6911d030a03640b74185a42a05742d8921682df0664815416dac4605760b6815d242a09fc03f96f282bb05740c5801d242e05742c897b7077d05b688e915f003a0634870415da2be0074870975502b7063488e401da42e0074b889214819758641a140c38296593200ed07722be030cba2911d019647a40c781912e5e40ac8ff801d11d60dfc00940cb81865d1406540c381860502065c0cb05d647fa0a0d2150316026a065d15f03224472061d6270a622b3c055405382761344901921907b600b401f815b238a032c1d5881f10322024411838d077a16f42e085e108a646c40618052819700fc90c920309a204ec0ad91c509fe0f6c01683b702ba208c4298519327e17943bf80cb0282457a0aec15b238a0f6c016838d077a16f42e085d90bba114c8d895a301875904061902a82b70f6c01680cd04321e2c3bf95a31036208c1d585d90719050627f818507fa0504b01414d8af625a20a0c583242904f63ce961c825b08a42d9961e821f09ccbd840a9826e00bc01f83d91325026e09681b70136228c5b7409b8136043c5ad8365015104be1d48c64825b04b45b783610136043c0548b5a825b04b458595ff056504b6087812d16de19642e38ac2825b0c9404d82b304362d9c09686f10e760a8caac831906aa0f5a096c10f0c6e652457a40a9ab2a02a2052c0a51bed04ae5bb94a51695047e0c58590822f1d7c54a4111aba24bec70a410f81362db2086c42d16450386c13864d288a103c01080e129ca13f43b98dad088d03fe5bb800d16c9027e03f811f013d031e58380c7036e03fc596810d169e06cc55f893102d62d32086c10d2f5a2d62063c0c7021b2c1c9408b4c82170d7c11a953281ff2afc14486351699031e4518b588177160c0c540b5880e63e2056cccf2952336204cce5d2952399a006c099001a05d40b18091016a0d4c0568ed32232128400b801109ca02ec82a40b5813200340ba8163012202d42a185ad0cc60ddc2329124816b16840488099001a058c05a833b037a05d40d340b582ea006c0568739002a0532056c54906a64462006c00d013202b445d81a920de2e0a056c09925862c52006c099162a2bfc05285a1108202445668b81126624bc20b81df0c760034c404099815a02d45c18637014a2bfc2d088410122031c3138acd01321cac73640c797061cf425785992d7e2cea04cc0b50a9202b405a8b830c6e029404885a10f46026205ac0ad15fe1cf42d08091016a006c56681df037a401c00a9143287e22cc55340b5815a2e040528091016a101c57f8b81061e168456681df2cca2df40fd81f1231e4c0c8d040b595fe2e0418785a10b5a03fc56683f50cc635040ef943f30824c7c339918c815b02442d080ad0036128405a85430b5a223c09783f4816b1684048873d015a02d425083570022423c05dc0a5022634f416b8ca6816b1284c0180bb0f4502b604885a1016a15243d180ac816b02442d080b53006031419d40b5814a16840b181bd0b26157caa688670f7602d43f180c731aa332a063c1632a9a219c3dd88630e6a06bc46d910d030e044cbf18ca7173e334c0f784050ca665bc8a140b582c655349b5886b0abe06f469681af221a5bcc83691c11b1d02b60de855f0a92401c8bc4011abae5bdc008409992422cea03bc669047e0dbcc85400d815a1f5411a829b095e164c39a828d051e02d43c7812b074a0e843fc87f5021a1f8495787c9022234ec197811700ee05b43cd87d70132003205ac28f051a02b431d8379061a59c40868803074a5e2a052c5a1018e32c4048805b1c062d2c5ea86372a5e058c73688bb0bae4dacabc99c11b41026609e87928123024405a86d10b42164c39a810b018e12bc08789fd13f22eec676863b03be0a6c11a8345014a04b4a0b85ef04aa08640868077013204443cd82bd0ed21f5c3fc87f502da4f9c95787c90b5659c41d0800d0f26096c09e412d8536077c25785d70da21f7c3f087f70d26230c15c86e306121c249458d93287a3652086c345046a0a6c0ef863b095e1b449ef877f0f361f4c08b810d025a09543ef87db10421a4c957832f02de1f5409e85ab039a0e843bd413d8b7e07e2096c34500ee026208bc2350536077c31d86d10ed226ec0b78098814b12bc1f383e1022d01de03b84090149043e2d0810b018e02d441e810b0b42031c18e8acc821702d40858b4b16522b340ef848311da21fc0af87e52fd610ea085c0910bae02d4085831d17aa016c04a8e0302c606b422c410b8da2358c5dd84af0226077cc6a87b5108a1fdc26282bf09fe0c24187872d1b25024605a80911ac62ca45dd957310fa1ee4c6a40918baa02d45a5810b1c06016c048410b9696058c3688e068123343c0b2829b0c7228dc51d86d108ee06b41ae88750f625bd42d285a7030e043c08583a3073e076c0ee80910e0d02d605a8c9a820712bc1d3890f0282130205ac63919620e9c20189b1136a) (q (ReplayFast.packedGroup 6 0x473a076c08d0b2a022407280d90052160c02980470d0e175c64180172fae06ac00d802701da30fc59d8dab1aa6372432a86ef0c720d846db873505be058c201886303b6222c44382610b8903b604686eb0112039406c80290b06014c02386870e3e009c9db871907a617b4b18801b01da036c5968c3317ea2ef2076c01702e5023604480e501b200a42c18053008e1a1c38f8027276e1c641e987050bda00acb188c83018201a400b97d702ae016400d8565011a05cc6d2408d811a31d4bc78e20811b2744382923b00c24274076813b011a0c642a59733009e11149d993d109a2473c10591b680a70224014858301ca009c06c8069002e4edc34385ed05ca1c7c38c83d311ba0c64174828324420d2c1a781408053022402c93b70036009c2b28121094e039406c85870d0e046c01482e50d6e569438a402981ca320c343871f0e324a542f6963101b2037c9db80470256014c092802903a50496526818506a244ac22a8c31184a0e9c61b40538236036406f80e501821c1409380290886049402991108053055c014412b8236036407280c102ae1c140db8127025600a64a895a5005104ae52b8125219a40640cc9110824b082c12e903f20763f5c0548fea82434b7c044c089023d016602c811f094e129411596b480b3054c9db96b503960c7c0fa80588113129c25281c4807714a4295801b004e15cc2c0857f03e219143f18259024a00ec044812b084a609c06d81211a6206b47d041218242233499b81fe824305e41b1812126aa2f6a0bcd38d18a504ae5a68b3d16a606dc59684af18ad04960f8812b332902262b9857f0b02009c212803b03e214ac294864504b21e6436a85730afe160400d802702560224219867f0c9e049436a8316824b1bb436a84ff19ee016c256817906b24c7446793a109aa0494539417986960674358894081135f5c9db87170ce62884044819d06ee0ccc19a846328561dca044c0890bd61d643538399082904ae0f887e30c8a15fc2b985290a56009c0c0403b8ae65f5c2bf858109fe006c013803b084a05e40954181840e288411b412b96ca04ac594417983e21e6436a85730b0214ac9db801b004e609c0bc87170a6e0b0419c41798036609c2c0857306d20fea01dc52b0a5207c432282590fc61e6436a85732fae15fc2c084ff276e006c01393ed0be600ec64189ed075a53641128393030200840128e470dc65c94ab183af02f20ce20f8c01b0a99076621a88cd24fe035443281d883bb1bb4258851511761d1c3008605295d002e00581dd0271002e579814315fe1b940058aed329e233499b925f15dd07760ee81f115e107760058af315da10140a199e515fd002e0fd809b02862bfc5798aef00160d940f9850b03ba04e20fdcaf303f62bbc10a8aeb04262bc40fe8ae90286005c57f84bb02622be210ac21315e207f457481fb02862bfc2a1953515fa2be43288ca0842707ec579814315fe084c575854315de37cc57e421383f607f4574821502722bcc258944d0432084c57e421990ca234c43093a115e612c40a18aff0dda1b541af935509a62be210acaf302862bfc4de8afd0a862bac5338aee83fb07ec05d8af30cc207f457e86450a8619fc5778aeb0bae085457892990baa218457b884510f21b6c4f698c1027108560fd81fd15fa150c5758aef02862bcc57f802710ae04e20fec73d03f6005c0fe84e515d5084e579814315fe26f434481390d9227b457b41fb83f60b3c00e41fd95e607f410a813883fb050c57f86e50d8251a4b5688ba83f707ec04d8661093a07f457e8219042604e210ccaf3042b006c4f6802715d62794a308af084272bbc0a18aff0dca538c57941fdabd2191421485ad0db606bcc8089b315d507ee579814315fe07ec21a814306ca2bfa0fdc8cd266e2bcc0fc8aeb25322bba0fcc76b30a107c601381dc8287050c57941e18a0a0782094c6470251050e0a18aed0cbe55fcbd68ae902ea06f4005967a82872bbc0a18afd08a607e43af925f10ca2314adb81392fae012c2ad41438cbe07e45788645028616b40f881392fae005cce641f189622bbc575944d10c24e8469594b707762bdc1648af8828706f400581f10286078409c41f9a8aa2bb4cd48af30016026c57781dd0272101ca3841dd83e215240ee41f18f3207bc0f887e315f22bbc57f86eb00aa2bb42898af280ab1bd43cc8055283210a42a39803018a0d3a0f8c7e315f22bbc04d8af10a021bbc0f8913915fd07c63cc81efabfe0d3a0f0c7051ae50776005934683b7545447440e18b5a50fcbdd80e083a32e345404037834e00dccf78040839b0cec92441c9af122b120d8c06b00d2039c0728e2c835f5f04c1380a3312a1a1c03580691c51069e03f95e8831b1bdc0c6402985c600a20c6d559038610f205ec0bd0cc211020a2c07f028901de4738076830f009c0d24185827a2a1a0c0c2c503a1040e367810282db182438641618c5e095a05dc57f0175057631881fc82b70dbc4124081a9ca02020a0d0df2236066c8fe413daca22a0465a8a3e815705843a640858dea015439440539f560604840404380d232ea00ec043003a0efcb1680aa8087485c0558565030a02149038043037a50c2021c18524260074870856502ba3cdc233961700863ee41f883f93276014a042c0ab030a0074870808522be50c4bdb815a810b) (ReplayFast.packedGroup 6 0x2a40168b0f0ca21bac0038ba5035a59ac67c828726fa0412003c0a906ca025425780a9295202ecb4c86490046558c0168b0f0dd619442a19945000e4ccc66d4007a95202ec003810700de1924331867f0d0a1ce401185430cea558c0ba9699007e4afc00b86db14da39140f282d1173209b401880eb0556081a003d4a90c92008cab18175012a12bc05480bb2d3200b458786eb007e4afc00b8543083e0194ca2803b332a340411c9841000e4c4a01dd96319b500b60548095007e00b42579173073500b6054835f016652a401d80bb2d32025401f80230c92558c2a1894f17662f941c78be70ca21b149aa88cf119a2354422887924fe1ecc40a817501560c4c18898f1065644d4c6c966b0d3e1074049802d0a1e1302059c0a9295202ec01f80230c92558c11a80b3050e1a1433183770531041e324866302460a5434240a9a95202ec04a803f00461924ab1854301522fac5d58bbb06ba4b0cc4281ad10162e4433193830d0902a632480232ac6145c04a803f015203b607683051a4d03b6257982d10ce1eecc6b40a9a95219240119563012a00fc2a18ced1afa04cc4ab4007823a0b4400340958c9252a405d80232ac600fc2a18005008200ec04a8d0f00ae2f5204ad699012a2f445d08bcf0dca19444034095ad32100c02b8b0f0dd6049a02bc8cb03c60a1c3278684807f008c3249563295202ec2a1803f169600145828041157a0d7cb4c8293168900fe01186492ac652a42a18057162a00fc5944057a952150c01186492ac602ec02b81351601015ea548117002e192439c805715822c24b4c803b0c8208d45af8b610ca25844054810b07fe06dc597847904ee665202bd29910ce21949cd88d3288e4d54b4c8b0e807f22745b240238db600fc08394a90176150c95f864900b606140118057012a04e4372803700261a143318c59172e0a246044095a952016c08980570db619242a188d9030a083c00b81ad066203b404a867a81db03b407196511ee1015ea54818500b6083c2a18057191e35e4089830f035a421c02c907080af52a495f818500b6150c32480d700ae00dc9be40d78662035a02bd2bf2952016c2a186490dca00dc28993f500262eb41448c24804752a40c280bb00b6005c2a186db004601745928b1d036e1b9428980570cc62c5c30f8a6d15c202861b78242804752a495f81850176150c36d873902f202840db805703ce187c14a85f502465eac72280232b5d05e6a54818501765a6402d84af08060d9429c886511a65b449aa8b78820f52a4083817902fa060408981852952150c6c98e410b762ffa0c2c03b2951060601d8e0082fb00ec09c4179970200ee2f9803b0181041e0bc86db007e1c14a54820f0a861b6c324805b173e2fac566830f11b2041a0bcd4a9041e4afc05d85430db619241a7805b2d3223640bc8cd30016331464d95af0e6a100c67a8c0c82f32364382830f02f235f45b295af035a044c63195d330d2637a0bcc8d9020e2ca45be86412b5e06dc1198cfd10c64a62083c11302c660c4c24905281531b9498e88cd24fe220446887ed051257940c78cf8812f0a8c4d381bf0406025c083404f837a05bc8bd40158aca06f40d9832502ea0d7439c87990852013c05483770dee198c018821f0a8e00541a7851d2ab212041b440a98f320c942b280d3069d013e2b294ca806f0d3439c804f0086606c072823903465e4c32280572f5600dcad781bd30365eac11c86630b0619fc0469501004602a201bce4f006d013e1a6804f0a8e10a40e6404f869a05e4c13820f009d05e6c13822c801300245a34173952e45f2016c02d012a0a420b2c8a300c9055eb1387fd0b450556bb695cd003e54442a74153abae083cb7b858a8283136c068413bad0650fc3404137b2c22832095cd391bee362c0b284af3326218c43387e10f764e6cc46823c803310a436a86f70076006439440e98dca15942578513080e24e43628515096605f41bd80e8824f058c1b281a081bb1904935402f826e00ba05ec73d08c203742e480bc824b0d5400e41238cc608ea090cf7316ed00fe322834f0ead00be01f802f1c39046eb138a5881db573404840e9890e128a02cc15700b1030600c872c8153052c0ab806d00de18949b18a271b65008e033806d052e5f0c1ab86630c8a008c17f40919f9a06f400b8fce811b0224091808d0372039cc0d804303da06f402c980f03ce1a1c46e82010bfe52a495f8017064e54043df40898246606c02181ed00b2603c0de808923ee005c8fc40898112004c0de8091002e00744a68326812348544a68379244d023602c86f7011a1b543948d072bd102361ab801c811306f451f80170f7d018622489b31c9e001202cd80f00860c8c0dc80e7037a0064558868680a705d4ad284de809f069c7348a80808f2e4c1448c050c8a4df2015c0e91b0d00a60488d8a803302249db80270032127496f80e501b21a1c73282af0bda1c7cbb7801702360e5c998854b0a49006604481570372023404480e501b200a42c18053008e1a1c38f8027276e1c641e987050bda00acb188c830182005cbeb8059003603b44e885d7002e159491d8061213a04ec0278121024a0554054820b003104968e79239236e082c1f1977e8243194c1dd88b1207a4c640cf88cf091d013e00b8565247659d402784451bb231349d983bb0516)))) (q (q (ReplayFast.packedGroup 6 0x1bc02884af012a2ca4045956d18f9022e0458033000a061c0fb4095811601bc02884af160200cc00281f728aa08d40c399111911022e0378051000a069400283c1027202d463e406f80a201760028c91001501460118b2500770014638403380a213340198359000a06f4238805c80731904045403380a2133400280330cc61974330865f2f7606dc2ac83d106c600ec91e403380a20d64be68645007219fc0288033152a1914028835932e2002c011806e80671b5437b8725006650f2037cb61170212c41b181b7085a1724ad78b7907fe057c42f938c807301441ac803900de06dc1b197cd17822e04cb88023001501be33e803900de014454a97cf00a101be322805106b21334cb8800b0b92008c1ff8b61096201bcb4c8b790a722194469882b2f9a2e02037d9710016008c5648645000a2dcc09d81df234a5f342ae40398bae19140288359099a00143f180b10be601bccb8800b013206dc2e480950072156491e8365007502661b181211599025600284290c8a08bc2a3406f86b2024c0034051812a0014266805100dd0256028870a81271ce403ac3690be60632037c55d2451014602884cd000a1d7c0de806582de15748be405180a22d94002809b099a01940378b610a0a0dd40029841012a03ec0b7917680df001404d80152d862c22032cac100260a240804051800a026c266806500a201bc03a8b810a0a157456681b70512024cc208095000a03ec0b79174812b00140a44093800a235a03ac06500a201bc0af86d5000a2b340db8289099a1ce432286f7037a15740b783d3229a17c428e406f80ca01441b7851680a30dc4002809b099a06f40b7816b00a20a7c1a780d303c22c42032c065000a05bcac2406580b612c429d936b10d6001404d8501000a51fc04d405da45245f41be801280af00140de404f800a157c19c404d81fe001403840478abe45e201fcc7f004633ea01dcb3b16fa0eec5ac402d829e00b201bc16f26c100c6018836506ba321a018c02306ca0d746a1402b91a62702014c029000a151c0274029856207bc37440238e0a00141e180230e0a0ac4002830f036600c440e949d006e00ac8bb8005005100de0028037080e010201bc03105620014382881d0366001438282b1293a45da014c40700b62c12011c0050e0a0ac419d9695000a008c0da81bd006e00a402d40238032008c1588005037a0c3c8ab8005037a1c14002803a806f008c38282b1000a06f40d98031006e00ee5a5949d080e45da01bc0c9000a008c0d981bd0e0a0ac458a833b01e900c60d98005037a0c3c8ab402b82d60d744394023861e008a014c70505620cec089840720da575c8ba4023a58e0066002816e801b026c002c005001a0014b6181a700c9003600b96948013005c8be4007869e0072002c03100320014003803a800b007400680190062008c0038009005200140158163006e015c685403788061b94093402b80162c145a18b4711fe240c03a40298062002400c8023005200ac0058037299a2c4201bc02310ae0032015c023005200c4006801910ae00fa014c009001a00640188007005600dc014403f866204e201bc031001a008c01b928118f900de0068331004500a60058b0111ea2c9447b80748013001c0188019001a00a4004800b15722c8402e8b25061e59940db86e5021a175cb3340098052008c02d800d001200c401b80130662011a014c02300b6003400c80310052215c06b40298046016c0068019000e00a442b8b72805300c4005802300b6100c00c800d0aca18e41d3802910c621849f3882f108a108c939936f084256ac08188e315920f942f280cf0ec24f72014c0232532016a006c0190062008c003800d014a03fc667816331aa1ec401d936b306600a2004c0190062008c003873f017601bc02d8009001a02b404c830f325603fa004c0090dca00c401f806f0126002c011805b095e1afc05d8007061e64a48fb88b323460ad40264009812602ec00c80070942643c00492328127008c037805b0662008c037805b006212bc00c813909960e6a037c031017601961a7875a807f02ecaf440318046069cb658175002e66c401899eb007d015ea238cc901e500fe08b803f117e05ac079403f90ce21949cd88d3288e1852018d6cb336222b40d380232d96191405d99b1000e04ac0188bd517762eacc4292c3172221d4331938126dd00c601181a72d96145c32280bb336200c46768005046a0d7410e403180ae03b46874023804666c402096cb00622fac5b28d7d091603b2018c0230c8a0064cd88007035e069cb658017007e00c4560403f86ca010401f8b5d16c22c74584810b0a0e2cbc5af81310e0205a45a6403f835e00c60ba822303625e4c3df4023807e00640118007008200ec0188065003900c60188b6480771ce401d40658dca19141a7809300ca08f45ae958d00de316a049c34f0c8a2bcc5cb81ad19f23024037c6630b5a00dc3424065861e019456081ad06ca1834af08b890f422f92032c30f0dca5634b3396650bae19fc32e866318b900fe00c80070e722d8468d803b8a860fd4070888e806338dc6628d7d25822faa016c6f70d49008e016857d0176008a016c0bb034e001c2508041321e008c2c281532961008e3ad8645034e45ec1a780bd208e2aac0cb8dc7244d001e32494a90176008cab1803f2d32) (q (ReplayFast.packedGroup 6 0x66014805300320122014cac10033014c014801906ca00ac5f080412aca22ec92b937526ca4d545eb8bbf04e22f92014c1ad0aca06f40289323010a00c401498c706ca006600c8bd532ee5592029c70b06e20052025c0310039012656683652b2a2af2010ce27010a28b2001c69122f1000601b8051037a012c152873d00fe000400183f70042157c2338c4a804356b4bef8c4a80071cf42ae855b0dfa56b423382bb189601ec05b8021285100060de8051054a1cf403f813f0002165c2ae86fd2b5a1a941b89841000500a60de873d00fe04f40e880950052290c4a39249001e000417580488097014439e807f0786026c09e81d1012a00a4521894705d6492400080498aba00b43c14045854a1cf403f955906d21bdc18c816d001a17cc0e08302807b2d5401e8e25008a01240258da6808b011462a404b80f2014cae8403d807a03c44518c552d2a15546d395171c1500f603c8565008a315401e8d192506075c712403d808a31542b2806b007a012c466406b81721dda022c04511764abcc788d1924ae55a4b618e2480a71ad45ee40498092209c712807900a6036c705824b03fd014e11f873d0b31012668c8bdd00f20124705404ba6e601160228078807b38949c69569007a387a022c87717b900f63d08c5480332d9404f962d1c5e028402280230dea1484aac808d0032606c033803c808b0114020962d1c5e028402586f700fe5564029858100d63aa451f40a1808a010472095b71182211443c80a51c1e6184c0c92c5122a045408483090bae0e746628a0d00fe010c0d5804517d60054ac792a318c602840f540a5808a3904adb88c50f7200740d58beb002a00c403f958f18c656bc22d815f2fc6494c0e386231af9027e04f8009835a00248bd409f9c5e06d4028917a80d75e4c03592b3029a02762c09248813344fc87d81992091025e11f94e6812b589c09f4005800a055a049c0050551022e00293ee811300144934085800a0d52040c00516fd01e60028e2280e300145b1406f800a2b2a031c00516ad017e0028b4880bb00145bd405b800a2ce202bc005164d0156002892a80a300142a4404f800a2e0a026c005187901160028e42807f00145ba403ba3fa446c0c8915c806700142a64031800a0d5a015c16308f900a601581750052017c1234029ac4e00a2015d00f027e3fecb138d1c80532b3c3874023800a15441e38023003a00140ba802b005200040a5808880570074a80802b15c6523413c893c8057585c567893c805354040e44011800a0044b24807f01f1008e0028023078e04f438a4023800a0f1c08d814b2c4e4b6451f4019811a148c6904015800a0492006c4eb3021001600681ad000a1c1402b8018800b00140118739001a00ac014865f0102186400a86f1028a1e64315807f0c8a02c40b89312805700543cc8005006500a600a8799069a05d400281bd0052145c01881ce80530054002875f00521e64015803380f65562018c02b00ce01ac0068799069a05d400281bd0c8a1ce43309309044e0dcc1bb846502fd00ae3f18799085201fc32280050e7200ac24d822b010a04a42a3402b801a1e641a68175000a06f439c809306ee1bdcaac809d0386013a00cc00d000a0062014c005004703c400681b5037a006603c917c802b0014006801500c603c200ac005002a00649b04015800a1e641a796c30aba01542af400d800a0034011802901362b0455e94551576497c9b5886b23822b2400a95ff156d00a60068033157d008e002809b005600a4011800d11c6237c56480e9157900ae0068ac08053008c006800501362b041b280d510ca00a4243925f03b22ae455d80bf156d00a60068abc80472b34006c00d0066001459e805b00462d1c36a884d069e0c640424023801a016c582823500522d2c0208033167a008c0a1807f0546182ca2a84ab32222caa014c00d0082016c9408b04801b00ac0068005037a05bc01880290ebe03148be4029805600343269563001600a402640318056003432686d50eae00cc1a78589018d00ae006864d006600c4011800b0056558c063402b807600c4015800d0c9a008c0058005080e026cab1803f28aa05ec581403f800a101c04d98f9008a2c5201dc031000a101c04d99fb005500c6015803316aa00c492f886310ce1fb49cd803b0df63854b4e8241162100ee92f886511a6114c1ef8b80806300cc5aa8005005612bc006864d0e722cdc2cc823128aa2e040188289036e08bcab68b108063026c59b891f124612bc20b816f2ada0d940f98b1101aa10d4284850d045e1e1446888d5036e15bc3f688150cb209941338389041a029c9d6402b96c2001404d802b2d862c240b781bd06ba0014203916706ea06dc14483872b76204a015cb61000a026c203804516c90036002800d0076151c5b08023034e002a006c03b0056003402e80232d862e02015c005013601441b28486801b0144257803f001a00ac0378487289a2194469803106be4e340ea402b80a20034015806f807e22b2015c07f095e1ce4243944d06b20d7c20f8865012e00aa01fc00501360144019803f00de061c0d4406f91460014038809f023200a465b403f8066031c0288403095e14e443188670fda4e6c04586fd0bb601bca2a8359027259c401f8e1502c9022e25784030a724dac4358005238101be00281a480a3) (ReplayFast.packedGroup 6 0x1dc33782fd021e3922006c0432fc60a9c0bb80ad1d1e052c061807f0372603c69b84f1006601ac04e8205146a097c61a804d04ea30fa002c015011e02a4bf18017004600340bb80b3004a00c419e8005003611ccae1864301ee04dc71580a68037008cbf18015011e02a400680170166009419e80050036198499880b10086606c2bd80271c92399434387010b9a094a013d81b02ee0394bc98060804b0a9c93b83432c32237407b8239006900160bb959301fa001403682110c8607aa00dc661266205dcb2896692f662b3ca0f8599111266ec1a0815d00e6094a00cc003002e2fb2009c1412e81002e0098053009e01c400580810032009c03186ed096200acca2801b00b627b401f401b802601c400580810032006c02b8053009e009c03184b1289a219446986ed0112015498e860f0fd6017a00cc01300160204029804f00e2005439e806f00a200b40db836d003200942af939900ba4d5446880390079006600980710136014c027802d036e0db406a886500a2018c2ae8019114a5c5402b402d8026002c040802d0026014c02786eb26020172016c015047e004c39e802d00b61664009805700e2014c0278c5900bd00b6009807100a6013c289805e8017004c005805b00a6013c372806f0056663446887ed005a38540db4019802601c402d840500a6018c2b1801911d100b600980710016016c015805f0026014c02786e5331a00544669337005d00ae009805306ca013a005c01300a6013c1b2801300a6013c03880150e7a01bc005815f000600b42ae80512b4e234401d859900ae028401581b68077005439e801300a6013c0378231047e06dc32c803b007e164c31d831b007b07e402b403b802a08fc0db82450006004c03787cb00ba00e402b985111125944bb684ed027d00b6005815f0006004c038801500a6013c037849d0aa2005c031802d0076188411f81b70cb2677c46887ed007a00fc020805d0072011402b40418026014c02781b70cb217a49f5403d802a004c03785930c760c6c2d780568077004c029804f0dca1d9400980150e7a166402b80710016057c001855100c612c44669337289900b6009801500de08cc21d400b805a002c0098053009e005403780312b1a2732016c01300e200b4009806300a6059c027402d80fe004c029804f0dca01c400a873d29da233499b82090b3203ca012c01301164d82009c013037a00ec3af802500c900660af80028027009401d8015005a06eca76801900824c844669373119e4e844688013047e198c31f873d0e623194a41803d164a1a3c311859902b60dbc1ff8b3700fa2de2020c041007500b600c8025007600b44b28b4c805b006c01d81dd004a00ec06d83652ec1004e00c8025007606dc32c836d0026006c01689ed008e012446480da809300ec35a99de808f009401d8b4d16ba1bb43649938805b00ec0db836d004a1d7c2b1802d00061bb40af948b12c601245974013807600640978025007606ecab888cd26e600f45b08df3002501162348888805b009401d8b4d01b64cfc596402580760d94012802702de06f400a8051318e456c0008030804b00b401d8025008304bc5b0402d807600b404d8365008100b601d8015004e009402286e50dd62de43d08271005a06da022c027004a00eca71812f168d00ee01d8051008a00ec025805302de06f400a82a500fe1cf40239179014a2222022c05316ca2ca4a7f8b4a80770094029804b002a00ec5c086c12906009431f804500a60054025803b17021cf44608b4b16b22d94a318b2932ca24840948b3a808b014c00a804b0e7a03445b28b4b096e248459d8661093a15443b880028077009c022402fb1565532016c11100b604bc59b4013968e56dc02f400d81665edc2be800d2c4e24f2006c70b0046003450784950ac500362be809e8007000c006814b2c4e606c02181ed0f7e000c006814b301e004c00a95af036e0a24012c01900dd0036006913f21f6066c914400d8132000cb288cb50f7e000c02195df249244fc0019651012200347158cb5010e00dc05d80130d0e42a487d80ef23f2085c06684ff248642a41f19743012a00ba006d24700f2000e7b3803704d60034001800d033a1474016800708f60092016c14f00d1009601980370176003428e819d012600b401d98112806205c841802507da189c2464093829e001c034c07f02820bec352403b806e00340718109033a00b412795af016a024a016c00d0a3a0504025400d83120054542800d005a00ec01b80bb0b1500ee0068037150a098c016c141054e138c018809706910036542800d000e5944018964b0076256c17a82eb00160d24310862704f6110403481e91059003601b800d0b1600340168015145e2a1405b9810805b01fc01689f6801b2a1401b818b00fe003417d8410816f56bc4c240978c4e18c404b823f02c211d2057c0af14fd01864378060816b23c4059d501003902c649e96512b8603dca4640af8bf22282056c14b011902ae0ac808c8153157c0118562814f45ec87b8195244d029621c855c8143100c32c9369119a4cdc29c869b0d2e0372024c0af10b60124822409f802e523204ec8dd0cba10aa04ad4b1025a0ada03dd2292092067c87d4079837a15ec04e406b81ce039406c8dbc809306ac127404189262f32015d5af002900a64db8ab50325))) (q (ReplayFast.packedGroup 3 0x56bc29b8a8b028e00c2006c003002e00142bd95590062001c04682a700ce05445f883490306028a002c005000600342be804b00260544c07981b0086014c054866127ea3924380861d0021004e0028003001a15f40218017002628fcae6976d01be007c96f8021141a1cf40aa81eb304a16cc34340138546300411c82db2b5e0212006c019000b02cc002800d002a004c00d849d2f1201ea00dc0790b0d004ec0d804302ee02b44cb80130b0d00562c6849d302a1e5c8529627015d00360028015054e05dc006826b0036004c07e80310195006e0028173001b005404780bb000a010cc0d800d00f6020cca38e2b1a2e) (q (ReplayFast.packedGroup 2 0xc4006d50100e9001e00197e30012010c00286f702ea0a9c93b9481015601640568303040a25dc37b83030b9a0302001c0050006008c00b80070afa15e400895592b5e00c4bef800d151500460428a4115165944006d75b0051001e0068003002e008c002811f0a56004400380851e5a1af2008c6f70e7a) (ReplayFast.packedGroup 1 0x2c00e80030002003c01b4001810a1cf4018800d0001000e00180092c46000c0028177000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38560 : (runProg 6 (evenMask 217) (s38560,get4 s38560 0) p38560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38560 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,Z6932,(R u1 Z8 1)⟩,⟨(R u91 Z958 91),(R Z4514 u106 106),(R (R Z7744 u30 30) u46 46),(R u91 Z958 91)⟩,⟨(R u53 Z1874 53),(R Z5192 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2721 53),(R Z5787 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3784,(R Z7103 u46 46),(R u65 Z208 65)⟩,⟨Z1178,Z4674,Z1178,Z1178⟩,⟨Z2031,(R Z5332 u109 109),Z2031,Z2031⟩,⟨(R (R u120 Z2907 120) u128 128),Z6006,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4010 u78 78) u106 106),Z7298,(R u65 Z428 65)⟩,⟨(R u91 Z1390 91),(R Z4814 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2243,(R Z5542 u106 106),Z2243,Z2243⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z657,Z4230,(R Z7502 u30 30),Z657⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z4902 u78 78),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2493,Z5690,Z2493,Z2493⟩,⟨Z3331,(R (R Z6747 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z6979 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),(R Z4562 u106 106),(R Z7784 u47 47),(R u68 Z1004 68)⟩,⟨(R Z1945 u46 46),Z5233,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2741 117),Z5810,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3837,(R Z7160 u47 47),(R (R Z279 u78 78) u86 86)⟩,⟨(R Z1256 u27 27),Z4706,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R u120 Z2070 120),Z5368,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2929 57),Z6110,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4038 u78 78),Z7364,(R (R Z491 u78 78) u106 106)⟩,⟨Z1436,(R Z4843 u78 78),Z1436,Z1436⟩,⟨Z2274,(R Z5561 u109 109),Z2274,Z2274⟩,⟨Z3094,(R Z6494 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z726 15),Z4286,(R (R Z7560 u64 64) u128 128),(R u15 Z726 15)⟩,⟨Z1720,(R (R Z5105 u86 86) u106 106),Z1720,Z1720⟩,⟨Z2560,(R Z5716 u106 106),Z2560,Z2560⟩,⟨Z3380,(R Z6790 u47 47),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3707,(R Z7028 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),Z4597,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z1065 117)⟩,⟨Z1968,(R Z5268 u106 106),Z1968,Z1968⟩,⟨(R u53 Z2763 53),(R Z5836 u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,Z3876,Z7197,Z334⟩,⟨Z1315,(R (R (R Z4760 u78 78) u86 86) u109 109),Z1315,Z1315⟩,⟨(R Z2157 u46 46),(R Z5394 u109 109),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2947 57),Z6206,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4142 u86 86),(R Z7401 u30 30),(R u4 Z561 4)⟩,⟨Z1487,(R (R Z4861 u78 78) u106 106),Z1487,Z1487⟩,⟨(R Z2321 u47 47),Z5584,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6627 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4384 u106 106),(R (R Z7648 u30 30) u46 46),(R (R Z809 u79 79) u96 96)⟩,⟨Z1789,(R Z5142 u86 86),Z1789,Z1789⟩,⟨Z2623,Z5737,Z2623,Z2623⟩,⟨Z3464,(R (R Z6862 u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,Z7071,(R u68 Z165 68)⟩,⟨Z1141,(R Z4632 u109 109),Z1141,Z1141⟩,⟨Z2007,(R Z5290 u109 109),Z2007,Z2007⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5866,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3978 u78 78) u86 86),(R (R (R Z7256 u30 30) u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1340,(R Z4779 u78 78),Z1340,Z1340⟩,⟨Z2222,(R Z5524 u109 109),Z2222,Z2222⟩,⟨(R Z2998 u106 106),Z6306,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4181 u86 86),Z7456,(R u15 Z602 15)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R (R Z4880 u78 78) u109 109),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R Z2452 u79 79),(R Z5670 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6702 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z885,(R Z4481 u109 109),(R (R Z7687 u64 64) u128 128),Z885⟩,⟨(R u4 Z1834 4),(R (R Z5165 u86 86) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,(R (R Z5765 u106 106) u109 109),Z2675,Z2675⟩,⟨Z3531,Z6902,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z6938,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4541,(R (R Z7755 u30 30) u46 46),(R u4 Z973 4)⟩,⟨(R u53 Z1891 53),(R Z5200 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),(R Z5791 u109 109),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3791,(R Z7128 u30 30),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),Z4685,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2039,Z5352,Z2039,Z2039⟩,⟨(R (R u120 Z2911 120) u128 128),Z6022,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4017 u78 78) u109 109),Z7302,Z440⟩,⟨Z1394,(R (R Z4818 u78 78) u109 109),Z1394,Z1394⟩,⟨Z2253,(R Z5546 u106 106),Z2253,Z2253⟩,⟨Z3061,Z6442,Z3061,Z3061⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4243,(R Z7512 u30 30),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5065 u86 86) u109 109),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2502,Z5696,Z2502,Z2502⟩,⟨Z3341,(R Z6769 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R (R Z6998 u30 30) u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),(R Z4570 u106 106),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u68 Z1012 68)⟩,⟨(R Z1950 u46 46),Z5249,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),(R Z5818 u109 109),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z290 15),Z3854,(R (R (R Z7171 u47 47) u64 64) u128 128),(R u15 Z290 15)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4723,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2078,(R (R Z5374 u106 106) u109 109),Z2078,Z2078⟩,⟨(R u121 Z2933 121),Z6138,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4042 u78 78),(R (R Z7369 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R Z1469 u30 30),(R Z4848 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2285,Z5566,Z2285,Z2285⟩,⟨(R Z3101 u128 128),(R Z6550 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4301,(R (R Z7577 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨Z1734,(R Z5112 u86 86),Z1734,Z1734⟩,⟨Z2584,Z5723,Z2584,Z2584⟩,⟨Z3415,(R (R Z6805 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3713,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1082,Z4610,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1082⟩,⟨Z1972,(R Z5274 u106 106),Z1972,Z1972⟩,⟨(R u117 Z2784 117),Z5842,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3880,(R Z7212 u47 47),(R u4 Z341 4)⟩,⟨Z1325,(R (R Z4765 u78 78) u86 86),Z1325,Z1325⟩,⟨(R Z2161 u46 46),Z5400,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2951 57),Z6226,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4150 u86 86) u106 106),(R Z7424 u30 30),(R u68 Z574 68)⟩,⟨Z1498,(R (R Z4866 u78 78) u106 106),Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z5654,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3183 u30 30) u46 46),Z6646,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z817 1),Z4396,(R (R Z7659 u64 64) u128 128),(R u1 Z817 1)⟩,⟨Z1808,(R (R (R Z5149 u86 86) u106 106) u109 109),Z1808,Z1808⟩,⟨Z2639,Z5742,Z2639,Z2639⟩,⟨Z3481,(R (R Z6877 u64 64) u128 128),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3756,Z7076,(R u68 Z169 68)⟩,⟨Z1154,(R Z4641 u109 109),Z1154,Z1154⟩,⟨Z2014,Z5297,Z2014,Z2014⟩,⟨(R u117 Z2845 117),Z5954,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3983 u78 78),(R (R Z7264 u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u91 Z1372 91),(R Z4785 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2230,Z5529,Z2230,Z2230⟩,⟨(R u57 Z3002 57),Z6326,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z614 15),Z4190,Z7461,(R u15 Z614 15)⟩,⟨Z1568,(R Z4884 u78 78),Z1568,Z1568⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5674,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),(R (R Z6710 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z911 u86 86),Z4490,(R (R (R Z7696 u30 30) u64 64) u128 128),(R Z911 u86 86)⟩,⟨(R u68 Z1848 68),(R (R Z5170 u86 86) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 Z2693 120),(R Z5769 u106 106),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3538,Z6910,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z6943 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),Z4548,(R (R Z7760 u30 30) u47 47),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5224,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2731 53),Z5797,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z237,Z3805,(R Z7141 u46 46),Z237⟩,⟨(R Z1205 u56 56),Z4691,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2055 u56 56),Z5356,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2918 57),Z6042,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z456,(R Z4024 u78 78),(R Z7328 u46 46),Z456⟩,⟨(R u32 Z1412 32),(R Z4823 u78 78),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2258,(R Z5551 u109 109),Z2258,Z2258⟩,⟨(R Z3074 u64 64),Z6466,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),Z4250,(R (R Z7528 u30 30) u47 47),(R u15 Z708 15)⟩,⟨(R u65 Z1692 65),(R Z5072 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2506 u128 128),Z5705,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3355,(R Z6776 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3677,(R Z7005 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z4581 u106 106),(R Z7809 u47 47),Z1023⟩,⟨Z1957,(R Z5258 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2751 117),(R Z5823 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z3861,Z7180,Z304⟩,⟨Z1288,Z4730,Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z5381 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2938 121),(R Z6158 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4046 u78 78),Z7383,(R u91 Z535 91)⟩,⟨Z1473,(R Z4852 u78 78),Z1473,Z1473⟩,⟨(R Z2291 u106 106),Z5571,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6562 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4309,(R (R (R Z7596 u30 30) u64 64) u128 128),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1762 u106 106),(R Z5129 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2601,(R Z5727 u109 109),Z2601,Z2601⟩,⟨Z3451,(R (R Z6838 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3722,Z7053,(R u4 Z154 4)⟩,⟨(R Z1098 u30 30),Z4616,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,Z5278,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z5851,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3884,(R Z7234 u46 46),(R u4 Z351 4)⟩,⟨Z1331,(R Z4770 u78 78),Z1331,Z1331⟩,⟨Z2198,Z5409,Z2198,Z2198⟩,⟨(R u57 Z2955 57),(R Z6254 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4162 u86 86),Z7435,(R u68 Z583 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z4870 u78 78),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2432,Z5661,Z2432,Z2432⟩,⟨Z3203,(R (R Z6670 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z845 65),Z4414,(R (R Z7672 u64 64) u128 128),(R u65 Z845 65)⟩,⟨Z1816,(R (R Z5154 u86 86) u106 106),Z1816,Z1816⟩,⟨Z2660,(R (R Z5753 u106 106) u109 109),Z2660,Z2660⟩,⟨Z3495,Z6884,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,(R (R Z7081 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1160,(R Z4648 u109 109),Z1160,Z1160⟩,⟨Z2022,Z5304,Z2022,Z2022⟩,⟨(R u120 Z2891 120),Z5970,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3994 u78 78),(R Z7279 u46 46),(R u1 Z395 1)⟩,⟨(R u91 Z1377 91),(R Z4790 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2235,Z5533,Z2235,Z2235⟩,⟨(R u121 Z3026 121),Z6342,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4206,(R Z7475 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1592 91),(R Z4889 u78 78),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5679,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R Z3258 u128 128),Z6733,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z916 u86 86),Z4501,(R (R Z7717 u64 64) u128 128),(R Z916 u86 86)⟩,⟨(R u68 Z1857 68),(R Z5177 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2699 120),(R Z5774 u106 106),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3550,Z6917,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z6967 u46 46),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z4557 u106 106) u109 109),(R (R (R Z7768 u30 30) u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1925,Z5228,Z1925,Z1925⟩,⟨(R u117 Z2737 117),Z5804,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z250,Z3823,(R (R Z7151 u64 64) u128 128),Z250⟩,⟨Z1235,Z4701,Z1235,Z1235⟩,⟨Z2060,Z5361,Z2060,Z2060⟩,⟨(R u57 Z2922 57),Z6078,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z466,(R Z4029 u78 78),(R (R Z7358 u30 30) u46 46),Z466⟩,⟨(R u91 Z1424 91),(R (R Z4839 u78 78) u106 106),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2266,Z5556,Z2266,Z2266⟩,⟨Z3087,Z6486,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z716 15),Z4270,Z7544,(R u15 Z716 15)⟩,⟨(R u65 Z1703 65),(R Z5082 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5709 u106 106) u109 109),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,(R Z6783 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,(R Z7013 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4586 u106 106),(R Z7820 u47 47),(R u53 Z1038 53)⟩,⟨Z1964,Z5263,Z1964,Z1964⟩,⟨(R u53 Z2759 53),(R Z5829 u109 109),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z329 u79 79),Z3868,(R (R Z7187 u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R Z1310 u30 30),(R (R Z4756 u78 78) u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5387,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2943 121),Z6174,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4126 u86 86),(R (R Z7391 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1478,(R Z4857 u78 78),Z1478,Z1478⟩,⟨(R (R Z2316 u46 46) u47 47),Z5576,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6590 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4374,(R Z7620 u47 47),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1777,(R Z5136 u86 86),Z1777,Z1777⟩,⟨Z2609,Z5732,Z2609,Z2609⟩,⟨Z3456,(R (R (R Z6847 u30 30) u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3729,Z7063,(R u68 Z161 68)⟩,⟨Z1129,(R Z4626 u109 109),Z1129,Z1129⟩,⟨(R Z1999 u47 47),(R Z5285 u109 109),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2821 53),Z5856,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3939,(R (R Z7247 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1336,(R Z4775 u78 78),Z1336,Z1336⟩,⟨Z2216,Z5417,Z2216,Z2216⟩,⟨(R u121 Z2976 121),(R (R Z6290 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4168 u86 86),(R Z7444 u30 30),(R u68 Z590 68)⟩,⟨Z1553,(R Z4875 u78 78),Z1553,Z1553⟩,⟨(R Z2448 u109 109),(R Z5665 u106 106),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3207 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z871,(R Z4473 u106 106),(R Z7679 u47 47),Z871⟩,⟨(R u4 Z1827 4),(R Z5159 u86 86),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z5760 u106 106),Z2668,Z2668⟩,⟨Z3505,(R Z6898 u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3778,Z7088,(R u1 Z188 1)⟩,⟨Z1167,Z4666,Z1167,Z1167⟩,⟨Z2027,Z5311,Z2027,Z2027⟩,⟨(R u120 Z2898 120),(R Z5990 u30 30),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4004 u78 78),(R Z7290 u47 47),(R u65 Z421 65)⟩,⟨(R u91 Z1384 91),(R Z4794 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2239,Z5537,Z2239,Z2239⟩,⟨(R u121 Z3036 121),(R Z6362 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4221 u109 109),(R (R Z7483 u46 46) u47 47),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1611 32),(R Z4895 u78 78),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2485,(R Z5684 u109 109),Z2485,Z2485⟩,⟨Z3263,Z6743,Z3263,Z3263⟩⟩,⟨⟨(R Z942 u27 27),Z4509,(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z942 u27 27)⟩,⟨(R u68 Z1863 68),(R Z5182 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,(R Z5780 u106 106),Z2706,Z2706⟩,⟨Z3568,Z6925,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z6934,(R u1 Z11 1)⟩,⟨(R u91 Z961 91),Z4528,(R (R (R Z7747 u30 30) u64 64) u128 128),(R u91 Z961 91)⟩,⟨(R u53 Z1879 53),Z5194,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2722 53),(R Z5788 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3786,(R Z7114 u46 46),(R u65 Z212 65)⟩,⟨Z1179,Z4676,Z1179,Z1179⟩,⟨Z2032,Z5335,Z2032,Z2032⟩,⟨(R u120 Z2908 120),Z6010,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4011 u78 78) u106 106),Z7299,(R u65 Z430 65)⟩,⟨(R u91 Z1391 91),(R Z4815 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2245,(R (R Z5543 u106 106) u109 109),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6418,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z663,Z4234,Z7503,Z663⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z4903 u78 78),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2495,Z5691,Z2495,Z2495⟩,⟨Z3333,(R Z6760 u46 46),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R (R Z6981 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),(R Z4564 u106 106),(R Z7787 u46 46),(R u68 Z1006 68)⟩,⟨Z1947,Z5234,Z1947,Z1947⟩,⟨(R u117 Z2742 117),Z5814,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3839,Z7161,(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4707,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u120 Z2072 120),Z5370,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2930 121),Z6114,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4039 u78 78),Z7365,(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1446 u96 96),(R Z4844 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2275,(R Z5563 u109 109),Z2275,Z2275⟩,⟨Z3098,(R (R Z6530 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4290,(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨Z1724,(R Z5106 u86 86),Z1724,Z1724⟩,⟨Z2576,Z5719,Z2576,Z2576⟩,⟨Z3382,(R (R Z6792 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3708,(R (R Z7030 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z4598,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z1067 117)⟩,⟨Z1969,(R (R Z5269 u106 106) u109 109),Z1969,Z1969⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z5837 u109 109),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z3877,(R Z7198 u46 46),(R u4 Z335 4)⟩,⟨Z1317,(R (R Z4761 u78 78) u86 86),Z1317,Z1317⟩,⟨(R Z2158 u46 46),(R Z5395 u109 109),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2948 57),(R Z6218 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4143 u86 86),(R Z7408 u47 47),(R u4 Z563 4)⟩,⟨Z1495,(R (R Z4862 u78 78) u106 106),Z1495,Z1495⟩,⟨Z2388,Z5585,Z2388,Z2388⟩,⟨(R (R Z3180 u30 30) u64 64),Z6630,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4388,(R (R Z7649 u30 30) u47 47),(R (R Z810 u78 78) u96 96)⟩,⟨Z1796,(R Z5143 u86 86),Z1796,Z1796⟩,⟨Z2634,Z5738,Z2634,Z2634⟩,⟨Z3465,(R Z6865 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R Z7072 u30 30),(R u68 Z166 68)⟩,⟨Z1146,(R Z4637 u109 109),Z1146,Z1146⟩,⟨Z2008,(R Z5291 u109 109),Z2008,Z2008⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5867,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z3979 u78 78) u86 86),Z7260,(R u68 Z373 68)⟩,⟨(R u91 Z1368 91),(R Z4781 u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2224,Z5525,Z2224,Z2224⟩,⟨Z2999,(R Z6310 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z603 15),(R Z4182 u86 86),(R Z7457 u46 46),(R u15 Z603 15)⟩,⟨(R u32 Z1562 32),(R (R Z4881 u78 78) u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z5671 u106 106),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R Z3233 u64 64),(R (R (R Z6705 u47 47) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z888,(R Z4484 u109 109),(R Z7688 u30 30),Z888⟩,⟨(R u4 Z1836 4),(R (R Z5166 u86 86) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R Z5766 u106 106) u109 109),Z2680,Z2680⟩,⟨Z3533,(R Z6907 u30 30),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,Z6940,(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4542,(R (R Z7756 u30 30) u47 47),(R u4 Z976 4)⟩,⟨(R u117 Z1900 117),Z5205,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2727 53),(R Z5793 u109 109),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3799,(R (R Z7133 u30 30) u46 46),(R u65 Z219 65)⟩,⟨(R u32 Z1187 32),Z4686,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2045,(R Z5353 u106 106),Z2045,Z2045⟩,⟨(R u57 Z2914 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z446,(R (R Z4018 u78 78) u109 109),(R Z7303 u46 46),Z446⟩,⟨(R u32 Z1405 32),(R Z4819 u78 78),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2254,(R Z5548 u106 106),Z2254,Z2254⟩,⟨Z3062,(R (R Z6446 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4245,(R Z7518 u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5066 u86 86),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2503 u128 128),Z5697,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3351,Z6770,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3671,(R (R (R Z7000 u30 30) u64 64) u128 128),Z35⟩,⟨(R u68 Z1013 68),(R Z4572 u106 106),Z7797,(R u68 Z1013 68)⟩,⟨Z1952,(R Z5250 u109 109),Z1952,Z1952⟩,⟨(R u117 Z2748 117),(R Z5820 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z295 15),Z3858,Z7173,(R u15 Z295 15)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4725,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,(R Z5375 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z6146,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4043 u78 78),(R Z7373 u46 46),(R Z517 u27 27)⟩,⟨(R Z1470 u30 30),(R (R Z4849 u78 78) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2287,Z5567,Z2287,Z2287⟩,⟨Z3102,(R (R Z6554 u30 30) u46 46),Z3102,Z3102⟩⟩,⟨⟨Z758,Z4302,(R (R Z7587 u64 64) u128 128),Z758⟩,⟨Z1736,(R Z5114 u86 86),Z1736,Z1736⟩,⟨Z2585,Z5724,Z2585,Z2585⟩,⟨Z3417,(R Z6814 u46 46),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3716,Z7037,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z4612,(R (R (R Z7851 u46 46) u64 64) u128 128),Z1088⟩,⟨Z1973,(R Z5275 u106 106),Z1973,Z1973⟩,⟨(R u117 Z2785 117),Z5844,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3881,(R (R Z7214 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1326,(R (R Z4766 u78 78) u86 86),Z1326,Z1326⟩,⟨(R Z2162 u46 46),Z5402,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2952 57),(R (R Z6230 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4157 u86 86) u109 109),(R Z7430 u46 46),(R u68 Z577 68)⟩,⟨Z1499,(R (R Z4867 u78 78) u106 106),Z1499,Z1499⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5655 u109 109),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6650 u64 64) u128 128),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z819 1),Z4398,(R Z7663 u46 46),(R u1 Z819 1)⟩,⟨Z1813,(R (R Z5150 u86 86) u106 106),Z1813,Z1813⟩,⟨Z2647,Z5746,Z2647,Z2647⟩,⟨Z3488,(R (R Z6878 u46 46) u47 47),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3758,Z7077,(R u68 Z170 68)⟩,⟨Z1155,(R Z4642 u109 109),Z1155,Z1155⟩,⟨Z2016,Z5300,Z2016,Z2016⟩,⟨(R u117 Z2846 117),Z5958,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R Z3984 u78 78),(R Z7269 u47 47),Z387⟩,⟨(R u91 Z1373 91),(R Z4787 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2232,Z5530,Z2232,Z2232⟩,⟨(R u57 Z3010 57),Z6330,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4197,(R (R Z7467 u64 64) u128 128),(R u15 Z615 15)⟩,⟨(R u15 Z1569 15),(R Z4886 u78 78),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5675,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3254,Z6716,Z3254,Z3254⟩⟩,⟨⟨(R Z913 u86 86),Z4491,(R Z7701 u46 46),(R Z913 u86 86)⟩,⟨(R u68 Z1851 68),(R (R Z5171 u86 86) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2694,(R Z5771 u106 106),Z2694,Z2694⟩,⟨Z3539,(R Z6913 u46 46),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R (R Z6945 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4550,(R (R (R Z7762 u30 30) u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),(R Z5225 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2732 53),Z5799,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,Z3806,(R Z7142 u47 47),Z243⟩,⟨(R u120 Z1215 120),Z4692,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z2056 u56 56),Z5357,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2919 57),Z6050,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z459,(R Z4025 u78 78),(R Z7339 u46 46),Z459⟩,⟨(R u32 Z1413 32),(R Z4824 u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2259,Z5552,Z2259,Z2259⟩,⟨(R Z3075 u64 64),Z6470,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4252,(R (R (R Z7530 u30 30) u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u65 Z1694 65),(R Z5076 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5706,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3357,(R (R Z6778 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3679,(R Z7006 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4582 u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z1959,Z5259,Z1959,Z1959⟩,⟨(R u117 Z2752 117),(R Z5825 u109 109),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z310,Z3862,Z7183,Z310⟩,⟨Z1291,Z4732,Z1291,Z1291⟩,⟨(R u57 Z2102 57),(R Z5382 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),Z6162,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4047 u78 78),(R Z7384 u46 46),(R Z541 u79 79)⟩,⟨Z1474,(R Z4853 u78 78),Z1474,Z1474⟩,⟨(R Z2292 u106 106),Z5572,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z6565 u30 30) u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4310,(R Z7601 u46 46),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1763 u106 106),(R (R Z5130 u86 86) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2602,(R Z5729 u109 109),Z2602,Z2602⟩,⟨Z3452,(R Z6839 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3725,Z7057,(R u4 Z158 4)⟩,⟨(R Z1100 u30 30),(R Z4622 u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5280,Z1977,Z1977⟩,⟨(R u53 Z2818 53),Z5852,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3885,(R Z7235 u47 47),(R u4 Z352 4)⟩,⟨Z1332,(R Z4772 u78 78),Z1332,Z1332⟩,⟨(R Z2210 u47 47),Z5411,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2956 57),(R Z6256 u30 30),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4165 u86 86),Z7439,(R u68 Z586 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4871 u78 78),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2433,Z5662,Z2433,Z2433⟩,⟨Z3204,(R Z6674 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u65 Z849 65),Z4418,(R Z7674 u46 46),(R u65 Z849 65)⟩,⟨Z1817,(R (R Z5155 u86 86) u106 106),Z1817,Z1817⟩,⟨Z2661,(R Z5754 u106 106),Z2661,Z2661⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3763,Z7082,(R u68 Z174 68)⟩,⟨Z1161,Z4650,Z1161,Z1161⟩,⟨Z2023,Z5305,Z2023,Z2023⟩,⟨(R u120 Z2892 120),Z5974,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u1 Z404 1),(R Z3996 u78 78),(R Z7280 u47 47),(R u1 Z404 1)⟩,⟨(R u91 Z1378 91),(R (R Z4791 u78 78) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2236,(R Z5534 u109 109),Z2236,Z2236⟩,⟨(R u121 Z3027 121),(R (R Z6346 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4210,(R (R Z7478 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1594,(R Z4891 u78 78),Z1594,Z1594⟩,⟨Z2481,(R Z5680 u109 109),Z2481,Z2481⟩,⟨(R Z3259 u128 128),Z6734,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z917,Z4502,(R (R Z7722 u64 64) u128 128),Z917⟩,⟨(R u68 Z1859 68),(R Z5178 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2703 120),(R Z5776 u106 106),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3555,(R Z6922 u30 30),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z6968 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R (R Z4558 u106 106) u109 109),(R Z7773 u47 47),(R u4 Z990 4)⟩,⟨Z1931,Z5229,Z1931,Z1931⟩,⟨(R u117 Z2738 117),Z5805,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z254,Z3830,(R Z7154 u46 46),Z254⟩,⟨(R u57 Z1242 57),Z4702,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2062 120),Z5362,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2926 57),(R Z6090 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4030 u78 78),(R (R Z7359 u30 30) u47 47),(R Z487 u78 78)⟩,⟨(R u91 Z1429 91),(R Z4840 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2267,Z5557,Z2267,Z2267⟩,⟨Z3088,(R (R Z6489 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z717 15),(R Z4274 u106 106),(R (R Z7545 u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1706,(R Z5083 u86 86),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5710 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,Z6784,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3686,(R Z7018 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4587 u106 106),(R Z7824 u47 47),(R u53 Z1043 53)⟩,⟨Z1965,Z5265,Z1965,Z1965⟩,⟨(R u53 Z2760 53),(R Z5830 u109 109),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,Z3873,(R Z7192 u30 30),Z330⟩,⟨(R Z1311 u30 30),(R (R Z4757 u78 78) u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2138,Z5389,Z2138,Z2138⟩,⟨(R u121 Z2944 121),Z6182,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4133 u86 86),(R (R Z7392 u46 46) u47 47),(R u4 Z555 4)⟩,⟨Z1479,(R Z4858 u78 78),Z1479,Z1479⟩,⟨(R (R Z2318 u46 46) u47 47),Z5578,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4378,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1782,(R Z5137 u86 86),Z1782,Z1782⟩,⟨Z2611,Z5733,Z2611,Z2611⟩,⟨Z3458,(R (R Z6855 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3730,(R Z7065 u47 47),(R u68 Z162 68)⟩,⟨Z1134,(R Z4628 u109 109),Z1134,Z1134⟩,⟨(R Z2001 u47 47),(R Z5286 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z5860,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3966,(R Z7248 u30 30),(R u68 Z366 68)⟩,⟨Z1337,(R (R Z4776 u78 78) u109 109),Z1337,Z1337⟩,⟨Z2219,Z5521,Z2219,Z2219⟩,⟨(R u121 Z2977 121),Z6294,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4170 u86 86),(R (R Z7449 u30 30) u46 46),(R u68 Z592 68)⟩,⟨(R u32 Z1555 32),(R (R Z4876 u78 78) u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5666 u106 106),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R Z3208 u128 128),(R (R Z6690 u46 46) u47 47),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z873,(R Z4474 u106 106),(R (R Z7681 u64 64) u128 128),Z873⟩,⟨(R u4 Z1828 4),(R Z5160 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2669,(R (R Z5761 u106 106) u109 109),Z2669,Z2669⟩,⟨Z3527,Z6899,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3780,(R Z7091 u46 46),(R u65 Z202 65)⟩,⟨Z1169,Z4668,Z1169,Z1169⟩,⟨Z2028,Z5312,Z2028,Z2028⟩,⟨(R u120 Z2901 120),Z5994,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4005 u78 78),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R u91 Z1386 91),(R Z4796 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2240,Z5539,Z2240,Z2240⟩,⟨(R u121 Z3037 121),Z6370,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4222 u109 109),(R (R (R Z7485 u46 46) u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1612 32),(R Z4896 u78 78),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2487,(R Z5685 u109 109),Z2487,Z2487⟩,⟨Z3317,(R Z6744 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u91 Z952 91),Z4510,(R (R Z7732 u64 64) u128 128),(R u91 Z952 91)⟩,⟨(R u68 Z1864 68),(R Z5186 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 Z2709 120),(R Z5781 u106 106),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3585,(R Z6928 u46 46),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3595,(R Z6936 u30 30),(R u1 Z12 1)⟩,⟨Z966,Z4529,(R (R Z7751 u30 30) u47 47),Z966⟩,⟨(R u53 Z1885 53),Z5196,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2724 53),(R Z5789 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3787,(R (R Z7117 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1181,Z4681,Z1181,Z1181⟩,⟨Z2034,Z5337,Z2034,Z2034⟩,⟨(R (R u120 Z2909 120) u128 128),(R Z6014 u46 46),(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4012 u78 78) u106 106),Z7300,(R u65 Z431 65)⟩,⟨(R u91 Z1392 91),(R (R Z4816 u78 78) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2248,(R Z5544 u106 106),Z2248,Z2248⟩,⟨Z3052,Z6422,Z3052,Z3052⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4241,(R Z7508 u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5059 u86 86),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2498,Z5692,Z2498,Z2498⟩,⟨Z3337,(R Z6761 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R (R Z6991 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z4566 u106 106),(R Z7788 u47 47),(R u68 Z1008 68)⟩,⟨(R Z1948 u46 46),Z5247,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2744 117),Z5815,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,Z3840,(R (R Z7167 u46 46) u47 47),Z281⟩,⟨(R u121 Z1268 121),Z4721,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2073 120),Z5371,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2931 121),Z6122,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z493,(R Z4040 u78 78),(R Z7366 u46 46),Z493⟩,⟨Z1447,(R Z4846 u78 78),Z1447,Z1447⟩,⟨Z2276,(R Z5564 u109 109),Z2276,Z2276⟩,⟨(R Z3099 u128 128),(R Z6538 u30 30),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4293,(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨Z1726,(R (R Z5107 u86 86) u109 109),Z1726,Z1726⟩,⟨Z2581,Z5720,Z2581,Z2581⟩,⟨Z3385,(R Z6796 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R (R Z7031 u46 46) u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4600,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u117 Z1069 117)⟩,⟨Z1970,(R Z5270 u106 106),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5838,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3878,(R Z7199 u47 47),(R u4 Z339 4)⟩,⟨Z1319,(R (R Z4762 u78 78) u86 86),Z1319,Z1319⟩,⟨(R Z2159 u46 46),(R Z5396 u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2949 57),(R Z6222 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4146 u86 86),(R (R Z7410 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1496,(R (R Z4863 u78 78) u106 106),Z1496,Z1496⟩,⟨(R (R Z2395 u106 106) u109 109),Z5586,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6634,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z811,(R Z4392 u109 109),(R (R (R Z7651 u30 30) u64 64) u128 128),Z811⟩,⟨Z1799,(R Z5145 u86 86),Z1799,Z1799⟩,⟨Z2635,Z5740,Z2635,Z2635⟩,⟨Z3467,(R Z6870 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3739,Z7073,(R u68 Z167 68)⟩,⟨Z1151,(R Z4638 u109 109),Z1151,Z1151⟩,⟨Z2010,Z5295,Z2010,Z2010⟩,⟨(R u117 Z2843 117),Z5868,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3981 u78 78),(R Z7261 u46 46),(R u68 Z377 68)⟩,⟨(R u91 Z1369 91),(R Z4782 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2226,Z5526,Z2226,Z2226⟩,⟨(R u57 Z3000 57),Z6318,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z609,(R Z4186 u86 86),(R Z7458 u47 47),Z609⟩,⟨(R u32 (R u15 Z1563 15) 32),(R (R Z4882 u78 78) u109 109),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2454,(R Z5672 u109 109),Z2454,Z2454⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z899,Z4488,(R (R Z7693 u30 30) u46 46),Z899⟩,⟨(R u4 Z1837 4),(R (R Z5167 u86 86) u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,(R (R Z5767 u106 106) u109 109),Z2681,Z2681⟩,⟨Z3534,Z6908,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z6941,(R u1 Z18 1)⟩,⟨(R u4 Z978 4),Z4545,(R (R (R Z7758 u30 30) u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R u117 Z1903 117),Z5207,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),(R Z5794 u109 109),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z225,Z3801,(R (R Z7134 u30 30) u47 47),Z225⟩,⟨(R u32 Z1193 32),Z4689,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2052,Z5354,Z2052,Z2052⟩,⟨(R u57 Z2916 57),Z6034,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z450,(R (R Z4020 u78 78) u109 109),(R Z7304 u47 47),Z450⟩,⟨(R u32 Z1406 32),(R Z4820 u78 78),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2255,(R Z5549 u106 106),Z2255,Z2255⟩,⟨Z3072,(R Z6454 u30 30),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z706 15),Z4246,Z7520,(R u15 Z706 15)⟩,⟨(R u1 Z1663 1),(R Z5067 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2504 u128 128),Z5700,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3352,Z6773,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3674,Z7001,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4577 u106 106),(R Z7800 u47 47),(R u68 Z1015 68)⟩,⟨Z1954,Z5255,Z1954,Z1954⟩,⟨(R u117 Z2749 117),(R Z5821 u109 109),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z297,Z3859,(R Z7178 u30 30),Z297⟩,⟨(R u121 Z1279 121),Z4726,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R Z5376 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),Z6150,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z523,(R Z4044 u78 78),(R (R Z7376 u64 64) u128 128),Z523⟩,⟨(R Z1471 u30 30),(R Z4850 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2289 u106 106),Z5569,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3103 u128 128),(R (R Z6556 u30 30) u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4305,(R (R Z7593 u30 30) u46 46),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1760 u106 106),(R Z5127 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2599,(R Z5725 u109 109),Z2599,Z2599⟩,⟨Z3422,(R Z6825 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3719,Z7038,(R u4 Z152 4)⟩,⟨Z1095,Z4613,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1095⟩,⟨Z1974,(R Z5276 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2787 117),Z5845,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3882,(R Z7223 u46 46),(R u4 Z346 4)⟩,⟨Z1327,(R (R Z4767 u78 78) u86 86),Z1327,Z1327⟩,⟨Z2189,Z5405,Z2189,Z2189⟩,⟨(R u57 Z2953 57),Z6234,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4158 u86 86) u109 109),(R Z7431 u47 47),(R u68 Z580 68)⟩,⟨Z1533,(R (R Z4868 u78 78) u109 109),Z1533,Z1533⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5656,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3201,(R Z6658 u46 46),Z3201,Z3201⟩⟩,⟨⟨Z833,Z4409,(R (R Z7666 u64 64) u128 128),Z833⟩,⟨Z1814,(R (R Z5151 u86 86) u106 106),Z1814,Z1814⟩,⟨Z2649,Z5750,Z2649,Z2649⟩,⟨Z3489,(R (R (R Z6880 u46 46) u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3759,(R Z7079 u47 47),(R u68 Z171 68)⟩,⟨Z1157,(R Z4643 u109 109),Z1157,Z1157⟩,⟨Z2018,Z5301,Z2018,Z2018⟩,⟨(R u117 Z2847 117),Z5962,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3986 u78 78),(R Z7274 u46 46),(R u1 Z389 1)⟩,⟨(R u91 Z1374 91),(R Z4788 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2233,Z5531,Z2233,Z2233⟩,⟨(R u57 Z3011 57),(R Z6334 u46 46),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z618,Z4198,(R Z7470 u46 46),Z618⟩,⟨(R u15 Z1573 15),(R Z4887 u78 78),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5677,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3256,Z6725,Z3256,Z3256⟩⟩,⟨⟨Z914,Z4494,(R (R Z7704 u64 64) u128 128),Z914⟩,⟨(R u68 Z1853 68),(R Z5172 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2697 120),(R Z5772 u106 106),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3540,(R Z6914 u47 47),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,Z6947,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z4553 u106 106),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R Z1919 u109 109),Z5226,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2735 53),Z5801,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,Z3808,(R (R Z7144 u64 64) u128 128),Z248⟩,⟨(R u120 Z1218 120),Z4697,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2058,Z5358,Z2058,Z2058⟩,⟨(R u57 Z2920 57),Z6054,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z461,(R Z4026 u78 78),(R (R Z7342 u64 64) u128 128),Z461⟩,⟨(R Z1418 u27 27),(R Z4825 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2261,Z5553,Z2261,Z2261⟩,⟨(R Z3078 u64 64),Z6474,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4258,Z7531,(R u15 Z711 15)⟩,⟨(R u65 Z1698 65),(R (R Z5078 u86 86) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5707,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3359,Z6779,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3682,(R (R Z7008 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4583 u106 106),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u53 Z1032 53)⟩,⟨Z1961,(R Z5260 u109 109),Z1961,Z1961⟩,⟨Z2753,(R Z5826 u109 109),Z2753,Z2753⟩⟩,⟨⟨Z323,Z3863,(R Z7184 u46 46),Z323⟩,⟨Z1296,(R (R Z4751 u78 78) u86 86),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5383,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R (R Z6166 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,(R Z4048 u78 78),(R (R Z7387 u64 64) u128 128),Z546⟩,⟨Z1475,(R Z4854 u78 78),Z1475,Z1475⟩,⟨Z2293,Z5574,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z6566 u30 30) u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 Z774 32),Z4311,(R (R Z7604 u64 64) u128 128),(R u32 Z774 32)⟩,⟨(R Z1764 u106 106),(R Z5131 u86 86),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2607,(R Z5730 u109 109),Z2607,Z2607⟩,⟨Z3454,(R (R Z6844 u30 30) u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3726,(R Z7058 u30 30),(R u68 Z159 68)⟩,⟨(R Z1101 u30 30),(R Z4624 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1984,Z5282,Z1984,Z1984⟩,⟨(R u53 Z2819 53),Z5854,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3886,(R (R Z7237 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1333,(R Z4773 u78 78),Z1333,Z1333⟩,⟨(R Z2212 u47 47),Z5415,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2973 121),(R Z6278 u46 46),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4166 u86 86),(R Z7440 u46 46),(R u68 Z587 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z4873 u78 78),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2435,(R Z5663 u106 106),Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R Z6678 u47 47),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z859,Z4420,(R Z7675 u47 47),Z859⟩,⟨(R u4 Z1822 4),(R (R Z5156 u86 86) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2665,(R Z5758 u106 106),Z2665,Z2665⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3775,(R Z7085 u30 30),(R u1 Z176 1)⟩,⟨Z1163,Z4652,Z1163,Z1163⟩,⟨Z2024,Z5306,Z2024,Z2024⟩,⟨(R u120 Z2895 120),Z5978,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4001 u78 78),(R (R Z7287 u46 46) u47 47),(R u65 Z415 65)⟩,⟨(R u91 Z1379 91),(R Z4792 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2237,Z5535,Z2237,Z2237⟩,⟨(R u121 Z3028 121),(R (R Z6348 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4214 u106 106),(R Z7480 u47 47),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1597 91),(R Z4892 u78 78),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2482,(R Z5681 u109 109),Z2482,Z2482⟩,⟨(R Z3260 u128 128),(R Z6738 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z938 u27 27),Z4505,(R (R Z7726 u64 64) u128 128),(R Z938 u27 27)⟩,⟨(R u68 Z1860 68),(R Z5180 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2704 120),(R Z5777 u106 106),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3563,Z6923,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R Z6970 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),(R (R Z4559 u106 106) u109 109),(R (R Z7775 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1937,Z5230,Z1937,Z1937⟩,⟨(R u117 Z2739 117),Z5806,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3833,(R Z7155 u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),Z4704,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2064 120),(R Z5365 u109 109),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2927 57),Z6094,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4032 u78 78),(R (R (R Z7361 u30 30) u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1430 91),(R (R Z4841 u78 78) u109 109),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2268,(R Z5559 u109 109),Z2268,Z2268⟩,⟨Z3092,(R (R Z6490 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z719 15),Z4278,(R (R Z7551 u64 64) u128 128),(R u15 Z719 15)⟩,⟨Z1712,(R Z5085 u86 86),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5714 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,Z6787,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R Z7019 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4588 u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z1062 117)⟩,⟨Z1966,Z5266,Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z5831 u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3874,Z7193,(R Z332 u79 79)⟩,⟨(R Z1313 u30 30),(R (R (R Z4758 u78 78) u86 86) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2140,(R Z5390 u109 109),Z2140,Z2140⟩,⟨(R u121 Z2945 121),Z6186,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4134 u86 86),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z557 4)⟩,⟨Z1481,(R (R Z4859 u78 78) u106 106),Z1481,Z1481⟩,⟨(R (R Z2319 u46 46) u47 47),Z5579,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6602,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z4380,(R Z7639 u46 46),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1787,(R Z5139 u86 86),Z1787,Z1787⟩,⟨Z2613,Z5735,Z2613,Z2613⟩,⟨Z3460,(R Z6859 u46 46),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3733,Z7068,(R u68 Z163 68)⟩,⟨Z1135,(R Z4629 u109 109),Z1135,Z1135⟩,⟨(R Z2003 u47 47),(R Z5287 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5861,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3967,(R (R Z7253 u30 30) u46 46),(R u68 Z367 68)⟩,⟨Z1338,(R Z4777 u78 78),Z1338,Z1338⟩,⟨Z2220,(R Z5522 u106 106),Z2220,Z2220⟩,⟨(R u121 Z2979 121),Z6298,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,(R Z4177 u86 86),(R (R Z7450 u30 30) u47 47),Z595⟩,⟨(R u32 (R u15 Z1556 15) 32),(R (R Z4877 u78 78) u109 109),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R (R Z2450 u79 79) u109 109),(R Z5667 u106 106),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3209,(R (R (R Z6698 u46 46) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z879,(R Z4475 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),Z879⟩,⟨(R u4 Z1831 4),(R Z5162 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2670,(R (R Z5762 u106 106) u109 109),Z2670,Z2670⟩,⟨Z3528,(R (R Z6900 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3782,Z7093,(R u65 Z206 65)⟩,⟨Z1174,Z4670,Z1174,Z1174⟩,⟨Z2029,Z5328,Z2029,Z2029⟩,⟨(R u120 Z2904 120),Z5998,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4008 u78 78),Z7295,(R u65 Z424 65)⟩,⟨(R u91 Z1388 91),(R Z4797 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2241,Z5540,Z2241,Z2241⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6378,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z653,(R Z4223 u109 109),(R (R (R Z7487 u47 47) u64 64) u128 128),Z653⟩,⟨(R u32 Z1614 32),(R Z4897 u78 78),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2489,(R Z5686 u109 109),Z2489,Z2489⟩,⟨Z3319,(R Z6745 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u91 Z954 91),Z4511,(R (R Z7738 u30 30) u47 47),(R u91 Z954 91)⟩,⟨Z1865,(R Z5190 u86 86),Z1865,Z1865⟩,⟨(R u120 Z2710 120),(R Z5782 u106 106),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3589,(R Z6929 u47 47),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z6937,(R u1 Z14 1)⟩,⟨Z970,Z4530,(R (R (R Z7753 u30 30) u64 64) u128 128),Z970⟩,⟨(R u53 Z1888 53),(R Z5198 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),(R Z5790 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3789,(R (R Z7127 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1182,Z4682,Z1182,Z1182⟩,⟨Z2035,Z5339,Z2035,Z2035⟩,⟨(R (R u120 Z2910 120) u128 128),(R Z6018 u47 47),(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨Z436,(R Z4016 u78 78),Z7301,Z436⟩,⟨(R u91 Z1393 91),(R Z4817 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2250,(R Z5545 u106 106),Z2250,Z2250⟩,⟨Z3060,Z6430,Z3060,Z3060⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4242,(R (R Z7511 u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R Z5063 u86 86) u106 106),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R Z2501 u128 128),Z5695,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3339,Z6764,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R (R Z6997 u30 30) u46 46),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z4569 u106 106),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R Z1949 u46 46),(R Z5248 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z5816,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z289 15),Z3841,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u15 Z289 15)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4722,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2076 120),Z5372,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2932 121),(R Z6130 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4041 u78 78),(R Z7367 u47 47),(R u15 Z500 15)⟩,⟨Z1464,(R Z4847 u78 78),Z1464,Z1464⟩,⟨Z2278,(R Z5565 u109 109),Z2278,Z2278⟩,⟨(R Z3100 u128 128),(R Z6542 u30 30),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4294,(R Z7574 u46 46),(R (R u15 Z730 15) u47 47)⟩,⟨Z1729,(R Z5109 u86 86),Z1729,Z1729⟩,⟨Z2582,Z5722,Z2582,Z2582⟩,⟨Z3413,Z6798,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3712,(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),Z4604,(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z1070 u86 86)⟩,⟨Z1971,(R Z5271 u106 106),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5841,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),Z3879,(R (R Z7201 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1320,(R (R Z4763 u78 78) u86 86),Z1320,Z1320⟩,⟨Z2160,Z5398,Z2160,Z2160⟩,⟨(R u57 Z2950 57),(R Z6224 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4149 u86 86) u106 106),(R (R Z7422 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1497,(R (R Z4865 u78 78) u106 106),Z1497,Z1497⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z5653 u106 106),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6642 u47 47),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4394,(R Z7656 u46 46),(R u1 Z814 1)⟩,⟨Z1805,(R Z5147 u86 86),Z1805,Z1805⟩,⟨Z2637,Z5741,Z2637,Z2637⟩,⟨Z3477,(R Z6874 u46 46),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3741,Z7074,(R u68 Z168 68)⟩,⟨Z1153,(R Z4639 u109 109),Z1153,Z1153⟩,⟨Z2012,Z5296,Z2012,Z2012⟩,⟨(R u117 Z2844 117),Z5872,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3982 u78 78),(R Z7262 u47 47),(R u68 Z378 68)⟩,⟨(R u91 Z1370 91),(R Z4783 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2228,Z5527,Z2228,Z2228⟩,⟨(R u57 Z3001 57),Z6322,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4188 u86 86),(R (R Z7460 u64 64) u128 128),(R u15 Z612 15)⟩,⟨(R u15 Z1567 15),(R Z4883 u78 78),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2472,Z5673,Z2472,Z2472⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z6708 u47 47) u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z905,Z4489,(R (R Z7694 u30 30) u47 47),Z905⟩,⟨(R u4 Z1838 4),(R (R Z5169 u86 86) u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2691 u56 56),(R Z5768 u106 106),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3536,Z6909,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z6942 u46 46),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),Z4546,(R (R Z7759 u30 30) u46 46),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5223,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2729 53),(R Z5795 u109 109),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3803,(R (R (R Z7136 u30 30) u64 64) u128 128),Z228⟩,⟨(R u32 Z1196 32),Z4690,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2053 u56 56),(R Z5355 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2917 57),Z6038,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z452,(R Z4022 u78 78),(R (R Z7306 u64 64) u128 128),Z452⟩,⟨(R u32 Z1407 32),(R Z4821 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2256,(R Z5550 u106 106),Z2256,Z2256⟩,⟨(R Z3073 u64 64),Z6462,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4248,(R (R Z7521 u64 64) u128 128),(R u15 Z707 15)⟩,⟨(R u65 Z1689 65),(R Z5070 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2505 u128 128),Z5701,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3353,Z6774,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3675,Z7004,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4578 u106 106),(R Z7805 u47 47),(R u68 Z1016 68)⟩,⟨Z1955,Z5257,Z1955,Z1955⟩,⟨(R u117 Z2750 117),(R Z5822 u109 109),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u15 Z301 15),Z3860,Z7179,(R u15 Z301 15)⟩,⟨(R u121 Z1280 121),Z4729,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R Z5379 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z6154 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4045 u78 78),(R Z7379 u46 46),(R u91 Z529 91)⟩,⟨(R Z1472 u30 30),(R (R Z4851 u78 78) u109 109),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2290 u106 106),Z5570,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3104 u128 128),(R (R Z6558 u30 30) u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),Z4306,(R (R Z7594 u30 30) u47 47),(R u15 Z762 15)⟩,⟨Z1761,(R (R Z5128 u86 86) u106 106),Z1761,Z1761⟩,⟨Z2600,(R Z5726 u109 109),Z2600,Z2600⟩,⟨Z3430,(R (R Z6828 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3721,Z7048,(R u4 Z153 4)⟩,⟨(R Z1097 u30 30),Z4614,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,(R Z5277 u109 109),Z1975,Z1975⟩,⟨Z2806,Z5846,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),Z3883,(R Z7224 u47 47),(R u4 Z347 4)⟩,⟨Z1330,(R Z4768 u78 78),Z1330,Z1330⟩,⟨Z2191,Z5407,Z2191,Z2191⟩,⟨(R u57 Z2954 57),Z6246,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4159 u86 86) u109 109),(R (R Z7433 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z4869 u78 78),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R (R Z2400 u78 78) u106 106),Z5658,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3202,(R Z6662 u47 47),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z840 65),Z4410,(R Z7670 u47 47),(R u65 Z840 65)⟩,⟨Z1815,(R (R Z5152 u86 86) u106 106),Z1815,Z1815⟩,⟨Z2658,Z5752,Z2658,Z2658⟩,⟨Z3491,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3760,Z7080,(R u68 Z172 68)⟩,⟨Z1158,(R Z4646 u109 109),Z1158,Z1158⟩,⟨Z2021,Z5302,Z2021,Z2021⟩,⟨(R u117 Z2848 117),Z5966,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3988 u78 78),(R Z7275 u47 47),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R Z4789 u78 78) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2234,(R Z5532 u106 106),Z2234,Z2234⟩,⟨(R u57 Z3013 57),(R Z6338 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,Z4199,(R (R Z7473 u64 64) u128 128),Z619⟩,⟨(R u91 Z1590 91),(R Z4888 u78 78),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5678,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3257,(R Z6727 u46 46),Z3257,Z3257⟩⟩,⟨⟨(R Z915 u86 86),Z4496,(R (R Z7711 u64 64) u128 128),(R Z915 u86 86)⟩,⟨(R u68 Z1854 68),(R Z5175 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2698 120),(R Z5773 u106 106),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3543,(R (R Z6916 u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R (R Z6958 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R Z4554 u106 106),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1924,(R Z5227 u109 109),Z1924,Z1924⟩,⟨(R u53 Z2736 53),Z5802,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z249,Z3809,(R Z7148 u46 46),Z249⟩,⟨(R (R Z1229 u86 86) u96 96),Z4698,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u120 Z2059 120),Z5360,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),Z6074,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z462,(R Z4028 u78 78),(R Z7353 u30 30),Z462⟩,⟨(R u91 Z1422 91),(R Z4838 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2264,Z5554,Z2264,Z2264⟩,⟨Z3086,(R Z6482 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z713 15),Z4266,(R Z7542 u46 46),(R u15 Z713 15)⟩,⟨(R u65 Z1700 65),(R (R Z5080 u86 86) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5708 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,Z6781,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R Z7012 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1033 53),(R Z4585 u106 106),(R (R Z7817 u64 64) u128 128),(R u53 Z1033 53)⟩,⟨Z1963,Z5262,Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z5827 u109 109),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3866,(R Z7185 u47 47),(R Z328 u79 79)⟩,⟨Z1302,(R (R Z4754 u78 78) u86 86),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5384,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6170,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4122 u86 86),(R Z7389 u47 47),(R u4 Z548 4)⟩,⟨Z1476,(R Z4856 u78 78),Z1476,Z1476⟩,⟨(R Z2294 u106 106),Z5575,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z6568 u30 30) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4312,(R Z7615 u47 47),(R u32 Z778 32)⟩,⟨Z1765,(R Z5132 u86 86),Z1765,Z1765⟩,⟨Z2608,(R Z5731 u109 109),Z2608,Z2608⟩,⟨Z3455,(R (R Z6845 u30 30) u47 47),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3727,Z7062,(R u68 Z160 68)⟩,⟨(R Z1102 u30 30),(R Z4625 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1998 u47 47),Z5283,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2820 53),Z5855,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3934 u106 106),(R Z7245 u47 47),(R u68 Z361 68)⟩,⟨Z1335,(R (R Z4774 u78 78) u106 106),Z1335,Z1335⟩,⟨(R Z2215 u47 47),Z5416,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2974 121),(R Z6282 u47 47),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4167 u86 86),(R (R Z7443 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z4874 u78 78),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2444,(R (R Z5664 u106 106) u109 109),Z2444,Z2444⟩,⟨(R Z3206 u128 128),Z6682,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z864,Z4472,(R (R Z7677 u64 64) u128 128),Z864⟩,⟨(R u4 Z1825 4),(R (R Z5157 u86 86) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2666,(R Z5759 u106 106),Z2666,Z2666⟩,⟨Z3501,(R Z6897 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3776,Z7087,(R u1 Z180 1)⟩,⟨Z1165,Z4662,Z1165,Z1165⟩,⟨Z2026,Z5310,Z2026,Z2026⟩,⟨(R u120 Z2897 120),Z5982,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4003 u78 78),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R u91 Z1381 91),(R Z4793 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2238,Z5536,Z2238,Z2238⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6354,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4218,(R (R Z7482 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z4893 u78 78),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2484,(R Z5682 u109 109),Z2484,Z2484⟩,⟨(R Z3261 u128 128),Z6742,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z941 u27 27),Z4506,(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z941 u27 27)⟩,⟨(R u68 Z1862 68),(R Z5181 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2705 120),(R Z5778 u106 106),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3566,Z6924,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3637,(R Z6978 u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R (R Z4560 u106 106) u109 109),(R Z7779 u47 47),(R u68 Z1002 68)⟩,⟨Z1940,Z5232,Z1940,Z1940⟩,⟨(R u117 Z2740 117),Z5808,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3835,(R Z7159 u46 46),(R Z277 u86 86)⟩,⟨(R u57 Z1254 57),Z4705,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2066 120),Z5366,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2928 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4037 u78 78),Z7362,(R Z490 u106 106)⟩,⟨Z1435,(R Z4842 u78 78),Z1435,Z1435⟩,⟨Z2273,(R Z5560 u109 109),Z2273,Z2273⟩,⟨Z3093,(R (R Z6492 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z722 15),(R Z4282 u109 109),Z7559,(R u15 Z722 15)⟩,⟨Z1718,(R Z5087 u86 86),Z1718,Z1718⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5715 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,Z6788,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R Z7027 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4589 u109 109),(R Z7834 u47 47),(R u117 Z1064 117)⟩,⟨Z1967,Z5267,Z1967,Z1967⟩,⟨(R u53 Z2762 53),(R Z5835 u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z333 u79 79),Z3875,Z7194,(R Z333 u79 79)⟩,⟨(R Z1314 u30 30),(R (R Z4759 u78 78) u86 86),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2151,(R Z5392 u109 109),Z2151,Z2151⟩,⟨Z2946,(R Z6194 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z560 4),(R Z4141 u86 86),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1485,(R (R (R Z4860 u78 78) u106 106) u109 109),Z1485,Z1485⟩,⟨(R Z2320 u46 46),Z5580,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3158,(R (R Z6626 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4382 u106 106),(R (R Z7642 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1788,(R (R Z5140 u86 86) u109 109),Z1788,Z1788⟩,⟨Z2622,Z5736,Z2622,Z2622⟩,⟨Z3462,(R Z6860 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,Z7070,(R u68 Z164 68)⟩,⟨Z1137,(R Z4630 u109 109),Z1137,Z1137⟩,⟨Z2004,(R Z5289 u109 109),Z2004,Z2004⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5862,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3977 u78 78) u86 86),(R (R Z7254 u30 30) u47 47),(R u68 Z371 68)⟩,⟨Z1339,(R Z4778 u78 78),Z1339,Z1339⟩,⟨Z2221,Z5523,Z2221,Z2221⟩,⟨(R u121 Z2981 121),Z6302,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z599,(R Z4178 u86 86),(R (R (R Z7452 u30 30) u64 64) u128 128),Z599⟩,⟨(R u32 Z1557 32),(R (R Z4878 u78 78) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z5669 u106 106),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3211,(R (R (R Z6700 u46 46) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z882,Z4477,(R (R (R Z7686 u47 47) u64 64) u128 128),Z882⟩,⟨(R u4 Z1833 4),(R Z5164 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,(R (R Z5763 u106 106) u109 109),Z2674,Z2674⟩,⟨Z3530,Z6901,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3783,(R (R Z7094 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1177,Z4672,Z1177,Z1177⟩,⟨Z2030,Z5329,Z2030,Z2030⟩,⟨(R (R u120 Z2906 120) u128 128),Z6002,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4009 u78 78) u106 106),(R Z7297 u30 30),(R u65 Z427 65)⟩,⟨(R u91 Z1389 91),(R Z4798 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2242,Z5541,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z6394,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z654,Z4226,Z7501,Z654⟩,⟨(R u32 Z1623 32),(R Z4901 u78 78),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2491,Z5688,Z2491,Z2491⟩,⟨Z3321,Z6746,Z3321,Z3321⟩⟩,⟨⟨Z956,Z4512,(R (R (R Z7740 u30 30) u64 64) u128 128),Z956⟩,⟨Z1871,(R Z5191 u86 86),Z1871,Z1871⟩,⟨Z2716,(R Z5786 u106 106),Z2716,Z2716⟩,⟨Z3591,(R (R Z6931 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38560 ok38560)
