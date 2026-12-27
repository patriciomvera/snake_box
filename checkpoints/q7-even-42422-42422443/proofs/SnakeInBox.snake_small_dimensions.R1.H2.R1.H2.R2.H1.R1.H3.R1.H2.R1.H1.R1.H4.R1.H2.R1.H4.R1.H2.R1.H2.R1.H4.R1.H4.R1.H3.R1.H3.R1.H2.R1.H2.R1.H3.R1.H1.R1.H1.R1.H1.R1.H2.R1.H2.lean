import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666572230702) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 9371972912422530613306) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 8560145011103226118156) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523800631) (lf 8560136017098110894116) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812062219) (lf 139646903238768) (lf 1812062219) (lf 1812062219)) (node (lf 1071961176664260750) (lf 17046683772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 1153030365788028942) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105598) (lf 8191291226307494019142) (lf 2105598) (lf 2105598))) (node (node (lf 10182836929063844724740) (lf 927836089560449068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136351858458776) (lf 17181925402) (lf 136351858458776) (lf 136351858458776)) (node (lf 130307766132933) (lf 1044957166320730132) (lf 130307766132933) (lf 130307766132933)) (lf 3522871)) (node (node (lf 122606352326807) (lf 963869282344288308) (lf 122606352326807) (lf 122606352326807)) (node (lf 516129) (lf 1022425980218163268) (lf 516129) (lf 516129)) (node (lf 1663147) (lf 999887084514967578) (lf 1663147) (lf 1663147)) (lf 3391851))) (node (node (node (lf 1597575) (lf 102263507779642) (lf 1597575) (lf 1597575)) (node (lf 3959791659) (lf 139646433361996) (lf 3959791659) (lf 3959791659)) (node (lf 122609439694991) (lf 720654007852498958) (lf 122609439694991) (lf 122609439694991)) (node (lf 13872496543862660726840) (lf 1153035864956862502) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1171471) (lf 10603642910) (lf 1171471) (lf 1171471)) (node (lf 3959873587) (lf 1022407284762116108) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601495359512) (lf 87963077918740) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449)) (node (node (lf 963857191810515078) (lf 1144008871808729132) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1022418281489170468) (lf 1548349) (lf 1548349)) (node (lf 131407143297191) (lf 7969714098252183502870) (lf 131407143297191) (lf 131407143297191)) (lf 3342661)) (node (node (lf 10805829785) (lf 9371972909123995729972) (lf 10805829785) (lf 10805829785)) (node (lf 55530505183301) (lf 1130525566756962392) (lf 55530505183301) (lf 55530505183301)) (node (lf 8523735143) (lf 1044949469739221018) (lf 8523735143) (lf 8523735143)) (lf 3473785))) (node (node (node (lf 1105927) (lf 14362402902) (lf 1105927) (lf 1105927)) (node (lf 4094009357) (lf 14362034262) (lf 4094009357) (lf 4094009357)) (node (lf 14027440272) (lf 720654007852548110) (lf 14027440272) (lf 14027440272)) (node (lf 1024123) (lf 8560226100085774745656) (lf 1024123) (lf 1024123))) (node (node (lf 7600770206283894702214) (lf 8486529181489698734110) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 137999446966292) (lf 101716973740197) (lf 101716973740197)) (node (lf 69825364451415) (lf 1044925280483049492) (lf 69825364451415) (lf 69825364451415)) (lf 3293461)) (node (node (lf 14563942553) (lf 9371783754641110941742) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 140752723427366) (lf 1564735) (lf 1564735)) (node (lf 108807751456828358694338600) (lf 8191183113528157863958) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490135)) (node (node (lf 88255274378863047984037892) (lf 14362001462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 846753699786293260) (lf 127008023044291) (lf 127008023044291)) (node (lf 958547) (lf 7010591498306157215776) (lf 958547) (lf 958547)) (lf 3506559))) (node (node (node (lf 598041) (lf 917511) (lf 598041) (lf 598041)) (node (lf 4228243495) (lf 1144040757645852762) (lf 4228243495) (lf 4228243495)) (node (lf 14497235140) (lf 6936723447322287325198) (lf 14497235140) (lf 14497235140)) (node (lf 115457101795695841518534718) (lf 8560226102284798001212) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14026940559) (lf 94563100704812) (lf 14026940559) (lf 14026940559)) (node (lf 93696104703966975552176150) (lf 1022420479572934678) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 139652943691934) (lf 999902477677985812) (lf 139652943691934) (lf 139652943691934)) (lf 3227941)) (node (node (lf 52229017165851) (lf 9371972905825460846638) (lf 52229017165851) (lf 52229017165851)) (node (lf 34638307647519) (lf 882808887701962812) (lf 34638307647519) (lf 34638307647519)) (node (lf 811083) (lf 8191246163922941165590) (lf 811083) (lf 811083)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 102262098198586) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302231115) (lf 7305631306099873546252) (lf 5302231115) (lf 5302231115)) (node (lf 1859763) (lf 8560172043696106668064) (lf 1859763) (lf 1859763)) (lf 94566926385196)))) (node (node (node (node (lf 548871) (lf 1144013270325116980) (lf 548871) (lf 548871)) (node (lf 466985) (lf 13825065036) (lf 466985) (lf 466985)) (node (lf 100948774286038799349235726) (lf 7969885229540465754124) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114800375) (lf 1153035864822644772) (lf 17114800375) (lf 17114800375))) (node (node (lf 11476770955) (lf 6862963501421172195358) (lf 11476770955) (lf 11476770955)) (node (lf 7583686701) (lf 125352647983204) (lf 7583686701) (lf 7583686701)) (node (lf 135804653068439) (lf 1153049057485979662) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195139) (lf 1153049061244076102) (lf 3195139) (lf 3195139))) (node (node (lf 30238650343447) (lf 94565516918828) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 846764697520144416) (lf 1531963) (lf 1531963)) (node (lf 1062977070778040484) (lf 828744798566563862) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3440955)) (node (node (lf 105014031999119) (lf 12080332852) (lf 105014031999119) (lf 105014031999119)) (node (lf 466977) (lf 1044959921273897028) (lf 466977) (lf 466977)) (node (lf 7584194637) (lf 1044926379994693658) (lf 7584194637) (lf 7584194637)) (lf 3408241))) (node (node (node (lf 1335443) (lf 1144016568860000314) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 113258019897422) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125297862) (lf 1044913185855012878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 1153024871048380472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 81604190059559036492267526) (lf 9371783745845017919518) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550824099) (lf 1022439170599796748) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 127550328356884) (lf 136903762043033) (lf 136903762043033)) (lf 3260685)) (node (node (lf 3825410071) (lf 7896017207143898185774) (lf 3825410071) (lf 3825410071)) (node (lf 33539064504365) (lf 1022431475628900388) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076843046387410583718) (lf 7674584207470803320854) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 2617548835) (lf 1144013269855240244) (lf 2617548835) (lf 2617548835)) (node (lf 125357547602052) (lf 140754334580840) (lf 125357547602052) (lf 125357547602052)) (node (lf 8523735087) (lf 1044957166320730138) (lf 8523735087) (lf 8523735087)) (lf 3375485))) (node (node (node (lf 581639) (lf 117656066375685) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 136353804124246) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 140747018027022) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 1153049060304551992) (lf 2089211) (lf 2089211))) (node (node (lf 1140973581) (lf 6641611587432091074604) (lf 1140973581) (lf 1140973581)) (node (lf 103366442524850) (lf 103360737280020) (lf 103366442524850) (lf 103366442524850)) (node (lf 69825364451359) (lf 140748628738068) (lf 69825364451359) (lf 69825364451359)) (lf 3227927)) (node (node (lf 50031738707987) (lf 927837189072076846) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341883) (lf 1022424879901212728) (lf 8523341883) (lf 8523341883)) (node (lf 136355080093924) (lf 7674692293861860409366) (lf 136355080093924) (lf 136355080093924)) (lf 3227993)) (node (node (lf 125905692565667) (lf 8322236470) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035945575395639430) (lf 972854491231715340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 974899) (lf 8560118000500578123808) (lf 974899) (lf 974899)) (lf 10604290078))) (node (node (node (lf 1253511) (lf 16644104312) (lf 1253511) (lf 1253511)) (node (lf 7449468943) (lf 15301738596) (lf 7449468943) (lf 7449468943)) (node (lf 52232775721031) (lf 7231952417295469838350) (lf 52232775721031) (lf 52232775721031)) (node (lf 141304358887615) (lf 1153043563014766652) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 936836693155233932) (lf 837764093791649836) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 3825655861) (lf 1130525562327777302) (lf 3825655861) (lf 3825655861)) (node (lf 811075) (lf 1044939574134423572) (lf 811075) (lf 811075)) (lf 3211559)) (node (node (lf 34636831121423) (lf 1144009971320455214) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866543) (lf 1022431477239513148) (lf 140200551866543) (lf 140200551866543)) (node (lf 1958125) (lf 1153035863883120662) (lf 1958125) (lf 1958125)) (lf 3457381)) (node (node (lf 96218610196643) (lf 117660227125306) (lf 96218610196643) (lf 96218610196643)) (node (lf 6107521091) (lf 1153009474932572172) (lf 6107521091) (lf 6107521091)) (node (lf 8121131109) (lf 1153030366995988512) (lf 8121131109) (lf 8121131109)) (lf 1144008871808172039)))) (node (node (node (node (lf 286739) (lf 8926396470) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 737356) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300615) (lf 8560226075896518934540) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114783959) (lf 7674674288259443916838) (lf 17114783959) (lf 17114783959))) (node (node (lf 909820592747806859) (lf 95668115193886) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 925741) (lf 1117019159747559526) (lf 925741) (lf 925741)) (node (lf 9076798002144061571222) (lf 828744798566531092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3416479) (lf 1153043564893814872) (lf 3416479) (lf 3416479))) (node (node (lf 84023517438318590189256710) (lf 126455380754476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558541550600218) (lf 1022431475360464928) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 57731273252903) (lf 999881586956779542) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 855771900802154638) (lf 125356405981236) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5033730115) (lf 1044959921408114758) (lf 5033730115) (lf 5033730115)) (node (lf 8389500973) (lf 855787287454646298) (lf 8389500973) (lf 8389500973)) (lf 3391859))) (node (node (node (lf 1089541) (lf 8926396492) (lf 1089541) (lf 1089541)) (node (lf 11745452195) (lf 136353267253326) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125265038) (lf 6789077437138304417806) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303956185273) (lf 7674728341350577111096) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 96216999387275) (lf 927828392979054622) (lf 96216999387275) (lf 96216999387275)) (node (lf 33538930286629) (lf 1022418280012775438) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232909840411) (lf 882793492458504212) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 5972893717) (lf 8486313017503677579310) (lf 5972893717) (lf 5972893717)) (node (lf 8389107765) (lf 1022418281623388198) (lf 8389107765) (lf 8389107765)) (node (lf 66527500755045) (lf 7674593214670058078230) (lf 66527500755045) (lf 66527500755045)) (lf 3408207)) (node (node (lf 11476967587) (lf 12482723894) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 7010402336126691033100) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 8191093047033168429088) (lf 16040911023) (lf 16040911023)) (lf 3473789))) (node (node (node (lf 1630343) (lf 126452897726554) (lf 1630343) (lf 1630343)) (node (lf 1062952877763674276) (lf 1144031961552912470) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728707) (lf 7231844330904412749838) (lf 1728707) (lf 1728707)) (node (lf 1711436586065756220) (lf 1153025970828460092) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 2214731789) (lf 783720901484331052) (lf 2214731789) (lf 2214731789)) (node (lf 31339772796967) (lf 124808529051668) (lf 31339772796967) (lf 31339772796967)) (node (lf 12913288357382309134366) (lf 891813885987192852) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3244315)) (node (node (lf 1319053) (lf 95665028546606) (lf 1319053) (lf 1319053)) (node (lf 8523341871) (lf 1022439173552586808) (lf 8523341871) (lf 8523341871)) (node (lf 136355080077480) (lf 7674701301061115166742) (lf 136355080077480) (lf 136355080077480)) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 16643981366) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 6789077436038792790028) (lf 5973286983) (lf 5973286983)) (node (lf 111830139851395718072385586) (lf 8560136014899087638560) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 783720902088310828))) (node (node (node (lf 1384581) (lf 1106044) (lf 1384581) (lf 1384581)) (node (lf 96218744414351) (lf 15435956326) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 1153022669206519822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445881521099734106334) (lf 1153035866567475262) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5570207763) (lf 9371783753541599313964) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 124806918242330) (lf 66524279136297) (lf 66524279136297)) (node (lf 1859779) (lf 999907975236206612) (lf 1859779) (lf 1859779)) (lf 3244331)) (node (node (lf 52228882915351) (lf 837768492777685044) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650796044462) (lf 1044959920737026108) (lf 139650796044462) (lf 139650796044462)) (node (lf 1941675) (lf 8560289131788860375062) (lf 1941675) (lf 1941675)) (lf 3457383)) (node (node (lf 8486285992611741450374) (lf 102262098313274) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 7231952416195958210572) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564533) (lf 8560262115688654241824) (lf 7852564533) (lf 7852564533)) (lf 11677319173)))) (node (node (node (node (lf 1335429) (lf 12482723845) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 16643981388) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967751) (lf 1153043559793541132) (lf 131405666967751) (lf 131405666967751)) (node (lf 66527500640313) (lf 7674701309857208188966) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731940491) (lf 810734800385507358) (lf 9731940491) (lf 9731940491)) (node (lf 11216124825265393434640) (lf 124805710831654) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 1777753) (lf 972859988789870612) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 711652314142883974) (lf 139649520484396) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1126004373065261234) (lf 1130531060557086752) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 131407277777095) (lf 7010483406417541988374) (lf 131407277777095) (lf 131407277777095)) (lf 3547567)) (node (node (lf 1318945) (lf 12080611380) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 1044959922079203408) (lf 14161600707) (lf 14161600707)) (node (lf 7584211047) (lf 1044939574134423578) (lf 7584211047) (lf 7584211047)) (lf 3375481))) (node (node (node (lf 565253) (lf 13825531982) (lf 565253) (lf 565253)) (node (lf 12550758539) (lf 1035941171509903438) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 7674521152677973508110) (lf 44535523155985) (lf 44535523155985)) (node (lf 1153058410315186360) (lf 7969885253729721565240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 113810124955787) (lf 10604118046) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025198314593337380) (lf 1022431474152505358) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 1044923081459761172) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178773)) (node (node (lf 10805780631) (lf 95665028251694) (lf 10805780631) (lf 10805780631)) (node (lf 12685107381) (lf 1022424878693253158) (lf 12685107381) (lf 12685107381)) (node (lf 62129454227529) (lf 6936804516513626652694) (lf 62129454227529) (lf 62129454227529)) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 13825065014) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 675616911396077580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584161873) (lf 7674593220167616217120) (lf 7584161873) (lf 7584161873)) (lf 3383707))) (node (node (node (lf 598023) (lf 15301910628) (lf 598023) (lf 598023)) (node (lf 1062952877763625100) (lf 16643981402) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1777875) (lf 8560009904213916385294) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529118) (lf 7969885255928744820796) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5436088337) (lf 810742496966901804) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 138004279394324) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699514015) (lf 1044936275599491092) (lf 140202699514015) (lf 140202699514015)) (lf 3244321)) (node (node (lf 1302559) (lf 11677859886) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 140752723574840) (lf 69823216705591) (lf 69823216705591)) (node (lf 892971) (lf 7674728322658879438870) (lf 892971) (lf 892971)) (lf 3490139)) (node (node (lf 1368103) (lf 8322416694) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 8559964867118130970636) (lf 7047028805) (lf 7047028805)) (node (lf 2056419) (lf 1153025968949411872) (lf 2056419) (lf 2056419)) (lf 927836090298646572))) (node (node (node (lf 756688309946728580) (lf 126452763590758) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 131404458745999) (lf 1015920) (lf 131404458745999) (lf 131404458745999)) (node (lf 122610110881991) (lf 7674701296663068655630) (lf 122610110881991) (lf 122610110881991)) (node (lf 9408965512754617893054) (lf 7969930296323065118788) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161207443) (lf 1116987273641558060) (lf 14161207443) (lf 14161207443)) (node (lf 136901614280873) (lf 124808529051674) (lf 136901614280873) (lf 136901614280873)) (node (lf 57731139018789) (lf 140751447654420) (lf 57731139018789) (lf 57731139018789)) (lf 3424565)) (node (node (lf 52228882882575) (lf 12080218164) (lf 52228882882575) (lf 52228882882575)) (node (lf 516157) (lf 1022424880303865918) (lf 516157) (lf 516157)) (node (lf 1958059) (lf 855771894291628058) (lf 1958059) (lf 1958059)) (lf 3211625)) (node (node (lf 1384489) (lf 12483166266) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386380) (lf 7674692288364302270476) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147479) (lf 1153049058693939232) (lf 8121147479) (lf 8121147479)) (lf 1026916381478387758))))) (node (node (node (node (node (lf 90119) (lf 12080685108) (lf 90119) (lf 90119)) (node (lf 335909) (lf 102262903799866) (lf 335909) (lf 335909)) (node (lf 52232238784527) (lf 7674728317161321299980) (lf 52232238784527) (lf 52232238784527)) (node (lf 7986798679) (lf 1153024869706203172) (lf 7986798679) (lf 7986798679))) (node (node (lf 2885804043) (lf 139646433361927) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 9150621013826612281444) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415255) (lf 1153035863346249742) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249059064) (lf 1153035867104346182) (lf 17249059064) (lf 17249059064))) (node (node (lf 1243022085866012676) (lf 117659287601196) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1116994424494424216) (lf 1022407286104293408) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 130307766132901) (lf 140752387293204) (lf 130307766132901) (lf 130307766132901)) (lf 3309881)) (node (node (lf 105014166282383) (lf 117659824472116) (lf 105014166282383) (lf 105014166282383)) (node (lf 499769) (lf 1022431477776384068) (lf 499769) (lf 499769)) (node (lf 9224444023323630321834) (lf 1044923081459761178) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457387))) (node (node (node (lf 1204363) (lf 102262098051079) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 117661569302606) (lf 3959808043) (lf 3959808043)) (node (lf 122609439662223) (lf 828740400520003598) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303956300009) (lf 7010609525898806263864) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 43432789811215) (lf 102265185058846) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550840499) (lf 846753702403866636) (lf 12550840499) (lf 12550840499)) (node (lf 1549304248486395928) (lf 101158828064788) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3326217)) (node (node (lf 1253401) (lf 6862999539014284247086) (lf 1253401) (lf 1253401)) (node (lf 4094124085) (lf 846766896543399972) (lf 4094124085) (lf 4094124085)) (node (lf 135805189808295) (lf 8191075027137100775446) (lf 135805189808295) (lf 135805189808295)) (lf 3162439)) (node (node (lf 10805829777) (lf 1035926877858742324) (lf 10805829777) (lf 10805829777)) (node (lf 11953832472922519257092) (lf 1044959922616074328) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449927759) (lf 140751447654426) (lf 7449927759) (lf 7449927759)) (lf 3506553))) (node (node (node (lf 122887) (lf 117656670568534) (lf 122887) (lf 122887)) (node (lf 33538124849165) (lf 117656066408534) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027440272) (lf 855761998686928910) (lf 14027440272) (lf 14027440272)) (node (lf 1040507) (lf 1153035866164822072) (lf 1040507) (lf 1040507))) (node (node (lf 7600842263877932630150) (lf 9150611968144450551838) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915996995749) (lf 124805575901204) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232909938719) (lf 140748494503956) (lf 52232909938719) (lf 52232909938719)) (lf 3326229)) (node (node (lf 14564139161) (lf 11677564974) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 846777891659677752) (lf 4228341815) (lf 4228341815)) (node (lf 136904835916005) (lf 8560117995003019984918) (lf 136904835916005) (lf 136904835916005)) (lf 3539287)) (node (node (lf 88255274414891845003001860) (lf 117656066375734) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 882782497342128140) (lf 127008023109831) (lf 127008023109831)) (node (lf 958515) (lf 7231952427191074488352) (lf 958515) (lf 958515)) (lf 3539327))) (node (node (node (lf 598057) (lf 1106032) (lf 598057) (lf 598057)) (node (lf 3154436111) (lf 139646433362010) (lf 3154436111) (lf 3154436111)) (node (lf 1761367) (lf 7305658328797149446158) (lf 1761367) (lf 1761367)) (node (lf 141304358953183) (lf 1153035866433257532) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805715085) (lf 11543167020) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1022421579084578838) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1144036915261587614) (lf 1044938474622779412) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3260709)) (node (node (lf 18144022421519) (lf 1035923580129165358) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672815) (lf 1022424880169648188) (lf 69823216672815) (lf 69823216672815)) (node (lf 811051) (lf 1153030366324899862) (lf 811051) (lf 811051)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 102262903504954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5167996995) (lf 7674566187574735667212) (lf 5167996995) (lf 5167996995)) (node (lf 1728691) (lf 1153029267484344352) (lf 1728691) (lf 1728691)) (lf 94565516541959)))) (node (node (node (node (lf 155659) (lf 1144013269854748679) (lf 155659) (lf 155659)) (node (lf 860201) (lf 113257214492748) (lf 860201) (lf 860201)) (node (lf 100949364581849158054887438) (lf 1153030365653811212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16712130791) (lf 8560262117887677497380) (lf 16712130791) (lf 16712130791))) (node (node (lf 13624254603) (lf 774706002426953758) (lf 13624254603) (lf 13624254603)) (node (lf 925743) (lf 1144039658134306916) (lf 925743) (lf 925743)) (node (lf 135804116066455) (lf 82465117093908) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 1153040265822011472) (lf 3227907) (lf 3227907))) (node (node (lf 30238650327059) (lf 94566322225196) (lf 30238650327059) (lf 30238650327059)) (node (lf 34638710399003) (lf 1022420480244023328) (lf 34638710399003) (lf 34638710399003)) (node (lf 1044961022799544484) (lf 846759197344481302) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3473723)) (node (node (lf 122606218043535) (lf 1026919677798596660) (lf 122606218043535) (lf 122606218043535)) (node (lf 1441185969646010400) (lf 140752723673156) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8389501029) (lf 936849882931986458) (lf 8389501029) (lf 8389501029)) (lf 3457393))) (node (node (node (lf 1597587) (lf 1089612) (lf 1597587) (lf 1597587)) (node (lf 11611234467) (lf 125358150811726) (lf 11611234467) (lf 11611234467)) (node (lf 8191291231262545068174) (lf 140747017977870) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905775456441) (lf 7674701319752812838968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81605370651179753903570950) (lf 10603823134) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550824083) (lf 140752723214348) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 17180082196) (lf 16711884953) (lf 16711884953)) (lf 3293453)) (node (node (lf 5972893719) (lf 810743596478529582) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860085) (lf 1044959919126413348) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870067985174806694) (lf 8191093041535610290198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437)) (node (node (lf 2886000675) (lf 1116991671956865076) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 639588114645499916) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 140752387293210) (lf 7449731119) (lf 7449731119)) (lf 3391869))) (node (node (node (lf 1171591) (lf 1144031961552699397) (lf 1171591) (lf 1171591)) (node (lf 130304812884133) (lf 14362312790) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107586627) (lf 6051252710184853962766) (lf 6107586627) (lf 6107586627)) (node (lf 2056379) (lf 7674701321951836094524) (lf 2056379) (lf 2056379))) (node (node (lf 2214731791) (lf 783720899202629676) (lf 2214731791) (lf 2214731791)) (node (lf 101167217918116) (lf 124807186710548) (lf 101167217918116) (lf 101167217918116)) (node (lf 69825364418639) (lf 846777889042399252) (lf 69825364418639) (lf 69825364418639)) (lf 3277079)) (node (node (lf 50031738707979) (lf 117659421818926) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228309039) (lf 1022425979412856888) (lf 4228309039) (lf 4228309039)) (node (lf 128108541542568) (lf 8191201127926667378710) (lf 128108541542568) (lf 128108541542568)) (lf 3277145)) (node (node (lf 125906229436579) (lf 15301640246) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865442438) (lf 1044912086343385100) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 811091) (lf 1153022670414479392) (lf 811091) (lf 811091)) (lf 10603446279))) (node (node (node (lf 1384583) (lf 1015813) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 136354743648356) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232775720983) (lf 7674674275065304383502) (lf 52232775720983) (lf 52232775720983)) (node (lf 141304358756543) (lf 1153049060572987452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1204243) (lf 102266124582956) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 140752723296278) (lf 66524279136309) (lf 66524279136309)) (node (lf 811043) (lf 972885277557686292) (lf 811043) (lf 811043)) (lf 3227943)) (node (node (lf 52229017165839) (lf 12080037940) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866527) (lf 972880880249536572) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941731) (lf 8191327228716233981974) (lf 1941731) (lf 1941731)) (lf 3359079)) (node (node (lf 127005338443943) (lf 963872582355566650) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 7674584201973245181964) (lf 13893198019) (lf 13893198019)) (node (lf 8121131061) (lf 7969930276531855818784) (lf 8121131061) (lf 8121131061)) (lf 95666437537838)))) (node (node (node (node (lf 548899) (lf 7516635143) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 8322236492) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945547) (lf 1153035863212032012) (lf 122609573945547) (lf 122609573945547)) (node (lf 16577781975) (lf 8560118003799113007142) (lf 16577781975) (lf 16577781975))) (node (node (lf 9887652990688889487364) (lf 783713204097630238) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583670289) (lf 1144040757646032998) (lf 7583670289) (lf 7583670289)) (node (lf 9076770979996205891734) (lf 846759197344448532) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3514795) (lf 1153049062854688862) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 11543642156) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1130517866417356832) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563847118798918) (lf 1044917583901573142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375425)) (node (node (lf 999887088878010510) (lf 126455917625396) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13356277955) (lf 140752723689542) (lf 13356277955) (lf 13356277955)) (node (lf 7315497005) (lf 936852081955274778) (lf 7315497005) (lf 7315497005)) (lf 3424627))) (node (node (node (lf 106501) (lf 7516815367) (lf 106501) (lf 106501)) (node (lf 12550791339) (lf 13825441870) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 7010438366023221690382) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956054201) (lf 8560172056890246201400) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 96217938927759) (lf 117658348077086) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538930286613) (lf 846754801915494414) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696389844703002698) (lf 891800691847462932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3244303)) (node (node (lf 3825475609) (lf 9371756733043346669614) (lf 3825475609) (lf 3825475609)) (node (lf 8389107757) (lf 846767996055027750) (lf 8389107757) (lf 8389107757)) (node (lf 66528037642343) (lf 8191102048734865047574) (lf 66528037642343) (lf 66528037642343)) (lf 3440975)) (node (node (lf 12013838499) (lf 102262903357494) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 7674485122781442850828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718415) (lf 8560027928508030550048) (lf 17114718415) (lf 17114718415)) (lf 3506557))) (node (node (node (lf 139271) (lf 8926396506) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 15301640282) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 7674566188674247294990) (lf 1728659) (lf 1728659)) (node (lf 1711436586065690684) (lf 7674728343549600366652) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 139277) (lf 9371729710346070769708) (lf 139277) (lf 139277)) (node (lf 34638441930791) (lf 124809468690452) (lf 34638441930791) (lf 34638441930791)) (node (lf 140202699579599) (lf 936849882931986452) (lf 140202699579599) (lf 140202699579599)) (lf 3408159)) (node (node (lf 1548449) (lf 95665833852974) (lf 1548449) (lf 1548449)) (node (lf 8523341855) (lf 1044959920468590648) (lf 8523341855) (lf 8523341855)) (node (lf 909421) (lf 8191210135125922136086) (lf 909421) (lf 909421)) (lf 3391835)) (node (node (lf 8412490009117514285188) (lf 1015862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 6936651388628737638412) (lf 7047028807) (lf 7047028807)) (node (lf 2023651) (lf 1153024869437767712) (lf 2023651) (lf 2023651)) (lf 783720902222528556))) (node (node (node (lf 1253521) (lf 17046741118) (lf 1253521) (lf 1253521)) (node (lf 105015105904783) (lf 15436054630) (lf 105015105904783) (lf 105015105904783)) (node (lf 103367511432038939215151126) (lf 7674692289463813898254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099734106302) (lf 1153043563148984382) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1812127763) (lf 94564040409132) (lf 1812127763) (lf 1812127763)) (node (lf 66524279136281) (lf 103360737280026) (lf 66524279136281) (lf 66524279136281)) (node (lf 1859747) (lf 140750776483860) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 34636696870927) (lf 102266661453876) (lf 34636696870927) (lf 34636696870927)) (node (lf 139650796044446) (lf 140750105632828) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958115) (lf 1153043560464629782) (lf 1958115) (lf 1958115)) (lf 3506535)) (node (node (lf 1035920284480454790) (lf 102262903619642) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 7674674273965792755724) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 1153040262600785952) (lf 2023543) (lf 2023543)) (lf 11678031918)))) (node (node (node (node (lf 1138823) (lf 12483338298) (lf 1138823) (lf 1138823)) (node (lf 1044936279962468516) (lf 1015884) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912858267791) (lf 1153049057351761932) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496543863466164312) (lf 8560145025396877279270) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11610988683) (lf 98966650126366) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 138001326563388) (lf 1466419) (lf 1466419)) (node (lf 1549304248486510664) (lf 999881586956746772) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3211529)) (node (node (lf 7895918115861830975622) (lf 1035922480617537580) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004373065261226) (lf 140752723378208) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 135805324288199) (lf 7231844335302459260950) (lf 135805324288199) (lf 135805324288199)) (lf 3178821)) (node (node (lf 2214846489) (lf 139650057355316) (lf 2214846489) (lf 2214846489)) (node (lf 8338874188302428700867) (lf 140751447810128) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523751535) (lf 140750239547418) (lf 8523751535) (lf 8523751535)) (lf 3408249))) (node (node (node (lf 1155205) (lf 1035941173053407310) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1035941172315209806) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 8191029986742780477454) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153058410315055288) (lf 1153030368606601272) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 113811198697611) (lf 136350046027806) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 140752723230734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 140748226035732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195157)) (node (node (lf 12416393367) (lf 1144009971319881774) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 1022425978204897318) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642313) (lf 7231952421693516349462) (lf 66528037642313) (lf 66528037642313)) (lf 3342673)) (node (node (lf 1351717) (lf 113258019799094) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 720652908340871180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13577312605488510992464) (lf 8560036935707285307424) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3408255))) (node (node (node (lf 204805) (lf 15436128358) (lf 204805) (lf 204805)) (node (lf 1433647) (lf 1015898) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 1153009475066789902) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529086) (lf 1153030368875036732) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 663569) (lf 98967589650476) (lf 663569) (lf 663569)) (node (lf 93694038668630720082395158) (lf 17181728788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139652943757518) (lf 140749836845076) (lf 139652943757518) (lf 139652943757518)) (lf 3277089)) (node (node (lf 18144022454295) (lf 136351119769646) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576082975) (lf 140754334187576) (lf 34638576082975) (lf 34638576082975)) (node (lf 909411) (lf 8191237156723686408214) (lf 909411) (lf 909411)) (lf 3539291)) (node (node (lf 30239724216359) (lf 139646433361974) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973352521) (lf 140746883809292) (lf 5973352521) (lf 5973352521)) (node (lf 2056403) (lf 7305793446681575456800) (lf 2056403) (lf 2056403)) (lf 11543814188))) (node (node (node (lf 1138699) (lf 126452897808486) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 17046683760) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804653084887) (lf 8560145012202737745934) (lf 135804653084887) (lf 135804653084887)) (node (lf 17249059064) (lf 1153043563551637572) (lf 17249059064) (lf 17249059064))) (node (node (lf 115460667523219) (lf 94566322110508) (lf 115460667523219) (lf 115460667523219)) (node (lf 136901614280857) (lf 124809468690458) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076773038304280644) (lf 999917870841004052) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3359031)) (node (node (lf 86441664369572614550798358) (lf 927840485325258804) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228358177) (lf 936853182742134846) (lf 4228358177) (lf 4228358177)) (node (lf 1859787) (lf 882793492458504218) (lf 1859787) (lf 1859787)) (lf 3228009)) (node (node (lf 2751782949) (lf 136351925076026) (lf 2751782949) (lf 2751782949)) (node (lf 12249124496039062568972) (lf 8560136003903971360780) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147447) (lf 7674674287159932289060) (lf 8121147447) (lf 8121147447)) (lf 1035923580867362862))))) (node (node (node (node (node (lf 155655) (lf 12080701492) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1144016568390123578) (lf 3825541157) (lf 3825541157)) (node (lf 52232104501263) (lf 1153029266142167052) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798647) (lf 1153030367264423972) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885902347) (lf 139647037456496) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959233624260750) (lf 1035953266943115364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 118211661586583) (lf 1153040261392826382) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105592) (lf 1153040265150922822) (lf 2105592) (lf 2105592))) (node (node (lf 1243022086067363844) (lf 9371909854331165917228) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 136351858360472) (lf 1022408385615937568) (lf 136351858360472) (lf 136351858360472)) (node (lf 128108474179749) (lf 140753058463764) (lf 128108474179749) (lf 128108474179749)) (lf 3359035)) (node (node (lf 122606352326799) (lf 963869284625989684) (lf 122606352326799) (lf 122606352326799)) (node (lf 4094107681) (lf 1022435875822960708) (lf 4094107681) (lf 4094107681)) (node (lf 7584194661) (lf 140748226035738) (lf 7584194661) (lf 7584194661)) (lf 3285391))) (node (node (node (lf 1335435) (lf 102263641997370) (lf 1335435) (lf 1335435)) (node (lf 3959775267) (lf 963883578277150798) (lf 3959775267) (lf 3959775267)) (node (lf 131405532684431) (lf 846754799297921038) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303956299993) (lf 7674692312553558081592) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 43432789794827) (lf 837756399626174494) (lf 43432789794827) (lf 43432789794827)) (node (lf 12148170915) (lf 1022420478901846028) (lf 12148170915) (lf 12148170915)) (node (lf 16711885015) (lf 103358119755796) (lf 16711885015) (lf 16711885015)) (lf 3195149)) (node (node (lf 1677910037) (lf 810743595539005486) (lf 1677910037) (lf 1677910037)) (node (lf 4094124077) (lf 1022420480512458788) (lf 4094124077) (lf 4094124077)) (node (lf 9076870068535266394310) (lf 8560009908611962896406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211591)) (node (node (lf 88521290481808) (lf 1035926878664048692) (lf 88521290481808) (lf 88521290481808)) (node (lf 11953940559313576148996) (lf 140754334498910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927727) (lf 1044953867785797658) (lf 7449927727) (lf 7449927727)) (lf 3187075))) (node (node (node (lf 188423) (lf 117655261069319) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 125358687682646) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712272) (lf 891790796242763790) (lf 1712272) (lf 1712272)) (node (lf 1007707) (lf 8560289150480558047288) (lf 1007707) (lf 1007707))) (node (node (lf 7600842271574581174406) (lf 9150620975343705309214) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103916265447589) (lf 124805710135316) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451407) (lf 846767993437601812) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 972878685320454294) (lf 113261375242286) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341807) (lf 1022420481854636088) (lf 4228341807) (lf 4228341807)) (node (lf 136904835915945) (lf 1153022669743390742) (lf 136904835915945) (lf 136904835915945)) (lf 3178841)) (node (node (lf 88255274414894044227608580) (lf 737334) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 963883583311200390) (lf 891789696731086860) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 974947) (lf 7674674284960909033504) (lf 974947) (lf 974947)) (lf 1089543))) (node (node (node (lf 79791760605869320014184452) (lf 16644087928) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7449468967) (lf 139646433460314) (lf 7449468967) (lf 7449468967)) (node (lf 48934106587207) (lf 1153012773601722382) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304358953151) (lf 8560262131081817030716) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14026940557) (lf 94566321930284) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 1022424877619511318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827491) (lf 140750105313300) (lf 827491) (lf 827491)) (lf 3309861)) (node (node (lf 34636831121431) (lf 95665834033198) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216672799) (lf 891816086956720188) (lf 69823216672799) (lf 69823216672799)) (node (lf 614443) (lf 7969930271034297679894) (lf 614443) (lf 614443)) (lf 3375461)) (node (node (lf 88859811120685952419553286) (lf 113262180548666) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 7969714092754625363980) (lf 6107537483) (lf 6107537483)) (node (lf 1126035161941164210) (lf 7969885240535582031904) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1116987273641295879)))) (node (node (node (node (lf 286731) (lf 1089590) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 14362001484) (lf 7046897705) (lf 7046897705)) (node (lf 100949364644900102929465358) (lf 7969930265536739541004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130775) (lf 1153040262869221412) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476787339) (lf 94568603549726) (lf 11476787339) (lf 11476787339)) (node (lf 368681) (lf 1117018060235931748) (lf 368681) (lf 368681)) (node (lf 9076798002144061571270) (lf 720658405899026452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260675) (lf 1153043564356943952) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 1144008871808548908) (lf 47832447049751) (lf 47832447049751)) (node (lf 94905178124558541550665770) (lf 1022421579755667488) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1062975421309026468) (lf 855766396733440022) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506491)) (node (node (lf 122608365592727) (lf 98964368736308) (lf 122608365592727) (lf 122608365592727)) (node (lf 1597507) (lf 140754334285892) (lf 1597507) (lf 1597507)) (node (lf 7315693645) (lf 1044936275599491098) (lf 7315693645) (lf 7315693645)) (lf 3482023))) (node (node (node (lf 1597603) (lf 1105996) (lf 1597603) (lf 1597603)) (node (lf 12550774955) (lf 126457662455886) (lf 12550774955) (lf 12550774955)) (node (lf 8781587041621250719886) (lf 675618011176157198) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 136905775325369) (lf 8560145035292481929272) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 81605370723237347941498886) (lf 86869740716062) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 837768498751226002) (lf 140754333827084) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354006220952) (lf 738678302235164692) (lf 136354006220952) (lf 136354006220952)) (lf 3326221)) (node (node (lf 2214797333) (lf 98967723868206) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860077) (lf 140752723410980) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 1153011674626949142) (lf 1908841) (lf 1908841)) (lf 3457357)) (node (node (lf 3422871587) (lf 1144013269855338548) (lf 3422871587) (lf 3422871587)) (node (lf 47834058006599) (lf 5903597691702104670220) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718439) (lf 140753058463770) (lf 17114718439) (lf 17114718439)) (lf 3416479))) (node (node (node (lf 1237127) (lf 1089626) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 139652339056726) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586579) (lf 6789122473134578204686) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 7969849227131725791292) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 139279) (lf 95669054717996) (lf 139279) (lf 139279)) (node (lf 103366241173668) (lf 124807723646996) (lf 103366241173668) (lf 103366241173668)) (node (lf 69825364418591) (lf 855785088431357972) (lf 69825364418591) (lf 69825364418591)) (lf 3326231)) (node (node (lf 10404224882845061103626) (lf 963865986091106350) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228309023) (lf 1022431476971077688) (lf 4228309023) (lf 4228309023)) (node (lf 1117020816129425576) (lf 8560136009401529499670) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293529)) (node (node (lf 125905692598437) (lf 15435874358) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 140746883760140) (lf 4899528773) (lf 4899528773)) (node (lf 811059) (lf 7010609512704666730528) (lf 811059) (lf 811059)) (lf 86868935032839))) (node (node (node (lf 1187973) (lf 1089660) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 15301836900) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106488855) (lf 8191183109130111352846) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310257855) (lf 1153030369009254462) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 837764096207568940) (lf 1543675923) (lf 1543675923)) (node (lf 3825655849) (lf 140754333909014) (lf 3825655849) (lf 3825655849)) (node (lf 1876195) (lf 140750642249748) (lf 1876195) (lf 1876195)) (lf 3309863)) (node (node (lf 17044242358287) (lf 98964368441396) (lf 17044242358287) (lf 17044242358287)) (node (lf 140200551768223) (lf 999902478013808700) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056429) (lf 8560262110191096102934) (lf 2056429) (lf 2056429)) (lf 3408231)) (node (node (lf 127005338427555) (lf 963872583160873018) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 8560036924712169029644) (lf 13893197963) (lf 13893197963)) (node (lf 8389566565) (lf 8560226086891635212320) (lf 8389566565) (lf 8389566565)) (lf 95666571755566)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060614198) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 15301640268) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 8560262104693537964044) (lf 114912858300559) (lf 114912858300559)) (node (lf 2039929) (lf 8560136018197622521894) (lf 2039929) (lf 2039929))) (node (node (lf 9887797105876965343236) (lf 810734797969588254) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 925737) (lf 136347764326512) (lf 925737) (lf 925737)) (node (lf 9076798002144061472918) (lf 891795194289242132) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 118208171548823) (lf 136350985551916) (lf 118208171548823) (lf 118208171548823)) (node (lf 105016045559987) (lf 1022439171941974048) (lf 105016045559987) (lf 105016045559987)) (node (lf 108203214782563847118798886) (lf 140747554897942) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408193)) (node (node (lf 999903581619609750) (lf 12080513076) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13624713411) (lf 1022435876628267088) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 140750105313306) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 172037) (lf 9060712524) (lf 172037) (lf 172037)) (node (lf 11745452171) (lf 139651802185806) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 7231799294908138962958) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 1153029269094957112) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 113811198713999) (lf 10603937822) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339638464533) (lf 1022424877082640398) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002650) (lf 936836688792256532) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260687)) (node (node (lf 5972959257) (lf 95663551856686) (lf 5972959257) (lf 5972959257)) (node (lf 68723570810925) (lf 1022420480646676518) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129454243913) (lf 8560036930209727168534) (lf 62129454243913) (lf 62129454243913)) (lf 3457359)) (node (node (lf 11476983971) (lf 622646) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 8190993956846249820172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 1153011675298037792) (lf 17114718383) (lf 17114718383)) (lf 3539325))) (node (node (node (lf 204807) (lf 8322236421) (lf 204807) (lf 204807)) (node (lf 1062952877763674252) (lf 15435874394) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134467) (lf 7969714093854136991758) (lf 14430134467) (lf 14430134467)) (node (lf 14020088513050675347516) (lf 1153029269363392572) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957261) (lf 6862999537914772619308) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 138003608223764) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976598687) (lf 972878680487821332) (lf 122609976598687) (lf 122609976598687)) (lf 3178785)) (node (node (lf 1548429) (lf 125356003328046) (lf 1548429) (lf 1548429)) (node (lf 34638576148527) (lf 1130531062167699512) (lf 34638576148527) (lf 34638576148527)) (node (lf 893027) (lf 8560145016600784257046) (lf 893027) (lf 893027)) (lf 3440987)) (node (node (lf 8412526037914533249156) (lf 17046683702) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 7674521151578461880332) (lf 5436416069) (lf 5436416069)) (node (lf 2023635) (lf 7674701306558673305632) (lf 2023635) (lf 2023635)) (lf 94563100622855))) (node (node (node (lf 1384593) (lf 17046757502) (lf 1384593) (lf 1384593)) (node (lf 105015105872015) (lf 139653412798566) (lf 105015105872015) (lf 105015105872015)) (node (lf 103367511432038389123694614) (lf 8560136005003482988558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445881521099733975230) (lf 1153049060707205182) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5570256915) (lf 11543347244) (lf 5570256915) (lf 5570256915)) (node (lf 8120639541) (lf 124807723647002) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 972891874627551252) (lf 1876069) (lf 1876069)) (lf 3309873)) (node (node (lf 52228882915343) (lf 837768495059386420) (lf 52228882915343) (lf 52228882915343)) (node (lf 139650795946142) (lf 140752723607612) (lf 139650795946142) (lf 139650795946142)) (node (lf 2056431) (lf 1153049058022850582) (lf 2056431) (lf 2056431)) (lf 3539303)) (node (node (lf 1035923583082487942) (lf 125356808634426) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124497688531386436) (lf 8560117989505461846028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8523817079) (lf 8560289137286418513952) (lf 8523817079) (lf 8523817079)) (lf 11677319175)))) (node (node (node (node (lf 1204359) (lf 12482723847) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 17046683724) (lf 1400875) (lf 1400875)) (node (lf 122609573945487) (lf 675618010907705358) (lf 122609573945487) (lf 122609573945487)) (node (lf 13872496543863466164280) (lf 1153025969352065062) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11611021453) (lf 8412526032412612132894) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 124807724097604) (lf 3691421747) (lf 3691421747)) (node (lf 1549287205854838808) (lf 1044917583901540372) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3227913)) (node (node (lf 963853893275631750) (lf 9371981911925203976236) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126003273486450858) (lf 140754333990944) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 135805324288167) (lf 7305631311597431685142) (lf 135805324288167) (lf 135805324288167)) (lf 3195205)) (node (node (lf 2214846481) (lf 8486529193584326639668) (lf 2214846481) (lf 2214846481)) (node (lf 1613893) (lf 140752723771472) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 140750642249754) (lf 7584211023) (lf 7584211023)) (lf 3424633))) (node (node (node (lf 1351813) (lf 113258758373454) (lf 1351813) (lf 1351813)) (node (lf 4094009381) (lf 1117005965608026190) (lf 4094009381) (lf 4094009381)) (node (lf 12396716465226540187664) (lf 8559964868217642598414) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1121531562716496056) (lf 7969930289725995352120) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 113811198828687) (lf 10604216350) (lf 113811198828687) (lf 113811198828687)) (node (lf 93091568007182266614972436) (lf 140754333843470) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1826911) (lf 828752495148040212) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 14563877015) (lf 102266258800686) (lf 14563877015) (lf 14563877015)) (node (lf 12685058221) (lf 1022439172344627238) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 7674674279463350894614) (lf 66528037642281) (lf 66528037642281)) (lf 3408215)) (node (node (lf 55528894341157) (lf 1144027563506122806) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 738667307118788620) (lf 118211393151171) (lf 118211393151171)) (node (lf 974965) (lf 1153012774809681952) (lf 974965) (lf 974965)) (lf 3441023))) (node (node (node (lf 598033) (lf 15436144742) (lf 598033) (lf 598033)) (node (lf 3154468903) (lf 17046683738) (lf 3154468903) (lf 3154468903)) (node (lf 1728709) (lf 7969732108252646506510) (lf 1728709) (lf 1728709)) (node (lf 14093884496544902398014) (lf 7969930291925018607676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 9731956877) (lf 810742499248603180) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 17181925396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609909481630) (lf 855787287454646292) (lf 122609909481630) (lf 122609909481630)) (lf 3178789)) (node (node (lf 18144022454287) (lf 11677958190) (lf 18144022454287) (lf 18144022454287)) (node (lf 69823216705583) (lf 855787289937690684) (lf 69823216705583) (lf 69823216705583)) (node (lf 909387) (lf 8560172038198548529174) (lf 909387) (lf 909387)) (lf 3244383)) (node (node (lf 56628540203047) (lf 136347764326454) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094345) (lf 6789122472035066576908) (lf 7047094345) (lf 7047094345)) (node (lf 2056371) (lf 7674728328156437577760) (lf 2056371) (lf 2056371)) (lf 11543830572))) (node (node (node (lf 1006739467) (lf 1117019159478976519) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260774) (lf 16644014200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122610110881943) (lf 1153025967741452302) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249059064) (lf 1153049061109858372) (lf 17249059064) (lf 17249059064))) (node (node (lf 10182836929063844724740) (lf 113261241024556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716906541208) (lf 127558583386138) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280612) (lf 1044953867785797652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3408183)) (node (node (lf 88521357582479) (lf 113261777895476) (lf 88521357582479) (lf 88521357582479)) (node (lf 516153) (lf 1044959920871243838) (lf 516153) (lf 516153)) (node (lf 1859755) (lf 891800691847462938) (lf 1859755) (lf 1859755)) (lf 3260777)) (node (node (lf 335911) (lf 12483264570) (lf 335911) (lf 335911)) (node (lf 1695823) (lf 1153024868095590412) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 8560118002699601379364) (lf 8523800679) (lf 8523800679)) (lf 95666438012974))))) (node (node (node (node (node (lf 286727) (lf 1116991671687872519) (lf 286727) (lf 286727)) (node (lf 7046766629) (lf 1144016568390221882) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465414) (lf 7674737324360576057356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986667575) (lf 8560226089090658467876) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 1144050653250650119) (lf 9597722763) (lf 9597722763)) (node (lf 385069) (lf 9371981942711529554020) (lf 385069) (lf 385069)) (node (lf 122609976533143) (lf 1153043559927758862) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162371) (lf 1153043563685855302) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 11543461932) (lf 1237015) (lf 1237015)) (node (lf 1116994424494424216) (lf 1022418281220735008) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1062977070778040516) (lf 720658405899059222) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3391803)) (node (node (lf 122608365609119) (lf 9371909858729212428340) (lf 122608365609119) (lf 122608365609119)) (node (lf 499745) (lf 1022439174357893188) (lf 499745) (lf 499745)) (node (lf 8389533805) (lf 140748494503962) (lf 8389533805) (lf 8389533805)) (lf 3375473))) (node (node (node (lf 1597579) (lf 1116994970222804999) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 13825163342) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131406606491791) (lf 972855590743343118) (lf 131406606491791) (lf 131406606491791)) (node (lf 141303956299961) (lf 8560136028093227171896) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 43433863667727) (lf 837756400431480862) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 1022424876948422668) (lf 12148170899) (lf 12148170899)) (node (lf 14564384921) (lf 114354578210836) (lf 14564384921) (lf 14564384921)) (lf 3244301)) (node (node (lf 2214797335) (lf 7600869301964008489006) (lf 2214797335) (lf 2214797335)) (node (lf 8389107771) (lf 1022424878559035428) (lf 8389107771) (lf 8389107771)) (node (lf 9076870068535266394278) (lf 1153009475603660822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 1335331) (lf 9371981916323250487348) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 140753059471464) (lf 15369543875) (lf 15369543875)) (node (lf 8523735119) (lf 140751984590874) (lf 8523735119) (lf 8523735119)) (lf 3219847))) (node (node (node (lf 319495) (lf 117656804786262) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 14362214486) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 999877188910268430) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 1153043562746331192) (lf 1007675) (lf 1007675))) (node (node (lf 1187857) (lf 1144001175227432990) (lf 1187857) (lf 1187857)) (node (lf 846777897163571364) (lf 124806918242324) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232909873183) (lf 1044926379994693652) (lf 52232909873183) (lf 52232909873183)) (lf 3211543)) (node (node (lf 50031738740763) (lf 8486430111093989425198) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1022421581366280248) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899561) (lf 7010609507207108591638) (lf 136904835899561) (lf 136904835899561)) (lf 3211609)) (node (node (lf 99517413499043) (lf 126450683035702) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 936825693675880460) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974931) (lf 8191183119025716002848) (lf 974931) (lf 974931)) (lf 8926396423))) (node (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (node (lf 4228243471) (lf 126459138850916) (lf 4228243471) (lf 4228243471)) (node (lf 48934106587159) (lf 6936804512115580141582) (lf 48934106587159) (lf 48934106587159)) (node (lf 141304358887647) (lf 1153040264479834172) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14027071633) (lf 1144008871808253996) (lf 14027071633) (lf 14027071633)) (node (lf 1515577) (lf 1022439171270885398) (lf 1515577) (lf 1515577)) (node (lf 843875) (lf 936853181466918932) (lf 843875) (lf 843875)) (lf 3162407)) (node (node (lf 52229017165847) (lf 1144009971320356910) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911243935) (lf 936852083230507068) (lf 105015911243935) (lf 105015911243935)) (node (lf 109412288176133264657432618) (lf 8191291199919214952470) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424613)) (node (node (lf 88859811120685952352403462) (lf 927843786141843514) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107553867) (lf 8560009903114404757516) (lf 6107553867) (lf 6107553867)) (node (lf 8389599349) (lf 8560181050895361425440) (lf 8389599349) (lf 8389599349)) (lf 1144008871808172037)))) (node (node (node (node (lf 548875) (lf 1105974) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 117655261069388) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644899552838074382) (lf 8191291194421656813580) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114783975) (lf 1153049058962374692) (lf 17114783975) (lf 17114783975))) (node (node (lf 13624270987) (lf 774706005648179230) (lf 13624270987) (lf 13624270987)) (node (lf 7583670313) (lf 126452159610982) (lf 7583670313) (lf 7583670313)) (node (lf 8191327264458147414166) (lf 738672804676943892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293443) (lf 1153049061915164752) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 125355869110316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558541550665754) (lf 1022424878290599968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892455) (lf 936831191234068502) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 122608365592719) (lf 1144013269855060020) (lf 122608365592719) (lf 122608365592719)) (node (lf 4765294659) (lf 1022431477910601798) (lf 4765294659) (lf 4765294659)) (node (lf 8389501005) (lf 140749836845082) (lf 8389501005) (lf 8389501005)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 126452897726540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 13825343566) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297806) (lf 5903633721598635327502) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303956185305) (lf 1153025970560024632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 81605370723245044590043142) (lf 113260301500446) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1482805) (lf 1022408384407977998) (lf 1482805) (lf 1482805)) (node (lf 52232909905947) (lf 828750296124751892) (lf 52232909905947) (lf 52232909905947)) (lf 3162383)) (node (node (lf 3825410069) (lf 8412526041208705155118) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 140754334023716) (lf 4094074925) (lf 4094074925)) (node (lf 62129454243941) (lf 7305658333195195957270) (lf 62129454243941) (lf 62129454243941)) (lf 3359055)) (node (node (lf 11208532131) (lf 102260621656118) (lf 11208532131) (lf 11208532131)) (node (lf 56630687899719) (lf 6789041407241773760524) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 7674584212968361459744) (lf 16040911055) (lf 16040911055)) (lf 3441021))) (node (node (node (lf 1368199) (lf 1106010) (lf 1368199) (lf 1368199)) (node (lf 846771849111306380) (lf 9371972927815693402198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761491) (lf 7010483402019495477262) (lf 1761491) (lf 1761491)) (node (lf 14020088513050675347516) (lf 8560145037491505184828) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 5435957263) (lf 9150368781461153497132) (lf 5435957263) (lf 5435957263)) (node (lf 103366442524836) (lf 124807857881108) (lf 103366442524836) (lf 103366442524836)) (node (lf 69825364353055) (lf 882806686598234132) (lf 69825364353055) (lf 69825364353055)) (lf 3162395)) (node (node (lf 12684894349) (lf 11677679662) (lf 12684894349) (lf 12684894349)) (node (lf 8523341879) (lf 1130517868027969592) (lf 8523341879) (lf 8523341879)) (node (lf 136355080093864) (lf 1153024868766679062) (lf 136355080093864) (lf 136355080093864)) (lf 3342681)) (node (node (lf 125906229502117) (lf 917558) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 5903633720499123699724) (lf 5436416071) (lf 5436416071)) (node (lf 679987) (lf 7674692299359418548256) (lf 679987) (lf 679987)) (lf 86870479208478))) (node (node (node (lf 1253509) (lf 1015815) (lf 1253509) (lf 1253509)) (node (lf 105015105904807) (lf 139653278580836) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232641372183) (lf 8560117990604973473806) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773386943) (lf 8560226103384309628990) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 837764097012875308) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 124805710135322) (lf 8120639543) (lf 8120639543)) (node (lf 1892579) (lf 972886377069330452) (lf 1892579) (lf 1892579)) (lf 3326247)) (node (node (lf 34636696870935) (lf 1144013269854765108) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015844126878) (lf 1044938474623098940) (lf 105015844126878) (lf 105015844126878)) (node (lf 1941707) (lf 1153040261929697302) (lf 1941707) (lf 1941707)) (lf 3424615)) (node (node (lf 783718705347707014) (lf 12482986042) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921925) (lf 6936804511016068513804) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389566517) (lf 1153035864554209312) (lf 8389566517) (lf 8389566517)) (lf 837765197128482862)))) (node (node (node (node (lf 1204357) (lf 136347495350279) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 917580) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945543) (lf 1153040261258608652) (lf 122609573945543) (lf 122609573945543)) (node (lf 66528305946681) (lf 1153024869840420902) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887797121270329483268) (lf 7896017198347805163550) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 925713) (lf 1144050653250650224) (lf 925713) (lf 925713)) (node (lf 9076798001593970114710) (lf 936831191234035732) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3383707)) (node (node (lf 118208171532435) (lf 11543740460) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150620029098) (lf 1044959918857977888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563297027211302) (lf 6789122477532624715798) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3522881)) (node (node (lf 999903581552427150) (lf 136351522422836) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13624729795) (lf 1022439175163199568) (lf 13624729795) (lf 13624729795)) (node (lf 15906668716) (lf 936853181466918938) (lf 15906668716) (lf 15906668716)) (lf 3252619))) (node (node (node (lf 303109) (lf 13825515598) (lf 303109) (lf 303109)) (node (lf 12550758563) (lf 1026933973060452430) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434573) (lf 7305586271203111387150) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153058410315186392) (lf 7674737348549831868472) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 96217938911371) (lf 86869740830750) (lf 96217938911371) (lf 96217938911371)) (node (lf 33538661720085) (lf 1022425976594284558) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696389844702937114) (lf 972865486348091412) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326223)) (node (node (lf 5973155865) (lf 11677384750) (lf 5973155865) (lf 5973155865)) (node (lf 103916399665325) (lf 1022421580158320678) (lf 103916399665325) (lf 103916399665325)) (node (lf 66528037642341) (lf 1153012774138593302) (lf 66528037642341) (lf 66528037642341)) (lf 3490127)) (node (node (lf 12013854883) (lf 113255738097718) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1152999579327774732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040714415) (lf 6789149504627947126816) (lf 16040714415) (lf 16040714415)) (lf 3359103))) (node (node (node (lf 335879) (lf 8322236423) (lf 335879) (lf 335879)) (node (lf 8707709974640019669132) (lf 917594) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 8191075022739054264334) (lf 14430134419) (lf 14430134419)) (node (lf 2089087) (lf 7674737350748855124028) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 810742496027377708) (lf 270353) (lf 270353)) (node (lf 31339772698647) (lf 127558583386132) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699579551) (lf 999900278654697492) (lf 140202699579551) (lf 140202699579551)) (lf 3211553)) (node (node (lf 12617777292) (lf 126455514972206) (lf 12617777292) (lf 12617777292)) (node (lf 34638576148511) (lf 140749837197368) (lf 34638576148511) (lf 34638576148511)) (node (lf 893003) (lf 1153025968278323222) (lf 893003) (lf 893003)) (lf 3473755)) (node (node (lf 8412526040113556504708) (lf 125351842578486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 8191029985643268849676) (lf 5973286981) (lf 5973286981)) (node (lf 2023603) (lf 8560145022098342395936) (lf 2023603) (lf 2023603)) (lf 94567060308012))) (node (node (node (lf 1384601) (lf 125351842578439) (lf 1384601) (lf 1384601)) (node (lf 131403384938639) (lf 16643981424) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110882003) (lf 1153024868229808142) (lf 122610110882003) (lf 122610110882003)) (node (lf 9445881521099197104318) (lf 8560181070686570725444) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12013723795) (lf 94565516804140) (lf 12013723795) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 124807857881114) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 64328477483045) (lf 1044949469739221012) (lf 64328477483045) (lf 64328477483045)) (lf 3375413)) (node (node (lf 34636696838159) (lf 9371783757939645825076) (lf 34636696838159) (lf 34636696838159)) (node (lf 1144019321196232862) (lf 140754334220348) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1958091) (lf 828750296124751898) (lf 1958091) (lf 1958091)) (lf 3178857)) (node (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827885064449117683724) (lf 1153022669072302092) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8121147495) (lf 1153043561135718432) (lf 8121147495) (lf 8121147495)) (lf 11678048302)))) (node (node (node (node (lf 1335431) (lf 12483354682) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 125352647884876) (lf 3154485291) (lf 3154485291)) (node (lf 113813078204559) (lf 78067070566414) (lf 113813078204559) (lf 113813078204559)) (node (lf 13872496543863466033208) (lf 1153030367398641702) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 774698310208405636) (lf 810734802667208734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 1022405085738827788) (lf 3959857203) (lf 3959857203)) (node (lf 1549304248486510616) (lf 140747554865172) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 3260681)) (node (node (lf 963857191877664902) (lf 94566322405420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1126004372998078634) (lf 1022408385884373028) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 128108608413863) (lf 7674566193072293806102) (lf 128108608413863) (lf 128108608413863)) (lf 3227973)) (node (node (lf 1297054836638023696) (lf 1026919678603984948) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530505150531) (lf 140754334384208) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584210991) (lf 972891874627551258) (lf 7584210991) (lf 7584210991)) (lf 3449251))) (node (node (node (lf 1613957) (lf 14362386518) (lf 1613957) (lf 1613957)) (node (lf 3020201997) (lf 1144027563506499662) (lf 3020201997) (lf 3020201997)) (node (lf 1712334) (lf 1153003977508569102) (lf 1712334) (lf 1712334)) (node (lf 1153058409375531192) (lf 8191291218610912624696) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6420178585566483398790) (lf 139648580960286) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103916265447603) (lf 124805307432980) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909938767) (lf 936838887815544852) (lf 52232909938767) (lf 52232909938767)) (lf 3277077)) (node (node (lf 12416458905) (lf 837765195719196718) (lf 12416458905) (lf 12416458905)) (node (lf 103916332548268) (lf 1044959919260631078) (lf 103916332548268) (lf 103916332548268)) (node (lf 108807456308923179341512744) (lf 7969822184643240591382) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424599)) (node (node (lf 88253503491431971867082756) (lf 117653784674358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 828739301008375820) (lf 127007486173379) (lf 127007486173379)) (node (lf 958563) (lf 6936804522011184791584) (lf 958563) (lf 958563)) (lf 3473791))) (node (node (node (lf 335897) (lf 1089648) (lf 335897) (lf 335897)) (node (lf 3154468879) (lf 126452159529050) (lf 3154468879) (lf 3154468879)) (node (lf 1777861) (lf 1153011674090078222) (lf 1777861) (lf 1777861)) (node (lf 14093884496544365527102) (lf 8191291220809935880252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805715087) (lf 9371756731943835041836) (lf 10805715087) (lf 10805715087)) (node (lf 93696104730989123407855638) (lf 846759199962005526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139652943757470) (lf 936852081955274772) (lf 139652943757470) (lf 139652943757470)) (lf 3195173)) (node (node (lf 34636831121435) (lf 139649654702126) (lf 34636831121435) (lf 34636831121435)) (node (lf 69823216705567) (lf 1022421581634715708) (lf 69823216705567) (lf 69823216705567)) (node (lf 909355) (lf 7674737329858134196246) (lf 909355) (lf 909355)) (lf 3277151)) (node (node (lf 88858040197222780681601030) (lf 12482871354) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159881) (lf 7231844329804901122060) (lf 7047159881) (lf 7047159881)) (node (lf 1859795) (lf 8191237162221244547104) (lf 1859795) (lf 1859795)) (lf 1035922479140667399))) (node (node (node (lf 1812045835) (lf 8926494832) (lf 1812045835) (lf 1812045835)) (node (lf 1071952929991475342) (lf 139654620758136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 1153029266276384782) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249059064) (lf 7969930297422576746566) (lf 17249059064) (lf 17249059064))) (node (node (lf 1243006692703223812) (lf 9150512896649229615148) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136351858458792) (lf 17181728794) (lf 136351858458792) (lf 136351858458792)) (node (lf 107598678076771388835266596) (lf 140751984590868) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 105014166282391) (lf 927840487606960180) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228325409) (lf 1130531062570352702) (lf 4228325409) (lf 4228325409)) (node (lf 2056395) (lf 936836688792256538) (lf 2056395) (lf 2056395)) (lf 3359083)) (node (node (lf 3825541159) (lf 139650460008506) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784583) (lf 7674701295563557027852) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523800663) (lf 7674692301558441803812) (lf 8523800663) (lf 8523800663)) (lf 95665028186119))))))
set_option maxRecDepth 524288 in
private def p24431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7a343c68700291ce606d87389f87035c06d8dc48e730f3c39c4fc1817e02344b2c08f0b0503f603280fd0d761a6a48fcc8902ba36b2468c91f05160a44468491f92ca0a1c48f4fbf879213c41cc85e49f77179407d8fba9f7b115422b802e9f7715f42bd80911e313ee66e983891c513ede2d08514882b038420a8fae9f6b10447d9c397078d3ec62e986369f5f023c0604fad8096013c13f4fab8c8a191c4f94fa989da142431c82151f2d3e9e322864314c93e96279857d03aa094a7d1ce47071237da7d0ca330996292a7cfc60d094a18ea7cec44f08c13e6e51984c514b53e661f680b901213e5e31b863902860bf27cac45d0bc93e4e035801f03a9169627385a50c0a077428a465b8c82196a7c8c5ed0b16193e320864e9f1f1b3c0a64ef384463d1a328c6410ca13a861118ea08cb7193c779865a8e6b1e3439a4f8d898219627c5c2ad0bc93e2601e82a306720b327c3c221064a3d1a7c2c29d05d20b727c1c5e308c13ade75b85d09f0307ec59f4f6f9ede01927bfc0651ede025a7bec4a509191da63c68768965f2cbc11f8aac971b2e7c5c683f315593dee2d085128d3b1e5c34e80648e7310f439c806489fb17b42c584e505960b240dd832109fa193c3b3c7670f3e1eba7bcc6d5033d3dde09d80789eeb1d14362c7a50d891e463d687910ba11a7e34f80648db3067c36c86c89ee71d1c35dc7a70d753dc603280931edf3d5434d4b5b96b60e2458e4f6d81da04427b4cba50c923da47b5cf6b146a12fc5264f6b898213145114f698c923d9e52e8a2709962902773c13d02311a9677386a49ecb0a7c150896c9ec70b7c7b0c7bd0dff1e7c37f4f5f8be21e4e3cf87930ba11d263cb87489ebb1b54357c7a50d5d1b663cb86d89eb70d241a789b29eaf17f42d084931eae12427acc5fd0b4210bc2168f57897a0eac3308f1b0a253d563d386a49ea7039c03c4f51808a1b1c0884f4f80ca070436f869a9e9b1c1c37e469f8d3e03fc3c286be9ddf0194777874a8e731a743cb87388dc31e5c370470f86221c3c25d4f4b81ce110a3c0c33b0f013c8632485b51e411c3e38787190eb53cee324860f0b5a19ca77dcf3b0ce51cfe3cf873e8e6f1d8c39b4ef98e321c3a3b8c78d0ee1159e2b38efb0e151ede32383591df11c1632382a106ae0c3232dc7b70e0a190c32d85c906193d2675987a89e8f191c1a18ef89d77191c1a381471e8e0c3c2b28eba9e8f0d1c74c472f8f721cba77fc4e71dfd3d162fe85a10cb13d0e1d885128d9f1e943674f419dde019279fc2170a9d1c0e3b087029e7b11242394f3b8bae0c5a79cc59b0cb11e0e3c185669e6f184433847ab8c8217fc32e46918d221eaa788c64507ca163c7884f358466160a18fc64b04660da42da86790bae0c7a799c0bd085d1d463dc87508cbf190c32f4f318f561eb438a4f2f8c021972796c45108a600ba24ac64b06d619e20f4c1e90509123e24a85d5091d3cae2d486430c020d8c32d4f2987da0fac0174f278c8619347818f258c8617f42d0865a8a2f139c28b4f2389de16bc1e186130a553c861b486728eff084c10785088d2f1a5c3bf85668eb3159c3d487b90efd1a4e34987589e3f163c38bc4c50c863c7c32687a90d2e1d443db87169e3f13141f385a70c8616f42e086591d5e12ca78ec7ad0ea53abe75787529e371dbc3de4f1989e213cc0174f178bfe132c32c4f158f621cb63c6872c9e27113c2494f118f761a443a987b70d2e1ea432685c109653c3e2cd8f0d8c86196a785c64b063d3c260db81f69e0f02f4119836705013c1611982809daf13b42ca8ed69e073bcc3db4f0187060b723b7c79f0edd0c0618085669dff0ec428b4efd8ace1d5c77dc78d0f053be6150830c8cb3190c32c4ef782860c1a77ac7511de71ee43d446f38de61e343df4ef183de16c40f94eef8f0a1a7a776c393078d3bae01e820f035e0752774c6bb1dcf1e9c36b4ee585460c5a23dc5d70bc6123223bc47708f617926f8c209041637226f5cee51be20f746f54ee587be0f6c6f64ee38a3e3b3a290c4ef0a42160a770c1af03a53b7e27684f107513b7610782509db73b646f083d51bd9376e6ed8de7079a37826edc3d307b2376a76cc3dd07b2377276bc64b045a160a76ac1431da53b2e1148eca9d9f013c7674ed3809e084403c4ed186de16d41b94ecf83e600b41e44ecd882e110a765c5b104fd3b2602880789d8f37e4762c5b91bdd36c66d8866b1b693b0e27786490c1e1792760c6310a9d1b7e3d386de8033013c00c4ebd841e3af275fc13f03493af602781af03e500660f9801900f11c8e3d287228cab1904382870d0d2e1a4c3d48759096a12dc2e085570ca93aee2e784b89d733ae432a87a90d2e1c143c7830d0ac6174275cc5550ab217441868eb78f261e7c3844eb58b6e10ca759c7b90e093ac632182a10c020c4c751865a9d5f1a443dd4ead877a00ba755c2e90715141e27685069d531b243cb86b28e2f190c2d383e70cb2171c25946958d2a1c5a753c147062505ee086817a9d4b194c2ac830c866b17bc2c883350c9d3a7e18785c31d3d3a8e3dd87078f5a1c1a750c29f06193a7e18885590c9d3a7632187510ea61a5c34887a90f7619342a986588f0308b418d43018f5a1e0217fc30100ee0bfa74dc5eb05ea187a74cc645028e0c4274bc7b90f6d3a562c883330ca5) (q (ReplayFast.packedGroup 6 0x43430384491e861d5437f873f20a1029e4e7834d0c961904269861114163c845178a1712b2029c2c7903d208217042e385cb0b9e1cc453b82ef0c9a1ec43d787351d4e1bfc829891305ba0eac3c0866f20991cc63088f2112b2192c8258fe105460eac4ca905306621cc4348864ea07b1d5c34987350f66414c1d58fe1207a29da7f0c44f0c2212948258f9f0bc23f82755c3311d55414e1f385ab081d414623a83ab20a241343048fa514ed4136790904d12b1414630382e50b863dfa827c2ef0c3d41360ec81dd0a5629c2825c609089e3e7c25285e51d8618dc824c4ed1fad278678889e0a08f0a8432a50458b1e285a821c6090ce9410650584b2a07f182c295503d8bce193254bc6010bf62a5a81dc29d0bde40d281cc1cf059d3f362c78fcca06f073c28448f78b2223da81ac4e70c0a1e4a819c2a306313a9e2d58ea6847308e418d4a0f82b60b7a25ac4b7096a0f942248a0e94170f9c1f28a0aa0631a843d4502f8726118270ec1dd1c3940b62c082549e7b04343038f3ca0570a8418746558caa0c3a49fc13d023d0d861b08357127d1e562da82330f2940a62b284baa04f04fc182502580e61112811c2a305913f4e19d8fd2a043092c2c1501f8272046280ec6bb0d31406e0e790198b2a143280bc141095940561168316a0270a8c2f250118bea179c2ab500f8f761a44326500d8b1617b4326500b845a3b92804c237200f08e47964ff78c163fda781c60f0b5a19c274ec5910666193a2abce9d0966155c2ae864d1e061962802ce970966157432c50038c1613bc1e1844f1f3e12947f050018a5a0eac2924ff78a863fda7ffce3b08da35127fbc5250a5215a42d8877f1fee07ba7fecf030c9d3fee0d981d09ff3165c2c14ff7835e14227fac29f06563fc27f9c39307893fc63278fef9e920c3a7f6c2130aa13fae0ad8d569fd308d405882809fcf37bc6f4840118b53f9622785e49fc7084c0f74fe18bca124c07b8fd89fbf3c742594fdd87461c440324fdb8d221e6a7ecc13b02313f5e10c854a9fab17a4298861c9fa708b418e4fd186720c727e7c281050608c40f9447188e21cfc3aa4fcd9dea193a7e5c6890d613f26362868c9f8f16d47e2c6090ce13f062da8f369f6f163c3264fa58bce3dfe2c78f431dea19327bdc0e101893db639a87569eb316cc79b4f5788f212b27a1c4491e5f0f942594efb87ce12ca758c6090b6619c2399c7330e7e11c2753c21f0e9d10ae2bb842a9d4b0e4c1e44ea18d0e1a3274fc6431ead3a563218f588e73012439c47b980663dfa27ec64109f91c3e323870e8f5b190475c47a78c823a923d2c04b1f811e7e2768fa48f3b190474f47978c063d0a3cac6491df51e3e3238ea68f1b0d64758478b89ce3eda3c2c6471d411e0e0228f6c8efb139c7bd477b8c823a520f4c23103d11dae3218f2e8623191c18844fb89ca13ea289c4e70a25070601b81c0838700dc0e141bf806e06fa1d1c03907450e9601c83a4812700cc04940958066025204bc033012d044e022811282230114088410f808a043a080c035020102a602180a8815b010c05640ab808602aa057c043015d078602381e083c7011c0f141df808e077a0f3c04703cd041601a8104838b00dc0e241e5808e0792081c035020503fe01a80fe876b01241da43b780920eda1d9c04907650eee02483ba877301241dc465d8c86197228ac4e70a291a863dc86a08ec71ee43b546fb8f721bea00ac78500291b8e3c286e28d531e1435447618f0a1df235ac7850d691c9e3c287268d171e5c345471f8f2e1dea38cc7970e3d1bae3cb86ea8d931e5c36446bd8f2e1af2380c7190e011d063b187408e9f1e343c1473b8f1a1e2a390c79f0f391be63cf86f88e231c4439047298e221d3a38ec7110e751bd638887288de31d8437a46ed8ec21bb2372c7610dc91a263d386888dcf1e9c38e46878f4a1a1a351c7a50dcd17463ca85d08d431e3c2e842278de2089a032c6a300c91a6e35080648d331a6c032468d8d32019200ac68d00291a3e34780148d171a2c00a46898d1200523a9c4c906be051c18785cf0c860c442b285c90abe19843dd87ad0ea612ea186c64706190c4e3238312861f191c187464d8c821932329c6410ca519863218660896f191425b44bb8c8a12ea259c645096512d632284b48973191425c44ff89ca13fa7d9c0511f653ed60288fb49f5f012c7d74ee7809a3b9a3c0c64b0f013cde3248f369e13013c7844ef1809e3bc23bfc4ed0efd3bb60288eec9e0f16dc7834f178b4e3c5a772c64b1dc93b861078ee09dc7084c7714ec184323b020f7c04f03dd07c602781f083e7013c0f941f7809e07da1e4c05107910f1e02883c6878b01441e243cb80a20f2a33ac6490ce919ce32486728cef192433b46718c9219c233cc6490cf107d602781f483a700f40e941b989e606e21cdc4f10735030e02580c28a5713bc295411b809a046a08ec04d023904860268120823f013408f40c58096031205fc04b017d030602580c0813f00ec04f4119809a0462284c4ed0a11142e276850a8a5313bc294452789de149a292c4ef0a49074601e81d083ab00f40ea41d7807a075a1d4c03f07510c5e32583168633192c18c431b8c960c6a18ec64b06390cd632083348a1b13b42864415809610527d5c6411f553e9e3208fa69f2700f47c94edf807e) (ReplayFast.packedGroup 6 0xa6c0db82a3091607cc0fb821304223f046448c710c32205c413888710fa18041ac82e51ec23c92245c049190245640238c65090232148b2851f1912122c1088c710c32219a245c0491902011c632851f191245642438f0322ba2aec55e8485090232148b2907b060a316c638848b0c3231f440b834f110d457655d8abd009232048ac8485090204e483d8c5aa2b3011c6328049190245748ac813b027a3b3c6388c850a3e1864644515d855e001402a915922ce30ac8ae8746a2b3011c632804919022af455d9158a2cf015402c813d094632128b2c2af008e31940248c81000a015455e8abb0c2a30ac08086c30e52458c7719159027604f431f51638092320402a805908c612042508c84a2b3047401591090a460f22245c13902fe047c08c80f7090b121424585e4a0f7011c6329163009232040db81f322b20e2483d8c70a2c708448b0c38918e1457e36b915d8d760402767c0771d9d456e10881f2a2b3147c2918636a2af06bc0e851558bde17b44974317855208dc18b4fe38a563f8c29251538a1a085c28351518c4e17928a7c6011e19453627786131fc93f367e68f428f2f139c3cb514b8c9a3bd477d51498b66136424a46a1853a181c350513d8786413489e84970a563b9c1099147805207ba36ec2070db945166ea837d1b89450e09d811ea2833f6c30f47638ec61ea289fc7b10e7616ea89ec3c30c2612327c6c5ff1f1944ee2ca8254a27314dc30d50a5845608bc8525137869e3c3289ac2a7059944ce786855f061944c63098524a25f0a74350512d8a8618f2895c3b11e2e132c3df8735080d44a608382dea24f051c82351258b8616f42e086ff0e7e0b7c23982e7093218ea891c221061944860d781eea23f086418250078bc64404803831ca23b073c2ca82508f471e8c3de511b8282446607381a4a22f3a5c7865115854e0b22889c5ef0656193a81bc595206d444621f844501c210ca07cc0f701f218a42f2510f856a06fa886c13b0c5a442e08e910981f203dc2f251078766441637a86b6a20703b4080503f8a9640fc2a85101855208dc18e50ff8a2207820e4c1c921fb165428443038276084418146ef8a2207841dc86f50ddd43ee28083a89e9f0344019804501da1a7a6b0c13f01be425a218c6f50d9910ae21584308de301240228d608d3716b433c42998d361bc414c46dd808e00dc0d48f4f03c21a8c36e868d0a720702868d0d10db91ab61d187110d5943e62a790f780ee12b287ac073095943ce087801103bd43c687580fea1df0a4404950ed8b6a0db433b50eb8e221b0a874c131216d439e389838a9e9f00dc29a852f1e9d439603a8442a1c718d42a750e187a61a72798ceab1e62437e2c385ef0662193a86ec56f0b02094286dc205006e01140948f40a1b3086431a8550a1af12b430585e488b7116c2f250d5824a03b40bc80ff219602aa869c0e50889434635181e0a123037484850cf81ca110a866c0ff21971af435950c98836110a863c0ed01fd43160d981d48d5714142a8405d80c2017403181bf0dca1b04355800b8202002c04950bb80c2017400680112175430e240811ca18301d42a550bf8c6a0c0a85ec6a7012542ee049905101fd06c60d881d2a173106c220c0e1088142de07780fea16b105c24383c4a1671e0c858c6c7215f1aec07f50ad8dca1b02855c2d70352078a854cf550d61429e080906b02214296153802e815b01f405650a3810e037406045c58b8a1734850cf0d213f3a8c1864ead9f7a41e424681171d59427610a81d2a1370a7417482b8a133058c093908101e61acc3648110a12f00fc03c509592ea237619288dca1270cbc19188eea123021c04f508f86e202f41b947a38e4218723a0c7410f4542362609010a1173cb423050898982294a843c5531e194216303908385421eb22e4c5c90619420604080aaa0ff0f6c5cc507d94fe14c4537507b82760c1283ccfbd092141de07d802ea0eb1c843de5073835206fa46ac333064e0cc446a5071845a0c6a837c139023d031606f80c4a0db0404835c6bb0d8d313e0b68c4ea0d31be415d49e1869a278281ac29d2069029e0538a568e6308cc3985067840e3d02832c36904663c842eb8f0aa0c70c6418d85d70af219ca82dc09320a31aa435f5047853e0c8c1874a05932a29a40de891293c30434303905e8f2b0da43ca4655828e195225ac58f0ca5029e53c80a7096a273c8238a0513c2412a25ac0a720a2416c25a40a782b2273c053906186ca1dac7888a16a0bf0ba414e82dea0af08cc78550518d26414482b5047869a051c8235059845a0cec18b50518f82414282bd05720b1417608682dea0b3416c82c89ce8cab0c9c1a38654a0b7051c4fc505994f20d3482389f8a0af05640538a78a0ab15e4785479d864e1e72829c36f0ce5411e1939046a0a3412c4e7504d8b5e184c1e18524a0970d943b550418aca0c4a81ec32b0f0940ce2fb87929fc30d6c111878e9dcb15643274ea784520a02507c1bd057123de2c788f6941716d41b486788ef7073c16640a7814e29ea398c3391dc9029e4e780a70cd60d3450b858f07ca1cc43d787a90f6a1bfc3a88695096a12cc2e385cf0b9626541748a0f1d551cc63bd864d0ca6244c2f783210e6112d625a84b709a6282a398c22d1dca26522e5c3392065029e4e7834d014e13742d98a47142e))) (q (ReplayFast.packedGroup 6 0x12f40534fd58bee3f528f9c21723e53dee20e8f7aa42f085c90b51bd842a46f2355c2170d5542fe10c90bea3e3084c8f851998c2246623cfc56b0f3d2b0e2b58ac28f2f168c3cb40ad819202b247bc58711ed1e2e2fe878a8f0704943c1477d8bfa1df2890c20f2241015e0218056a2db03748b6469b8c1e1a6a770c03d1dc148be2db80bd050948b61108359061948ae3078fe298db058c0b38c6ca01f403c8a7520d854e4832914cffd229d489e177861ca44b3be43da86508343068c0d08078893f154c2ac90a08937126c030849e80b311a491280590939489623483ff07653dee0c58f7aa44700a408e5221808a04ac34e521f8a0e074a90ec23504ee259290dc40302f202ba90cc5b70859485e28281d48e3304dc34e43a380721c6434e8009074542ee2bc85810865017685d805ca42b0ad4082521384c645f2908c15d22f9483e2b4857904a1146607384448833146420c83c6a41b0a94017520b805a074a904c41d08810fd62c783e507e93d4e09c8f529e9b0a841728f4d0619404e3259012a40f16d41b68672a40b0a941538f28a3570f841fa4ea98baa18ea141d1ab01e63aa213dc2830af209ea901c7c30cbd48063dd8707205547fe2c391128f1b088c3c64f8181da3e02863c125218d47f6243811aa3f703ac07f51f980ee01d40d251f7818202fc1fe825b0ddd46de1e291b7079147761ff91dca35f02048d751f582e646ba861c18b21851bd621181852145019637a8064a3cb3d0436d819ea3471894884508b82b6067a356c07f01aa3dbc8f2425987e61ab48f2424f8c2a0bfa00ec24f0ae2096200bc023003a005c014908a9d533aa408750af8282468a250c4a1215e1d1a8f9c5050a9942fe0a190bea3430edc8d083a4a3e3147c0f9515fa2be067a8f7c143095947b60e8863f03a947ae0a091eaa16703b40928463216547ae06f8185034947a635e80fea3cf16d479d915b04f9479606a83f30129478e03f8094a3c304b40b391d0a3bf1844269919ea3bb0f3c1d946d9824e056c36c8110a3b7086403c51d98282037c0d250b1828206927c0c12521623e028ebc21105f9475603e80c90155474e81284aca3a303b48c151cf842e3b228e6c5b30ced0c1e10c8306a1c3012487051cb802e007403c51c983660ab28e3c2c10bc947160398075057e0bf28c8d1092321470e1ca83a8a383105c23c83c4a37f01241c78fdca37b0b040ea51bb843215328dcc3931d4a0f148dbc5af0a4d46d609690b6811302240458582a36714141d451b1880605ac055426b84d602a28abc20f22ad46be20080aaa35b05b413180a8a35705b4840469f806a1a7a8d4c03502620f6c34f51a7871e14441da51a5889e125a8d1c03b01c601e28d0c6e70e49467e2d98678a33b0c8c1a28784a337179c327519989a6282a7acc4d31eb1107e20f84250b05465e2368110a32b03bc15a8100a327147c7d95191827a11f408d518f806e04ac02283df20cd46360778f73826203fc7b9849ca31710847d7518988460f128c3c44f094a11828c2c12501da05c48595183833e3ba407f518188463fca8bfc03907ae3d028bec081015142661c3838916892d2e23680cb21312b0e2be82548e732b0c5908b45056e2b1a0ccc5730af610a459f819916a62d345a58b510b721ce28bdc5b91621025e1f980d5012d45c60928f8181da043a595d17117120f545cc4b1f963e3e0459541bf802206fa839c2b720e545e635f80fea2ef037404380bea2eb03448b9c07f01252ae606d80cd15712b0e8b98acb05622b0a8b9c2b3056a2c9258fc20704022c7a8b8c3dd07b22e0a8b7d16f0d31002e34e86990d4e1aec005516f8d760412562c5730af610a45628ad2a2db021c0614b3f841607f459f4acf8d96044239cc3ff006a13bc51c8b05025a1ce2562c4ef15ae2b4456285b9159e28e61ff851114711a96068807f0d4945ae21c84849eeb04447ba849c9347267c29889a28d4b024c352819ea2d30f3c34c516785de25aa55dc4ed09e62aea534ca6914ce14dc5384a698a6214cc534516588360f1a8b1c4f9161d45760938110a2b3174c2ef84ef09e2124c2488417078d443627684f3042e0752861c41d21451e7e036807501ca1e7a83dc4ed09de3f5c1f14f6189de13c423c83c89ddf2cac56b82b516a53b3e1c48b52957b050c03c821504a52aee10a81d487c72c6c1c48b58873f16341cf83e307f5221e10c82fc90cf13b427780770a95201e2cd85f51e19122e26089e880af011402b8c3e890b3bbc24e43038ad215c414040598e4e1d2a02bcabd157601240238c8118ca121428f852300ae18dc31c84812219015e55d8abd008e31940248c81090a148c8848057102e321202bc80709ea122c0238c65060631c455d8abd0092320424285232212147c644850f00b2015c30c85410ec21d2c8b191670239201e245804718ca0c0c63880491902121428f8c891dd6317c4338807190921f60db82ac90cf011c6328abb157a012464084850a46442440b48279dd6455c31fc5950a0d12160238c650092320455e8abb0c7e07cc01481b7090a3b3c08e48078c32201c15a8c2a902f04f4861463f8092320403b863f190a12041e4802b023918fe0238c65042231c41098c890916126430c863f100e0ba440b448b808e31940248c81020e2af455d916522b2121c2408485190a) (q (ReplayFast.packedGroup 6 0x1d3489c858d0dca13fa3a2c5c10bd212cc53684bd0ef6175c248462185de17ec82786210bd214b481b8a6c857b1eec38387bd0e421bfc37c83590bf60a8417585eb224648c416f82dd0c3e0f7c100812b093a1d343a287470d8a1aec86382bd0dca1e347f0814902213dd60958f7485cb011c02282e487ef16ec93083f6a083410425d513989ca163432385a904461d3a7eac5eb24613a8e2f491388ba34aec26285d0948722dc0868a428ea716dc7ea46e583521b922b1c3210ac64af44cc875306424af41488a788ea70cf448b470f8ea63a8c38752c585de0b7a961cef90f861c343498449098219842ae84baa5833bb423052bf8b0209fa95ec5fb0bce4a022b1c5eb0ac543460d490d103853f5605e827e8dcb1bb437281e11faa07022b1c3210bf60d6415085630b8a1c8437f86f905d648c415d861f05be03b41ef84671ee5164e2c9870aa577169c2628660a5030a841ac92808f1b16a43c6513b845a44ea95cd01b11d54ade38082de8f0b3acc3c251318b6244c2907c29d1311421e033809e9d5f03dc090455b842a483a2aad0870aaa156c757864ca07b40f44cd52298b3648a295ac39324314ace2c3864ca5631394818900ca55f01340258190a0d341a43d752ad83ba1c2437f82dca0030f842dd9001080d4aae8848120a5531c1c3488ee506194a9e13d82131f9d403e2cd900e9d6f08a488e478fa48e1eba2c9c64704420f842c945618aca158475b878ea10f19043c887930f761ebc843500b86ae0a840a3900aa54b17d479c52a389de15245d350a186ba16a411190a08b570f9c2d552a18ce619d494fc5b309b94a762bc8254a10f421c32651339d2e3acc89945178b42145a94dc4c11165299e29b8a66a44b0cac91252998b0a1d3a1adc35b20794a5e06f80c0a52b286c519843714f14a4e9498978a42703349095293932a10dc4be52918c221792947c2c30bc94a363428674a4ff0d0c4ea435186a249fa945c5d70cf14a263d98fb6a50f02f413d5285899a2902941d27512260a1c4ac527ba4f625cc19889fc8ac7190c2b15281893e3ff293fc5a91e1941f683e8a74a22f133445a4eafa22e1ea22e8ceaf1df5171638485c48ac7158c2e887931df217163de91328ac7158c2e2448f891e27fc93ec35112791a5e34b927d099e1324513527d94ba131c51a5225a44a1e1293dc32706462662197d27b13320cbc48b527b86620ccc46d4697917e22d426288ae891f0d241a2895e88ab139c1f386968463124424785db0bbe115c22a805104613cd632485b51e69449e1a39126a4f3184426b8494846308c42c152778bee253a93ac29105162332836c0ed024a41b2939c4d9233d44be82787990bf644ba938c5ad0a493d4634481251ea1499630885b524c949be26c869aa4cb135c932526d86d6172a935c611091949a61b58780a2cf0bd48b352678b6a49961b68678a09f17ec827503389ce40ca4a8c32706862542931c20b23c93ae6193864106860a843038eb88b9b3acc2b185cd06193f461518fd0a0bb181c82e52618a5a0e74283525f86ce0c6a92ec5d70c793d267a48e9c8b5716ac3a7525b85d20aea92cc04f00a214aa841c58104a525462fd9082921324241438950a4af0f941fc45f78546388a28ac5990a6617dc28a4fdb9fb6437a836d06d021d457e077812d22bd3ba6774819ea4ab14cc2fb861ca48f139c9234f8b805600b47c54231846a08c401751ab886e46aa815c34320551a5e2d18696862312e42b28310a4a716749294dd187060e246e85253886e16ea923c6030f2508ae152822aa47716b43078526a017191c3aa875b0f263be42b18312845708ac91d4a1f846207b40dc48a7807a00ec00e488f8b12161450f4325914e0c94447473186ce1cc22c9c5930e9d371e62881791a352a5654a8dc71a2e05e46264c6d83b23e1254acc6d1a8205ac6184337866e402a4eec07500e60c124d5ca9513560ba44ee4a9585de491a547c36904660c6a544ca95151214c45474a918a6e2a42711c36920ad370671183871b81494637d8798a49f150c926c60b0a4d259e4b3924d12410f0602883c1005d259e148828712cd493614588d2a49711ec7738496a493009c0605153a2a6153c283524785ea25b20e8c50d22a607423d5c353099a1eaa799c5b71e6549161a7914ea48708cc1b38f0aa4830d4c264865c9fbf3e3422484c11fbe1eea91fc6011d2e3acc786855f1e8d48f629b92278bf6489a91dc1c7037148e61518fd28e0b193c7a48704a46f08b412847a38f46201a91ac2190aa148ce19382231f223d247a34ffd864e193c3d48eb3069218047a3855f1ff91c3e26481470cbe19742af855d0b8e1c3a7fecffd1e1940f68898f492079448e14f8329224548c617585fb0c39435e27790d69d5b13547564e9f89ce3a7a74ac4e71d29403e2c3900ea453161c91451d1824e4742250c131094146fe1e691bea30704b48c146ef87a61bba7dfc0511f7d0a0e0b682828db303cc36c51f5819e47d28d6c0812359422e093908a8917122c4f74f4f824e3d3a895c5a7225517162ad85c4a45b0a84916522b8b5a48aa8a7c59b229d485609792149ea701347a95195825e46528d7c0cf235d46c606791b0a34f0f648d351978256465a839c1fb20e5443e09680fe9ac308646b050ff840243fa102c205221d438e10c90e2814f) (ReplayFast.packedGroup 6 0xde440385e70bea0e0c3d148078b0e179c403919a9e0300f48e74eff902e120401583c494fb18041a78f8494d7013402884968aab0a742aa4a598bae492a524cfcb01550fa61f484ba8eeb0e1c1c08e508e030a841a1860703ba22ec3b687750e0e1c047808ef294630a749234a19838e4b1a4fdc2df1df20e1418749d18b52196a2abc4c10aad256e17f8e2e881f0f9c3f38f6d081d24562f78f7e8627130422492c309fe0c4c3dd855f0cc122ee3018efe8f2b1e5452c48698c0a410205cc3ed017210ca25bc4c7096d1ede27292988f2b29f43db879514311736323864f0f621ea42e692308eb313942c587591f211e563ca89fb064e163c1f292d10d261e544fd88691176051c25b84b9146217042e783411fe121a64ad858f0f2a27ec2e185ef0bda265c5358869122a08848ae830d1df21ed4329495b8b1e1e544fd83270c9e1ea475989d10b9e112452484d70c224994946895b06821d4a4e8c58f0f2a27ec193864f0f523acc8428a4924ca256c77989d0a10b1e544fd915d210a27422a6c4ef09da15327fec58f24ad29de92f87a88f6f1edc53b4a7f8bda3ff2196c221065a0d2432dc65b14fe170c84f4a7f9e1a16f432d47b794fe27443ca89fb064e1e544fd859b0c020d6478687bb0d2247fc4cb8707245a245419e87b71f22087488e8a6aa45b0cb491652d586b2453a968c70d0f2a27ec96a92d112294b5653e87b314ee1e544fd83271f2229ac8ff899710d321a44328256a5a7161c32752d19f0e27428aec79513f60d0c4e84237855208dc78547958f2a24541488a76946328c4308915ca59f0b341648215204d4b366a7816318ed3bfe2d18efea59713042ff85568f2b0cec3ca9239132e274417f82e914fa19fc1988e28946312f4263919f14611e56342879512b60a2c53b52c9807a0b2a963c1cb1dc24af63b18526a5771af4345805502014ab63428f02a4c30c9c9305289868e17ec15082ef25114a8e3428f58a5134b14940c15b071549c622481470975201e2fa87af0f521c8474b861d06fa201a92fce971e5548f61a7865ca0eb279c15e89baa00b1d448024ea3877a10a23b5c5f5254a41d4751465f869e1daa2e4c65f0cba157c2e45231844616aa8aec4c31491231629788c4a27b166c32f513789863d0a3c6c52f0f19448e30092808ec7085c2a845af8b5e44f2326c7710a2514562c385150ec619322d3c5a7098a1962546c5330a5e2a32879c3c908514296306863ca06f4144863502b880235a217ac2f50bd618727e4c4d91d613d2625f8f7e9dcb180489b4b57889e12942484a8b885210b405e84de94c7182433c4a518d921bac8794a4f80fa02a24a8c11f02321834884492186762412486c3811c5d03f609880ef01f92416119925e910b130c7bf48818672408a425c69325111f9e22484bf1df5115622a87a88ef70f5c1ed83f48ed33dbc8ba42e5897e3f3212bc33d2036095c3bd83a7214902168918309010a0dc415e861506860bbc19382e48a7b03b434f42e592ce19f47178e51067a0bfa170c3271dc903d67a48f86810b021489182e50612185433e82bd05de0c9c17f8b570bce0a8432385fb06864984717837302b21da42c3864f1fe21ebc3da86ff0e421e4c34a82e105be489c07a838b08ce04ac29d853d22ba0a5c4258fc88ed30af453d42e58c2a448c33e85e7010a0af4172876905222414387890c8ed32944531870f88923ae2172c32724c20bbc1a185e7057a0a8432385fb04520cf45b982e50e1e161c32787af0dfe1c843c982df0c3a119c2969037149d1c3e5458881110a095a172c32724c20bbc1a185e7057a0a8432385fb1f221ebc37f87210f260b7c91e846714a102161848615224619f404282ff05de0c9c714833f0476185433e82ff05de0c9c71485e705420d0c0aa81530e9a336c5fb8dcb236a41448ba4085a246179c15e92310e1e0c843b487af0f521ed437f87211d661a542f382bd054217ec1a182ef209e489c4a8902b1f0e3d1c1c582e505ba04d41ef80f512421f9c4868085035607f414b869908961a22930c5e7209e1e6c772c7070d223b947a3470f855e185433e85e708c60af43875231a2460abc30a867d0bce118c15e833d0e1f1da43d787a90f6a1bfc3908eb30d2a179c15085fb06860bbc193904f20560b7c672838b0262056c3b3435f86be1c3a868c1fb21a1486e27692a288ab191422a51f7819e486a8fac08123e946b606691ac8a2f17f428b488f8b0e223a6b0c04b1ac146f60d991bca27308048fb42578b2a0cf480d81cf04ae1dec1d3809b2419448e15e8a80a14f04b434f504185424ab47794fef8446159c7794fe18c1e49c2338c6711da219d2510c1b503ed267e2998531133d224e1aa8892901702f475a478d8b3216ea23dc47b027a0bae884811885c317ec023804510160bac17047698c9a3edc2c38a208ecf03b4853475384460c323a6c3271fde19423a2c1d90ea518862c087528b8b1bfc2e242bd8c420d6415e880714f11b963b3864c85730c8c15c42bd857a188619392bc857b296c15e87bb149613042248f1d0b1b3cbc50d456387260ea227fc7071e3a410215ec46314b61eec3838f1d0f7a1c8437f87bf0ed2158c1ac85fb0542113c15e82ef1f0e0b7c16e81071332245c3108499025611841ce8a1b07ca1d14913852d07be080481b849d14da)))) (q (q (ReplayFast.packedGroup 6 0x11c4d381fd12662c3c096838116f2097c12d8263156a012c3b4803b01ba021c01788df017d1da649992e1167207f4023891d006a2a9c49d876884bf2e0c12f891d0d3a1acc14c823b12762a9c8488af524222ad212fc25f171524ce00689a71eaa24cc0a88aa6926724cc49dc4ed09e608ec11f909d164d09ae077826a926745cc57a400da5c21b1c01a8b39008e00345728125127624cc34c898f134f036c5c1498f967200345728125127600d402386c712661a6486980d3154d24e687f851100260eda499cae509de13c448e81ff12662e241e98b81078e0f2420b841b08c62e1c55a81790f0524ce10c86350a9907fe2e985e10bb213bc5c283d122b207fa48ec4ed09de24cc5c1400d801a2de409d8b39008e00d42b9857d09de13c40fe893904fe06244c7891d016a037c07083c7161e2e0c5c0812d22d1247609d800d16f215f42b9893904fe06244c78b3903fa011c01a89a7161e04b448e8698934f04ec0068b790afa15cc49c827f031206924c7c0c701ae06945874939801a2de449c80c701a6035c0668aa7161e2ad4043817f017d24e659c81fd001a2de409d8047006a24e448e8699025a48c4587491d89da13bc414891c927304ec03a8305167200345bc813b006a15cc49c8b89105225040968131161e2e140bf8633023e0dd423e8f36927318c45c5493387b62cac5c286352375003659c82610682174c2b9857d04fa00345c18b8b04be24cc33c81bd069e24e2499c381161e04ec2ef8181023e11f4230425f89da13bc2dc8933171100365c58b3903fa15cc2be834104fa04ec02380350ba613bc7608b891052003433c825f0d32031c06b80cd161e2ad44bbc17d0349097e0988b850c6619fa006c8290dd21ac439284f1216a3dec5c08ab50a2243fc066800d0026097c1db815908c6047a49dc20112762e224a0c04704021a6249dc4ed09de2e2c499c6310a9124767eb8b8890534b8c1e98809a4be2e02163c14f16c509ae096810083ff3efc5c041df83fe0b5c0ef425f89de13cc054826b04b607dc59c41bd84be0d042be81bd13aa17847858808837b247412f83410ae615f449d81bd04d3012c0278284837b097c4ea82c7105224741a0893b04d22e4c2b9857d09de0d0c4bb82e9037a09f41408ebd07024b0c0be8b06923b27541a5825e84d3275412f834b04d2097c1a0893a9153129431e426984be0d042b9857d09de09a475e827c90130d341a188a8837b23c42768a01172613cc0eb81bd12ed0b1e2be85e104be0d04785425f84be2752134cb932131097e1638b930ae6177c2be85e109e613c412f8fad04d220244a0891d131e0dcc4d3893304fd269e1b98b9309de3af49168ecf251a05fc96149419282263e13482c70672266a4a0c25f04d217845c988091282492c4d44809a59220224a0cb930bc225041654961820a01241e9901c928315f42b98fad0bbe178427784f309e23af413f827d06e624ce05b818920ed24762b9857d04fa48b45be426997260ba43408b5884bf097c163891d12820ce446984ed12c22e4c27981d704d224ca4a0c91d06760b1a48ec25f12d213b44b085ed058e2e4c1b88941168e0ba449980f5067a234a46fc18901f513de10981f2858f24745af92df058e2b845c9837302fe2c2a163c98f17262d142be85e109da15ac27784f305ae2cd40f98ebd04263b741638b2516e2237c4d089ad12ee13dc07a498f97260ba45a2491d923a263c4d6832325be281a4c7c33125ad24765c985e1059112c65a38b3705ae2b8a12fc4ef09e6096c0fb825f06e22cdc0ee8a9309de13cc12d81f704be0dc459b84ed03ba2a1c9198fb084d30ba40dec1bd1641097e12f825b0afa178478583750bc215f418e83211e1613bc27681dd150e2e4c132826304ba0a1c48e92391526269c32082e915e22ac40c78b510962298212fc4ef09e6096c0fb8b3706ea40c419084ef09e6096c0fb8aef15322e4c59884ed05d20e245828183030e2abc59e825f04d2259c91c89a1135a263c258c4b10eb140c65c98b3107062cd27d8c9f703ba25025d1c4490c0e40c25c9cba325c241242e985e10bb213bc3408ba720fa12947df8b92974741243408ba71f6241f25cacba307be0f745ca4ba3a0fe2e8a5c9cba716822e4c2888a74a5c70f641ef8b84a5c313bc279915aa5af0ccc19392d6a2c718cc17f4b17a2c62c5a96fc57d0bc20c72414c343105141262779048a5bb060c75f493b8afa178449d83431e16250283ec4ed09de41f2550cb2915420fcc59352db8646281a96cc331064e25da96bc5e112ee3f4c46f52d18bbe1182963caa516c60fcc5b44b03953e08fc58152c38bbe15f42f0856b09e613c4129809b20ed4a661e7869ea51b1784165833e896f0f9c25b525f89de13c424083c8a2c7458c581524b89da13bc9255257842e3c0481f524b934214bc4d346e58dca13ea923cb2d047e2aaa918c17f0349430627684ef21813b3e7678b16a13317841654b0ba1322c2c1c18b06a2f745ec58b4769961e2a9c57a80d1025a1da2916c4ed09de084c2a54b0d968e0e2458645179e8a3c6c28b51cf9b6a08fc5f4519b8b22466a8aece09047e304a84fc28705221ff2846d0690c9d42162528636a0830c9c3294fcb889242327bfcc83080a3a0a7b6ce8d1d0e10046434a6b8c22113c53548078b5a183c92c47a3900e) (q (ReplayFast.packedGroup 6 0x179c3ed8e9d051e0a4c3d787a922ba1c8474b84370876186c30e92a5106e04dc24284bd099a3ccc3e445f7807a00fc296850b10b1109621288728a2f13947af44258a2e21942fb85d5084a193425e92670f91193643685f7089e20fc4268fa5105517de28b842500de00fc23084ad24ca1f2228bc6090a2e499c436884d097a00fc8c385f71036193439888030bde20fc7e6882a8c9b0c8448245f79056163c82087a90ea23d0c41f4517884a1f2224ac5870ca5109621284950f2a206c43685171019148e0ba816d1a45148662b8171185d145e150834d064e179c954874d0dfa1c54944449586d2415c2eb86851e41109621285f7092a182450584bd109a21b440189151055125601f9187107d109640d803f230e2134406883f10da0a8420fc4c30ca90d8e6bc8c4f1a3109de05e90bb245d09b603e80c90532293a046c84d098a20da029c64d0f610106027804b0b0215dc1424027808630ec378808d004e35c42dc8860804f09b4029804117ae009c28085031ab634ac1f9823f0fa909b602980471a661bc4770826c80a7009c2ca804318761bc42b18d5b011a1bc40238d33004e16541388d7100822f5c2dc83f3106501060208027008630ec0238d330de245b420d8d6700a609342ca826d9a5609c46b885b904da21da138c2130a3e152a029c043212230ea020c0431876011c69982751aa601041bc8d4a808301040218c3b008e34cc13a8d53067a0e041be8d231a8204fc8eb4041808e34cc0208ebd1a56010c61d82751aa600140298271047e08f45eb8d4b029e34446918c9b02be460a138c041008630ec0238d3304ea009c2b486f10fbe1f8c13887e90cf2298c30887e51dc614cc6b84271808e012428b426d89f2158c6ad40418de2011c699851f1ae2010c61d82750d36354c02085b9011b42e46b3404190260d3c4414027808630ec0238d330de22ba4573802701c2359c020827104ea09dc05980b51aa6160c8c98fb31ae21a6c2dc89cf11060d943e64041808630ec01380e11ace03745eb8075008e34cc37881ef03ea44840da851f1a56094c6b8823f0b721f8a013c0431876011c69986f115d22b9c0208027083e06d40f786f1008e34cc046851f1ae22ba40218c3b0082009c1e1852315ce107c10e84250f4a106c6b382111a8216e43ff88451026181c1368883092a467c411834103063d341c28d2284db010c02383630b5209b43798660811b1bc40238d3300822ba40218c3b004e2b9c510841e804f030c013808d011e14841e34041808630ec0238d330de22ba4573827104ea09dc90e841f0b0603048c98d71150e010437843978556490a020c7c7072e01047d983c50a4607ac0f6807920f205040ca4a87808630ec37885b92192359a102c205215a4652534c17322f929867788ea703dd284e15a8ce2940f00341ce92d086271804150831294030e3c1d949e381a246d44ecd05123c5275e1e98f4093532d341c28b68934f05648a1498fa5c222b24a0c0ef0d3d24ee27684ef0a9524ce10c9096923b11b424248ad8092011c59d48298d521d2a404c5b9174d1ee62ef85e102fa03ea3b3c1250ecd1da60798f748eb31aa4049453d824a14f238cc3d10e31003676f800c8dcb2e9c2dc8b9c87e317b42c586e4853342a404942659426278c0a388ac801b0034566425d81a21b620ffc79509da13bc534410189de13c41e4400d820200341048b48820307fc5c1800d169204bc3b48ae501da097455382650202036c4044265801a2d2427684f3055e0ad41598b2716c609240eb425d8ed22b94076804503fe2e0c0068b49025e00d454e84ed09e603544048101055e0ad41598b271dd644340eb8b3917122cac11d82d70b721ee44eb829913b20fc4132825d0eb120260768045170600345a4812f006a13bc27886b90d7e1b147a08b2b079e2e041e4846302260b5c9168b388ed307fc5c180db10121afc3b4800d169204bc01a84ed09e620a45938af501de040415782b31dd644340eb8b6316722e2411d824912822a9c7aa88de9053202435f800d1692465457a480983fe2e0c06d803503fe2e0c3b4800d169204bc7a080491702001427784f10792497c2318f7317091da61ed83cf10122e120ffc00d169204bc01a85e10ed22bd40778829055e0b2c16481010d721afc357891d156a010c0668f4109da0e241be8b0f16f2039c0ff923115ca0cf48d68ee1167107fe0a0813903fd247600685e110520b2c1648b4909da13cc070838906fa2c3c5bc8183034a0cf403b81d2905300345a4882907122c3a414c933164e2bd4077800d169204bc41481010d7e1aa448e8aa7047e237a48ec00d1692053c48e493395ea03bc0068b49025e20a408086bf0d5213b427981d70476237c5538249123b0e0c5b148df80fe034c049482995ea00345a48769025e00d42e985df0bc2176427684ef09e613c415a82b3164e2d8c01e910d1f26075c7758249171208ec59c8aa701a6011c8b986a70d3a43844148b8122ca3eea3b4c4ed09de07e4106854b17110b1e35d90c684bf01f4049400d801a3d5457a825f154e034c49d917284bf2bd43b4825f058e03bc00686bb02020abc15b8abb164d097e09f825f01ca00ec00686df024a2b947698f5316720854593814f16c608f48394769961e2bd400686bb2369097e01a85df0bc213cc27892e11672) (ReplayFast.packedGroup 6 0x162e3298a808aab01b42aa455787ae0e922aac44f1499122e036844f149a181c4ea806d891616344158459089e1754223879500da260c4e085ef0c020d3c2aa406d9f4e17fc03685570cba17b43fe92cb241e27122abc5430b5101b603685ef0662194496587af138a28c452a406d9312264c036897889171f04227845910561e54459858d08ba111c2d0865d0bda40343d48e9706a2122c2ab89c489171eac2c5865f0982122c4a78731116919765298a1513964224788923c8b43113c45985d520361a0431b85430cba27344e289b500db1684036465d869e197452b87d78522241a32ec4c10cba3c443eb8a168f83163422e844f13821f04522901b12060a4452347c1889e21042c587c113d122ce30085ff13811f5e2c38447200a1ea432983210b361e9c14888e90fae20da2c6c44f088e178c2c647c1867220da2d4c6810c6d16365258a5b143617fc54c83e50b1a1a4c3e08fdf0cba16a41a0895d20ae3d6a415c82b088e178c2278a4b153222cc3dd8f1d0b192a662608a5a8b1b163452d48b38bea296c2608f8d0cba16a41a0895d20ae27f415e89d29057113c4158a410bea178c54c8351129e22cc82b834106ce445c32e4a998bce1eec3488fb7142122ce4f782bd138920ae2f385f5089e178c22390111f9613244598a0d1f6e1ea474b882b13d2490c1a8894a90570af44e041b9894a1e52004c1b90ae21432003c23f22e900160048007000a000c41590bc952703248b94a878066034c7a04a7f81aa478a53bc17304d91566195855894b313b42f24a4f806a04b406b868c9443100c0574a138c0218342528f9f089e1bc4173852d05be041c74f4a0f8c16150c31c4a0b8b9e0c3a2e6c345064e1732500c089013d08be117809b1f31274628e8ebc923b182431d4915842a0bf23d3c32706923c343dd87070d2219442e187a6921b3c5432748a78f2e3c6c78b4889a57e4862441c0f302de0532399d073056e1b8c35f880c8343180c1d885a3097e0f9c2248733080d00c601881a084af00c412b4231806208c21e0c031078121fe0188f5290f300c4902487780624832439c031157921b6018900890d300c4756486580623eea42fc0311e51216e0188f2c90b300c478c485380623b4a426c0311da921160188ec8805f00c40174079806201e2421c12b123908f6120823d17d520fe3249290906f00c480348338bbe17542ed92aa83e316d42d681f0906304a4087482b806a4aea38cc0490e31103e25f840e9047178c52c48218bf64b123fec5ed0ff917de02485f68173135405c46f3886e1bca2c5c58b14fd206e06f92dc9027130c79e45158bce1452408c35510d1203609291028f1703843c543ed879a280205dc3ed0175202e199919a8897032c90843e988960fa2401c0c9149d009e02280268bd717ac89747ff87a644e23fec641256116be30985ae85730a7c15c45ab8c8a16aa3fcc34f247d1bbe01c91be8747080437740958b1246aa01dd1b11eba1f12007c3f307461a9c04a8003001e00ea3f9c179024a03b423786b5159d0c961928327066622222acc6910e0e0a7c889855906191fbe3068fe48fd729dc7db47e98afa3c2a3f2c051009a18342528f128fc715a42b7842c8fc3183424940a387c210e4051840c884f01a403381a4849709141258420840b06a41024421884e10842c147df88fa24fa3edc6272211122609d8119023e122488447d58faa30341e88c068fab0f3c1ed8c088fa3090446f47cd8062476a2fbc3d30bed1f260ad81108d6b1ad439380ab001e0eca3e3c38f079a0e923e2c16b033d1e8601980c90d191e2e20d80c08efb113c3068f7c892f01d42a740b9806216dc30983c30a56202c05c81ed1e523ef408b84968ed70f541ee8e768e9b00d40198bba8e2b167439d8735086e4002379c3e10b3a101a378c60d21091986104812f128119663268dd906fa372a326c3891219187609d89508bef00dc83345e98256044205dc2350176024229ec43713c914c6119827c86bb1d447598eba81eb00c40268f76807f120440b802b079100f616a9170807700e41f983d51fb900c601d8031007e00f407a835d0ff103d62988031007a1fbc3f5886d007617b407a853d0fa10d7680d835c8a7b0cf445345319f1200ea1aec03106b913360b18baa807b0a2c42f403b806200ec14587f2807700c401d803d0a62427c3f0801d099a200c43f85ef006248943fe453180621ff41a58810899b0cec410442580fa3dc21aec35d0fa20a2c3f0435d8062427a149c5f1141d09de13b8e27056e3362147c29f214109de1588a12811b0c9c037c35d04462742018c06f011a21642128031007e461c01e850b0a86210c41888790b4201b4429408d8522216401f803d0a1a16543ed4071808a14f2037c06f201a21b2037c425101a1804018803f230e1ea474b885f0b36196441f84c1109901b61f28fde806320ac42680310f2a1094036849900de02343b5885e80df01bc018879500da12b424c85e9084a17d427a8071051e186c3d087990ee23a5c13b885b0aa2413213bc4251e8a3c943be878b097a13241a083ab03b209dc3e4428f8a5a14c4826885a80db109401f83e50bea1184223844f107e130425986930f8219741a7880c80631e542fb84250cae01b401d8031007a00fc2fa87c510b220ac286867b10da15bc2ca885f088a))) (q (q (ReplayFast.packedGroup 6 0xa9c610810f008601f464681290d320bde7aa90ee835b0df46734011802206b417b8dc905220a2c66c812d055e041435f86a90d721abc19e8d8d11be112c5fa909118dd0bde0d6833d00220abc104851302520df41c48dd71bf232e486386b90d821abc38186850c2a0bdc16b8dbb1b0649d412d827518b203340b6917c8a27004476783891a4a2c646fc86850d02182431e84ab094a0ebe8d1811c835b00440d68dc9070e389a0d6c0111ba1043e31e84ab094a0472008c011035a054c66c8e27021e05446a18bf50482034c587807f1b1906b60a981ad00220b3c8908151075e09d428990c70d7e1aa4148829707062fec12f8c748a270e0c67143af875e431c35f86a905220df40f243af86fa33a20f2cc0111be36620d6c01102a606b20efcbd911be344a0d6c10f07063532087c139009e44541678119041e068c03c401191020abc404801119b2384c86386b90d7e1abc35488a91c5a043c1b7837304b60a440d6814f17ea237c6c641ad99b2431c35c86af0592175c724866b1c8a06b407380df1c8247dc63741ad834a050431e8684821f060c6c691ad18dd00464048b3b110204a400890c701da1ae436286a305220a2c14b837d070601c408782d703be044c0f281ab035a180c1d785990a261db4383830d05ae26c2087ce15029e2fb46c4807f161d004640481291676220466382d705220a2c14b837d070633a46718d05029e2f2c654807f01261a9c36486eb14a200440b8866b1a01004616b812906e60dc40ac825b021e00440ef48a985b241b40b78d8c9013202456b8ad919b2327409c837d19d234140bf8b6290132204157880916f22d4a404c29705220abc1be812f0706041435c86bf0d5e1aa44a888091a9a053c5ec91731a25202609c8b81101205fc30488a9023d25464408b5512a234d46aa8b8506e525464a8817f06e5254609c8e1b16fe2df45c1895092ef04e406f8976970b05640c18d13242630f25c0c1390c92386c5be8b81170705640be8c7b242636625c0c11f023218441538fe49013192409c817f023e046430892a31e961a1488488091d1d2d564408b5506e605fc3418d7496ab1a0c73a4b5396a62d547168d43027205fc1b9811f023218448844b7985220de414b8e27029e2fd46c6917301de2da635386bd02052d8e08c811f12a20a9c229883f0d052d7e65c80711a492d5e85984ac96a31e0c83590c6969312045a3c13d09591ab61ea86ac8cff19ac33f4b3d880246bc88283ec9677082410581fd1c2509661ea807d04b110c687587c6877311b48cb8431077108e62c68239005d2ce671f85b91c892cde1558822966b184c24942f385e60b7c095861e966334346bc8163188528b6516817302be05bc6174a2d86c605740ad8c328a471484291815b02c230ea290ca2d0a461482516cc411a0e05e46c04469937211a4174897c902301fc03e8c4088d328b44f28945102226e21ffc46907fe288a593c18301892c8675f81a5028218ea587d03701252c16097869e95eb2fcc6358d8b02da09b2578ccd315d30e0c66f47f3880a1fca573c07505f92b961cd887695c73db420183ff19012b865db840118151dbe6098c831ce21dbc6d1499399b630ac6558c9f199204a44c94acf8bae18e42a3807888e3112423887e68f9b051c3a88eb320523a62189c14706250ca609f80e70f990a4e1948221053e0cd43d48eb3061a1ebc37c837d05251fce06487f2959b15ec2b9842c957b10048fa91050769002e01a800a9577141490591b2956b037c0c291890846492249cc6a30e4624e2558c505237a3f92557c3c51fe611442304aa7824a42dc361872914892a7623680ed0941229e89585b9114d2a662d8924e8a47057429147e3804a1f8a0f9c1b703e500b67df802d079129de0978133191929566af8d59192e035c02483cd128123a6474890694a73aa423041958322065405e84da948b0f6c2514a3181a6035c0668be3030a2eca4eac0db01a62f1a4c9c2d7050521b66968c5f1b6a361c7028b4b1c19046e43688bf149a130c52e40f9895603e408d47e380460ab2109c04f042601e20d9c1b303ad1e4602587e2847b08f43c849478b3e16742cc894691d3130448148b3a30e158c3be486d90da4a1445a486d89924a6a415c959086e25123fec43711f91f0612184f9121d1eb63068b568f5727e429ec53d13bd1e4e6d185b91b591e466ff823f17f109a62b8856904d11dbe1338a768e63180416e465f9ed63d9a016c02b005a0ab232ecd1102c6311a20ac273082a160a328c5ef0656448a30dd20125a916a603982fc8b430d3414e8645089204343c886fd20bd11962fc876f0e4240cc28984650c35163615583188b17337466582d31989149e7f185270ac64364230455583de08441098638893f0d3c300832705421fe424f848b8f524102223c153259d01b610b8219059500260368a81088e11747d3806d091600242aa8a1d13fe29bc2c7832709ca17b42c587af0f260a844ea4555943a27fc2c783270b161ea475985551336406c48c8f8713a9155619385ef053e49fc3d6400980da297450e887510da2a042c789d50aaa122c22e85e30b1a162c3d787a90df21bfc3a887e7226e28d445f8fd1106e3f4c785899b02aa24641a085ef053a0ba47cc82931f0a426c42d8a6f03b206ec004458d86620ccc4cd92391231) (ReplayFast.packedGroup 6 0x1a04324808a8a13000c00881550d021924313808b809a04ec2fb844f0c2211841ce800d107e44248e3811909ae49ac1c9856310ee142404c808b010e15a4429842f24763bb2313c1e5055e189c36d8deb052a2d7a36dc0fd025a1a1430a86c30e520e1c7308a451cc9189e6718387197117de09d811d054e2f0400b4525852e01c2212c0350416035c09689608823082c06b83871cba2e0c6a44299870e337a0f2c0d701b637b2001cb8902a6000a0dfc105101a04c46b740fd820a20340988d6c8007434c0088b8900062e1c07e8cbb058a0abc3818df90416316c6da8be9239e033403e80930d4e1af437081bf020503f606b8011171210fc0018b8707fa0b1419e82af02aa1c0c07e8035025a041435c86bf0d5e117c0f2820b00ae3d041ec8c7f180a36740ae91d483cb04b408286b90d5e035c1fe891e81fb035c1fe8b4f08be142c6768cc316262f32001c43f00222e2416282af02aa111406380e101fa07943a6829916a62d2c082820b0d721afc35786db000620445aa83df17c90a663a68c8d195a32dc5dd8cb918420114103823f07be04ac21241e581fa10fc22280e1018e019c03a8b8902aa0ff400882bf058a0ce419e82af053200d409681050d721afc35d86af0dc60794560820b170a015c20b869907be14e47488d6f02ce10420f2c2af025a041435f80350d021a143138bc10c9216cc230918703ca082c29281930cf20dbc05d885b143e3efc5bf89d70a462de462245258b66105c33585251699079634082af03ca19ac5bf8b9d0a46059c68941e5825a041435f86a905220e040f2441185220a2c0e280af18b90a6607e843f088a03840638075171205541fe8011057e0b1419c833d05322efc34086850c4e2f0432485b308c2142c8c385df08a2165c3f785f7082e10448db81930cf2160c137836e8fdf0f7c1ec8cea81fb111407080c700e62e240aa8011057e0b1415787ef006a2f245e28a930416015c6c28df307be03f2549cd831b662f9c62c80ef047e2da45494bc98fde00d422280e1018e01cc5c48155087e0ff400882bf058a0abc09681050d7e1aa45e28bc90416015c7a083df182e38340038da697930abc560c12d020a1ae4357891f923e0a2c0578c888fdf1114039801117120afc5e48cbb15822afc34287ef0fb604725e4c44501c2031c0398b8902aa10fc1fe8011057e0b145a78bbf178b1a145e08017230e04725e0cedf17552efe1058cab179a33fc66180570066001c09a83df1edd2eae34086850c4e19247ca4b4f99522f2c6608c29000e057485490809633010c61b45f781ae3f8414c820b163217dc3358b4d9f9e49d25a5cbe701a60172421c0cd01a62eb214cc0d7193a2f2c6608c29169608fc0b1829923a91b6e1fe86db082e14840558c55185e463c625411381da044a02ecdb31a4a2f9c101823f00ba01c236dcb53006a082c4eb8de5170634722fbcb4f169a082c2fb804510862f2467d8c27150e1b6a421c045175600cc421848508d633c22fbcc8f1936325460e85f70db71b6c3e24bab977a2f145dc80371085030e93380c2908701144214b9d9b5237d4291915e971314645c44b938522243a5c5cc8b19261f445dc4b89a1a6055a5c3c6330d092e16105805713ae3d041ef8e8497070f7c0384b8180fa2c3a5bfc12d1dd204125becc2504da2f025bcc04302d6058c7a083df1ad52d565a981050d7e3d0454380cd17592d4e09881251a412d3e093813519312d361ef83d319dd2d2e614807d17952c6602b80d7152a04b403889411a292a566558c9f19fe33cc5a58c2a845708ac04d885a94a334145ab8d748fa70a4414587d28a2737e41c38e6a80230abc00885b90a2629440a881530a32334c6c58bf31c4a03bc5b487d094a3144c00885b9055e29447218b4d169e334c6e2812d020a1afc3548a9502aa1a043428d8b17e6182431e800708b24a3c6fd4a959b8a0e1c7124a518a26004410582af21a610fc52883fd152a0cf458c8dcb19b62fdc6c7812d006a09ac35c86bf0d5e1aa44eb91751c760a2485c80ad18e12c66528902504160abc34086850c92182431e84a508be1164222807501c22c6401a8b55251e2d4c2858ad9025a041435d8291121e14e40388699008630c25aac4f30ad6178490f82ca96a719241d74b19958e2efc667928f197a142c589c4f9047e243a54ac513152a372c1c38e28952b0b242eb90d3222a144c3408685021e11140708ae90cd62a54148828b16260e1c5ee826d18992c4e5f7826d18cd2ba66e0838106f236fa4ebc04913ad2b666e188091a2d1d66098800b87be041400586bf00061d62528c0d701a62f72289c0110b720abc289812f020a1afc3548a5102a2054c28c829107062fe446f8d9295af16e46098e630fa21e4a528c5130712004410585b914a22c447628b130d0a1a04304863d08be116414b8ed90bca01c4153810f1a3d2946289812f055e041435f86a9071200448698a5117d23614069829122e5294609782af020a1afc354820b0d0a1a04304863d0c92117c2228291052e038452888110125294631e8a9f115225468d1810e91532f3c5ef880987b201c2381c0e108891b2629c81c48d830e0c6e74513871200442dc851302a614645744513841616e465a8cbb15822afc34286810c1218f422f8459088a434c65885e5018e03845dd874d07b2)) (q (ReplayFast.packedGroup 6 0x22041c681570282405c01881a506e6037c7f4828110ee0f042c0839a87ff197c26d8fa28773175c2d89259077e21e4545438d82a209367dc8247870e0e0c6e540fd800a000c07e863b14a6175c16582c900da0cf455d40fd8006001444080fd0bc60b2c164806d067a00240aa9275089e175490385b50ce2137405d854f028b17544038a1910b503f600184610d560b3c19e92750006001444084611dbe1aac167833d02aa054c07e82cb0bae0a6c90385b50ce2051425e80bb087e0a440d6853d0ffa23cc445865511f506b672183891bdd03f609586ab059649d407e85790aee16c42a7854900d60e9c43b809104f2196207ec6ab0596177407e8145828a153c2a4806b074e21da0a2c5d724b221dc1c983a71fda14aa07ec2350176041421f921d050203a41b98213028a04540c6865f1f45001600180fd0006002c002412b8a02165a002c005067a49d4002812b05861a0432480030d0a188c212845308a2177c19e852d0b6a077c14887dd035a079628181cb020a00ba0efcee10a863af20d6c90f09fa245a095c6810c9200144408fab067a0c84001852d059617842f18461073a1a1493a85b5025615142a3888f2386165c2c1821d0522243c27283f111de23ec48588e512360f947a385990acd04ae00282cb0bc61a140018461073a1a04324833d0b6a04ac0d641c5983e32840b18c8a835b14b409ac291121e0fc448b412b8bc2150c28083a703e6041443b82910fb9041611a896504fd0016001800b00060b3c16485e3042e0a942f085d70bba001415784610d56141455d91b30ac6470c2a5823b00420e3428781ad00e61a0491585ad04b640fc0e28b6302ae124c07380df14c24864335812b026a077c14a81050262049469f41df841204bc082412b95e204ac098812f1c790716059836d14c106b62a5850f0476470c2b18615088a01e40918681245616b412d903f02ae00c409c8493025606b4531842904ea04d414a8105820a1afc35480db038a0e0c0ef41c581b6071402280ed00e246a41e78e58838b2f4c46f8d0a826b036c09a81c50706335c66a83ff19a107166528ce102e22df20d6c66b09ba0ff40d681050d7e1aa414a80db038a077e0ef804501da01c48d483cf1c71077e69c8d090fa22f420e2c38306fa39346c88aa71a8d06b606d8135035a328c66a8cd1199a03cc1ed816f077106b61c1837d19b904d66488bb9193232545c5820900661c64353412b84b604ac531827515e2041435f86a9026a2bd410481ac825719ac26e83fd0256041435c86bf0e461aa409a81c5035b0a5c0d641c580c608241da8e36835b01c43ea88df1b260e0c6c541359a1e237c5ea412b835a334a002c003000a03f63188684811720ac4a1405d80e2347c687812d14a900462a7880700f100160aa8003000a002e3178684800b000c16782c90bc6177410b85e108c2141455d91c30a96091c12685830b5a1a02001c2af0022000c00287930116002c2dc8cf9182603bc06981030d7e1aa456b9173058a4572005c2af1836341406980ef02061afc35491730fa208fc70782c51cd50016002800300220abc07e85b90116054c0f28b870d0a1854005805d218e1afc354812b1cba30343e88d9e8257431c35f80ed024a011410583df094201c4543846b018e303c5188ebe80bb011410589d5194e337c5e38cf50fa200cc1ef812b1edd002e1058c9717aa002c069805c81fb001400882af026a036c0458153170e079420880fd0d7e1aa40e281df052a01c2212c4611dbe17920efc1df1a9a09045ec441181b62f2c6718ca9193a33f401987d1008a04ac1ed8f55052a1a620f2c6810c921a1430482f9170e04fc2848119023a068c0c088450ef907161ed843b182a29fc6d24135800600441578da119ee03bc08186bf0d52022c60880d30fa245cc730823f058a381a045c151000901766b2875917a9002e5ea82411a910016001800b0f263b1c06b800500220abc02e85b9041633e4212826b1d061ae435f86af0dc6022c1628e09026a35a403885390522071209ac48105160e042258e71190606248a1408b8006002c7638011082201763c98ec701ae0abc6828ba704d61aec36b908b16fe05640b08ba91aea1224749400b800a2e1c00840078c9204743329108800b000c00882af0116002c0038ec7000a0b143c985f70b72082c67c8c131ad23a2c1ef8f4e800b3b1c28985b9041633e474583df0009001e005808b000600441578157058a0afc0038deb0a4a079402e8cb8800f1a1430a82af01ae04d42dc820b0c4e04b408286bf0d52001c03883df172a0f645d58e78800f2f5469480071a1d189e10580d7194e2f1c67a8c97197e00cc1ef92210d4e001a09ac13501fa04b435f86c30d521ca43138a45182a36940038e0a8c4f368460880071c0d14962dc820b1a3e2f8c65a80d300e1001609681050d7e00d406b80711e8235245ea82410009002e045800300220abc2928ec701ae055c3c982c50bee16e41058cf918263a2c8ae812d001517de60d8d0504d61afc35480071c1d149609d86810c92055c15f86850c12142408e8fe51dbe461a284c0171dbe442209accf7195233f45e58cc1000e04d41ed88290945022e001808b1d8e055428984118b720a661c38e628117000c00885090b72082c0aa808b0532347c6f5852519690a6620882988117) (ReplayFast.packedGroup 6 0x135c08c40f58726158c2a183c68133000c008806d0c5618d42308edf011219247ca82a5057e404c10c800501ea0214557922b0a9603f412b809902ad03f614587f681331f4c04c40f58c5618d42308edf0c923e5415f82fb240e16d47e384dd02ae3b7c86980f5045202747d6893281eb04ac848838d07260e54216408980060044036862b0c6a118476f800501fa02243f280f502ae0266008806d05f6000c10c863508c201e41ce852d013a026455d88d1059a0fc443b83a7172503d6008806d05f6000c10c863508c202243f28079000a18ac76f80fd01ea08a404e801d04aa15b455840f580da02240028011000618ac31a84611dbe03f410c8abb059a055c008806d05f6000c10c863508c21f9403c839d0a5a026443b83a702690226002801100da000c315863508c23b7c07e901305f61854044837124ea03d400e8505238e071c8908fd70aea149a07ac4610432434c04e80f51266211495784df023605167438d031ae63a4474683cf153903f615782c5057e05547ca8add163a2ab45978b0101ae09ac05bc07f20b50226315863508c20bec10c80891d6e3f5c27e852500f102260ab8abb226a047416685dd02563b7c80990d3212202242a581f3074e09ec1c68ed10b6e136c0c940898a8616c42b191c3085a40fc2c184db0cbe09bc3ba8df680db01b42f184470006004410c854f00da002400880050006022419e82c502aa49d4059cf03100e113c2ea85e3143e481c42d80bb09b9022600485ad0bc60b340a280890a061d8a044c5df0bb602240ab406d802201b40018219204d01b600180b700da000c00882190a5a118476f86ab0a9e48d428083a701fa177415f830500d2095c05985ad071a055a07ec2cd067a49d2036c06d000602de008808f8286447a036c003002208642308edf246a140403682bf059e055a036c4610006004491a83a70a0208642a786ab000a0b340368a1f067205544ee821901fa118476f80f501f602dc04740fd80d20c12047c21901ea16c4017823501760dcc270828104fa023c28e921d04623da205bc0fb0b6208641828069005e08d405b809104fe15fc28e8424802303f422c8010832b16d40ef827f03ca06c2082d2b510ed03e62ba903e8023074c0a980108167128446840858b663f24829406d80da3b0c2a7401183a60cf493a81d3000603f40028085002212ac7cf862916b604142f080f9016616d47e3867308be055426e80bb032a02c410984dd07fa12f4161833d05220a5c3ee887710f20e6c211899304b20e246d88d85040a36f20cac445082e104c0338ae4816700140428881032902c605a80e8802302140e9833d000603f424c8881000a02cc2eb82c308be05540ca8671002201d403b8445095a4a8c14881ad064a1ff429e88fb24c22382008c5d70aa2153c28684fd0ade15c40e580bb0122137405884a70021072e15282a710ee0e6c1df83c109b906561b9865881670214001800500da153c7618b5b229a137c08d8fa2810b074c19e8321000603f444080050a5a117c0aa808509563e7c314920716b60414153811d032a0d0414887dd01662b3c2228079121e151448c88e9227a3e8c3dd818f09b61a442db88791f223a5448d40b3816603a40c9843f082e104c05d8ae4820b18a403690d714b2152a042c4990a5a04142eb92070f2a0a4404287a311ce49844784105859601b42a685510a9e140c0e58ec30b622d6c8a685e5095a147428d8069027a041407d802f07360fac1ff4509a50e423c90c438d940202240338876810b23bc04288e4864b23e421b88fe859f175c2ee85510a9e0e9c2d884fd011221da0e9c00301fa00141649115059e175c10b838d09563e7c08e850903a608ec81c854b064a01e485780c70b010c9692c85690af2054412a41d38a12074c002838d1f3e445416480fd0956047400182cf042e175c44087d300620c94313c36f0c4d0c961b884df023635cc7348dab1ce605bc19246278ce64a7c33841d3800a0e347cf9115059203f4255811d0bae074c903850902a22c8406f80c70acd17de7128bf3048215da2b3c2910acd160606f85668aef334c5f98c6b170234f22b3c259070633945fe8d4f170231da12cccdb1a8a2fdc5c08c7083a700141c68f9f03a616dc26d865f1c8e0e0c73441d3800a000c07e82cf042e220416485d7054a0e3425581d30a9614147cf85090a32054412c8b2106e6037c9534259834600c4422804b1f5a3f3c2c081872432197c12c4509800a09320e9c2170a8616c427e81d300f2149401885088a4b02740ab450986e6037c75342599cf63a1c6438e8d18320e3c12c44fd8b6249621c6c00301fa0b3c10b82c9054a17842ee80050aa2153c81c8503071a13f478185ad245611e487a90171402055a27ec003059e085c2a89039071a234429684a192ce0a4414587a3119d0e3616780030d56085c07e85512072153c16485e10bae17744408005071a3c0c90391910942055c0a08519034a037c02b84fd19ca38a45fe8e551cc6365401a812f04121ab227ec325070635146c7816d18e1128616485d7059e000c440821701fa1544281854f0b6217842ee8005071a481c78191912072434c0a88a0121ea4a8c7dc8325082214f419382910ffa23ea208cda31bde056c6b4438d800a03f400182cf042e0b242eb854f0b62496435582a5222a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f8a01bc035006e00cc5de43b9962e2c0c487401180221a121cdd1670f290d8e1b188c30a6623021cac3cf0ed50e3629c853b0a6a2a0a169c2d31c56354416b8e1885a70e3469e82d31a610e3616a82d91c210a968bb84d922d904ae09582a486c714dc4624325994e3e0468742fb99ce3e046a842f9841207f46db42f7887622aa07dc0fb10b10b3e2788f8a81bb035c8c1408781ba021c06190a2859b455c31f8eea858736e46e28d7f040a36ba0b5c16b18590a9e2d9842f08560fac1e4422b808a08aa152c363145a31040bb8d0684df0e241c08ccc83e7235446841d385222232057c0ef230502b63248665062a1792008c0030c5e18cc22f81b1002209bc05780ac8363082c1018209036237f2057c6330c5e02bc0f983d507b20a9422280e107122fd46a181d318dd0a961c48e4083e707cc1c48d3a83e70a9422280e107122fc463481d382c60a44145826c815f074c05781f3088a10fc07083fd054e0e2461880430126005e0968016854f0e245e841f38712350c2dc8d3c815f00e4022812700e20a9c222843f01c20ff405780930712308a057c127008a1a7435981f307120a2c0578bae854f01c409382a7001e0e2466942a787122fcc2dc8bf483a7074c1538d3b1aba04cc2dc8d59088a10fc07083fd186a010c04942a7808a049c1528445087e03841fe8093071231a2152c3891c6216e471941d387122fc2056c01108be09bc319862f1be202b40e98edb1bb60f6421f90b9082e34945f38c5907fa37d403e90d51971074e31786330022117c1378df1015a0a941538d171a4a16e468f8445087e03841fe81d3185e29dc04942a79be201c41538129825232ba153c071008a003c65a8445087e03841fe809318410a965f388a9177502b65ef8d1b1bc2370c02281290b723774222843f01c20ff4628807d0126376c20b8ddf1b8e02ac17b86b0812701f4019869d015a1a9c144809284df031c06b80db01a611145f1425f8706394a0efc4f30bc906c60fc882716750046319862f0022077c0d8825f0712434c669425f8712035c869823084af082c1018dfc846338c469e8e4107b2082c03841b1802218cc3178df1036232bc6e4829715b106c60ef86250c6618bc324800308b2434c8bd826f036217920efc0110c4a18cc252862f0006077c12f82a501b2069c2dc8d431c66011407683d50d3e07e41018b3b104e37f20efc38903be095a008c6250c6612943178649073a434c006845b046200446e28d3d19a63f0c09390c723c21aec59c86d70cd6067c0b28e2a80230044152c5b919b1004612f80d90b72350c0088d8c84bf16e46e44231a1a6000c1528231071206c668f8cb5218e1ae436286c1049235fc19f81b1062a3752118c38903bf000c6f881df0492097a0efd15703be08c2152d0d304ae0e24137cdf11a3e32d46f68daf056a485435f829705221b8c36490da84bf16e46e84257871237c412b85b91b65095e00180db0b7232e45af82b5087625e2118c0db0b722d7a056c7a10d5e02b2115c049008e34ba0f9c16702ca058c5d8866b176907960ad84cc83a701140e941df886a3b6c1ee83cf2372379a07cc2fb01f107163d580091b5a39d41858e6a826b04d40e241d3808630ba0e7c071038e010c61c41cb81aa032464141c7806a45ba0dfd0cb089506c60b7803c801300243ca41a7825e04b40928d16832b0f541d241699826097c6414097812e024c03e8c7e8167316c5f4807d016505166088c0317aa08344044135826a05740ad8c1c826b32340b68c20825728b4598816902ca30b2082c6810d0a182493940f985f201e205dc0bb1d1e0f4c74140bb87ba0f3c74440b190be3ad204cc099016203540678bac81632f8c0648c528133034406c80cb176502461e989388113361462d816d1a4d0216635837f18f101b664181631ad1005e0998127192100460ad91d0801314cc53340058ce2021426e400380060014008821900da18ac31a8089002e0cf40a8801d24720b040e781c70122448404c844f001202142a58aaf2455026623084250ac603e2048c151045209542b4856b0ada15bc7d685e510b60024048881b23cd005e93a808902a60044001806d0c6a18ac10c80050132118400b85db0bc6177c2288009059a481c2da86731642206c0338194813302240a881530022000c03686350c560bec10c80051dbe11746b08abb2026146416691350bba02643f280310c3a124c1c980f5017621da04cc2a5023a02649038fc71642137403380bb10be041204cc6150162150c1d485630772026208dc2910516232a058cea50c2a02c459084df01ce10ac04c40b19d4a068c222801901321884284408981620cf40ab801100da02242f180b1067a0b3400180050236071c095912101fa08aa095c44f0c56481c2da8fc7045213747d6885b013602ea059cbe919762c3c69340b1a4ea022422e811b002201b422982fb089e047422885df0bc6176c001862b0432001415792071f8e137409a82c502aa02cc228844f079202ec1fe8635043204ac0588fd70a1a1e4403c412b88a2113c1e484452412152c03384f5025504d616681572122065400d90868257216c0d3886d0406070c37186bf037e2a5465d411b8012022204cc4db0cbe0512044c011000601b431a862b05f600142308edf011219247ca82a701323d6407a926b0926) (q (ReplayFast.packedGroup 6 0x423405d805c8333182400392071f9212ac33985690af20664025916d04ed06660038fc90c1219cc2b9920709561924149823b029e10fc1e3876e816f49a400180071f9210fc25586090642068c04e845908be02dc0c780e8816f031c03a823b087e001c90381590c9219cc79d85690af215cc1e585e50526062c12991c905fa03ac00882b703320acc05b4293a216064213bc07910e6094c10b8638833310dc234402d811614f4949802d0ea6191c2c2870b03321edc1ea83ef07223f7212fc89d1132227c44b8895048b13942f6900d0c8a2e8a087c10f1b32056c6aa423d9baa347c0b78d7e84730b0c11f8dae8187030c0c94231842609d4074421b862e08e207dc5e10bbe03ea0fac877059107c64558437115d069e02281a683d301240228d1c83a306bc0f840b783d207d40e880b7216d07466bd8d7703a235f20faccb3195e074465841e997be2f845ee81d184121bba0e7cddb160e2c1455f41298b2a454a087c15f02ca344a01ecf61159900b65158437142900662b7902c802f15a494e4011802e04a2005c2452041001e0019163007e0b3400c800b000e0504324800306fe07a40d28075018e039c06f80e3005a48ec8ab845908be435c285829b036e00f40088af1056208c40d8823d04be04bc48788d70742073a008d23b22ae0cbc00881b2807b2a3c0f7402d800e050400c810f034a038c06f80e7018e019c03a862503d20dfc166800b0c92000c22c845f10ca3fec0e882a70cd600b4158823d11b500b67fd81d10b6600b45479274805b0cbc7e7864903ea00b41ca842f007907461e584dd03a2086c54783c6846b0a2c492421ba52614f4191801083d3001c0a0837f059a0064324800308b2117c0a8863f15861a1431281a50bca01d4862801c83a317dc1c1837a836726244c189731136107c4cc41a1914226c44e989c5083e27020a2c1450516065e498892b124e068449441458516081c2f78945129e252c1728942807b0a2c49b4019800e05043248003032e198c26c84d706fe0064403923b1fc200c41e281eb07320b3c93492748033001c0a0819709ae0dfc26c86670cc619ac0c281a302b2002c324814508860ebc14981b305a6006401e8319120a3c2201ecebd009e126400181d1050207a411a885b059e00bc0758af10562040c1ff86b911aa1b146a48e25007a392a0e8cebd093207dc27981b708b6142c13b41b389ae13640ac8499000606cc54782fa836705640018303063208dc18d8f090ae2086c7fd81b300d607441d382388607126400182fb864a0bec18188d506160faa181ccdf1f023522149c007032e19ac26c814500060c0c149442f9676162c14b85b900e23532181c18522ae09ec1e34293800e065c0c2866b0cce136426b814106fe05141d781a3000610bc00c9275151e0c0c3bf8293089625cc1a184470b72393a225c32f00210a4e00182932525111e46a88dc885f09ec10d4293939626c4471829313a50ebe0c28003067e3c1493a421b84361f4c0184145800e05040cb84d706fe1364333866b030a068c0ac800b075e054c0a88144875f06147534145888608ec22f8144832f1a143129267032e49d400381a3094a18948cf8183075e18bc91d9267224216cc223814f21ba11142174447800e054c00e44138ade420a1d7c445054d065e342862524ce49d41668685000e068c221862524ce18bc0ac800b0476065c0c1845f02a205161e3814486f7337c72b8e611a92397c6398bf907a61fca0a2c28b052e2bc42bb8145070609b4639427785620ffc145892f12460c9c13b41978cf215a42bc819704a90b360a9800684ef37fc73084f91ca5065e0438196833317c427d87850ec9043e80b8006810b267c29b899c802316e413b400b8016001c34284a520dd002e0058007030205fc32486850c4a298c2b98950800f000c8b18011000e1f7c008800708fa06645a3813d0cc6043c33592230c9205640c584d9010a13b41d740858006075c09e837f059a09ec8f690e5078e08ec8a2837b010a0924145838104da2ffa1e3c28b01150dfe31784ac86f70dfc715837b1c49066600880070cc619ac3ef847d027a192400184d9023a03dc884856b0afa1fa421f841302aa094c19f410f827a19241ce800d095a4424317810e800f002c003803f894a1a12003c011027a047449f801101d600a40018007088e117c166923b0cd219240c4803f078e1a148d191ed0af62cfc03a843308862cac8bd8ab9158a2c140cc42b7856e4512223c011027a192434284a514c615cc1d742b787120e047154007800e1a12158c2b1056e337c15a8dfe8567460c13742b1856e0acc1588cbe84ef09dc70044358b0e44fc1f8442d951a2a445424007802204f432484a50c4a001c53184298ae6442a161c2c319690ffe4bf89a5131a06844c24207929225344b181a112a5001e31783ff094a004409e80030cd2001c2bd925f22222cac214842d16522c4457c8ad117322e3c10380d700921092216d2930b723bba212c12d1281104e39c929313522c421ffc625094a004409e8649073a003488543f18bde4b4a1f5c9f713da279c0d089f2856f37ec66982b71c490f1e02480470086318a1dfc035007200cc5e141dfa3da43140ef438581ae0efa1bfc37f070a392a0d3c049163104a60d3812919190f061ce800d23863fe21dfc0db01a6) (ReplayFast.packedGroup 6 0x7e0aa8007003e02ec087848308be129c0a987931d8e278c5c682ea8177055401f801f02a602ea0aecc1b1d1239f464483ed00fa441405540898186482404440b39a2a05740599209187d064e222843f01c213540c9425d81e60ab43638f55052245d205dcec708c61e4c12e80ba83ff07fc90d409381a6015c169820b071a024c0388c3e85a735d4644816d1b590b3e1b18a50859b04ac20e841b23490b0e06587c48077036401d42b386b20c4a158c0cf14410ab609387c8854f010c3d041fb83f642aa089c125022506ce2a381b283a3083c0e842998b120fda149ca35086e287213bcb1d160205845d2426f9b7a34dc0b18c6484bf219418a812a81d3056432c80e903122d5c69383891a89096614888f4849715d42bf8432847345841c4826d17ed001e25280070d0507a606c9182831f07a46f48cbb1b9637bc6c283cf0cc100b60c7802c840f03544ec41cd89e213bc2bd857321e506ce0e690fc818702cc6c28d2702e237da059c0c302b605846b94087a2a61522005c9e7064625fa002c00b168e0012005c005027a001c00586490c1210a47e24005810e001c0028155040e06ca043c087000e002c75890cf0009021e00580071d6200143048087040e00f4003800b1d62001430480871e060f2c0598eb103e622ba103c0b3000a038c85841f395c63dfc7b641a787063922059c007000a02cc0d38155036747bc12641a7a02e02ce003800b000a1824758808703260544002c00523a602ca0a2c4150f4902ce0a2893f034e0014003800b1e0643e405980ae8333066433a4145800a001c0a281a7000606ca057c3851d8e043c0578792828b0014003800b1e0643e40018007000a405c0ac90f5088a0e1400f810f0f263b1c09680ef0289069e0029016833319dc2eb9054828b01fc352819f04761b540d3833e818734540b38daa800b000c324800b000e3f142b9860908b21794061814502ae410c18a8fc70c1200120a2c00b000e3f142b980c30af215a478186090c92054c22c85e508be42c403a82551f2e3fec286854a8187192400580071f8a15cc30484590bca3ac4255904306d6442c3f1814502ae030c8e2843f033206b20a2c00b000e3f14821836b0af215a47818eb11f8e12640a9825503e60f1c0a241c5a59a374a0d9c2ff049906c606580d1176d00b6148802c80db01b46f741a786123e3a0d1c125025e35120d0c29507122fdc71a86ad1b1d065e6f18be91b0a0be435641918bc2177c432418f81ae210a05dcd750b7235a2005c18f017643d485891ef0016001c126418f8176002c00391d308be13640cb8157032206640c74191800e3cec87c819083330db41e34197a02e02ee00580bb02ae434c003818f0b72093431a85128177054430480030016001c05d90b123b201d4063893f1f2e18d42b340bb8a32182400580071f92061c90380ba8323001c83181970c7e42445a38190832f00240e28e8e831f0a646f740bb878e398c1bc8e7081673b1c3c9815b082216e46ba4099801e3614693816f1bb1007e60d85b91825003e0078d9b02ca3452007c15f1fd5002e003801f21ee474c04c845f08b243d4324800302a605540cb818f127e13748c585b3084602ec87c87931d8e003c059815b0cda1794005850b001235d205dcf3b0c1e3b0c295831504ea451c43e400f9dee00441c280990c9206647f080bb0cda1794005850b03620d8c0d18c1b001e39f20c7d0f7000e05640c78f3b21f206667638793070a3bdc057826e832f054c00f91d302aa000c0cc893f000e43dc77b8385032e0cfc83292748333007c5a38153003e474c0aa83850006001c87b819106d60cfc77b8197847600b2059c0b31d8d043e68285b919f102de0f881ac81671e4c087815f0b7239c2005c00b1ff500f6044803d1892058c68a409989de13b42a586e4807b05740ad8c3e803f000c304801f000e026495080b30c9200f420e91d908b20cfc18a85e520f61b9201ec0030c12007c0038099254202cc324803d08b202dc2f2414f84722f8a01ec5e10bbe00f422290d32182019c31c914310c902de18a833e8167182400f800701324a8419d800309561924059845908be055405b804b083a108c1c28197127e1794125814f0536406405a827500f208ac0fc8199110e3b1c3c981a1034735a467c80bb00e106861ca84250b7234120ccc385035a08ac1df8011033206840d982e91a8a372c0ad8d8e83330bdc12f8f4103421afc1748d45218e336a0cbc56b0afa1b94886825281d332ec1c48cda816f055422c801f013202cc3048007254216cc001823b095619240cb893f0bca053c114827f016e111406391c5005902de0748231016d065e01e879f0889053e00f833b0c12001c31340b790a618e2059c609000e4a8419d80030956053c858807501ce037c1b785b30c1208a413f8f9705fa3b8c90c84131dd6283c75e4099803e137202ed051216d00b6059838904b1007e003801f0c12481c93a401f8c12001c9038fc9064249a405b81990682061c0c7818d0cde0554001843f0956182400386490932026422c845f059e0efc1e281a700ba14b431a8213002214ac4a3801f00d607e42a38865053606b4045853d044600b200fc0792396152c00f82ad14b1017621f80990c12192431c8f970c7e3f84173806b03f2223c432829b078e0a2c103819722aa))) (q (q (ReplayFast.packedGroup 6 0x4b1c0578b4481f7174c2bd857d09e63e6442c80fb10d21ee40c081008267054c00f408f801a13b45ba8ba715561f045964089871a2dd200fca070112007c3198b0a8113007c1d08b1a803f13bc2788a07011212941e485730af644440aa81cd140e18bc04484a503be174c2ec801f241212ac21f81f709b2047c0c8401f82aa13bc27883c92412137c1c281bd011e15cc2be84ed0266007c13f81d51fa2073a0eac5730afa13b400f827f037a13cc0eb833b039f0d8c1b88b0c826705641cc800d00720e742be84ed0ad608c412983b9026647920e6c1df07c5022627784f1140e174c0ef83bf0c7212941e4800d073a2cac276839102aa0f1c00282c5003e2cfc45681d5039a2b1404481cf15f22bbc57b8a3915f9073e006839d01de10940e741d5940e00142b9857d0bc219ac785827d03aa0c4458682b70f560d144ac41d5927e0752162c1df078e281c25280050ad605542be85e10596094c16243c7877e174c0ef86810c7104ce0968133158d0efe0ef8a070c5e0f8a162c00d073a13b450b8a051541077e503863503be18cc27784f125c212941e4898f011e055458f800d073a15f4276856b0732094c1dc8adb084a2bfa0efc00d073a174c2ef85d909da085416281de875f00342768aa5164a2c4c5b843a1870e2dd21ccc0d701a62a7a1cac00d073a15ac2798215243d0e4606b80db16210e3646a909321290e160248043156d0d862db888883ef019c22241d5939e13bc27981f7096207541b089ce83ab273c44988a48033005c00e80191dae07521c1c0e71d990dfe003800484e709cc210437da30e03d43be422b8402275a0d8c1b104562fa21b7c26106dd0dee2019080822b045417e4379895201e21bbc34f0c023d8c772436f84ce31821b1c34924f90cf622792c124d50cb68c38eed0ef90c963d686848637268c3ca431580ea16a2189c13922150c4626c810523990bee25e8f42814312fc32285a301410b962168a88850b07ac2a2924c84f30d0c2f382fa81430ec427384491df6103c1728757014208743b8827905090c2e83a8a3c86071c2c01642fb85420bec930425f8a86097c7fb42fb9d720b8423386fd10410be62c98f86857f0afc3ab42f794160c42168d25505a21192175c5d70c750b9e34987b309690b961f38efd0fcd0b567338d4f08d639a2169c34f04950b3e4da843713710b3616b8474857f162438a42ad8bce1e5213cc1d9117509de15085c50e61097e7f9863e84bb17bc2f6899084af182c896424b8bde48a211fc4bf145d06de0db8554847b1fe417490e6820315cc08084328473175c31c42318412095a115c1b10192316a102d02515ce11120f8c073088505960b2823c83cb174c31e41a38b0e41120d0c62b0bc9043e0878dcd06fa36fa0b2c16502be056c6a841659b2e0594687419785aa20c20c9cf5d2101063e47a87fd122505de07690a682e7188c2f2416b87a639fa0aec5870b360cb20a7c5ef1fe104a61058f40821f0de41c18dc081d3000c48940bb8d2612ea05bc34f135d02d600189f8816729ec4fc82bd139d02be15a823f11ad023e00683d9079a2e42044c00d15522c545698afb172e0fcc4f1408785de26c201fcef9240500de0258051085500b61a287528023150c31f4007807e001c00886e521a6054c016846315fe2aac58d825d15d500b600380110dca15cc2bd847d24be4442008c00709de219c860821309da15cc92b90e302aa2d645a08b2d15fe2b6c9238204800f054c003400f879e2af2004c009001e05bc0b98c3e801f31240bb8d14801331f46ab816d1b35001e01f8155094a001c0478007094a00b4057845f094e118c0438009092e3cfc10980b300220efc20880c308f208ac0d080368013021c00384a5005a02bc22f84a7089e118c30980b51eb20f0c79183850166063c007800901121792059c011070a0efc07480b305ee1f2c08740b58c26129c23180bb0822030c01e8479078e196413c82310a55021e00384a5005a02bc22f844f090611f45a480b50a92021c094856d0bca000c59b833e816b11f4253844f016e3c8c2d7842b016a084a05bc48308fa02dc13b847b0bc902ee0f880b2815f001c00190bf000e1294016814f087e111424b844f0c263d64033870301762d6c05782cc817712940a784a701d21c0c05d414f894a129c016848308fa2d24381843f04960baa016c155005903a665d8b571a4d00b60a784a5000e023c25380e90059053e00384a509062d2422f814f02ba36146f48cbb1b962fa46f180ef009204bc10480d3079a1a7a0aec0070906117c0a7815d031219320aec0070906117c0a781590175053e86c90bf058a0afc286856d1fc900ee040803a826b0e3c1e683b6821f0a548f240bb85220a2c11c40b3982635a46f7825d1b4500de01b8011032e053a057c25f06e5024e29185210cba059c0b54089862a08c41bb401f9dc20cf477540099602056c576400782a6001c21f904d07fa111407080c7003e056422f803f094a434c2318003032602bc5a4800902b9007e003843f209a00fc1fe844501c2031c03a845f094e12948698463000602bc0448b49003e0d8c0ae4089859e04d40448ef70346024c0f280b2815f10fc826844500ea113c283850b025215a42b6856f1ff611dc2f2847f2221007e23e848304ee0baa003c01f000e054c0aa8159015d) (ReplayFast.packedGroup 6 0xd1440f40379072025c26c803686230d04027804b04f50c1e025802100a201348158d62860b39c42008e6c84df0694137416380960084028804f1c3e1004710406d809601447f38021009a01b40b184011ac50b861828e43080238ea095c68105c219ac183806900ce0694025804d02550c1e170887109ae203c403885d109e2104224864110c6000c40290df0bde0a743c742e1809601442158839109e1a04028804d060e12fc1708840860f1a04403805110ba29ac42083b11d0220b421b886285c318448d241e5a2863f640f2837284f3063416241bd83420c1a0a5c4cf098e2992082c4d9020a04fc53c838f027e27e409f814b139e0c9c7798ef90f6a12d450b414b92b204fe1cb83a9064e0a2c09f84d9020b43b41b68104827f06f44a1894f0296125477a813e837b0a2c1d4839702b20c441a089370f2a0a8419385870bce09e41708ff10dfa1e6c913853b03790ea626c83a907661824933895c87670ea426c868521da25721d4c25b073f0a2c4ae439780060e3c4fe838f09b20e7c1cb92ad13ed0e5e1c789b1073e0e5c3ca439f89b21824933828b12790e5e29989731fb63f521c7c36b06210d9e92889e0867b16741f0843708190cae1be87ac862f4b6496d430fa5b226b2173c2e7226d090e38587bf0b9102ee1f38327028e0c0c1a387a90f3a4b4c38685c1017509066e58d8f02c2391a115cdd50cd637ba095c12b012d086e05e84d506ce0e5c18b821b077a02c20f2c61103c9074e7818f59067905261cf8483127d025e45e81d3114622e4001889b06560a7c04b90df0f5e1ea437c8eb3116a08ac187814911420ba479880dd057508ae0e988a3068622820e9c1d30f0208ac45c41d383a622e2115c8bd012e000c44d8341066208ac45f836905162242115d2291141025e2f78003113500866158021009a00f40108c5b01ae025a010c02102a631da04bc04d187e049c01a83c718e20144640804f18ca013461f806900d60bf418282af101a1d9c35f846d0456321431a8c8880430e1c62d8151176e0f1c638804f18ca013461f80691856090c62f8097122a00841d48c2b009a30fc157880d0d7e013c632824318be04940288c8100ae1414644820107a62a1a04bcbb7070e316c1c782af0482025a1c7c04d187e013c632824318be10447c9409798fe013461f8bb7101a1ae435f87230d52025c0288c81071e0f340268c3f078e31c40278c6500d23d2c1fe83b3234e0fec644424384861cca208cc7f009a30fc09280ed00a2320427a840f886203fa1e3c04f009a0f1c40743ff830e109a1fdc46308da321431a84ac87ef03648e8437ba20e4202161c6b30d7a46d20c9c0cb03260b0a01dc12d0075072e20b8ff282d3036c1bd4097839605a40e5809687df0aac7e943ed894a42921f5c4f722b618f21f1c5b50ce50f1e63282d7187d0efe16f861708e50e7e0f28ee686fb18540dc860d073e0e540f2837d07733f6492e439f8c2a06e4324860d08c61a5c5d0849b0e8e1aec1be8ad50c7a04c48fd8fd885ef0794090414ba3be0d0426984630b660ff432b858702b249e449e89370542410419387b10f5e1ea439686ff0ea23acc17b8f87061a052c0a48225073e3cbc2e380030f5a24b4083905e873f23341f287f50fe212bc268875d0ebe1a2c35488df0c820fec1cf839d12aa406c008892d2076255a09fc94b1e8644dc22484bd112224dc09f86850c12452449e8eb90bde000c496413f926e3f247818795027e255a1bac3750f010c0e7598147068e282c3e64223864e088c2e685bf0b8616ac18143af8c1a150c7fb84790c6d0e863238fee8733162492943658196036420641c1853e0c8c1a4859b05d21fe430d83770e264a020b3c00312f1042e1b286010bde0a7419882e902ce3a747c8864f0aa63c341bb87bd0f86042c37c86ff0d2a426c15d8a7d1d56080c0d481c1215a443a0b3c3650c021ebc3d487b50dfe3a5c34a905f2096059c75542c9824203dc16443958c1a07fa1c8c29f0bde0cac83491fe870b05248c14371a4de477c1e44363819e100435a401f8762007a164d1430591022627285f101110c4e42f8ea3005d02de1a480b68237046c48442f38eaa182489242d1899209ce26288b0801b003413942cb801a0c4a0d0c00d034105ce0068172828b00340a240ad801a02b2162c00d09110a1600687da84ff00342104255801a20fa128c00d1e6908c60069012842b00348e341ff801a3f920f2c00d2211077e006858283af00342f24133864e04ca0eac3dd040212120e7c69b23be0cf20e6c365229d06f64108769209d06461a6882082f71324057413f8bce4acc3d787210c82166429982d10a2904ce1ae848a82030d340bd40fb801a0a8c8a8902281f316c414240af9e223ce42de83e50b8e212c259408f8bf60bca044c6070b41007e25f8470801b007c0068684803f07fc006c00d03ee023c00f813309e6178416484ed02a22b0c0eb92df015e0224317838d075d0226047801f02661784164815115864b7c04440af811e007c00680e703ca24ec869844300ee03ec88c408f803e003407381330afa15ac09f8a070c6601e407c821525be0944044400d82664b7c503801f02a2023c279857d0ad6095427685e10592075c1c6800c811f15f42b582550c6618d41ca808e801b17841648ac3001a0e745658b25154a)) (q (ReplayFast.packedGroup 6 0x13ac27380be8003058c584806b00022dbc10c8076817f0784130826316ba0624559400183f20f7c0008b33042201de1c48b428003056406b805500022acc0c4807587022d72000c04709d6139c13181e10d461bac34686b3000202a2035c1f900ee01d40b18b0909d613a408c811f15e6008c0758463159202fc01a8b4300d6214c5b78b3307be011c0c88a4f15660204343416380aa13ac274813910fe039c0fc8af302c641bc80f8463004603ac5648035017e2d0c035885316de2ccc1ef804703222acc06680811d410646275878b0ffe2d9205fcac90046139c272819116de085c1098b2316660ad4868825b04c602fc559419195922bcc06f87790d7643a20b1caf303f204e427584e702fe05f45ae8ab3019a099c53486b30dd61c7c0f08b330422084c5a180df16dd05160838ac88257015424e412789d613a408e811f01d605643438f78820f13ac27282b50385040e27484e50aad037e27384e50c3208341ef854080cb13a427283a480c312045b2804900aa01841e9806480c313a4273846309022d941e983b680bf13a427281950a322d9a02ac055161204b4564405580aa2d0c0978ac880b710141bd405595e62b240928adf02622dac077805b00aa2a6c27584e900be0abc0a4817d1566020434386b90205017e5798ac9024a2b7c0988b6b01de016c02a805f09d613a40958aa301c601843bb86a30d0e0204559817d01be041c5994061a17e2dbc030805f09ce1394093412b95e62b240988b6b217e2dbc077805b00aa018402f84eb09d2139c272807f0d121de4093c24f0a81041e27584e703c2096c05f80231dcd037e06f884c81fb0b147cf40f18b36167451f40a1862e0c3a047c0f101de12e200ac01522f1021e261927080a7114c15581d68023132404b400d93fa192405089e924ca184404b8087136200342f3844f1f6e1ebc37f8721209e1264248810703fe0a6c0c8400d810e02844f49265001a1e54008837d0649004600680a113d2021c008861113f21e542da867913624994324804113ee1664302832503721df40f283ab0c7a14b40298fb6802300444fc4087814227a493280970c2212f426989e513de113c04381b913f2023c008c5ef0021023e7db87b10e5a02541ce8460810f163c2f38fb722961ebc2e38721011e021c30f408f8bce3edc3d48751096e1ebc39086ff0f621cd42c7914b0b9e171c4f4844f103220744d883e105de0d3491380fd05ba023c21c81d4814302843ca89ef02563e9425f810513c90286050809713f227bc17380b5800649ea050c9f90c12163c2da836d020a499c4f789e5097a02843f382bf13ed00360938609240e025c0a28f5913d227bc00689f9136227d40448011800625ca006c5b5024e3f140a28f590c1219cc1a084bd240e192417b8011012e058c31b891d0a02003401e8b21016a0c52008c097002227dc4f489ef0c12191422489f91e8626c40868755224a40d414892b912e5058e00289f8802318242a180110c6e001445289eb140627c4476833305cd0516093814513ee16d43048673240e3f1432484dd075e113c7cf84a504f22cd42b19186828b16d40938fc50c1219cc90386490a1e13742278f9f094a09e42498eed230d049e4f78795028a27f44f285e71e92049a0a2c79513fa27bc08281270257179c4428096824f27f43ca858f0b6a179c4f492650c223d647e08673097a0d0440e8819136227bc043809713ca3edc2fd83e52296113c3d887af0f52173c39a86ff0e421d4416e808f244e413c25b820107be45ac07ed04f03221264083816d09260eac20440858bce450474e4079810a265a028c07900a1038609c9118817303840a240b1866e256a00dc01b0435027e00d83128107006c194407980360de2036c01b03e901ae00d893280d3006c05c4031803600c2033c01b106d014600d8868809f006c42f404d8036216a017c01b005d012e00d80788083006c791904d078609d40f6862f091a115c05840378b0a1e32010c6090c6d006e0fb803710ea010400d886300a2013c025827b06c23b2c1a080210b0e01342fe8f270b8220e42e8884e80430104027804b00a20d8441a80211079010607e88628043006c11d812b10c61624145804b004201a4028804f00d607cc183816307c210dc25e8b9b1d06019c92980410a5a14443fd85290fda182c16b82e080cf166c32187890f0e0c0474b80830356491489e8f4503ce0d243758226808304ac028804b03e612f4431843702c60c1c00d823b0b120a2c010804f052e09ec1a083ff227a01b47f387bf04da049c1c3873b0082398c92982490dba382200dc12b10c60a2c025802100ce0144027801b013e1f4c148836104f61f640f9804107fe01b4136404d80a2012c4178851015e3c7c25e842b10750106028804b15c2304a01bc12b008200dc0348067009601340ac81a500790106095825100820144025802100da07cc1ff8304808304ac020825100a2012c010830500a2012c0f9880704de21ec41287cf09ae0db4134884684df025c145836d0fed09a640087011029010613480410fee201c42e8269101e09440278e1c84d3203c403836b06d209a443d880103ba1f3c0348067009e012c026826e84d30da407e425184a209a41a5881484d30c441a080410f021f4a128c34106221fdc020c04104d20942188c3110fee) (ReplayFast.packedGroup 6 0x38a409b81390dea010c02b869f03f22112011c0591c52399c09b8d9500aa04e40c080331cb6121c02191fd005603ac67290b51cc6008c1f98e55005200e434f403380b238a4733813707a200cc024805f1e821afc6ca90b719c9017e01c805980aa06045bb82c480ab374c02c805519ca3ee46ca80ef134e460a02ccd9519ca11f473384871cb60f44231918c80ab036406880cb1cc62ff48618c76809b482463b404387b6009485a8e62807705846ca4039841238a2014c04900ae460472d402587a20f5c72d83931ca9008e10390b6801f082c06b807080032b240078b6b00b200940148b0900022a8c0218af28003003c5b58ac9004600940148b0901ce00e402c800115be03b40c8804500aa13ac27484e7218e005435c807b00fa1c8c559878b0076030201cc159004b000456f8ac901da003c5b580590bd21b1c0008adf058e2b22007c00f004a2acc2208022801f008c0128ab3001e2d9402f8aa300022b7c56480ed0322011427584e909ce0ff420e8b6d08de0eec392868900fe2bca012c00f16ca017c551800115be2b2407681910046011427584e909ce032403e868f0d121bb4392802507fa01341dd8061076a00a40868b6f00c62c240f1814101ce084c599402589d213ac0008adf159203b40c8804500be2a8c03e86890d8e1ac4343800f16ca015403580650f0645c440183ad04b60a9c0fc81db166607bc012803880cb0194011406b80022b7c56480ed0322011402f8aa300fa0324011804d00cb00a4035400f80be2a8c0008adf159203b40c88023001e2d8402284eb09d20e4c8e08b6d00ca0f14231806d156601f40bc8f5080db003c5b0839300be2a8c01191c116da0194220406b9e962c22032c00115be2b240768191004601141fe841b1566032403e81790099018627484e707a60ed202fd0d3004501662318023001e2d840008adf08d611b45b681cb16c9008e0078b610046117c5b5404380022b7c022805509d603cc01a84e9002a020455980ff0d721c8c03d84e716a246140ac8b6d252e1bd401dc3fd07762d92011cb6700462bcc56483db2319008e01d800115be008c559816d15e500ee5b3803b1591008e0008adf08d6008c5b6403b801e2d840008adf008a00d4076803b16da010c231846d00462d945598ff3019e0ff4026808115e5013627584e91491010e0008adf07b61e0c3668729025500ee0008adf01da0f6c2358f748047003c5b0800115be118c236918116c9003e0118b6b09ca13a400785568047003c27484e5074a00ec5b3804316120504073804b03f22b241ec83cd00462dbc5b286e901063c0436f8b43020e2c8a021c0291592000456f80431686050c5ab863316e5010e564800f00022b7c27484e5074a1f1c7c08b5107b22d9416b846316de3b8c599403b801e13a4272819480732a6c10481fd0416080c5a18b3316de2c8c85f81af13a20b0402681d68053000456f815b15e5008e0008adf09ce0f5c1ea83d9079a2dac5b38b6f16ca0504073821301063c045998b4303f62c8a007c7110d86000456f90c715910006564800f15e600045b0803909d613a4077802302fa2acc02180810d0e1c6c02f4023801e2bcc077800116c20154273906f08c6008c392813516ca12045b590f10205008e007800116c21b9c02f400f95e600045b0800f16d60f5c5848ac900ca43ac8da400f801e2c240008b610072015409e802315e600a45b6818b1566010c0658081024d00a609e802315e62c24564811d01d600ac007815900022d8402a802916ca3bfc1fe81931566062405e8b5d0b1a0dc4247402980aa1394207402380022d8427484e709ca118c2408b65079a4682007cb09001e2dac3ef8af316da058404b400f959200045b083d700ca1c4436180768003003c0008b6709ce139401d813920de407c07b80590ec21b8c0118b6f04160f742dc853e8047008c014802b15922a6c0308b4300da0824083921716450166007803b203e03dc0118029005641bc09c8af315922a6c35f805916de01845a1806d242e4654591406188ae06840de9135042a184c8f940598e96003c01d906f08c62b2401a800116ce036c02a820b07ba018424e8b6a80772bcc0078ac915362c2401d86bf04d60e241578b4316e63f6414282fe8077003c0008b6709d21c9c01d893f0fbe118c2408b6d23ba2d9201dc00116ce2dac1ed86e30ec2003c5648a9b0076118c4198eaf22862d0c10480df020e2dcc5b78b2302e61aaa01dcb6b15924634579400f801e2db40c0818d00ea2c22007c00116ce003c5b583db02b2036c02a8a9b00b22d941c9803b02fe05f45ae8ab304ce100c15886b30d6e1d2438e843d0b7212745b784630792146c165403b95e600045b38b0900ea0624559803b159101660008b67001e2dac1ed805509d20162007caf3159203bc0078b0902b200040f48b66801f05640008b6709d613a4273817f030205f45798b5d16da2acc0078267008602045b282b1102e1ac407581910d11000654d800116d60394584887f03f22bcc0a4815902fe05f45ae8ab304ce033404080a90d661b84375806b166608441078b43028a2c8a072c00116d62a6c0a48ac901ae01540ac819f0dae1aec03bd1b515e500060b18b090002039409d807681cb012c0728156832300d456440bf8726106487d91f10a3e06d47da81de80d7)))) (q (q (ReplayFast.packedGroup 6 0x11848138ea511020e6c7ff407f8c1219b4332807f0c22175c00781591fa6030c164832e80ff0ce40a982ff07360902026c08100fe18243ca807d0be6020c4e9810d05de0d34409804d0e86170c95b408380fa01fc26186090f2a179c7d2804d1369020630487950c1e17cc2eb808114e6273417780851fa62442040ca5b00fe18243ca807d0be6179c4e2810d05de0d34040904f0f321bec17181dd24ee2622040c3671d3501fe30785d7012e49a4711808100fe046a040c957050e244203fc07d0892191430786090f2a175c04b810524d20dac785821d010249b4273807f0bd625f203fc6110c12025c936839b05fe041403e860f07620f2c03f8e3a8103274c4e689c51372238c2c88455101501fe304868480fb184403e890324d2175c03f866520b101fe30487950c222704177807d1206025c1a680b106d2252c1458a4680fb01f43088287129501f62eb8e2280f70a7492d407994ae08fc523407781ae498c1ee83df02d501d612b827080e3000c01c406d8c02417a035c10f07122ba2032c4d5013d018e148891880b3191402c406180c2052c51482d1147d018645b8273118d007e301801e80bf0a841a684490986051c27f86d30201016e006893c80b30a841ab84490ac2021c224900a80ab15e40e8825280a716d4782404da09e1d04409404581221a3200cc79511c60af4475401782a2005c02280430d0208b400e92390956440418e89150032085c11c4045845a44ec00e8053002e010c116868105d60c7200bc22d009a44ec00e801700aa408c77592bd0a92010c022867d034e003a022c01d2276005c02a90231dd64af402182e5008a015e198803a80ab08b489d801d00a746f418e404d8bae0c72022c0790635010e00b822d003a44ec021831d06d60a8c86291f902ad010e9459014807719ec0074039867e0e340074033898e02ea015c64b01f500a61ac861a8047180401140258c96014a011c35904ed004e08c811f08ae03dc12a400f8046003c06b8dd2801f003c73380131a9e009416a846d1cb600ac63b86f5005100ae0078e670026353c012846d1cb60b5401180cf0706398a014c02301a62ff2011c023004b003c73380131a9e3394076812516ee3dcc07f8b5107b60f5c1ef83d1004a1ae40ac8e631caa39ac72d90fb0d8a106408980bf1c2e0b6416b8e511c5202e404181c48047003c73380131a9e33940768125008a118c16a846d1cb603fc35f8029235245fc0118e628053004c6a78ce501da049407f86c30e52003c733846d1cb60b542318063094600a46e9802b1f02004c6a78ab518ee05b46ca402b8c2a07e417890271c5100a60098d4f19ca03b40219182801f003c73480131a9e36540b880970026353c0078e691b2a05c40148e6319ca03b4092802b1ba6050407f8b510d721afc23186af0d8a12b401c8e29032e39440c1816918ed00ae0ac83f6801f00a473180131a9e33940768d95001e374c06c815b2305003e6ca800f0052398c0198d950026353c67280ed024a03fc7c086b90d5e1b3c04b8185030e31dc728808100560d5444140338026353c67280ed024a01140ac816d02de31dc7289177164e206c5fe84231c52035472d8209253100ae067917c801f096c67280131a9e00cc031802b0076374c6ca815b1f020bb47148635001e39aa024c1bf236900ee01d80131a9e3394076812523d631dc02a81591b2a43348be402b806600ec0148e630026353c6728125009a05047ab8e5b23d631dc200805502b200ac6ca80490505015667280131a9e42c4071828d17022ff2026c0331ba633940098d4f00862d447c0846300930bb48f78e288087004c6a7815b1b2900ce01d80291cc6004c6a78ce501da049402280330d3e0f3c1ea8e5b1caa11e48c09017038a460c6e9403b8052398c06c80431ba500ce0148e630026353c67280ed024a011401d804300661a7a021c0291cc6031c06790b1030a31da01dc6150052398c67280131a9e01146e980d902ee47441e783d5038a06e472d91811ca900ce1ea80328073004c6a78ce5024a00d402286351cd6036c1ee81288057004c6a78ce501da049423184790222396c36583cf06c500a66728d95005200ac21f83fd0e0631dc06582c3210100ae28c8dd28053004c6a7817102da0134734402383963952009cce50026374c01181591b2a03bc06e8ce48047004c6e980231cd200ec04b4013802636540118e69012e05d44bb8c7680273654009817d02fe31dc728815902a22ff40648ce501de020401486b30da229a41a2814c8053399c672813123d1004e01480390026045c88d4013807221fc6ca80290902118c09c80231cd204640be817f18ee39440158ce518ee02040ac8e5b04ce033405480130d660f4c35e8e6b0106085c71491951c05004e01a8c77010207e402480ab00b61acc009869d025e38a410c82111cd60dbc1d18e168073365401484811cb6118c731803902b205f463b8b3d006500e65bb81488067117c72a40298272047449f8d9502a22ff46728b7702b205f463b80c90056420435980291c5247bc31682ca8057008c73483fd080a3bfc72d40298d7a03ac09780fe804701540c087df00aa0604011802917fa03540708e628053054402a40239cce008c5fe8d9519ca03bc02c8e29026e00a472d804907a2082434f40299b2a03bc02a80e300b2) (q (ReplayFast.packedGroup 6 0xf402b8009150200f43ca85f50b361e041a08f0d0f7a1c8417a83ef067614b429b8a6d0c7e07241d3802f013644ea01ec99906761a14012403b87620b3445d401d931a0ba44e44017802e1e0404140178042000c00b8341003a0c8419d802111a20a44464824b11c500760048681004a257200bc009004225a4039829111a500260408009063e0da403e800920ca1a141b48079067600841bf831f00a216d42988233009a192c13f84230b2e3fdc11b83ea8013020403a802100060204116833b00f2021400b866b007a007489d800923f2431418e40098676008401d8085002e01e4335800f0682000c02184d3048e002417f4043887e022c1c3822a807b0fbc19d864b02a245dc01e81211fb203f4035401786760fbc11680810086005c04d917700ce0c7488080931d5e208c0178ee7205d021604b808186d60414040407f94b6274c525807f1331020e0108291119901f603e84dc810301f401d80210102020c02587a90ea225145138a0914460bec18f40839466020603e808100420a4448b8021120e012c3d487510fce240a03ec07d010200841488013122d01f68ef807c81030cec03c407f811229b203cca8f20e24a0a03ac02111a20196148801280770a2c0104009a47200241b5831522863afc01e91770075014e001802080830c8c020400b8022002a028c36900a5012e0088494802b00d400a4041869e08f2015c60d0081008603a89f90042012c19c800f0d0a019c0154021804201441a689ce80a326540328a7b009601d453c85ef00a21ebc37c8079089e1ed434a87a90ea21c843d8872d0042295c4fc8861139e426c03d8eab0376066c0ce8203142e0f94047869f0ef6413c3ca81b9014e0c7c0e988b3039e4a0c056807e80a3012c53c80510c9d01e653c85ef139e020401087af0dfe2784523407594ae008453c8051026501964e7802114ae13248308a7880bb190419a86a10f51008604b8065020a28bc010809700ca041403e80790106017452b807514f101f626b927900fa16b41964083a4ca256203cc021012e01949328959012e0194934809700ca04144fc8a5714f201441118a2e80eb088c4fc4065812e01943ca807514f629e42f3807901033edc50b407994ae1ea474b85a70166273c5178f2b1e0e256203ac7950bea2a5c4ed40658042019453d844f0c1a08c453c89f9093e273a032c021094a3e7401080650d023e7a039c33b0d020092032c021012e129430686810de2086408a87ad1e26135407a40218042025a02ec8f714f1008652b8a79148e01442248a1700ba29ec2608f2f0d261ecc010405d94ae285c5238449020a01e479786930f6629e4028802080ab1a040074051834629e2025c01114f101162a18ff7249e097c7f991570a15005e19d8016803f0f4c0224009803e0024523801f001218241f1828b1295007e79d801f14e20a2c025401f8096182433985b320860f8c00f8a7914660ec40288e6d0512245c2b4826104ce387c64082a500a9014600486090ce616cc79d83ca803f012c30486730b6615e40d1801f00a228bc02e85a5137101763b68691201a194c86f828914560c844be911d11f901463cb876d0d2200860088652803f0024304852d003e001431b401f8c1219cc2d98009004214b431b8499003e295a010c52d145e0014010404b8012182433985b3208612f41f18f3b009600144ab8945076201443cb87730e6e1bcc4a140518a5a0082025c60907c62562004d04309ae025c025904309ae182433985b307c6026406280088097410c26b864901f900ee19d81568073017446f40258022003a00dc587121a025200cc6811d19004e0098097003624640088025007200ec19c80188073113c306823111d60d7c48340259232236c08588e28027006c324809700720e5414d8013120e004448988eb0b0e000c1a38147029e236a009c097007219241ca82a90c2200942278231094a4a0c2da919906d208cc547815300a609f41f581eb002601cc0f88faf230e077c1e0818f0a020ee40b240138c22004c17e849300ea0fb201cc6110d0a00e4790928280731a1407480388037025c48188e3003603a446d401b93c21bf434890df122500461988011010a25e2008c333003603a4008401b810248e4008c58f0022027c04083310642265c2f38fb70f523a5c4cd89890bea3f2c38b83512482260c4be892d0036025a008c011010a02aa008c085066226240258085066200444bc80af1329012e042809f0d020204198804b065e0c8488083ef0f020e1c0288187002d0146306824d062a08146f79293045e01942ad805080970c840408905010a027c340833125063f4c14d85d7036e020c2ca81b31f5201fc282803103660c841c3913b013a434c6f18dbd1bde012c02381fd01b60f5409181c71975020e054808281570cc404f899a815309744bc896b0fd624b204fc08106620c84042899505162a3c4964085810248e419980e88107261c52e89a1048a25ba040c0b5064e27e2035c06b0cfe093203fc595246d013630485d7009a025c1b5831902a649b417f807f0cc6196203fc609009a025c03ec36b0d0a0662026c6090d0a175c026905902b2182403e807f0b960bfa03fc8810736372c717815f1b1d01f68fc8153204e003c440832e809b056402684990c1201f430786110baa199403f91f920de) (ReplayFast.packedGroup 6 0x29cc2fe801506460154147895d000e3e84525801d114d005600089fd002e00cc1488921122d001e007800700360062005c00f0016000400a401d8aba159414f8323069200fc186400f805604fc3408003000200a44908229001a27f4007898d0646007401189c8801f000409f8681005224844fe8003124208ec05e825b027e1a040ac927b005a003a014cf0700e1006e9328681000600043788f9f043204543d684d50036005600a8024803749943408f9f00061bc410c81150f5a1354002868100160004078844f0006009494a858900321bc47cf852d043216ec08a87870f5a1f8474b872f097a0eac2038a3b1e8a28fa00cc0050d02000494a843f00060062005c00500060004340800b252a10fc00cc9ab00a5002e0028681005603e4018860b001616c40018001252a10fc5cf801b003224841199243008a3e5c1e090d91f05006621f8001252a00347d084db0031006e0009295087e06b2005c00100060014015800b08c603c44cc8a8113a63e6c92282910f7a245c37f892113fa49ec00d80288017118c078815912fe26ec51f9245053a0ba41a782910f7a0ddc48086f90dfe2d4449087310616002c0ec807b153217c451b400580020024002402b851600044ae401784b6000400b88d080370d2419182430e6a1804020905f06ca1b62000c025005600dc000801125a61ea474b92451e3e2712000c28b007200940008a5d0056004401b92d30f521d443f383e704761ec439d87350e5a16742c38159086e006c1cc83f9073a14b4136863f08160eac4af8a4d14de44c42978a748073004401b92d30f523a5c01c9245009900e60008062806f00ac01b8001000617bc0128f1f1335005e490828b002d00de2f7802b0002056452e8003006e25c401c829111b100e60008072806f17b42f7800313160ab42e185bd0b3a00442c3808d02ba0d2432d913311b23c3c2b2872b0f0e16543df80250e6a10dc14c826d081a102c25e84cb07561df44c0402b800200440158a5d0b36015401b85bd0bde000c14888d906761e9c4b84037800200440158a5d25a61ea474b9245006e0a2c49a4037800200ac52e801125a61ea474b9245007200dc000802b14ba02dc490804c806f004496987a91d2e491478785ff006e01a44df4039800200ac52e801100724b4c3d48e97248a26da01cc5ef000625ea011c745004500de008858724523c9c4e3402b800600ac000828b0066004414880371242236c48c82d311c500de0008011005627fc4b983f10f523a5c92289b08067005c49e402b8002004402a86810b0e0c240158003052200cc247803700de40f201bc92d12be194449b403382b2096c05e802d82aa00b4136815317d22f6c0248bcc805b054c0d88c5b18920e14615402b800625f400883f10f523acc14f8001052200ac823802d05d226e2016c01107e21ed434a87af0df21ec439685ef05760e2c096802500723ff4149900f059d00ae1a48343137900060088009027e000c000802b12fa27942f783f1053e1ea4759802d128a4994511870f137100ae09f8a268003000c00087d7006600ac0124033a1be2622015c0090f5e1bfc145805b1312253c2da836d24ca08a44e2827d14820d0c015400180960f9c2ce8003001200442c386410f6200cc19f80010e9e00dc01e82230442233201ec93d043e23aa01bc58707ce1674320874f0012499401b88eb12e627a42f7844900ba26c201bc2211206236c22485ef1d72238a019c7b1004a08ec39d87350e5a0f9c2ce858702b210dc145839907ea0fe4296839d04da103420584bd07563f8401b85b506da00cc876403792ae00dc31f89548067298c342402b8c0e31b2006ca81000b296c00680051496130c25f8097027e28ca002c00d1496274c012828b00b600ac00686850542181c224802507ca25741a18005021a051c043805f09fe1d6c37e89fa800b0d0c2da886f10d618240028025012e04fc1b69267252a10fc5198b7b0b3a0be40018917045209f403582b723ae08ac31881231cde2abc03b402b93a6009401589fd0066025c09f895d06da0d0c03a4033804a00ac04b813f252a10fc4fe859f07ca16245cd800324f60e82015c3e513fa0d5c303810d008601643ca82f3010d0036006839e802b0f841f28a28801b000c03c9265002a4a8c26991df06823d640158097004a00347b2899914e6014452d91270c0a019c3844015804a003493289d3146621bc04b807914b601f401e800305420d0c1f0803324f6449c181870b0e121c3437b87350dfe1a4c19e84bb07d202942e085c7089a0ae403d82df05ba06a4084801480fb131c52d407993a60ba402b405385fe390a012ca1b00a6009450e4053804200244ef805300a20a8404b83470b0e0044508814700f23fc2029c05300fa4acc3d48eb30012277c0018235233a250a03ec5ef000608d2029c05300f317bc0b34053a4ca283400489df14221c3c4da40258042286c02986570d02009412c4053936a277c50d80530ca225e203ac43f252a39c2035c185030e0a02033c6ff22521eb202bc003133100ce019899880a3025c010800913a6014c4d8896b068e161c2f78ff5028e2712019c989006625f2026c29111c5010e2618147089217e41508059021a0d5c27f86fd0e7a0efa01ec097028e0034132402f80a600ba012c33b004900be010833b0012))) (q (q (ReplayFast.packedGroup 4 0x940138011130a270c4248a2514fa0ba414e86010516028c1cc86f305be0a541e9809102121a32008c353005e00243de873f0dfe1efc3b885ff08923f4c14d807f04be274c4f0905d12fe00ec4d2400d8002025c00280090f761c1c3de86ff0006001c32b8643001a003c008896d1386449c2ff844913660cec1f78fd322020dd414d804f0b6e145c76b89ca8023000c00689990002025c00280090f7a1bfc4f08a4a801f025c1a989c9148601b44c6400d800a00243de86ff000600344e4898d14fa07647918a5f000a195c0038001012e000c4c689c9038227cc017829d00121ef437f83530d02284a006c00b00ae000404b800500121ef437f800706a6195c325802f0d02274c14e8a13200629ca005c003000a000404b927b06be27f2004d24513a5001e148891700020192002c0030002025c0038051069a002415080050b0e004400585ef21be0d6c2ac82e91e620a447fa87050f5e1bf41c8819b033a056c2af82250df200d416d905f05720a5402386050dba078421a86a3004a10ec346400b8002161c04b813313110016002800c8013001c00280250516016a003ca81000a0004050809714ba161c32987a906ba27fa002c00100120014008805505220cec009400580122a02000c00f000228cc005800f0006000400289991502) (ReplayFast.packedGroup 2 0x9414580a307321bcc14a801e800f003c002865700020034003800b005e1384195400f8002025c00280090f761c1c3de86ff0006003c0088013002a25b41598974802b278489389b28027261489389ec802300040028657001a138c001809700121ef437f800f00c21efc39d8735000e0d4c2cd83ef0242)) (q (ReplayFast.packedGroup 1 0x7343dd86910095000e0008097000a00243de86ff0f7e1cec39a800306a6166c32b800d00c2003c23180071392263442b88551452180453e905f0212) (ReplayFast.packedGroup 0 0x21000e00140018001012e00940bd89c4800f000c0008097000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24431 : (runProg 6 (evenMask 217) (s24431,get4 s24431 0) p24431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h24 h32 h48 h64 h74 h77 h78 h91 h96 h100 h106 h110 h112 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u88 := (R u24 Z1182 24)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4240 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z5576,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6854,Z1984,Z1984⟩,⟨(R u57 Z3012 57),Z7529,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4718 u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1179 u88 88),(R (R (R Z5852 u48 48) u112 112) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2224,(R Z7021 u64 64),Z2224,Z2224⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),Z7820,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R Z464 u42 42),(R Z5146 u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z6292 u64 64) u77 77),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2598,(R Z7170 u74 74),Z2598,Z2598⟩,Z3579⟩,⟨⟨Z738,(R Z5382 u109 109),Z738,Z738⟩,⟨(R u32 (R u24 Z1614 24) 32),Z6602,(R u32 (R u24 Z1614 24) 32),(R u32 (R u24 Z1614 24) 32)⟩,⟨(R u117 Z2751 117),(R Z7304 u77 77),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4406 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),(R (R Z5704 u102 102) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2018,(R Z6886 u74 74),Z2018,Z2018⟩,⟨(R Z3077 u64 64),(R Z7622 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z281,(R (R (R Z4959 u48 48) u91 91) u112 112),Z281,Z281⟩,⟨(R u57 Z1248 57),Z5974,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2266 u42 42),(R (R Z7053 u74 74) u77 77),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357⟩,⟨⟨(R Z545 u91 91),(R Z5189 u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1500,Z6358,Z1500,Z1500⟩,⟨Z2658,Z7197,Z2658,Z2658⟩,Z3641⟩,⟨⟨(R u78 Z785 78),Z5407,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1724,Z6680,Z1724,Z1724⟩,⟨(R u53 Z2817 53),(R Z7386 u77 77),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3862⟩⟩,⟨⟨⟨Z88,(R (R Z4596 u48 48) u112 112),Z88,Z88⟩,⟨(R u24 Z1090 24),(R (R (R Z5789 u48 48) u109 109) u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z6917 u77 77),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7721,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z329,Z5042,Z329,Z329⟩,⟨Z1316,(R Z6112 u74 74),Z1316,Z1316⟩,⟨Z2413,(R Z7093 u74 74),Z2413,Z2413⟩,Z3418⟩,⟨⟨(R u68 Z590 68),Z5234,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z6446 u64 64),Z1553,Z1553⟩,⟨Z2690,Z7245,Z2690,Z2690⟩,Z3722⟩,⟨⟨Z887,(R (R (R Z5474 u48 48) u91 91) u112 112),Z887,Z887⟩,⟨Z1805,(R Z6738 u74 74),Z1805,Z1805⟩,⟨(R u57 Z2917 57),Z7435,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4659 u48 48) u112 112) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u24 Z1134 24),(R Z5831 u109 109),(R u24 Z1134 24),(R u24 Z1134 24)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6961,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3237,Z7757,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5090 u91 91) u102 102),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1365,Z6194,Z1365,Z1365⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7134 u74 74),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3491⟩,⟨⟨Z709,Z5302,Z709,Z709⟩,⟨Z1570,Z6537,Z1570,Z1570⟩,⟨(R u53 Z2731 53),Z7275,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3756⟩,⟨⟨Z940,(R (R Z5528 u102 102) u120 120),Z940,Z940⟩,⟨(R u53 Z1874 53),Z6786,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2943 121),Z7466,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4310,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 (R u4 Z987 4) 24),(R (R (R Z5656 u48 48) u102 102) u112 112),(R u24 (R u4 Z987 4) 24),(R u24 (R u4 Z987 4) 24)⟩,⟨Z1999,Z6864,Z1999,Z1999⟩,⟨(R u121 Z3026 121),(R Z7556 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4907,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u24 Z1186 24),(R (R Z5858 u120 120) u126 126),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2234,(R Z7036 u64 64),Z2234,Z2234⟩,⟨Z3319,(R Z7832 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z499,(R (R Z5168 u109 109) u120 120),Z499,Z499⟩,⟨Z1447,Z6309,Z1447,Z1447⟩,⟨(R Z2608 u122 122),(R Z7177 u77 77),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3593⟩,⟨⟨Z748,(R (R (R Z5390 u48 48) u109 109) u112 112),Z748,Z748⟩,⟨(R u32 (R u24 Z1623 24) 32),Z6622,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u53 Z2756 53),(R Z7330 u77 77),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4418,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R Z5730 u109 109) u126 126),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2024,(R Z6899 u74 74),Z2024,Z2024⟩,⟨Z3086,(R Z7696 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z302,Z4978,Z302,Z302⟩,⟨(R u121 Z1279 121),Z6018,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,(R (R Z7066 u74 74) u77 77),Z2278,Z2278⟩,Z3376⟩,⟨⟨(R u4 Z554 4),Z5199,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1505,Z6378,Z1505,Z1505⟩,⟨Z2663,Z7209,Z2663,Z2663⟩,Z3651⟩,⟨⟨(R u1 Z814 1),(R Z5414 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6712 u64 64),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u53 Z2821 53),(R Z7395 u77 77),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4613 u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,(R (R Z5799 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R (R Z6931 u64 64) u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z5057,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z6129 u74 74),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨Z2417,(R (R Z7106 u64 64) u74 74),Z2417,Z2417⟩,Z3425⟩,⟨⟨Z618,(R Z5266 u126 126),Z618,Z618⟩,⟨(R u32 Z1557 32),Z6502,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7251,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3727⟩,⟨⟨Z897,(R (R (R Z5486 u91 91) u109 109) u126 126),Z897,Z897⟩,⟨(R Z1815 u100 100),(R Z6743 u74 74),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2922 57),Z7442,(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4094 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4664 u48 48) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u24 Z1139 24),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u24 Z1139 24),(R u24 Z1139 24)⟩,⟨Z2194,Z6984,Z2194,Z2194⟩,⟨Z3246,(R Z7767 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z384 u88 88),(R Z5103 u102 102),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨(R u32 Z1395 32),Z6224,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3500⟩,⟨⟨Z713,(R Z5312 u126 126),Z713,Z713⟩,⟨Z1594,Z6546,Z1594,Z1594⟩,⟨(R u117 Z2737 117),(R Z7282 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3780⟩,⟨⟨Z944,(R (R Z5552 u48 48) u112 112),Z944,Z944⟩,⟨(R u53 Z1888 53),(R Z6792 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2948 57),(R Z7473 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4354 u91 91) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R (R (R Z5680 u48 48) u102 102) u109 109) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2004,Z6872,Z2004,Z2004⟩,⟨(R u121 Z3037 121),Z7582,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z225 u77 77),(R (R Z4930 u48 48) u112 112),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5866 u126 126),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2238,(R Z7042 u74 74),Z2238,Z2238⟩,⟨Z3331,(R Z7847 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z515,(R (R Z5173 u48 48) u112 112),Z515,Z515⟩,⟨Z1471,Z6326,Z1471,Z1471⟩,⟨Z2623,(R Z7185 u77 77),Z2623,Z2623⟩,Z3613⟩,⟨⟨(R Z752 u77 77),(R (R Z5397 u48 48) u112 112),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R u1 Z1666 1),Z6646,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2762 53),(R Z7353 u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3835⟩⟩,⟨⟨⟨Z35,(R (R Z4498 u102 102) u120 120),Z35,Z35⟩,⟨(R u117 Z1062 117),(R (R Z5735 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2028,Z6906,Z2028,Z2028⟩,⟨Z3096,Z7706,Z3096,Z3096⟩⟩,⟨⟨Z310,(R Z5010 u126 126),Z310,Z310⟩,⟨Z1299,Z6058,Z1299,Z1299⟩,⟨Z2310,(R Z7074 u74 74),Z2310,Z2310⟩,Z3384⟩,⟨⟨(R u4 Z561 4),Z5203,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1513 32),Z6406,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2668,Z7221,Z2668,Z2668⟩,Z3682⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z6722,Z1782,Z1782⟩,⟨(R u117 Z2845 117),Z7408,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4632 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1124 u88 88),(R Z5813 u120 120),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6938,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7740 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z5071 u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1343,(R Z6146 u74 74),Z1343,Z1343⟩,⟨(R Z2426 u48 48),(R Z7121 u74 74),(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3445⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5288 u109 109) u120 120),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1562 32),Z6522,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2718 u100 100) u120 120),Z7259,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,Z3733⟩,⟨⟨Z911,(R (R (R Z5491 u48 48) u91 91) u112 112),Z911,Z911⟩,⟨(R u4 Z1827 4),Z6753,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2929 57),Z7451,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4122⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4668 u48 48) u112 112) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1167,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1167,Z1167⟩,⟨Z2210,(R Z6991 u64 64),Z2210,Z2210⟩,⟨Z3258,(R Z7786 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u1 Z396 1),Z5114,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1403,(R Z6250 u77 77),Z1403,Z1403⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7155 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3521⟩,⟨⟨Z718,(R Z5332 u109 109),Z718,Z718⟩,⟨(R (R Z1601 u91 91) u96 96),Z6562,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),Z7290,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3789⟩,⟨⟨Z966,(R (R Z5562 u109 109) u120 120),Z966,Z966⟩,⟨Z1928,Z6831,Z1928,Z1928⟩,⟨(R u57 Z2955 57),Z7481,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R (R Z4225 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4393 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5690 u48 48) u102 102) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2009,(R Z6882 u64 64),Z2009,Z2009⟩,⟨Z3072,Z7599,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z256 78),(R Z4944 u109 109),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u24 Z1205 24),Z5903,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2242,(R Z7048 u74 74),Z2242,Z2242⟩,Z3351⟩,⟨⟨(R Z540 u91 91),(R (R Z5177 u48 48) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1496 u77 77),Z6344,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2645,Z7193,Z2645,Z2645⟩,Z3620⟩,⟨⟨Z758,(R (R (R Z5401 u48 48) u112 112) u126 126),Z758,Z758⟩,⟨(R u65 Z1700 65),Z6666,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2807 53),(R Z7368 u77 77),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4528 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5743 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2034,Z6911,Z2034,Z2034⟩,⟨(R Z3100 u122 122),Z7713,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨Z322,(R (R (R Z5038 u48 48) u112 112) u120 120),Z322,Z322⟩,⟨Z1310,Z6078,Z1310,Z1310⟩,⟨(R Z2320 u46 46),(R Z7080 u74 74),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3412⟩,⟨⟨(R u68 Z577 68),(R (R Z5218 u91 91) u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),Z6418,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2678,Z7238,Z2678,Z2678⟩,Z3691⟩,⟨⟨Z859,(R (R (R Z5457 u48 48) u91 91) u112 112),Z859,Z859⟩,⟨Z1790,(R Z6731 u74 74),Z1790,Z1790⟩,⟨(R u24 Z2878 24),Z7417,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4650 u48 48) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z1128 u88 88),(R (R (R Z5820 u48 48) u109 109) u112 112),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6944,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3232 u64 64),Z7749,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z5080 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1358,(R Z6164 u74 74),Z1358,Z1358⟩,⟨Z2447,(R Z7126 u74 74),Z2447,Z2447⟩,Z3471⟩,⟨⟨Z705,(R (R (R Z5294 u48 48) u112 112) u120 120),Z705,Z705⟩,⟨Z1566,(R Z6530 u64 64),Z1566,Z1566⟩,⟨(R u53 Z2725 53),Z7266,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3739⟩,⟨⟨Z917,(R (R (R Z5504 u91 91) u120 120) u126 126),Z917,Z917⟩,⟨(R u4 Z1834 4),Z6762,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2939 121),(R Z7460 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4148⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4694 u120 120),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1175,(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),Z1175,Z1175⟩,⟨Z2220,Z7003,Z2220,Z2220⟩,⟨Z3263,Z7803,Z3263,Z3263⟩⟩,⟨⟨(R u65 Z428 65),(R Z5135 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1435,(R Z6270 u77 77),Z1435,Z1435⟩,⟨Z2576,(R (R Z7162 u64 64) u74 74),Z2576,Z2576⟩,Z3566⟩,⟨⟨Z723,(R (R (R Z5356 u48 48) u102 102) u112 112),Z723,Z723⟩,⟨(R u32 (R u24 Z1608 24) 32),Z6570,(R u32 (R u24 Z1608 24) 32),(R u32 (R u24 Z1608 24) 32)⟩,⟨(R u117 Z2745 117),(R Z7298 u77 77),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3794⟩,⟨⟨Z970,(R (R (R Z5568 u48 48) u112 112) u120 120),Z970,Z970⟩,⟨(R Z1948 u46 46),Z6842,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3002 57),(R Z7488 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4286 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R u4 Z982 4) 24),(R (R Z5582 u120 120) u126 126),(R u24 (R u4 Z982 4) 24),(R u24 (R u4 Z982 4) 24)⟩,⟨Z1986,Z6857,Z1986,Z1986⟩,⟨(R u57 Z3013 57),(R Z7530 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4719 u120 120),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1180 u88 88),Z5854,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2225,(R Z7026 u64 64),Z2225,Z2225⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7822 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z5158 u48 48) u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1444 u91 91),Z6294,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2599,(R (R Z7171 u64 64) u74 74),Z2599,Z2599⟩,Z3586⟩,⟨⟨Z739,(R (R Z5383 u48 48) u112 112),Z739,Z739⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6606,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u117 Z2752 117),(R Z7305 u77 77),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4407 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),(R (R Z5718 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2021,(R Z6890 u74 74),Z2021,Z2021⟩,⟨Z3083,Z7688,Z3083,Z3083⟩⟩,⟨⟨Z290,(R (R Z4972 u48 48) u112 112),Z290,Z290⟩,⟨(R u121 Z1268 121),Z5989,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z7057 u74 74) u77 77),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3359⟩,⟨⟨Z546,Z5194,Z546,Z546⟩,⟨(R u32 Z1501 32),Z6361,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2659,Z7199,Z2659,Z2659⟩,Z3642⟩,⟨⟨(R u78 Z786 78),(R Z5408 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R Z1734 u42 42),Z6682,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2818 53),(R (R Z7387 u64 64) u77 77),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4606 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z5794 u109 109) u126 126),Z1093,Z1093⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6923 u77 77),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z330,Z5044,Z330,Z330⟩,⟨Z1319,(R Z6114 u74 74),Z1319,Z1319⟩,⟨Z2414,(R (R Z7094 u64 64) u74 74),Z2414,Z2414⟩,Z3420⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5251 u48 48) u102 102) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),Z6493,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2694,Z7246,Z2694,Z2694⟩,Z3724⟩,⟨⟨Z888,(R (R Z5479 u91 91) u126 126),Z888,Z888⟩,⟨Z1808,(R Z6740 u74 74),Z1808,Z1808⟩,⟨(R u57 Z2918 57),Z7436,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u24 Z1135 24),(R (R Z5834 u109 109) u120 120),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2189,Z6964,Z2189,Z2189⟩,⟨Z3243,(R Z7758 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5095 u48 48) u91 91) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1366,Z6198,Z1366,Z1366⟩,⟨(R Z2453 u109 109),(R Z7135 u74 74),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3493⟩,⟨⟨Z710,(R Z5305 u126 126),Z710,Z710⟩,⟨Z1571,Z6538,Z1571,Z1571⟩,⟨(R u53 Z2732 53),(R Z7277 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3763⟩,⟨⟨Z941,(R (R Z5530 u102 102) u126 126),Z941,Z941⟩,⟨(R u53 Z1877 53),Z6787,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2944 121),(R Z7467 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4311,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R u4 Z989 4) 24),(R (R Z5659 u102 102) u120 120),(R u24 (R u4 Z989 4) 24),(R u24 (R u4 Z989 4) 24)⟩,⟨Z2000,(R Z6868 u64 64),Z2000,Z2000⟩,⟨(R u121 Z3027 121),Z7559,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4909 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R Z5859 u120 120),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2235,(R (R Z7037 u74 74) u77 77),Z2235,Z2235⟩,⟨Z3321,(R Z7836 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z505,(R (R Z5170 u109 109) u126 126),Z505,Z505⟩,⟨Z1450,Z6310,Z1450,Z1450⟩,⟨(R Z2610 u122 122),(R Z7178 u77 77),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3594⟩,⟨⟨Z749,(R Z5391 u109 109),Z749,Z749⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6626 u64 64),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z7347 u77 77),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4486 u48 48) u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z5732 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2025,(R (R Z6900 u64 64) u74 74),Z2025,Z2025⟩,⟨Z3087,Z7699,Z3087,Z3087⟩⟩,⟨⟨Z303,(R (R (R Z4995 u48 48) u102 102) u112 112),Z303,Z303⟩,⟨(R u121 Z1280 121),(R Z6026 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),(R (R (R Z7067 u64 64) u74 74) u77 77),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3378⟩,⟨⟨(R u4 Z555 4),(R Z5200 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1507,Z6394,Z1507,Z1507⟩,⟨Z2665,Z7212,Z2665,Z2665⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R Z5415 u126 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z6715 u77 77),Z1765,Z1765⟩,⟨(R u53 Z2822 53),(R (R Z7396 u64 64) u77 77),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4617,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,(R (R (R Z5800 u48 48) u112 112) u126 126),Z1120,Z1120⟩,⟨(R u57 Z2100 57),Z6932,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7735,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z5065 u109 109),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z6130 u74 74),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2418,(R Z7118 u74 74),Z2418,Z2418⟩,Z3427⟩,⟨⟨Z619,(R (R Z5278 u48 48) u112 112),Z619,Z619⟩,⟨(R u32 Z1558 32),Z6506,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7254,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3729⟩,⟨⟨Z899,(R (R (R Z5488 u48 48) u91 91) u112 112),Z899,Z899⟩,⟨(R Z1816 u100 100),(R Z6746 u74 74),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z2926 57),(R Z7443 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4665 u48 48) u112 112) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R (R Z5840 u48 48) u112 112),Z1146,Z1146⟩,⟨Z2196,Z6986,Z2196,Z2196⟩,⟨Z3247,(R Z7768 u64 64),Z3247,Z3247⟩⟩,⟨⟨Z387,(R (R Z5108 u48 48) u112 112),Z387,Z387⟩,⟨Z1398,(R Z6230 u64 64),Z1398,Z1398⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7147 u74 74),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3501⟩,⟨⟨Z714,(R (R (R Z5320 u48 48) u91 91) u112 112),Z714,Z714⟩,⟨Z1595,Z6549,Z1595,Z1595⟩,⟨(R u117 Z2738 117),Z7284,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3784⟩,⟨⟨Z950,(R Z5555 u120 120),Z950,Z950⟩,⟨(R u117 Z1909 117),Z6800,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2950 57),Z7474,(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4194 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4355 u91 91) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2005,(R Z6873 u64 64),Z2005,Z2005⟩,⟨(R u121 Z3039 121),Z7586,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4933 u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u24 Z1198 24),(R Z5868 u126 126),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2239,(R Z7043 u74 74),Z2239,Z2239⟩,⟨Z3337,(R Z7852 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z517,(R (R (R Z5174 u48 48) u112 112) u120 120),Z517,Z517⟩,⟨Z1473,Z6328,Z1473,Z1473⟩,⟨Z2634,(R Z7186 u77 77),Z2634,Z2634⟩,Z3614⟩,⟨⟨(R Z753 u77 77),(R (R Z5398 u48 48) u112 112),(R Z753 u77 77),(R Z753 u77 77)⟩,⟨(R u65 Z1689 65),(R Z6650 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2763 53),(R Z7356 u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4499 u102 102) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2029,Z6908,Z2029,Z2029⟩,⟨Z3097,Z7710,Z3097,Z3097⟩⟩,⟨⟨Z315,(R (R Z5022 u48 48) u112 112),Z315,Z315⟩,⟨Z1300,Z6061,Z1300,Z1300⟩,⟨(R Z2316 u46 46),(R Z7075 u74 74),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3385⟩,⟨⟨(R u4 Z563 4),Z5207,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1515 32),Z6409,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2671,Z7224,Z2671,Z2671⟩,Z3683⟩,⟨⟨(R u65 Z845 65),(R (R Z5429 u91 91) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z6725,Z1787,Z1787⟩,⟨(R u117 Z2846 117),Z7409,(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4634 u109 109) u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1125 u88 88),(R (R (R Z5817 u48 48) u109 109) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6940,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7742,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u24 (R u4 Z346 4) 24),Z5072,(R u24 (R u4 Z346 4) 24),(R u24 (R u4 Z346 4) 24)⟩,⟨Z1346,(R Z6158 u74 74),Z1346,Z1346⟩,⟨Z2444,(R Z7122 u74 74),Z2444,Z2444⟩,Z3462⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z5290 u109 109) u126 126),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1563 32),Z6526,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2721 53),Z7262,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3735⟩,⟨⟨Z913,(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126),Z913,Z913⟩,⟨(R u4 Z1828 4),Z6754,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2936 121),(R Z7452 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4124⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4670 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1169,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1169,Z1169⟩,⟨Z2212,Z6995,Z2212,Z2212⟩,⟨Z3259,(R Z7795 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5130 u102 102) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1404,(R Z6253 u77 77),Z1404,Z1404⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7157 u64 64) u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨Z719,(R (R Z5333 u48 48) u112 112),Z719,Z719⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6565 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2742 117),(R Z7291 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3791⟩,⟨⟨(R Z967 u91 91),(R (R Z5564 u109 109) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,Z6833,Z1937,Z1937⟩,⟨Z2999,(R Z7482 u64 64),Z2999,Z2999⟩,(R (R Z4226 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4394 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1018 u88 88),(R (R (R (R Z5691 u48 48) u102 102) u112 112) u126 126),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2010,(R Z6883 u64 64),Z2010,Z2010⟩,⟨(R Z3073 u64 64),Z7603,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4945 u48 48) u112 112),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1235,Z5914,Z1235,Z1235⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z7050 u74 74),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3352⟩,⟨⟨Z541,(R Z5185 u126 126),Z541,Z541⟩,⟨(R Z1497 u77 77),(R Z6346 u64 64),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨Z2647,Z7194,Z2647,Z2647⟩,Z3632⟩,⟨⟨(R u32 Z764 32),(R (R Z5402 u48 48) u112 112),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1706,(R Z6669 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2808 53),(R (R Z7369 u64 64) u77 77),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4536,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,(R Z5745 u126 126),Z1076,Z1076⟩,⟨Z2042,Z6914,Z2042,Z2042⟩,⟨(R Z3101 u122 122),(R Z7717 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z323,(R (R Z5039 u48 48) u112 112),Z323,Z323⟩,⟨Z1311,(R Z6098 u64 64),Z1311,Z1311⟩,⟨Z2321,(R (R Z7081 u64 64) u74 74),Z2321,Z2321⟩,Z3413⟩,⟨⟨(R u68 Z580 68),(R Z5221 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1534 78),Z6422,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2683,Z7240,Z2683,Z2683⟩,Z3696⟩,⟨⟨Z864,(R (R Z5462 u91 91) u126 126),Z864,Z864⟩,⟨Z1791,(R Z6733 u74 74),Z1791,Z1791⟩,⟨(R Z2880 u64 64),Z7421,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4654 u48 48) u112 112),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1129,(R (R (R (R Z5821 u48 48) u109 109) u112 112) u126 126),Z1129,Z1129⟩,⟨(R u106 Z2164 106),(R Z6945 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3233 u64 64),(R Z7753 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u24 (R u4 Z353 4) 24),(R (R Z5081 u48 48) u112 112),(R u24 (R u4 Z353 4) 24),(R u24 (R u4 Z353 4) 24)⟩,⟨Z1362,(R (R Z6166 u64 64) u74 74),Z1362,Z1362⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R Z7127 u64 64) u74 74),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,Z3472⟩,⟨⟨Z706,(R (R Z5295 u48 48) u112 112),Z706,Z706⟩,⟨Z1567,(R Z6532 u64 64),Z1567,Z1567⟩,⟨(R u53 Z2726 53),Z7269,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3741⟩,⟨⟨Z922,(R (R Z5505 u91 91) u120 120),Z922,Z922⟩,⟨(R u4 Z1836 4),(R (R Z6778 u64 64) u77 77),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2940 121),Z7461,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4162 u48 48) u112 112)⟩⟩,⟨⟨⟨Z175,(R Z4696 u120 120),Z175,Z175⟩,⟨(R Z1176 u88 88),(R (R (R Z5849 u48 48) u112 112) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2221,Z7007,Z2221,Z2221⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),(R Z7816 u64 64),(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),(R (R Z5136 u102 102) u126 126),(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1436,(R Z6282 u77 77),Z1436,Z1436⟩,⟨Z2581,(R Z7164 u74 74),Z2581,Z2581⟩,Z3572⟩,⟨⟨Z728,(R Z5365 u109 109),Z728,Z728⟩,⟨(R u32 Z1609 32),Z6577,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u117 Z2747 117),(R Z7299 u77 77),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3795⟩,⟨⟨(R u4 Z973 4),(R (R Z5569 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1949 u46 46),Z6846,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3003 57),Z7516,(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4288 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z5583 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1995,(R Z6862 u64 64),Z1995,Z1995⟩,⟨(R u57 Z3014 57),(R Z7551 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4720 u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1181,(R Z5855 u126 126),Z1181,Z1181⟩,⟨Z2230,(R Z7030 u64 64),Z2230,Z2230⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R Z7826 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5164,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R Z1445 u91 91) u96 96),Z6298,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2602,(R (R Z7172 u64 64) u74 74),Z2602,Z2602⟩,Z3589⟩,⟨⟨Z740,(R Z5388 u126 126),Z740,Z740⟩,⟨(R u32 Z1618 32),Z6610,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2754 53),(R (R Z7306 u64 64) u77 77),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R Z5723 u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2022,(R Z6891 u74 74),Z2022,Z2022⟩,⟨Z3084,Z7691,Z3084,Z3084⟩⟩,⟨⟨Z296,(R Z4975 u120 120),Z296,Z296⟩,⟨(R u121 Z1270 121),Z5990,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2271 106),(R (R Z7058 u74 74) u77 77),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3373⟩,⟨⟨(R u4 Z548 4),(R Z5196 u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1502 32),Z6362,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2660,Z7200,Z2660,Z2660⟩,Z3644⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5410 u126 126),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1736 u42 42),(R Z6708 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2819 53),(R Z7390 u77 77),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4607 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R (R Z5796 u48 48) u112 112),Z1107,Z1107⟩,⟨(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R Z6925 u77 77),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2082 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7730,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z332,Z5048,Z332,Z332⟩,⟨Z1325,(R Z6118 u74 74),Z1325,Z1325⟩,⟨Z2415,(R Z7097 u74 74),Z2415,Z2415⟩,Z3422⟩,⟨⟨(R Z595 u74 74),(R (R Z5261 u48 48) u112 112),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u32 Z1555 32),Z6494,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2701,(R Z7247 u64 64),Z2701,Z2701⟩,Z3725⟩,⟨⟨Z890,(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),Z890,Z890⟩,⟨(R Z1813 u100 100),(R Z6741 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2920 57),Z7438,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4662 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u24 Z1136 24),(R (R Z5837 u109 109) u126 126),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2191,(R Z6970 u64 64),Z2191,Z2191⟩,⟨Z3244,Z7761,Z3244,Z3244⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5100 u91 91) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z6202,Z1367,Z1367⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7136 u64 64) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3495⟩,⟨⟨Z711,(R (R Z5308 u120 120) u126 126),Z711,Z711⟩,⟨Z1572,Z6541,Z1572,Z1572⟩,⟨(R u53 Z2735 53),Z7278,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3775⟩,⟨⟨Z942,(R (R Z5535 u48 48) u112 112),Z942,Z942⟩,⟨(R u53 Z1879 53),Z6788,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7469,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5673 u48 48) u102 102) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2001,Z6869,Z2001,Z2001⟩,⟨(R u121 Z3028 121),(R Z7560 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4914 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5860 u126 126),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2236,(R Z7038 u74 74),Z2236,Z2236⟩,⟨Z3323,(R Z7841 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z512,(R Z5171 u109 109),Z512,Z512⟩,⟨Z1469,Z6314,Z1469,Z1469⟩,⟨(R Z2611 u122 122),(R Z7179 u77 77),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3595⟩,⟨⟨Z750,(R (R Z5395 u109 109) u126 126),Z750,Z750⟩,⟨Z1659,(R Z6628 u64 64),Z1659,Z1659⟩,⟨(R u53 Z2759 53),(R Z7351 u77 77),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4488 u48 48) u102 102) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z5733 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2026,(R Z6901 u77 77),Z2026,Z2026⟩,⟨Z3088,Z7703,Z3088,Z3088⟩⟩,⟨⟨Z304,(R (R Z5000 u102 102) u126 126),Z304,Z304⟩,⟨(R Z1282 u91 91),(R Z6028 u64 64),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7068 u74 74),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3380⟩,⟨⟨(R u4 Z557 4),(R (R Z5201 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1509,(R Z6398 u64 64),Z1509,Z1509⟩,⟨Z2666,(R Z7214 u64 64),Z2666,Z2666⟩,Z3675⟩,⟨⟨(R u1 Z825 1),(R Z5417 u126 126),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1770,Z6716,Z1770,Z1770⟩,⟨(R u117 Z2843 117),(R (R Z7397 u64 64) u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4622 u48 48) u109 109) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,(R (R Z5801 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u57 Z2102 57),Z6935,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7736,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u24 (R u4 Z340 4) 24),(R (R Z5066 u48 48) u112 112),(R u24 (R u4 Z340 4) 24),(R u24 (R u4 Z340 4) 24)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z6138 u74 74),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨Z2420,(R Z7119 u74 74),Z2420,Z2420⟩,Z3430⟩,⟨⟨(R Z620 u14 14),(R Z5283 u126 126),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1559 32),Z6510,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R Z2716 u100 100),Z7255,(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3730⟩,⟨⟨Z903,(R (R (R Z5489 u48 48) u91 91) u112 112),Z903,Z903⟩,⟨(R u4 Z1822 4),(R (R Z6747 u64 64) u74 74),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2927 57),Z7444,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4107 u120 120)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4666 u48 48) u112 112) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R (R (R Z5841 u48 48) u112 112) u126 126),Z1155,Z1155⟩,⟨Z2198,Z6989,Z2198,Z2198⟩,⟨Z3256,(R Z7781 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),(R Z5111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1399 32),(R Z6232 u64 64),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7151 u64 64) u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3505⟩,⟨⟨Z716,(R (R Z5325 u91 91) u126 126),Z716,Z716⟩,⟨Z1599,Z6557,Z1599,Z1599⟩,⟨(R u117 Z2739 117),Z7285,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3786⟩,⟨⟨Z956,(R Z5557 u126 126),Z956,Z956⟩,⟨(R u117 Z1913 117),Z6816,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2951 57),Z7477,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4356 u91 91) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5687 u48 48) u102 102) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z6876,Z2007,Z2007⟩,⟨Z3052,Z7595,Z3052,Z3052⟩⟩,⟨⟨(R Z250 u14 14),(R Z4937 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5869 u120 120) u126 126),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2240,(R Z7046 u74 74),Z2240,Z2240⟩,Z3339⟩,⟨⟨Z526,(R (R Z5175 u48 48) u112 112),Z526,Z526⟩,⟨Z1474,Z6338,Z1474,Z1474⟩,⟨Z2635,(R (R Z7187 u64 64) u77 77),Z2635,Z2635⟩,Z3615⟩,⟨⟨(R Z754 u77 77),(R (R (R Z5399 u48 48) u112 112) u120 120),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1692 65),Z6654,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2786 117),(R (R Z7361 u64 64) u77 77),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4508 u102 102) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5737 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,Z6909,Z2030,Z2030⟩,⟨Z3098,(R Z7711 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z317,(R (R (R Z5029 u48 48) u109 109) u112 112),Z317,Z317⟩,⟨Z1302,Z6070,Z1302,Z1302⟩,⟨(R Z2318 u46 46),(R Z7076 u74 74),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3386⟩,⟨⟨(R u4 Z564 4),(R (R Z5214 u91 91) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1518,Z6410,Z1518,Z1518⟩,⟨Z2672,Z7225,Z2672,Z2672⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5447 u48 48) u91 91) u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z6728,Z1788,Z1788⟩,⟨(R u117 Z2847 117),(R Z7410 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4641 u109 109) u126 126),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1126 u88 88),(R (R (R Z5818 u48 48) u109 109) u112 112),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u121 Z2123 121),Z6941,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3183 u46 46),(R Z7747 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u4 Z347 4),Z5074,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1347,(R Z6160 u74 74),Z1347,Z1347⟩,⟨Z2445,(R Z7123 u74 74),Z2445,Z2445⟩,Z3469⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R Z5292 u48 48) u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1564,Z6528,Z1564,Z1564⟩,⟨(R u53 Z2722 53),Z7263,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3737⟩,⟨⟨Z914,(R (R (R Z5493 u48 48) u91 91) u112 112),Z914,Z914⟩,⟨(R u4 Z1831 4),Z6758,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2937 121),Z7455,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4143 u102 102)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4672 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1172,(R (R Z5846 u48 48) u112 112),Z1172,Z1172⟩,⟨Z2215,Z6999,Z2215,Z2215⟩,⟨Z3260,(R Z7796 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5131 u48 48) u102 102) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1407 32),(R Z6262 u77 77),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2560,(R Z7158 u74 74),Z2560,Z2560⟩,Z3550⟩,⟨⟨Z720,(R Z5338 u126 126),Z720,Z720⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6566 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2743 117),(R Z7292 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3792⟩,⟨⟨(R Z968 u91 91),(R (R Z5566 u48 48) u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1945 u46 46),Z6837,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3000 57),Z7486,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4227 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4395 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R Z5692 u48 48) u102 102) u112 112),Z1023,Z1023⟩,⟨Z2012,(R Z6884 u74 74),Z2012,Z2012⟩,⟨(R Z3074 u64 64),(R Z7604 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4946,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u57 Z1239 57),Z5923,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7051 u74 74),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3353⟩,⟨⟨(R Z543 u91 91),Z5186,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1498 u77 77),(R Z6348 u64 64),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2648,Z7195,Z2648,Z2648⟩,Z3633⟩,⟨⟨(R u32 Z766 32),Z5403,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1712,(R Z6670 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2809 53),(R (R Z7376 u64 64) u77 77),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4548 u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1087 24),(R Z5750 u126 126),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2055 u48 48),Z6915,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3102 u122 122),Z7718,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z327,(R (R (R Z5040 u48 48) u112 112) u126 126),Z327,Z327⟩,⟨Z1312,(R Z6100 u64 64),Z1312,Z1312⟩,⟨Z2401,(R Z7084 u74 74),Z2401,Z2401⟩,Z3415⟩,⟨⟨(R u68 Z581 68),(R (R Z5228 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1543 78),Z6438,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2684,Z7242,Z2684,Z2684⟩,Z3718⟩,⟨⟨Z882,(R Z5463 u91 91),Z882,Z882⟩,⟨Z1802,(R Z6734 u74 74),Z1802,Z1802⟩,⟨(R u57 Z2914 57),(R Z7422 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4656 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u24 Z1130 24),(R (R (R Z5822 u48 48) u109 109) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6954,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3234 u64 64),Z7754,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z5086 u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R (R Z6168 u64 64) u74 74),Z1363,Z1363⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z7128 u74 74),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,Z3488⟩,⟨⟨Z707,(R (R (R Z5296 u48 48) u112 112) u126 126),Z707,Z707⟩,⟨Z1568,Z6533,Z1568,Z1568⟩,⟨(R u53 Z2728 53),Z7270,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3753⟩,⟨⟨Z935,(R (R Z5506 u91 91) u126 126),Z935,Z935⟩,⟨(R u4 Z1837 4),Z6782,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 Z2941 121),Z7462,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4164 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4699,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z5850 u48 48) u112 112) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2222,(R Z7008 u64 64),Z2222,Z2222⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),(R Z7817 u64 64),(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z5141 u48 48) u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z6286 u77 77),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2582,(R Z7165 u74 74),Z2582,Z2582⟩,Z3574⟩,⟨⟨Z736,(R (R Z5366 u48 48) u112 112),Z736,Z736⟩,⟨(R u32 (R u24 Z1611 24) 32),Z6594,(R u32 (R u24 Z1611 24) 32),(R u32 (R u24 Z1611 24) 32)⟩,⟨(R u117 Z2748 117),(R Z7300 u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3797⟩,⟨⟨(R u24 (R u4 Z976 4) 24),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u24 (R u4 Z976 4) 24),(R u24 (R u4 Z976 4) 24)⟩,⟨Z1977,(R Z6847 u64 64),Z1977,Z1977⟩,⟨(R u57 Z3010 57),Z7520,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4238 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4303,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z986 4),(R Z5586 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1998,Z6863,Z1998,Z1998⟩,⟨(R u57 Z3015 57),Z7555,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z202 65),Z4727,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5856,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2233,(R Z7035 u64 64),Z2233,Z2233⟩,⟨Z3317,(R Z7831 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z493,(R (R (R Z5165 u48 48) u109 109) u112 112),Z493,Z493⟩,⟨(R Z1446 u96 96),Z6306,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2607 u122 122),(R Z7173 u77 77),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3591⟩,⟨⟨Z741,Z5389,Z741,Z741⟩,⟨(R u32 (R u24 Z1620 24) 32),Z6618,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u53 Z2755 53),(R (R Z7319 u64 64) u77 77),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4411,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z5725 u48 48) u109 109) u112 112),Z1044,Z1044⟩,⟨Z2023,(R Z6896 u74 74),Z2023,Z2023⟩,⟨Z3085,Z7695,Z3085,Z3085⟩⟩,⟨⟨Z301,(R Z4977 u126 126),Z301,Z301⟩,⟨(R u121 Z1271 121),Z5998,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2272 106),(R (R Z7062 u74 74) u77 77),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3375⟩,⟨⟨(R u4 Z551 4),Z5197,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1504 32),Z6370,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2661,(R Z7201 u64 64),Z2661,Z2661⟩,Z3647⟩,⟨⟨Z811,Z5411,Z811,Z811⟩,⟨(R u106 Z1746 106),(R Z6710 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2820 53),(R (R Z7391 u64 64) u77 77),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4608 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1108,Z1108⟩,⟨Z2083,(R Z6929 u77 77),Z2083,Z2083⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7731 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z334,(R Z5056 u126 126),Z334,Z334⟩,⟨(R Z1336 u122 122),(R Z6126 u74 74),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2416,(R Z7105 u74 74),Z2416,Z2416⟩,Z3424⟩,⟨⟨Z615,Z5263,Z615,Z615⟩,⟨(R u32 Z1556 32),Z6498,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2707,Z7248,Z2707,Z2707⟩,Z3726⟩,⟨⟨Z895,(R (R Z5483 u91 91) u109 109),Z895,Z895⟩,⟨(R Z1814 u100 100),(R Z6742 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2921 57),Z7441,(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4663 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u24 Z1137 24),(R (R Z5838 u48 48) u112 112),(R u24 Z1137 24),(R u24 Z1137 24)⟩,⟨Z2193,Z6982,Z2193,Z2193⟩,⟨Z3245,(R Z7762 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z378 68),(R Z5101 u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1394,Z6222,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7139 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3498⟩,⟨⟨Z712,(R Z5309 u120 120),Z712,Z712⟩,⟨Z1593,Z6545,Z1593,Z1593⟩,⟨(R u53 Z2736 53),Z7280,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3778⟩,⟨⟨Z943,(R Z5540 u126 126),Z943,Z943⟩,⟨(R u53 Z1885 53),Z6791,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2947 57),Z7472,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R (R Z5676 u102 102) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2003,Z6871,Z2003,Z2003⟩,⟨(R u121 Z3036 121),(R Z7566 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4919 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u24 Z1195 24),(R (R Z5864 u120 120) u126 126),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2237,(R Z7039 u74 74),Z2237,Z2237⟩,⟨Z3325,(R Z7842 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z514,(R (R Z5172 u48 48) u112 112),Z514,Z514⟩,⟨Z1470,Z6318,Z1470,Z1470⟩,⟨Z2613,(R Z7182 u77 77),Z2613,Z2613⟩,Z3596⟩,⟨⟨Z751,(R Z5396 u109 109),Z751,Z751⟩,⟨(R u1 Z1663 1),Z6630,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2761 53),(R (R Z7352 u64 64) u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4496 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2027,Z6902,Z2027,Z2027⟩,⟨Z3095,(R Z7704 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z306,(R (R Z5005 u48 48) u112 112),Z306,Z306⟩,⟨Z1288,Z6050,Z1288,Z1288⟩,⟨Z2308,(R Z7071 u74 74),Z2308,Z2308⟩,Z3382⟩,⟨⟨(R u4 Z560 4),Z5202,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1511 32),(R Z6400 u64 64),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2667,Z7220,Z2667,Z2667⟩,Z3680⟩,⟨⟨(R u65 Z840 65),(R (R Z5423 u91 91) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1773,Z6720,Z1773,Z1773⟩,⟨(R u117 Z2844 117),Z7405,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4624 u48 48) u109 109) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u88 88),Z5806,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6937,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3180 u64 64),Z7739,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z5070,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z6142 u74 74),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨Z2421,(R Z7120 u74 74),Z2421,Z2421⟩,Z3441⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1560 32),Z6512,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2717 u100 100) u120 120),(R Z7256 u64 64),(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,Z3732⟩,⟨⟨Z908,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z908,Z908⟩,⟨(R u4 Z1825 4),Z6749,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2928 57),Z7447,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4667 u48 48) u112 112) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1166,(R (R Z5842 u48 48) u112 112),Z1166,Z1166⟩,⟨Z2207,Z6990,Z2207,Z2207⟩,⟨Z3257,Z7785,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R Z5113 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1401 32),(R Z6242 u77 77),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7153 u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3506⟩,⟨⟨Z717,(R Z5326 u91 91),Z717,Z717⟩,⟨(R (R Z1600 u91 91) u96 96),Z6561,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2740 117),(R Z7286 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3787⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5559 u48 48) u109 109) u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1925,Z6829,Z1925,Z1925⟩,⟨(R u57 Z2953 57),(R Z7478 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4359 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5689 u48 48) u102 102) u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2008,(R Z6877 u64 64),Z2008,Z2008⟩,⟨Z3068,(R Z7596 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R Z254 u14 14),Z4943,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5870 u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2241,(R Z7047 u74 74),Z2241,Z2241⟩,Z3341⟩,⟨⟨Z532,(R (R (R Z5176 u48 48) u112 112) u126 126),Z532,Z532⟩,⟨Z1495,Z6342,Z1495,Z1495⟩,⟨Z2639,Z7191,Z2639,Z2639⟩,Z3619⟩,⟨⟨(R Z757 u77 77),(R (R Z5400 u48 48) u112 112),(R Z757 u77 77),(R Z757 u77 77)⟩,⟨(R u65 Z1698 65),Z6662,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R Z7364 u77 77),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4526 u48 48) u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5741 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2033,Z6910,Z2033,Z2033⟩,⟨(R Z3099 u122 122),Z7712,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z321,(R (R Z5034 u109 109) u126 126),Z321,Z321⟩,⟨Z1305,Z6074,Z1305,Z1305⟩,⟨(R Z2319 u46 46),(R Z7077 u74 74),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3390⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1531,Z6414,Z1531,Z1531⟩,⟨Z2677,(R Z7226 u64 64),Z2677,Z2677⟩,Z3686⟩,⟨⟨(R u65 Z851 65),(R (R Z5456 u91 91) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z6730 u64 64),Z1789,Z1789⟩,⟨(R u117 Z2848 117),Z7412,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4643 u109 109) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1127,(R (R (R (R Z5819 u48 48) u109 109) u112 112) u120 120),Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6943,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3211,Z7748,Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u4 Z351 4) 24),(R Z5076 u102 102),(R u24 (R u4 Z351 4) 24),(R u24 (R u4 Z351 4) 24)⟩,⟨Z1349,(R Z6162 u74 74),Z1349,Z1349⟩,⟨Z2446,(R Z7125 u74 74),Z2446,Z2446⟩,Z3470⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),(R (R Z5293 u48 48) u112 112),(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1565,(R Z6529 u64 64),Z1565,Z1565⟩,⟨(R u53 Z2724 53),(R Z7264 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3738⟩,⟨⟨Z915,(R (R Z5495 u91 91) u120 120),Z915,Z915⟩,⟨(R u4 Z1833 4),Z6761,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2938 121),Z7459,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4144 u102 102)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4679 u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1174,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1174,Z1174⟩,⟨Z2216,(R Z7000 u64 64),Z2216,Z2216⟩,⟨Z3261,Z7801,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5134 u102 102) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1418,(R Z6266 u77 77),Z1418,Z1418⟩,⟨Z2575,(R Z7161 u74 74),Z2575,Z2575⟩,Z3563⟩,⟨⟨Z722,Z5339,Z722,Z722⟩,⟨(R Z1605 u91 91),(R Z6568 u64 64),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u117 Z2744 117),(R Z7296 u77 77),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3793⟩,⟨⟨(R Z969 u91 91),(R (R Z5567 u48 48) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1947,(R Z6838 u64 64),Z1947,Z1947⟩,⟨(R u57 Z3001 57),(R Z7487 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4396 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),(R (R Z5696 u102 102) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2016,(R (R Z6885 u74 74) u77 77),Z2016,Z2016⟩,⟨(R Z3075 u64 64),(R Z7617 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z277 u102 102),(R Z4950 u126 126),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u57 Z1242 57),Z5970,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2265 u42 42) u48 48),(R (R Z7052 u64 64) u74 74),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,Z3355⟩,⟨⟨(R Z544 u91 91),(R (R Z5188 u120 120) u126 126),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1499 u77 77),Z6350,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2649,Z7196,Z2649,Z2649⟩,Z3635⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z5404 u120 120),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1718,(R Z6672 u64 64),Z1718,Z1718⟩,⟨(R u53 Z2810 53),(R Z7383 u77 77),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4594 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1088 24),(R Z5752 u126 126),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R Z6916 u64 64),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u112 112) u120 120)⟩,⟨(R Z3104 u122 122),Z7720,(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z328,(R (R Z5041 u48 48) u112 112),Z328,Z328⟩,⟨Z1315,(R Z6110 u74 74),Z1315,Z1315⟩,⟨Z2412,(R Z7089 u74 74),Z2412,Z2412⟩,Z3417⟩,⟨⟨(R u68 Z589 68),(R Z5231 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6442,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2689,Z7243,Z2689,Z2689⟩,Z3719⟩,⟨⟨Z885,(R (R Z5473 u91 91) u109 109),Z885,Z885⟩,⟨Z1803,(R Z6737 u74 74),Z1803,Z1803⟩,⟨(R u57 Z2916 57),Z7434,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u24 Z1132 24),(R (R Z5830 u109 109) u126 126),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z6958 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R Z3235 u64 64),Z7756,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z5087,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1364,Z6193,Z1364,Z1364⟩,⟨(R (R Z2450 u109 109) u112 112),(R Z7131 u74 74),(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,Z3489⟩,⟨⟨Z708,(R (R Z5297 u48 48) u112 112),Z708,Z708⟩,⟨Z1569,Z6534,Z1569,Z1569⟩,⟨(R u53 Z2729 53),Z7272,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3754⟩,⟨⟨Z938,(R (R (R Z5525 u48 48) u102 102) u112 112),Z938,Z938⟩,⟨(R u4 Z1838 4),Z6785,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z2942 121),Z7465,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4714 u120 120) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1178 u88 88),(R (R Z5851 u48 48) u112 112),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2223,(R Z7015 u64 64),Z2223,Z2223⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7818,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5145,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z6290 u64 64) u77 77),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2585,(R (R Z7166 u64 64) u74 74),Z2585,Z2585⟩,Z3575⟩,⟨⟨Z737,(R Z5371 u126 126),Z737,Z737⟩,⟨(R u32 Z1612 32),Z6596,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2749 117),(R Z7301 u77 77),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3801⟩,⟨⟨(R u4 Z978 4),(R (R Z5571 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1982,Z6850,Z1982,Z1982⟩,⟨(R u57 Z3011 57),Z7525,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4239 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24431 ok24431)
