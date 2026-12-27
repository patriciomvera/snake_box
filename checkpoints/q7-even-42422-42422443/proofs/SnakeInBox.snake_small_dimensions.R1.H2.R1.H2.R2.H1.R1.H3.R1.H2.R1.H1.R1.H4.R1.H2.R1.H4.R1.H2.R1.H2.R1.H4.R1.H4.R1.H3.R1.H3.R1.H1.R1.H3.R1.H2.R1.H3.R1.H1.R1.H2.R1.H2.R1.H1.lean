import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s27123 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263507845178) (lf 90117) (lf 90117)) (node (lf 3825606697) (lf 9371954907919625748556) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 17181671523) (lf 52232104501263) (lf 52232104501263)) (node (lf 13872496543863466033208) (lf 17180639294) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 9597722763) (lf 139646903238776) (lf 9597722763) (lf 9597722763)) (node (lf 1450157) (lf 139653412798566) (lf 1450157) (lf 1450157)) (node (lf 121510733373595) (lf 140750105968652) (lf 121510733373595) (lf 121510733373595)) (lf 3244303)) (node (node (lf 14161207443) (lf 126451891093532) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 124807187431444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074085041039229092) (lf 990906277163565076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260741)) (node (node (lf 1279039888305635340) (lf 9371972909123995729972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4899528773) (lf 140752723427366) (lf 4899528773) (lf 4899528773)) (node (lf 7449927759) (lf 972880884611612708) (lf 7449927759) (lf 7449927759)) (lf 3375481))) (node (node (node (lf 1335443) (lf 1026933973798649934) (lf 1335443) (lf 1335443)) (node (lf 3020251147) (lf 125358150811726) (lf 3020251147) (lf 3020251147)) (node (lf 123709085573325) (lf 7674512144379207122956) (lf 123709085573325) (lf 123709085573325)) (node (lf 1711436586065756268) (lf 140751447769168) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000834017453136398098436) (lf 12482723868) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824099) (lf 1144037459111116896) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034767) (lf 1153040261258608652) (lf 53332690034767) (lf 53332690034767)) (lf 3244315)) (node (node (lf 1237015) (lf 113261241024556) (lf 1237015) (lf 1237015)) (node (lf 138551150198956) (lf 1022435872735952918) (lf 138551150198956) (lf 138551150198956)) (node (lf 57731273498665) (lf 990883187821690906) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 6509830173) (lf 12482936890) (lf 6509830173) (lf 6509830173)) (node (lf 15638012101) (lf 1022424879901212728) (lf 15638012101) (lf 15638012101)) (node (lf 958547) (lf 120958090723376) (lf 958547) (lf 958547)) (lf 3408255))) (node (node (node (lf 1171591) (lf 15033171973) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292772) (lf 16912449620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1153003977374351372) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902529086)) (node (node (lf 13892706443) (lf 981897974504865820) (lf 13892706443) (lf 13892706443)) (node (lf 103915996881045) (lf 1022418279878557708) (lf 103915996881045) (lf 103915996881045)) (node (lf 141302345474265) (lf 1153029266276384782) (lf 141302345474265) (lf 141302345474265)) (lf 3162407)) (node (node (lf 5972959257) (lf 9298140892434703007788) (lf 5972959257) (lf 5972959257)) (node (lf 14161584323) (lf 140752723329050) (lf 14161584323) (lf 14161584323)) (node (lf 909411) (lf 990888685782564896) (lf 909411) (lf 909411)) (lf 3277151)) (node (node (lf 55528357437477) (lf 1008908579166224442) (lf 55528357437477) (lf 55528357437477)) (node (lf 14698504387) (lf 17181728956) (lf 14698504387) (lf 14698504387)) (node (lf 2056419) (lf 101161378496568) (lf 2056419) (lf 2056419)) (lf 138547391594524))) (node (node (node (lf 1253509) (lf 1026940570734198874) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 125358956118106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12691792317210304249880) (lf 792710506539778060) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3416479)) (node (node (lf 14026940559) (lf 983068) (lf 14026940559) (lf 14026940559)) (node (lf 1107986675349635222) (lf 1022413881966198798) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 811043) (lf 6789194534027151147028) (lf 811043) (lf 811043)) (lf 3277113)) (node (node (lf 50031738707979) (lf 927840484922605620) (lf 50031738707979) (lf 50031738707979)) (node (lf 1026930679425286276) (lf 140754333990944) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693645) (lf 7969876233336327274528) (lf 7315693645) (lf 7315693645)) (lf 3424615)) (node (node (lf 1368103) (lf 1035940071327039564) (lf 1368103) (lf 1368103)) (node (lf 130306960662733) (lf 124809335324742) (lf 130306960662733) (lf 130306960662733)) (node (lf 7852433461) (lf 114361826525264) (lf 7852433461) (lf 7852433461)) (lf 918833288956182580)))) (node (node (node (node (lf 548875) (lf 13691314252) (lf 548875) (lf 548875)) (node (lf 11879653543) (lf 9298194953222417596492) (lf 11879653543) (lf 11879653543)) (node (lf 114363102478534) (lf 17181728862) (lf 114363102478534) (lf 114363102478534)) (node (lf 1040507) (lf 120959433162820) (lf 1040507) (lf 1040507))) (node (node (lf 10403045515) (lf 981879282806915100) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 8412724223781565628506) (lf 11879686289) (lf 11879686289)) (node (lf 9224362949183415074970) (lf 120955674804236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 46732801122323) (lf 1144052852273938460) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126003273486450858) (lf 1022435872601735188) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 65427989127207) (lf 140752253517844) (lf 65427989127207) (lf 65427989127207)) (lf 3211591)) (node (node (lf 10805797007) (lf 7600977394952135344186) (lf 10805797007) (lf 10805797007)) (node (lf 5436416069) (lf 1022424879364341808) (lf 5436416069) (lf 5436416069)) (node (lf 17248919761) (lf 990899681167441956) (lf 17248919761) (lf 17248919761)) (lf 3506553))) (node (node (node (lf 106501) (lf 1089620) (lf 106501) (lf 106501)) (node (lf 1417387) (lf 139651802185806) (lf 1417387) (lf 1417387)) (node (lf 14027448465) (lf 8559955859918876213260) (lf 14027448465) (lf 14027448465)) (node (lf 139104664527037) (lf 1153049062452035672) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7527046280383705464964) (lf 1135009369000722460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339638464533) (lf 9372081021903331885156) (lf 31339638464533) (lf 31339638464533)) (node (lf 1576312652513886286) (lf 1153049057351761932) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3490077)) (node (node (lf 152833659912198) (lf 94566053740588) (lf 152833659912198) (lf 152833659912198)) (node (lf 4228325409) (lf 1022405086678351898) (lf 4228325409) (lf 4228325409)) (node (lf 66527500738601) (lf 120958896783386) (lf 66527500738601) (lf 66527500738601)) (lf 3178841)) (node (node (lf 15100813465) (lf 1144016568389894202) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 124809335210040) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1153030368069730352) (lf 974899) (lf 974899)) (lf 3539327))) (node (node (node (lf 139271) (lf 15301927012) (lf 139271) (lf 139271)) (node (lf 103915728511147) (lf 1144034160575987796) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933972369429) (lf 6493992581253686394892) (lf 48933972369429) (lf 48933972369429)) (lf 140754603163894)) (node (node (lf 2214731791) (lf 113257751363612) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759956) (lf 1022425976460066828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 141302345474209) (lf 1153035863346249742) (lf 141302345474209) (lf 141302345474209)) (lf 3162411)) (node (node (lf 12416393367) (lf 9371972904725949218860) (lf 12416393367) (lf 12416393367)) (node (lf 8338874188302428700867) (lf 1022418281220735008) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 828750298675085344) (lf 811051) (lf 811051)) (lf 3440993)) (node (node (lf 88255274378863047984037892) (lf 9298194943326812946490) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 15235514430) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 140752253812792) (lf 1728691) (lf 1728691)) (lf 837764097616855084))) (node (node (node (lf 1384593) (lf 1026943869269082208) (lf 1384593) (lf 1384593)) (node (lf 11879669927) (lf 139652607492186) (lf 11879669927) (lf 11879669927)) (node (lf 123159866572952) (lf 7969822179145682452492) (lf 123159866572952) (lf 123159866572952)) (lf 3383707)) (node (node (lf 11879587985) (lf 1026940568519524380) (lf 11879587985) (lf 11879587985)) (node (lf 3825639449) (lf 1022431474152505358) (lf 3825639449) (lf 3825639449)) (node (lf 1859747) (lf 1153022669609173012) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 14698111123) (lf 119858847760436) (lf 14698111123) (lf 14698111123)) (node (lf 56630151028807) (lf 124807187562532) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315497005) (lf 7969930276531855818784) (lf 7315497005) (lf 7315497005)) (lf 3359083)) (node (node (lf 1384615) (lf 119860458373196) (lf 1384615) (lf 1384615)) (node (lf 130306960629901) (lf 1022435876628267088) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023543) (lf 140751985410136) (lf 2023543) (lf 2023543)) (lf 12080701492)))) (node (node (node (node (lf 1204357) (lf 112159112495180) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 981897974504915022) (lf 12416524453) (lf 12416524453)) (node (lf 113813011087502) (lf 7674485122781442850828) (lf 113813011087502) (lf 113813011087502)) (node (lf 2089211) (lf 1153035867104346182) (lf 2089211) (lf 2089211))) (node (node (lf 1155085) (lf 12080021532) (lf 1155085) (lf 1155085)) (node (lf 3959840787) (lf 9298194960918998990938) (lf 3959840787) (lf 3959840787)) (node (lf 139103053766861) (lf 882782499087351820) (lf 139103053766861) (lf 139103053766861)) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 8043618180232095678508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126002723126591642) (lf 140752723279892) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 108203214755541699262988326) (lf 990879889018322966) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375437)) (node (node (lf 87971266216078) (lf 9298077849736501100602) (lf 87971266216078) (lf 87971266216078)) (node (lf 7047094345) (lf 124809335144496) (lf 7047094345) (lf 7047094345)) (node (lf 15638077617) (lf 1153018272770555942) (lf 15638077617) (lf 15638077617)) (lf 3391869))) (node (node (node (lf 1155205) (lf 126452763508820) (lf 1155205) (lf 1155205)) (node (lf 1400995) (lf 1035941172046774350) (lf 1400995) (lf 1400995)) (node (lf 15101206729) (lf 6789077436038792790028) (lf 15101206729) (lf 15101206729)) (lf 9445872513900345131196)) (node (node (lf 1215980696489771014) (lf 13690830876) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11363716797751741415444) (lf 1022395190134030348) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 53332690018337) (lf 7674566188674247294990) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 1677910037) (lf 123156845821996) (lf 1677910037) (lf 1677910037)) (node (lf 175926021652512) (lf 124807187480602) (lf 175926021652512) (lf 175926021652512)) (node (lf 15638257833) (lf 1153029267081691162) (lf 15638257833) (lf 15638257833)) (lf 3342681)) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 6107521035) (lf 124807724630084) (lf 6107521035) (lf 6107521035)) (node (lf 2023669) (lf 120958090985520) (lf 2023669) (lf 2023669)) (lf 98965106622492))) (node (node (node (lf 335897) (lf 1089656) (lf 335897) (lf 335897)) (node (lf 103915728511141) (lf 1144037459110920276) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486623764) (lf 1153011673955860492) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 141304359002337)) (node (node (lf 3288473613) (lf 123151745450012) (lf 3288473613) (lf 3288473613)) (node (lf 12416508055) (lf 124803965763596) (lf 12416508055) (lf 12416508055)) (node (lf 141302345375905) (lf 1153049057485979662) (lf 141302345375905) (lf 141302345375905)) (lf 3522861)) (node (node (lf 14563877013) (lf 1144008871808794668) (lf 14563877013) (lf 14563877013)) (node (lf 55531042086981) (lf 1022425977802244128) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 972880884343177248) (lf 1941707) (lf 1941707)) (lf 3375461)) (node (node (lf 125906229436579) (lf 113263388508236) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 1022431477776384068) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121131109) (lf 12617236542) (lf 8121131109) (lf 8121131109)) (lf 11543814188))) (node (node (node (lf 1646761) (lf 125352379449351) (lf 1646761) (lf 1646761)) (node (lf 96768433111182) (lf 138553498501216) (lf 96768433111182) (lf 96768433111182)) (node (lf 123159866572952) (lf 1153022669072302092) (lf 123159866572952) (lf 123159866572952)) (lf 3260681)) (node (node (lf 1543675923) (lf 1144034160575987740) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289616048152) (lf 140752723230734) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280644) (lf 120958896734228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3350935)) (node (node (lf 120409073868947) (lf 12080578612) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106405347334) (lf 124809335046180) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941677) (lf 1153040262600785952) (lf 1941677) (lf 1941677)) (lf 3539307)) (node (node (lf 1892519) (lf 13691191372) (lf 1892519) (lf 1892519)) (node (lf 8707854109071898132620) (lf 140752723771472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2089207) (lf 140753059151976) (lf 2089207) (lf 2089207)) (lf 98964972961844)))) (node (node (node (node (lf 1597575) (lf 13825515598) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1135020364117213262) (lf 15637881001) (lf 15637881001)) (node (lf 101553310987325458780586000) (lf 6789068428839538032652) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1711436586065756268) (lf 990910679236673616) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 42334217707533) (lf 1035926877187244060) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 8486529217773582450784) (lf 12148170899) (lf 12148170899)) (node (lf 138553499295962) (lf 1153035863212032012) (lf 138553499295962) (lf 138553499295962)) (lf 3293463)) (node (node (lf 83572884127876) (lf 8043699245025388494892) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100905971885) (lf 124807187447830) (lf 139100905971885) (lf 139100905971885)) (node (lf 1108013067185963174) (lf 120956345892886) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3178833)) (node (node (lf 10335993998) (lf 8043708259921224646714) (lf 10335993998) (lf 10335993998)) (node (lf 14564270279) (lf 140752723509296) (lf 14564270279) (lf 14564270279)) (node (lf 129757943038128) (lf 828759094768107568) (lf 129757943038128) (lf 129757943038128)) (lf 3506557))) (node (node (node (lf 122887) (lf 14630469637) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 15033172052) (lf 12550758539) (lf 12550758539)) (node (lf 6107603027) (lf 7969669056758351577100) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 13892722831) (lf 112158239719452) (lf 13892722831) (lf 13892722831)) (node (lf 134702859493557) (lf 1022405085738827788) (lf 134702859493557) (lf 134702859493557)) (node (lf 1585320401457315872) (lf 1153018271159943182) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424547)) (node (node (lf 2214797333) (lf 139649520484396) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 1022435873004388378) (lf 5033746499) (lf 5033746499)) (node (lf 909421) (lf 120956614590490) (lf 909421) (lf 909421)) (lf 3473755)) (node (node (lf 12013838499) (lf 8412697184591615311930) (lf 12013838499) (lf 12013838499)) (node (lf 13758980235) (lf 15235514556) (lf 13758980235) (lf 13758980235)) (node (lf 2007219) (lf 972880885953790008) (lf 2007219) (lf 2007219)) (lf 1105948))) (node (node (node (lf 1253511) (lf 17046683653) (lf 1253511) (lf 1253511)) (node (lf 130304812916909) (lf 1144040757645852756) (lf 130304812916909) (lf 130304812916909)) (node (lf 53332287332425) (lf 7231916387398939181068) (lf 53332287332425) (lf 53332287332425)) (lf 3162371)) (node (node (lf 5436219409) (lf 14630469660) (lf 5436219409) (lf 5436219409)) (node (lf 16577257623) (lf 1022398488803180558) (lf 16577257623) (lf 16577257623)) (node (lf 1153045214162190496) (lf 6789140490831622602772) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3473717)) (node (node (lf 7969822190145161576596) (lf 112162266251316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125907840311491) (lf 138003474546720) (lf 125907840311491) (lf 125907840311491)) (node (lf 2056395) (lf 120957016981536) (lf 2056395) (lf 2056395)) (lf 3506533)) (node (node (lf 8412490009117514285188) (lf 9371873843126332932172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1044959921273897028) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566549) (lf 140750643232836) (lf 8389566549) (lf 8389566549)) (lf 94566926450732))) (node (node (node (lf 1812045835) (lf 126452763656294) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 936852085981970444) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244301)) (node (node (lf 10403094675) (lf 1135030259721961500) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1022405086275698708) (lf 1531963) (lf 1531963)) (node (lf 134705812644005) (lf 7969876226739257507860) (lf 134705812644005) (lf 134705812644005)) (lf 3522881)) (node (node (lf 18143888236557) (lf 9371927873127721943092) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035937878814244998) (lf 1022425978204897318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484301) (lf 1153018272636338212) (lf 16980484301) (lf 16980484301)) (lf 3424627)) (node (node (lf 7046766631) (lf 8412697194487219961932) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 140752723837016) (lf 52232238784583) (lf 52232238784583)) (node (lf 66528440164409) (lf 118753564753982) (lf 66528440164409) (lf 66528440164409)) (lf 102263507550266))))) (node (node (node (node (node (lf 90119) (lf 1135009369605242938) (lf 90119) (lf 90119)) (node (lf 7046832169) (lf 1026932873280389196) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 17181728988) (lf 114912858300559) (lf 114912858300559)) (node (lf 13872496543862660726840) (lf 7969885260326791331908) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403029131) (lf 1144052852743716988) (lf 10403029131) (lf 10403029131)) (node (lf 1450153) (lf 16912449656) (lf 1450153) (lf 1450153)) (node (lf 1126020867820241098) (lf 882782497342472204) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3260687)) (node (node (lf 14161240211) (lf 1144040757645852700) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1022424877485293588) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8707908163813707907236) (lf 990910675210141716) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293509)) (node (node (lf 1279038238836817932) (lf 9371981916323250487348) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5436416071) (lf 1022418282294476848) (lf 5436416071) (lf 5436416071)) (node (lf 8523735119) (lf 120958896865316) (lf 8523735119) (lf 8523735119)) (lf 3408249))) (node (node (node (lf 1597587) (lf 113258624122958) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 126457662455886) (lf 3959775267) (lf 3959775267)) (node (lf 14027448525) (lf 7969660049559096819724) (lf 14027448525) (lf 14027448525)) (node (lf 208915598835820) (lf 120960775340120) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 112711552835723) (lf 981886979388424220) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550824083) (lf 9372081019704308629600) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 120955675066380) (lf 69825498701915) (lf 69825498701915)) (lf 3277083)) (node (node (lf 1252013892092182534) (lf 8412643133699505373228) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 138551150149804) (lf 124809334931478) (lf 138551150149804) (lf 138551150149804)) (node (lf 66527500755017) (lf 990888685379911706) (lf 66527500755017) (lf 66527500755017)) (lf 3424597)) (node (node (lf 6509830169) (lf 981886979388637242) (lf 6509830169) (lf 6509830169)) (node (lf 14564335817) (lf 1022425979412856888) (lf 14564335817) (lf 14564335817)) (node (lf 958515) (lf 96763331985456) (lf 958515) (lf 958515)) (lf 3441023))) (node (node (node (lf 1237127) (lf 15033475168) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292748) (lf 17046683732) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698569875) (lf 990876589812301836) (lf 14698569875) (lf 14698569875)) (lf 14093884496544902398014)) (node (node (lf 1695887) (lf 1008919572671741980) (lf 1695887) (lf 1695887)) (node (lf 134702322458773) (lf 124807187365900) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709890961569) (lf 990900779202691086) (lf 123709890961569) (lf 123709890961569)) (lf 3211559)) (node (node (lf 5973155865) (lf 9371927868729675431980) (lf 5973155865) (lf 5973155865)) (node (lf 13624729795) (lf 1022407286104293408) (lf 13624729795) (lf 13624729795)) (node (lf 909387) (lf 792721501656055840) (lf 909387) (lf 909387)) (lf 3318163)) (node (node (lf 55528894308389) (lf 9298167921729048674362) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504331) (lf 17181925564) (lf 14698504331) (lf 14698504331)) (node (lf 2056403) (lf 140749836894264) (lf 2056403) (lf 2056403)) (lf 139646432673797))) (node (node (node (lf 1384581) (lf 1026940570868416602) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 126458467762266) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12691900403601361141784) (lf 1153018271025725452) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3449251)) (node (node (lf 10805715085) (lf 16912449564) (lf 10805715085) (lf 10805715085)) (node (lf 135252279607446) (lf 124807187382286) (lf 135252279607446) (lf 135252279607446)) (node (lf 1876195) (lf 990888684977258516) (lf 1876195) (lf 1876195)) (lf 3309881)) (node (node (lf 10404224881745549475850) (lf 113261777895476) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1026932878448541828) (lf 1022408385884373028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693613) (lf 990899680899006496) (lf 7315693613) (lf 7315693613)) (lf 3457383)) (node (node (lf 1324080283297005574) (lf 112158239785036) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 121510062301325) (lf 124807858077766) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980549861) (lf 140751448539216) (lf 16980549861) (lf 16980549861)) (lf 98964972666932)))) (node (node (node (node (lf 286739) (lf 1008918475643289676) (lf 286739) (lf 286739)) (node (lf 12416524455) (lf 9371981929517390020684) (lf 12416524455) (lf 12416524455)) (node (lf 936862535504150670) (lf 17181925470) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1007707) (lf 140752253911108) (lf 1007707) (lf 1007707))) (node (node (lf 11476885643) (lf 1008900880973791260) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9371954915616207143002) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 140746884104204) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227925)) (node (node (lf 29139004497941) (lf 98967589650476) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126003273486450842) (lf 124809334915092) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 57731273252903) (lf 140747421237268) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 10805764239) (lf 112162668904506) (lf 10805764239) (lf 10805764239)) (node (lf 5973286981) (lf 1022425978875985968) (lf 5973286981) (lf 5973286981)) (node (lf 15906513073) (lf 990910676283883556) (lf 15906513073) (lf 15906513073)) (lf 3187075))) (node (node (node (lf 172037) (lf 1106004) (lf 172037) (lf 172037)) (node (lf 11611234467) (lf 8412697195586731589710) (lf 11611234467) (lf 11611234467)) (node (lf 14027432137) (lf 1153002877862707212) (lf 14027432137) (lf 14027432137)) (node (lf 139104664395965) (lf 17181671518) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 918828891447050372) (lf 1144016568389681180) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716797751741530148) (lf 1144040757646000230) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1576329145255452750) (lf 7969660050658608447502) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3522845)) (node (node (lf 1253527) (lf 1135001672419541036) (lf 1253527) (lf 1253527)) (node (lf 4228259873) (lf 1022407285701640218) (lf 4228259873) (lf 4228259873)) (node (lf 13282128667113555558440) (lf 140750106083354) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211609)) (node (node (lf 15100813457) (lf 119859250413626) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 1044959920468590648) (lf 5302231115) (lf 5302231115)) (node (lf 811059) (lf 1153035865627951152) (lf 811059) (lf 811059)) (lf 94566925828124))) (node (node (node (lf 204817) (lf 15436128358) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1026943867054456916) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7674584201973245181964) (lf 48933972254741) (lf 48933972254741)) (lf 17181958394)) (node (node (lf 3288473615) (lf 1135020364117164060) (lf 3288473615) (lf 3288473615)) (node (lf 9002839869819446395028) (lf 1022431474018287628) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 141302345441489) (lf 1153040261392826382) (lf 141302345441489) (lf 141302345441489)) (lf 3375405)) (node (node (lf 14563877015) (lf 1035922480349102124) (lf 14563877015) (lf 14563877015)) (node (lf 1613893) (lf 124807187529760) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 1153022670414479392) (lf 614443) (lf 614443)) (lf 3473761)) (node (node (lf 88255274414891845003001860) (lf 1144016568390189114) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386436) (lf 16846127166) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224480056518695862450) (lf 140749837156408) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 918828890909671468))) (node (node (node (lf 1646737) (lf 1144037459110920199) (lf 1646737) (lf 1646737)) (node (lf 11879669903) (lf 125359358771296) (lf 11879669903) (lf 11879669903)) (node (lf 15034163352) (lf 990893082486964236) (lf 15034163352) (lf 15034163352)) (lf 3178761)) (node (node (lf 14027071633) (lf 1035947767908483100) (lf 14027071633) (lf 14027071633)) (node (lf 8120639541) (lf 1022435872199081998) (lf 8120639541) (lf 8120639541)) (node (lf 1876069) (lf 103364025630740) (lf 1876069) (lf 1876069)) (lf 3473723)) (node (node (lf 12550627467) (lf 123157382692916) (lf 12550627467) (lf 12550627467)) (node (lf 12027628456416746422278) (lf 1022424878559035428) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1941733) (lf 990906277968871456) (lf 1941733) (lf 1941733)) (lf 3391851)) (node (node (lf 15503532199) (lf 123158993305676) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 124809335406672) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523817079) (lf 127558114312296) (lf 8523817079) (lf 8523817079)) (lf 981883683739484212)))) (node (node (node (node (lf 1597573) (lf 1144026463994478597) (lf 1597573) (lf 1597573)) (node (lf 15637749925) (lf 1026933971449708622) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 7969633027961332547596) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 1153040265150922822) (lf 2056411) (lf 2056411))) (node (node (lf 42333143932939) (lf 981883680853491740) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482931) (lf 9371981937213971415130) (lf 1482931) (lf 1482931)) (node (lf 139103322218701) (lf 1153029266142167052) (lf 139103322218701) (lf 139103322218701)) (lf 3211543)) (node (node (lf 83418980732527781374738436) (lf 9371783753541599313964) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399665325) (lf 1022405086409916438) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563297027211302) (lf 1153018271696814102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440973)) (node (node (lf 10738679958) (lf 9371864826031473524794) (lf 10738679958) (lf 10738679958)) (node (lf 7047159881) (lf 138003474677808) (lf 7047159881) (lf 7047159881)) (node (lf 17248690353) (lf 140750106181670) (lf 17248690353) (lf 17248690353)) (lf 3416479))) (node (node (node (lf 1220741) (lf 8926462036) (lf 1220741) (lf 1220741)) (node (lf 1532075) (lf 9371981930616901648462) (lf 1532075) (lf 1532075)) (node (lf 15101206673) (lf 846759202713157644) (lf 15101206673) (lf 15101206673)) (lf 9445872513900345000124)) (node (node (lf 9961593089371192508422) (lf 1008918473160097820) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 1022398488668962828) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332689952801) (lf 7969714093854136991758) (lf 53332689952801) (lf 53332689952801)) (lf 3277089)) (node (node (lf 2214797335) (lf 125355869110316) (lf 2214797335) (lf 2214797335)) (node (lf 175926021586976) (lf 1022424877887946778) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638241481) (lf 990906277566218266) (lf 15638241481) (lf 15638241481)) (lf 3359067)) (node (node (lf 87650737709102135901454371) (lf 12483231802) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13893214411) (lf 124808529936464) (lf 13893214411) (lf 13893214411)) (node (lf 2056437) (lf 140752253747248) (lf 2056437) (lf 2056437)) (lf 102263507337244))) (node (node (node (lf 598057) (lf 1106040) (lf 598057) (lf 598057)) (node (lf 97318390243469) (lf 1144039658134208596) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 6789149493632830849036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249067233)) (node (node (lf 5435957261) (lf 8053751836) (lf 5435957261) (lf 5435957261)) (node (lf 16577405095) (lf 1044959917515800588) (lf 16577405095) (lf 16577405095)) (node (lf 1153045214430691536) (lf 990876590349172756) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309873)) (node (node (lf 12416458905) (lf 102266661453876) (lf 12416458905) (lf 12416458905)) (node (lf 97926090784102505085681668) (lf 1022431475360464928) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 120958896832544) (lf 1941675) (lf 1941675)) (lf 3391845)) (node (node (lf 99517413531813) (lf 8486430127586663841868) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 1022435875822960708) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121131093) (lf 17181409342) (lf 8121131093) (lf 8121131093)) (lf 981879285692973100))) (node (node (node (lf 7379454317793767374980) (lf 1144039658134208517) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11812552846) (lf 139653010145376) (lf 11812552846) (lf 11812552846)) (node (lf 1794139) (lf 103363488759820) (lf 1794139) (lf 1794139)) (lf 3293449)) (node (node (lf 1812111379) (lf 1026943867054456860) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 140754333843470) (lf 12416622761) (lf 12416622761)) (node (lf 107598678076773038304280612) (lf 103364025892884) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375425)) (node (node (lf 120409073868939) (lf 138550545711156) (lf 120409073868939) (lf 120409073868939)) (node (lf 127007486173379) (lf 1044959919126413348) (lf 127007486173379) (lf 127007486173379)) (node (lf 16980484325) (lf 120957017243680) (lf 16980484325) (lf 16980484325)) (lf 3285391)) (node (node (lf 1384489) (lf 138552156323916) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 124809335472216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023655) (lf 107758448312382) (lf 2023655) (lf 2023655)) (lf 98964099989511)))) (node (node (node (node (lf 1204363) (lf 13825064967) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1144027563506171982) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 846758103201513484) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436586065756268) (lf 1153040265822011472) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 42334217805837) (lf 98964099989532) (lf 42334217805837) (lf 42334217805837)) (node (lf 1532083) (lf 9371972933313251541088) (lf 1532083) (lf 1532083)) (node (lf 1135030266232520908) (lf 990910674673270796) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326231)) (node (node (lf 810731505810817156) (lf 8265060173910305767468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916332548268) (lf 1022424877619511318) (lf 103916332548268) (lf 103916332548268)) (node (lf 1108012517094375590) (lf 1153040261929697302) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244369)) (node (node (lf 1318945) (lf 8412643141396086767674) (lf 1318945) (lf 1318945)) (node (lf 15638012103) (lf 140754334122032) (lf 15638012103) (lf 15638012103)) (node (lf 140753327751344) (lf 1153022671488221232) (lf 140753327751344) (lf 140753327751344)) (lf 3539325))) (node (node (node (lf 188423) (lf 14630821978) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 15301640276) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 990874390789013516) (lf 5704933395) (lf 5704933395)) (lf 69826975227999)) (node (node (lf 13892722831) (lf 1144026463994478620) (lf 13892722831) (lf 13892722831)) (node (lf 101716973625493) (lf 1022407284762116108) (lf 101716973625493) (lf 101716973625493)) (node (lf 1585320401457250336) (lf 1153022669206519822) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178789)) (node (node (lf 3825410069) (lf 8265123224305089069100) (lf 3825410069) (lf 3825410069)) (node (lf 97322144410151951708749891) (lf 124809334964250) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 893027) (lf 1044956070164627482) (lf 893027) (lf 893027)) (lf 3490139)) (node (node (lf 8338730055520019054755) (lf 9298140900131284402234) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893198019) (lf 16846127292) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 120958897029176) (lf 2023651) (lf 2023651)) (lf 119855693643804))) (node (node (node (lf 1384583) (lf 17046741118) (lf 1384583) (lf 1384583)) (node (lf 103915460010125) (lf 139646433427540) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526963769429) (lf 7674638245168773726220) (lf 66526963769429) (lf 66526963769429)) (lf 3227907)) (node (node (lf 9731956877) (lf 15033171996) (lf 9731956877) (lf 9731956877)) (node (lf 101167016493206) (lf 1022399588314824718) (lf 101167016493206) (lf 101167016493206)) (node (lf 827491) (lf 846766899831537684) (lf 827491) (lf 827491)) (lf 3506485)) (node (node (lf 1269787) (lf 8043699249423435006004) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 124805307940896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1663147) (lf 87967238963232) (lf 1663147) (lf 1663147)) (lf 3539301)) (node (node (lf 8412526037914533249156) (lf 13690896460) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 140752723673156) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389566517) (lf 140750777450566) (lf 8389566517) (lf 8389566517)) (lf 1135001673023848492))) (node (node (node (lf 2885787659) (lf 1135033558861054054) (lf 2885787659) (lf 2885787659)) (node (lf 3288703017) (lf 139653278580836) (lf 3288703017) (lf 3288703017)) (node (lf 12765696388194831515674) (lf 972880883000999948) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260685)) (node (node (lf 12013707411) (lf 1144037459110920220) (lf 12013707411) (lf 12013707411)) (node (lf 34638576115739) (lf 1022407285298987028) (lf 34638576115739) (lf 34638576115739)) (node (lf 128108474179749) (lf 990899680093700116) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 15944730714125) (lf 8412724202890844700724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035941177416278150) (lf 1022431475763118118) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980484269) (lf 846777896021721124) (lf 16980484269) (lf 16980484269)) (lf 3506547)) (node (node (lf 3288670245) (lf 9298140910026889052236) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 140754334449752) (lf 44535523106831) (lf 44535523106831)) (node (lf 66527500640313) (lf 140751984590910) (lf 66527500640313) (lf 66527500640313)) (lf 12483338298))))) (node (node (node (node (node (lf 155655) (lf 1135009369739460666) (lf 155655) (lf 155655)) (node (lf 7046897705) (lf 9371972922318135263308) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 17181925596) (lf 114912858267791) (lf 114912858267791)) (node (lf 13872496542763149099064) (lf 990910678431367236) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11476770955) (lf 918828887084204060) (lf 11476770955) (lf 11476770955)) (node (lf 1450129) (lf 17046683768) (lf 1450129) (lf 1450129)) (node (lf 1126020867820241050) (lf 936825693676224524) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 138546787581980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 1022425976996937748) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9003074083391570215076) (lf 1153040261795479572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 1279039888305586188) (lf 1144013269855305780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 5973286983) (lf 124807187660848) (lf 5973286983) (lf 5973286983)) (node (lf 17248919785) (lf 140750106165284) (lf 17248919785) (lf 17248919785)) (lf 3424633))) (node (node (node (lf 1597603) (lf 1135020364721520718) (lf 1597603) (lf 1597603)) (node (lf 3959775243) (lf 13825409102) (lf 3959775243) (lf 3959775243)) (node (lf 14027448521) (lf 990873291277369356) (lf 14027448521) (lf 14027448521)) (node (lf 141304224653533) (lf 140752254074968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 774698310208405636) (lf 1008908577555300380) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1482805) (lf 9371981942711529554020) (lf 1482805) (lf 1482805)) (node (lf 69825498701903) (lf 140752253452300) (lf 69825498701903) (lf 69825498701903)) (lf 3375389)) (node (node (lf 1252013892092182534) (lf 9371873825534146887724) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8523341883) (lf 1044959918186889238) (lf 8523341883) (lf 8523341883)) (node (lf 66527500754985) (lf 1153018271965249562) (lf 66527500754985) (lf 66527500754985)) (lf 3490133)) (node (node (lf 6509830161) (lf 102262635135034) (lf 6509830161) (lf 6509830161)) (node (lf 15638077641) (lf 1022431476971077688) (lf 15638077641) (lf 15638077641)) (node (lf 974947) (lf 140749300023344) (lf 974947) (lf 974947)) (lf 3473791))) (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (node (lf 11068532857727317475340) (lf 1035947767908483156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119860928987282) (lf 7674566187574735667212) (lf 119860928987282) (lf 119860928987282)) (lf 14093884496544365527102)) (node (node (lf 1187857) (lf 1026933971449659420) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 124803965501452) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 141302345474257) (lf 1153030365788028942) (lf 141302345474257) (lf 141302345474257)) (lf 3227943)) (node (node (lf 10268893333) (lf 9298167914032467279916) (lf 10268893333) (lf 10268893333)) (node (lf 14161600707) (lf 1022408385615937568) (lf 14161600707) (lf 14161600707)) (node (lf 909355) (lf 1153018272367902752) (lf 909355) (lf 909355)) (lf 3375457)) (node (node (lf 55528894341157) (lf 9371954898024021098554) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 124807723647038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 1153040264211398712) (lf 1859795) (lf 1859795)) (lf 139646432673799))) (node (node (node (lf 1646725) (lf 119855693889626) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 14630715482) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12691900407449987383320) (lf 7231952416195958210572) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3514795)) (node (node (lf 11879456909) (lf 17046683676) (lf 11879456909) (lf 11879456909)) (node (lf 135251876954262) (lf 1022424877082640398) (lf 135251876954262) (lf 135251876954262)) (node (lf 1892579) (lf 1153018271562596372) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 10404368996933625331722) (lf 12080283700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1026932878649892996) (lf 1022413883442593828) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389501005) (lf 7674737335355692335136) (lf 8389501005) (lf 8389501005)) (lf 3260777)) (node (node (lf 10847144904496058220550) (lf 1135019264605585484) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306155323533) (lf 1044959921408114758) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980549813) (lf 120960776110168) (lf 16980549813) (lf 16980549813)) (lf 98961684070407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932874152804428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144026463994839116) (lf 15637749927) (lf 15637749927)) (node (lf 114363102478478) (lf 140753059471464) (lf 114363102478478) (lf 114363102478478)) (node (lf 1007675) (lf 140750642462788) (lf 1007675) (lf 1007675))) (node (node (lf 13624369291) (lf 94566053412892) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 9371972930014716657754) (lf 3959857203) (lf 3959857203)) (node (lf 123709890977997) (lf 7969876222341210996748) (lf 123709890977997) (lf 123709890977997)) (lf 3277077)) (node (node (lf 46732801155093) (lf 8043591158634331406380) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126003273486385306) (lf 124804502634516) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 108203214782563847118798918) (lf 990876590483390486) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)) (node (node (lf 10403111055) (lf 8043699252721969889338) (lf 10403111055) (lf 10403111055)) (node (lf 7047028805) (lf 1022431476434206768) (lf 7047028805) (lf 7047028805)) (node (lf 17248886993) (lf 1153040262869221412) (lf 17248886993) (lf 17248886993)) (lf 3219847))) (node (node (node (lf 303109) (lf 123154228576340) (lf 303109) (lf 303109)) (node (lf 12550774955) (lf 1026933972792016974) (lf 12550774955) (lf 12550774955)) (node (lf 15101206733) (lf 6051207673089068548108) (lf 15101206733) (lf 15101206733)) (node (lf 139104127525053) (lf 140753059414120) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 918828891648401540) (lf 927853678659469340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11363716797751741530132) (lf 9372081023002843512934) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1843297) (lf 1153002877996924942) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 1237139) (lf 1144008871808499756) (lf 1237139) (lf 1237139)) (node (lf 3825606689) (lf 1022413882771505178) (lf 3825606689) (lf 3825606689)) (node (lf 13282196222757233557544) (lf 120956614328346) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227993)) (node (node (lf 123156108083344) (lf 123157785346106) (lf 123156108083344) (lf 123156108083344)) (node (lf 6107537483) (lf 140752723574840) (lf 6107537483) (lf 6107537483)) (node (lf 679987) (lf 990910677089189936) (lf 679987) (lf 679987)) (lf 94560953008135))) (node (node (node (lf 335889) (lf 15436144742) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 1035951066443415636) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486623812) (lf 738667311011233804) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 17114808566)) (node (node (lf 5435957263) (lf 1144027563506122780) (lf 5435957263) (lf 5435957263)) (node (lf 9002857884217955877012) (lf 1022435872064864268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622460577) (lf 120955809284110) (lf 123709622460577) (lf 123709622460577)) (lf 3440941)) (node (node (lf 10805780629) (lf 9298194935630231552044) (lf 10805780629) (lf 10805780629)) (node (lf 55531042021443) (lf 124805307678752) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 103364830937120) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490145)) (node (node (lf 88255274414894044227608580) (lf 9372080998813587701818) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12249124497688531386380) (lf 127558583386174) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007157) (lf 118759872987198) (lf 2007157) (lf 2007157)) (lf 927836090164428844))) (node (node (node (lf 1384601) (lf 1035953267547095140) (lf 1384601) (lf 1384601)) (node (lf 11879637135) (lf 126458870415456) (lf 11879637135) (lf 11879637135)) (node (lf 14564262040) (lf 828739303558807564) (lf 14564262040) (lf 14564262040)) (lf 3211529)) (node (node (lf 14027202705) (lf 119854821228572) (lf 14027202705) (lf 14027202705)) (node (lf 8120639529) (lf 124809334865934) (lf 8120639529) (lf 8120639529)) (node (lf 59930430971941) (lf 936852086518841364) (lf 59930430971941) (lf 59930430971941)) (lf 3506491)) (node (node (lf 14698111115) (lf 125356405981236) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 1022431475628900388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2072813) (lf 1153035864554209312) (lf 2072813) (lf 2072813)) (lf 3441003)) (node (node (lf 1368227) (lf 125358016593996) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 124808529166416) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147495) (lf 17181671612) (lf 8121147495) (lf 8121147495)) (lf 1026919680013271092)))) (node (node (node (node (lf 1138823) (lf 1144026463994478599) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 1035941170838667342) (lf 12416589993) (lf 12416589993)) (node (lf 44535523156041) (lf 5534689831825006821388) (lf 44535523156041) (lf 44535523156041)) (node (lf 2056379) (lf 120959567380550) (lf 2056379) (lf 2056379))) (node (node (lf 42334217674763) (lf 1008905279020367900) (lf 42334217674763) (lf 42334217674763)) (node (lf 12550840499) (lf 1144034160576233562) (lf 12550840499) (lf 12550840499)) (node (lf 1135030266232520908) (lf 7969885229540465754124) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227927)) (node (node (lf 83418980840614172431630340) (lf 918828887621337132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 139100906021045) (lf 1022407285433204758) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608413863) (lf 120958896750614) (lf 128108608413863) (lf 128108608413863)) (lf 3457357)) (node (node (lf 10738679950) (lf 927843783457488954) (lf 10738679950) (lf 10738679950)) (node (lf 13490512069) (lf 124806381682736) (lf 13490512069) (lf 13490512069)) (node (lf 140753327947984) (lf 1153040263003439142) (lf 140753327947984) (lf 140753327947984)) (lf 3441021))) (node (node (node (lf 1351813) (lf 8053751815) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 1144027563506466894) (lf 1400971) (lf 1400971)) (node (lf 8265082710607389065360) (lf 7231799293808627335180) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9445872513899808129212)) (node (node (lf 1216014781417381894) (lf 1026932871938015260) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 103916265447589) (lf 1022399588180606988) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287299617) (lf 1153011674090078222) (lf 53332287299617) (lf 53332287299617)) (lf 3326241)) (node (node (lf 3825410071) (lf 11543707692) (lf 3825410071) (lf 3825410071)) (node (lf 175925618933792) (lf 1022425977399590938) (lf 175925618933792) (lf 175925618933792)) (node (lf 15638241449) (lf 990910675612794906) (lf 15638241449) (lf 15638241449)) (lf 3391835)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 124809066807384) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 140749300285488) (lf 2007267) (lf 2007267)) (lf 229381))) (node (node (node (lf 79791760605869320014184452) (lf 16912523388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304007577765) (lf 126451891093588) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486509076) (lf 1153012773467504652) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17249050849)) (node (node (lf 3288604689) (lf 138546787287068) (lf 3288604689) (lf 3288604689)) (node (lf 16577405079) (lf 140752723214348) (lf 16577405079) (lf 16577405079)) (node (lf 1013430876934635680) (lf 7969714097152671875092) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375413)) (node (node (lf 14563942553) (lf 9371783757939645825076) (lf 14563942553) (lf 14563942553)) (node (lf 97926681079912863791333380) (lf 1022435873407041568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859787) (lf 103364831199264) (lf 1859787) (lf 1859787)) (lf 3424613)) (node (node (lf 125906229502117) (lf 927853681478058060) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301387) (lf 124809335308356) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121131061) (lf 972885284268736580) (lf 8121131061) (lf 8121131061)) (lf 1026915281966759980))) (node (node (node (lf 1138699) (lf 1144039658604183652) (lf 1138699) (lf 1138699)) (node (lf 11812520078) (lf 126459138850916) (lf 11812520078) (lf 11812520078)) (node (lf 12765696389844703002698) (lf 882808890453426188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3326217)) (node (node (lf 1812127763) (lf 1035951066443415580) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 1022399588717477908) (lf 12416622745) (lf 12416622745)) (node (lf 107598678076771388835266596) (lf 140750106034196) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408193)) (node (node (lf 981886983751221386) (lf 139650057355316) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 927851487757353094) (lf 140752723410980) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906676941) (lf 140752253616160) (lf 15906676941) (lf 15906676941)) (lf 3482023)) (node (node (lf 2751782949) (lf 139651667968076) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898083468) (lf 124809066037336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528440295513) (lf 120960238354494) (lf 66528440295513) (lf 66528440295513)) (lf 918836587491065914)))) (node (node (node (node (lf 1335435) (lf 13825531982) (lf 1335435) (lf 1335435)) (node (lf 3020251171) (lf 119860592590926) (lf 3020251171) (lf 3020251171)) (node (lf 12396644407632502259728) (lf 666609714825691148) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 208915598884980) (lf 120960238469200) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 80999653353768227677749252) (lf 1144013269854748700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466531) (lf 1035951067651424352) (lf 1466531) (lf 1466531)) (node (lf 138553297944780) (lf 972854491634925580) (lf 138553297944780) (lf 138553297944780)) (lf 3162395)) (node (node (lf 98966046916740) (lf 918828890037256236) (lf 98966046916740) (lf 98966046916740)) (node (lf 1135011022429913260) (lf 1022425977131155478) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1908841) (lf 990879889286758426) (lf 1908841) (lf 1908841)) (lf 3260753)) (node (node (lf 2214830105) (lf 927843785873408058) (lf 2214830105) (lf 2214830105)) (node (lf 14027399365) (lf 124807187726392) (lf 14027399365) (lf 14027399365)) (node (lf 140753059315888) (lf 120958896963632) (lf 140753059315888) (lf 140753059315888)) (lf 3359103))) (node (node (node (lf 319495) (lf 14630469639) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 15435874388) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 675616916227932172) (lf 6107586627) (lf 6107586627)) (lf 69826438225983)) (node (node (lf 1171595) (lf 113255335444508) (lf 1171595) (lf 1171595)) (node (lf 134702591025317) (lf 1022408384273760268) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401054597152) (lf 120958896685070) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173)) (node (node (lf 5972893717) (lf 8412697176895033917484) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 124804905287706) (lf 13356277955) (lf 13356277955)) (node (lf 893003) (lf 140752253567002) (lf 893003) (lf 893003)) (lf 3539291)) (node (node (lf 1351717) (lf 8412724206189379584058) (lf 1351717) (lf 1351717)) (node (lf 14698537163) (lf 15235252318) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 140750106329144) (lf 2023635) (lf 2023635)) (lf 125353251864604))) (node (node (node (lf 1646727) (lf 17046683655) (lf 1646727) (lf 1646727)) (node (lf 130304812884133) (lf 1144052852273938516) (lf 130304812884133) (lf 130304812884133)) (node (lf 66526426865737) (lf 7969786150348663422988) (lf 66526426865737) (lf 66526426865737)) (lf 3260675)) (node (node (lf 10805715087) (lf 15301640220) (lf 10805715087) (lf 10805715087)) (node (lf 135252279705766) (lf 1022405085873045518) (lf 135252279705766) (lf 135252279705766)) (node (lf 843875) (lf 990882087907393556) (lf 843875) (lf 843875)) (lf 3522869)) (node (node (lf 50031738724379) (lf 8265060178308352278580) (lf 50031738724379) (lf 50031738724379)) (node (lf 918844288368394372) (lf 1044959918857977888) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1126029664382959786) (lf 140748226281504) (lf 1126029664382959786) (lf 1126029664382959786)) (lf 3359079)) (node (node (lf 8412526040113556504708) (lf 1008918473160163404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121510062301381) (lf 1022431477910601798) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564565) (lf 972891881338503248) (lf 7852564565) (lf 7852564565)) (lf 1144008872278605868))) (node (node (node (lf 1812062219) (lf 1144040758115811430) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 15436021862) (lf 3288702993) (lf 3288702993)) (node (lf 104576584825607806998102042) (lf 120958896668684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3162383)) (node (node (lf 14161191059) (lf 125352379449372) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 1022408384810631188) (lf 34638576050203) (lf 34638576050203)) (node (lf 134705543946405) (lf 882786897133862932) (lf 134705543946405) (lf 134705543946405)) (lf 3490115)) (node (node (lf 18143888187405) (lf 9298167918430513791028) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177349128326) (lf 124809335062566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 990893084097576996) (lf 15906480301) (lf 15906480301)) (lf 3539315)) (node (node (lf 3825541157) (lf 9371927886321861476428) (lf 3825541157) (lf 3825541157)) (node (lf 61029271347279) (lf 15235514462) (lf 61029271347279) (lf 61029271347279)) (node (lf 13872496543863466164312) (lf 14764720190) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 12483354682))))) (node (node (node (node (node (lf 155659) (lf 13691297868) (lf 155659) (lf 155659)) (node (lf 11342766245) (lf 1035940072535146572) (lf 11342766245) (lf 11342766245)) (node (lf 113813078204559) (lf 127558583386206) (lf 113813078204559) (lf 113813078204559)) (node (lf 1024123) (lf 1153040265016705092) (lf 1024123) (lf 1024123))) (node (node (lf 13624254603) (lf 11543085084) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 139654889193596) (lf 11879686313) (lf 11879686313)) (node (lf 1126020867820175514) (lf 972854491232059404) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3178773)) (node (node (lf 1220629) (lf 139646433427484) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1022431474555158548) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892455) (lf 120956211937300) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 10805797015) (lf 9372080995515052818484) (lf 10805797015) (lf 10805797015)) (node (lf 7047028807) (lf 124806381420592) (lf 7047028807) (lf 7047028807)) (node (lf 15906709681) (lf 140748494716964) (lf 15906709681) (lf 15906709681)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1135020364855738446) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 138552290541646) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15101206735) (lf 666609716973174796) (lf 15101206735) (lf 15101206735)) (node (lf 141304224522429) (lf 140751984640088) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 918813498284261508) (lf 102262634922012) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1144039658134372452) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451407) (lf 140746884366348) (lf 69825364451407) (lf 69825364451407)) (lf 3473693)) (node (node (lf 152833727062022) (lf 11543412780) (lf 152833727062022) (lf 152833727062022)) (node (lf 4228325425) (lf 140752723296278) (lf 4228325425) (lf 4228325425)) (node (lf 66527500738633) (lf 990893083426488346) (lf 66527500738633) (lf 66527500738633)) (lf 3539285)) (node (node (lf 10625756950164750401552) (lf 1135009369000935482) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15638143177) (lf 1022435875017654328) (lf 15638143177) (lf 15638143177)) (node (lf 974931) (lf 1153029268558086192) (lf 974931) (lf 974931)) (lf 3506559))) (node (node (node (lf 1630343) (lf 15301910628) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 119854821228628) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369477) (lf 990879888347234316) (lf 48933972369477) (lf 48933972369477)) (lf 115457101795695841518534718)) (node (node (lf 1140973581) (lf 1035941170838618140) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 1022424876948422668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890896033) (lf 990906276760911886) (lf 123709890896033) (lf 123709890896033)) (lf 3309863)) (node (node (lf 10805780631) (lf 9371954890327439704108) (lf 10805780631) (lf 10805780631)) (node (lf 14161633475) (lf 1022413883174158368) (lf 14161633475) (lf 14161633475)) (node (lf 811083) (lf 990893083829141536) (lf 811083) (lf 811083)) (lf 3408225)) (node (node (lf 88253503491431971867082756) (lf 9371972912422530613306) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 124808529051710) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 120958627856440) (lf 1859763) (lf 1859763)) (lf 810742499852582956))) (node (node (node (lf 1253521) (lf 1135026961791287386) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 138553095848026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034163400) (lf 7674674273965792755724) (lf 15034163400) (lf 15034163400)) (lf 3547567)) (node (node (lf 14026940557) (lf 1008926169741606940) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1022425976594284558) (lf 1515577) (lf 1515577)) (node (lf 1859779) (lf 990893083023835156) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 12550627475) (lf 1144013269855010868) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 1022418281489170468) (lf 1630279) (lf 1630279)) (node (lf 8389500973) (lf 7969885240535582031904) (lf 8389500973) (lf 8389500973)) (lf 3309929)) (node (node (lf 1324114368224616454) (lf 1144026463994544204) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 121509793800333) (lf 140752723689542) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443547829) (lf 118759873036376) (lf 16443547829) (lf 16443547829)) (lf 12080685108)))) (node (node (node (node (lf 1138821) (lf 1035940073407561804) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 13825114190) (lf 11879653541) (lf 11879653541)) (node (lf 114363102445710) (lf 5903597691702104670220) (lf 114363102445710) (lf 114363102445710)) (node (lf 2072827) (lf 990906280519008326) (lf 2072827) (lf 2072827))) (node (node (lf 7453250302387237781643) (lf 1144008871808172060) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840803) (lf 1035947769116541018) (lf 3959840803) (lf 3959840803)) (node (lf 139103322218715) (lf 990899679556829196) (lf 139103322218715) (lf 139103322218715)) (lf 3326229)) (node (node (lf 46732801187861) (lf 102266124582956) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224218816401005428890) (lf 1044959918052671508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 7969714098252183502870) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 87971266216078) (lf 918836586618650682) (lf 87971266216078) (lf 87971266216078)) (node (lf 5973352521) (lf 1022435874480783408) (lf 5973352521) (lf 5973352521)) (node (lf 17248886961) (lf 140748494979108) (lf 17248886961) (lf 17248886961)) (lf 3375485))) (node (node (node (lf 565253) (lf 125353251864660) (lf 565253) (lf 565253)) (node (lf 11611234443) (lf 9371972923417646891086) (lf 11611234443) (lf 11611234443)) (node (lf 14027432081) (lf 6493929530858903093260) (lf 14027432081) (lf 14027432081)) (lf 9445872513900345131228)) (node (node (lf 1171471) (lf 112155823800348) (lf 1171471) (lf 1171471)) (node (lf 11363716796102272647188) (lf 1144052852273938552) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 1153003977508569102) (lf 53332690018385) (lf 53332690018385)) (lf 3211553)) (node (node (lf 1253401) (lf 119858310889516) (lf 1253401) (lf 1253401)) (node (lf 175926021652528) (lf 1022418280818081818) (lf 175926021652528) (lf 175926021652528)) (node (lf 15638257893) (lf 990899680496353306) (lf 15638257893) (lf 15638257893)) (lf 3277145)) (node (node (lf 2617548835) (lf 125356808634426) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 15235252286) (lf 6107553867) (lf 6107553867)) (node (lf 111830139851395718072385586) (lf 1153040263674527792) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 98964972404764))) (node (node (node (lf 598033) (lf 983045) (lf 598033) (lf 598033)) (node (lf 103915460059277) (lf 123153356161108) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544182333624451366932) (lf 8560027917512914272268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17249067261)) (node (node (lf 2214731789) (lf 688156) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424645268) (lf 124809334849548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 141302345441441) (lf 140747018584078) (lf 141302345441441) (lf 141302345441441)) (lf 3457325)) (node (node (lf 12416393365) (lf 9371981911925203976236) (lf 12416393365) (lf 12416393365)) (node (lf 55531042054213) (lf 1022424878290599968) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941731) (lf 936852087324147744) (lf 1941731) (lf 1941731)) (lf 3514795)) (node (node (lf 95119098552483) (lf 927853679062138956) (lf 95119098552483) (lf 95119098552483)) (node (lf 12249124496039062568972) (lf 1022425980218163268) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389599349) (lf 14765490238) (lf 8389599349) (lf 8389599349)) (lf 94566926155820))) (node (node (node (lf 1646745) (lf 125353252028516) (lf 1646745) (lf 1646745)) (node (lf 11812552870) (lf 15033368672) (lf 11812552870) (lf 11812552870)) (node (lf 123159866572952) (lf 8560117989505461846028) (lf 123159866572952) (lf 123159866572952)) (lf 3227913)) (node (node (lf 1204243) (lf 1135026961187029020) (lf 1204243) (lf 1204243)) (node (lf 8120639513) (lf 1044959917650018318) (lf 8120639513) (lf 8120639513)) (node (lf 57731139018789) (lf 972880883537870868) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 14698373275) (lf 126455917625396) (lf 14698373275) (lf 14698373275)) (node (lf 12027736542807803314182) (lf 1022435873675477028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1941709) (lf 990910676015448096) (lf 1941709) (lf 1941709)) (lf 3457387)) (node (node (lf 15503515811) (lf 126457528238156) (lf 15503515811) (lf 15503515811)) (node (lf 8707800064226900869260) (lf 1044959922079203408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523800679) (lf 17181409374) (lf 8523800679) (lf 8523800679)) (lf 1035926879268028468)))) (node (node (node (node (lf 1204359) (lf 13825064965) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 113257751412814) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 6493920523659648335884) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072701) (lf 140750776680518) (lf 2072701) (lf 2072701))) (node (node (lf 24740957921293) (lf 1026919677798285340) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170915) (lf 9372081016405773746266) (lf 12148170915) (lf 12148170915)) (node (lf 123160135155916) (lf 990906276626694156) (lf 123160135155916) (lf 123160135155916)) (lf 3277079)) (node (node (lf 810731505810817156) (lf 112161729380396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 1022413882503069718) (lf 139100906021037) (lf 139100906021037)) (node (lf 1108013067185963206) (lf 140750106050582) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3490125)) (node (node (lf 10738647182) (lf 113262180548666) (lf 10738647182) (lf 10738647182)) (node (lf 14027399367) (lf 1044959919931719728) (lf 14027399367) (lf 14027399367)) (node (lf 140753327947952) (lf 990893084902883376) (lf 140753327947952) (lf 140753327947952)) (lf 3473789))) (node (node (node (lf 1613957) (lf 138547391594580) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 14630469716) (lf 12550758563) (lf 12550758563)) (node (lf 1728595) (lf 7674521151578461880332) (lf 1728595) (lf 1728595)) (lf 9335178535360133824700)) (node (node (lf 1187983) (lf 1035940071326973980) (lf 1187983) (lf 1187983)) (node (lf 103916265447573) (lf 1022401787203895308) (lf 103916265447573) (lf 103916265447573)) (node (lf 1585320401457315920) (lf 1153012773601722382) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359011)) (node (node (lf 5972893719) (lf 138550008840236) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 1022431474957811738) (lf 4765294659) (lf 4765294659)) (node (lf 1049465172316979368) (lf 1153040262198132762) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440987)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (node (lf 14698520779) (lf 14765490275) (lf 14698520779) (lf 14698520779)) (node (lf 2007251) (lf 1153049059767681072) (lf 2007251) (lf 2007251)) (lf 229383))) (node (node (node (lf 1187975) (lf 16912449543) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 1135033558256894036) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777753) (lf 6789194529629104635916) (lf 1777753) (lf 1777753)) (lf 141304291885280)) (node (node (lf 5436088337) (lf 139646433132572) (lf 5436088337) (lf 5436088337)) (node (lf 12013854871) (lf 140754333827084) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214430691488) (lf 990879888884105236) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3424565)) (node (node (lf 14564139161) (lf 918833285667848244) (lf 14564139161) (lf 14564139161)) (node (lf 97926681115941660810297348) (lf 124809335013408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1859755) (lf 140750106132512) (lf 1859755) (lf 1859755)) (lf 3457381)) (node (node (lf 6641602578041397330052) (lf 9298086866831360507980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912724082829) (lf 124807723860036) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566565) (lf 120959433932868) (lf 8389566565) (lf 8389566565)) (lf 1035922481221517356))) (node (node (node (lf 1006739467) (lf 1144039658134208519) (lf 1006739467) (lf 1006739467)) (node (lf 11409866894) (lf 15301804132) (lf 11409866894) (lf 11409866894)) (node (lf 12765696389844703002650) (lf 891816089708183564) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3195149)) (node (node (lf 10134659219) (lf 123153356161052) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1022401787740766228) (lf 101716906541208) (lf 101716906541208)) (node (lf 134705812644037) (lf 120956211675156) (lf 134705812644037) (lf 134705812644037)) (lf 3506497)) (node (node (lf 18143888236565) (lf 8265123228703135580212) (lf 18143888236565) (lf 18143888236565)) (node (lf 8486430125394151096454) (lf 1022424878693253158) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676909) (lf 140748226543648) (lf 15906676909) (lf 15906676909)) (lf 3359091)) (node (node (lf 3825541159) (lf 8265123241897275113548) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1044959922616074328) (lf 1695823) (lf 1695823)) (node (lf 66528440295481) (lf 120960775290942) (lf 66528440295481) (lf 66528440295481)) (lf 927843786745823290)))) (node (node (node (node (lf 1597579) (lf 1026933973664432206) (lf 1597579) (lf 1597579)) (node (lf 3959791659) (lf 123159127523406) (lf 3959791659) (lf 3959791659)) (node (lf 12396644407632368042000) (lf 7231790286609372577804) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 208915598884972) (lf 140752254009424) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 81000833945388945089052676) (lf 102260219002908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466515) (lf 9371981940512506298464) (lf 1466515) (lf 1466515)) (node (lf 138553499295948) (lf 8560262104693537964044) (lf 138553499295948) (lf 138553499295948)) (lf 3195163)) (node (node (lf 98966248267908) (lf 9371864818334892130348) (lf 98966248267908) (lf 98966248267908)) (node (lf 138551150198964) (lf 1022431474689376278) (lf 138551150198964) (lf 138551150198964)) (node (lf 66527500755045) (lf 990882088310046746) (lf 66527500755045) (lf 66527500755045)) (lf 3342673)) (node (node (lf 2214830097) (lf 9298086856935755857978) (lf 2214830097) (lf 2214830097)) (node (lf 14564270277) (lf 124806918291512) (lf 14564270277) (lf 14564270277)) (node (lf 974965) (lf 140750106263600) (lf 974965) (lf 974965)) (lf 3383707))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 983124) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 8559964867118130970636) (lf 6107586579) (lf 6107586579)) (lf 14093884496544902529118)) (node (node (lf 13892706443) (lf 13825064988) (lf 13892706443) (lf 13892706443)) (node (lf 134702591025301) (lf 1022413881831981068) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709890961617) (lf 140750105985038) (lf 123709890961617) (lf 123709890961617)) (lf 3309861)) (node (node (lf 3825475609) (lf 8486484153190006341676) (lf 3825475609) (lf 3825475609)) (node (lf 13624713411) (lf 1044959918455324698) (lf 13624713411) (lf 13624713411)) (node (lf 892971) (lf 140747823890458) (lf 892971) (lf 892971)) (lf 3162463)) (node (node (lf 55528357404707) (lf 8486511182484352008250) (lf 55528357404707) (lf 55528357404707)) (node (lf 13893197963) (lf 127558584074344) (lf 13893197963) (lf 13893197963)) (node (lf 2023603) (lf 120958627594296) (lf 2023603) (lf 2023603)) (lf 8926461980))) (node (node (node (lf 1187973) (lf 17046757502) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 123159932829786) (lf 130304812884109) (lf 130304812884109)) (node (lf 66526426865689) (lf 990888684440387596) (lf 66526426865689) (lf 66526426865689)) (lf 3326211)) (node (node (lf 11879456911) (lf 15435874332) (lf 11879456911) (lf 11879456911)) (node (lf 135252279705750) (lf 1022407284896333838) (lf 135252279705750) (lf 135252279705750)) (node (lf 811075) (lf 1153011674492731412) (lf 811075) (lf 811075)) (lf 3178809)) (node (node (lf 50031738707987) (lf 9371864822732938641460) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412634141899923931268) (lf 140752723378208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389501029) (lf 7674728328156437577760) (lf 8389501029) (lf 8389501029)) (lf 3408231)) (node (node (lf 8412526040113757855876) (lf 1026932871938080844) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724033677) (lf 1022435875957178438) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852564533) (lf 120960239239248) (lf 7852564533) (lf 7852564533)) (lf 837768495663366196))) (node (node (node (lf 5033385995) (lf 138547391594616) (lf 5033385995) (lf 5033385995)) (node (lf 1369121227708629008) (lf 138553901154406) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 121510733439131) (lf 103363489021964) (lf 121510733439131) (lf 121510733439131)) (lf 3211535)) (node (node (lf 10403111059) (lf 1144039658134208540) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1022413882368851988) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9003074085041039229124) (lf 1153029266679037972) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227973)) (node (node (lf 1279039888305635348) (lf 9371954894725486215220) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1646665) (lf 1044959919260631078) (lf 1646665) (lf 1646665)) (node (lf 8523735143) (lf 1153022670682914852) (lf 8523735143) (lf 8523735143)) (lf 3252619)) (node (node (lf 7046766629) (lf 1008918474770874444) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 127558584336488) (lf 52232238784527) (lf 52232238784527)) (node (lf 13872496543863466164280) (lf 17181671486) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1026922978548154426))))))
set_option maxRecDepth 524288 in
private def p27123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x327c7c37909ce0d142e54f8d8afe143a7c5c26905b93e26020804504e13e1e2b181c504813e16274855703b6098a7c1c5ef14fd3e0653884a5144d3dfe692817918c53df66448cf702fa35627bdc15503593de60bb817d18853dde1d9840c9eeb341c0be8ca29ee70d44697ccfb1a5e05ec6474f718846166a372c6070dc93c1e71d87508f233c1c3c8479d8c0e1e72310c5d70abe181c3104f6f8bae157c30dc6070c353db636c86cf8eea1b3a7b5cd8519ea0aa46de4f69806200dc21683f49ecf0ebc71f4f6582f62ca2753c427081d38f671e83308c3b181c30e4e85884e166a3cec61b1d4e1e72372ce850dc93d8e14682aa9ec30aac3abc7570eea1b627afc32105993d76018803505023d6e11482629eb31d543c386cc9eaf0c7c1334e7b9cf616ba5bfc1f516fd3d067a080549eab01547a080a09ea7109c2ca4f51846609da7a7c7750ead3d362bf850c8cdf1dfc33780549e971074791cf2300a93d262eb855f09b60b2c0de84f30c363d1e3aa87870f293d1639486918f161a42797c1531e5d3cce0d38f330d293d0e39586898f1a1a227a0cf310cd9049607881249e7b3cf479fc4a1094628a279eca73094e287a33bc4a5143903f607e86769e7710cc0394f39808601141724f378bbe1de63c387790b5d1cb63bf872c9e6b1ab433ec78b0cf93cce3bf86b09e373c6c5334f318f1a19da797c0e900e53cb6021804505c13cae07580729e5319dc3c686929e4f0d2c226486390c621840394f25894e2882338c0550ce21cba791c66f0efe1c6a790c04104ed3c7e07080729e3b055c0394f1b894e289a78cc25706413c5e10f83029e2b0a041394e819c7e17647404f1386061bbc23e4f11868a0dd2787c5670c3d39ce15182a11d91192630886488ddf1bbc37d873c8e6739cc3994e7f8c1a057473f4f0d8df61bba3b1c7750ec51e763ce86e50c83182432085a905fd3c2e73a878e9e13185431885b906113c1e3c987469e0b17bc2bf863e9d8315542e284888e9b1d347604f03842a0bda780c09b06a20f3a77fc42308153bf61d080728d3b1e2c34e4efb8ce2015271bc6150ab608dc11c8e368dc71d0c37145158a2a14da766c12b00e53abe2b785948edf1dbc2a64633891e18cc2db84828e6b18542e482a105463b3424546618cc21e42334c60b0f3a1e8433486610f1e1cd4757853d0c3d3be61198ed69def056c2354ef584661572779cec90ab93bc61168ebc9ddf030c2064eed8f3e1cca760c60b08f211dc2a18ec09dd7189c6bb46458c121912741c5830c891d36303879d0f4219a4330878f0e6a3a0a332c6650e99391630a8e449dd308e40b58ebc88d7185414d830a88cf119c037846a9dcf18547174ee58ae20c8a771c3bf0776009a30cc6090c323ac4770c6090bde15fc320451389ba144a76fc3b31d713b762b286238bb2188a76dc64f0c911da633487690a993b662b8828104c11cee332873a9daf0a6c0ad83118c2a0c4276ac4a70c123b4c30c878f0cd21ccc3ce8e609da7129c1d785830c12167c2d0863f1ce211d2768c7930e693b3e1e18ecd8782009a765c22d1ca93b261dc83b5004d3b1e31f8e719ce21cd2762c08d068e040c0134ec38ec21e8a760c5a70c7d3afe27384e9004d3af630a829b06211c563ba87149d77124c2bc86349d7315f47484eb78c12190275ac4e30bc615cc2804eb3818608cc1394eb19d4e1e723b0c7870ec11dae3b5854c9d5f182c23a85a10c3918fe304863e9d5b1ccc3cf87109d57055c17b4ea98e663a9e3cf878e823703dc08d46718ee619c2080c29f0b96040416f4ea5867a0dda167c035040e06d40ed42c5858a16e41674ea381d206b2052c03104ae0292750c68901fb1e3435740fb81fa03ec2e54e9f852a0c2274ec0ad014a15bc74dc087046a157274cc29305bd38ce2f98e329acb0e141c78d649d2f06d40ec4e9596a20e0c5a94e93872a0e5c1f54e918c2a08b42ae420b808a082c039411781f2045a747c0f9029e045a746c2290afa3a2e1db855c9d13011c1cd80729d0f1af4053857d04c11af601880a480071e3435e40018012000c000805506d619ac383c78b0e0d3a1633486218f1e1882741c47708f21684740c53d0c4139fe18285ad08f5198e0e286629cfb183c2b985e30c6139ee3bc87870dd1396607b811c8e27184c72c466386a2177404d84db09ea1d5433186cd0e26394473cc54b079d39de0b4816d004d39d63cf86e49ce71e7c3a24e718cc21e8271ace35091539be20b84ba9ba337443138dfc9cd7184c0b78e6a9cd318547344e518ad23942727c4db0bbe158c7274e6d8c2a39ae14d8e6984660c42733c295059913fe27184fe9ccb1a543bf86809cc7184c1db84889cc318242c183af0c7e169c23a4e5f8c1e15e41db86370b6e122237cc7a90666199e33386f89cbb38ec3a24e5b8c3e14fc17f4e59877a120a72bc5db0ace186a72ac61505360c22726c3010b463932729c7a10dcf1e4c3734e5181360912722c29b1c89393e0e284f49c9b0c0c29f861a9c97182439987350cd219843c787a10c3214e431f4e498cfa1e2c38c4e478c2a391611983089c8715343d0876b8f261daa720c5d505d6180271fc60b087211d271ec6f31c771e7c3ce4e3981360602639c09b18e538de2448e358882110c0134e3389ca07c428d4e3186860df2717c5f10c99) (q (ReplayFast.packedGroup 6 0x2a8428f8a9aa08b01a403382f6a087410c4c285e114b5410e2e985d512cd3ea62ed8fa8a08317bc7708ec30ed938d61ca8e34a07f1cfc3d1503d835e071a81dc25303b140e62eb8618a06f00dc01883ee9b8b37ec6e283271b5d40d63228e5d097540ce0a8811ea06308b4186502f81360612816c0e3015940ae0f7851aa0531a24349502781b602b2812c5e5062a0a543188553061d408e08782aca04307fc77d501f8b9e187280ec5611fdd406e1468300a0330eb41e75017821e114a809cefb20251a9677686a4a02b17ac32150138e5e118a808c1f105c9403e2b2861ea01b169c2a18474a01706f415850098af618c2803c1c50bbe13ca802c5a90c8d400e2ec861ca00317943184fff8bda1de27fec53f0c353fee11482649ff308a41394ff7845215727fac1c505553fce1ac83ee9fe310e423b4fef86a213d27f6c1d505993fae18385ca9fd339c423c4fe79dc615727c6c5e71f193f9630d8eb10c853f8e2f384fe9fc3151c23a4fdf8102009a7eec5db0c353f6e725874c9fb307542804fd78722106a7eac29506153f4e11c830c9fa3176c30e4fcf8d6e1e3a7e6c0711f9701b42384fc981c60fba7e3c06b06bd3f161b9802684bb09742ae4fc383aa15dc2824fc1851a0c12791ce5d0971106e791841a9f6717ac2e78fb29f7f198430d4fbd8bae186a7ddc22d1d3d3ee621c877c9cc30edc7304fb78f323ed635481808e8f1d1c25c4fb39c9611d429e85431f5b186c758863e8efb17643be8e4b08ea1e847d64fb18df61c6a3a3c7470e8a198471d861b0a7218fa7d7ce3b08ea3eb62a1863e9f573ac430d4fa9821e114c30d87250f313c2e30d8f0b06013cbe2498f2e9f4f112c6854fa586a61bc402a4fa38ae6178c3174fa18ba213c27cfc5fd0e9f1d3c3c04f498ae63d227cec6610f053e6e2e8851f0bfd3e6633686c703c53e5e73f84789f2b147c709c5611c253e360ea82c69f0b1e84768879e9eab159c30d477d9da219843be4f4d82461a4432f4f498bc613fa797c5790c5d3c5e2a8862e8e671ccc25c4f1389e23c3e2268edb8e4a1d6274ec4970c5d3a1e2b2861a9d033aa430e4e7f9d52186a730c48d0905396e1d784749c9b174c22d85fc9c270d442784d959b2a142c7094e35867a0de23cfc3ad1c7d1e4e0148f548f1b181c7a4478b8c1a3c4a3c3c6071cb51e162718f848eff0eb473f477d8c0e3a023bdc0311d391dde3098e348eeb00c474347738c0e3932319c6130c651dc62538e608edf13747c64125807604923b6c4dd1e991d9e10a8f2e8ecb183478b475d8c0e3c3a3aac6111db5144626e85108607183418144f189b613c2088c02b0221143626e850c839300b40e441cb805a072a0e3c02d038d0d56017835486a700bc1a94357805e0d5a04ec0290139027e014809e814300a40504129807604a2093c03b024d048e01d8122822b00ac08a40b1807202c2059c039016502d601c80b483cb00f40f241e3807a078a0e6c02d0399079e01e81e6822700ac089436d807e0db21b7c03f06dd0dae01f836a86e300fc1b846438c12190a287c4dd0a1d1d4e3c987528d6f1e7c35b46738f3e19ca3a7c79f0eb919763b9865c8e031dcc380467b8ee619ea38ec7730ec91a0e3b986828e1b1dcc38e470b8ee61c3232dc77f0cb51bfe3bf86fe8d8b1dfc36246958efe1a52345c77f0d151bee3bf870a8dbb1bec36e46d18df61b42355c6fb0d550cee3a7833a8e4b1d3c39247178e9e1c5a354c74f0d511d0e3ba876e83671e1c0d9473f8f0e1e1236bc7870dad1c8e3c387228e0b1e1c3aa46f18de21c12398c6f10e611c7e378871e8e1f1bc438746fd8e861d9a369c7430da51b1e3a186c68d7f1d0c35f469f8f1a1a7a113c78b044d19663c586588d931e2c39f46c18f161b022d7c77d0b5d1ae63bd85ae8d6f1ddc2d7454d8ee2153233ac76d0a990cee37e833a844f1b2411341b38d7206ca339c6b70365015633a80548cdb19cc02a466b8cda015232fc66b00a9003632f800c8cbb1974006465b8cb600327c9c3510ac217741e7809104ce06f427a4f918f52191a741c6091d050bfe30682fe8603183418043058c1a0c1230fc6070c3d191e304864688f3182c23c447d8c1611f223ac60b08e911de305847688f7182c23d44f389b613ca27ac4db09e9198e2b486629eef108c7bb4f718ade3dc27b4c56f1ed13c460238f109e2b08a478a40a581ca029208dc03302353a960238ea49d77183c75d4e9f8c2a3a7a74bc2071d2d3a3e0198e8e822f00cc08b4379808e0de21bec04706f90dde023837686eb011c1ba437b808e0dea718c0471c61192e308864a8c9b18443264e2f8c2238ba0ecc03503b1121e3098486890b184c242448b8c26122a241c6130905122630984889cbf124472f40ab806202aa053c031014d06ee27481ba8693139c1a4411d8066047208cc0330231146e272851a9cb300cc72c40a9806202a2056c0310159047e019811e8a03138c280451989ca146228bc4e50a2d075e01a81d683bf00d40ef41db806a076a0eec03503b90d7e01b835e86bb00dc1ae4363806e0d8a1b0c03706c10d9601b836486131854184430b8c2a0c2a186c61506190c3e30a830e9caf181c72b450389c6140a282c4e30a0918de30786368c6b183c31a46318c1e18c2317c60f0c5d3d762b88f5c9d83184c76046598cb2) (ReplayFast.packedGroup 6 0x138c29b913b0c4e4454606513b89ca138c29b8bff222b138c2728a3d0a3e28ea889c57b063232d43c2911109c613942748a891ef606b4037806d029a076c29b91430c4e2fcc22d8a3d12ca28ec28f9114996b444418c84e309ca15ec89d8a89222632d47bd81ad00de01b429b9147a28e189c8a1514797fe45165f985fb1751450e606914197f217ec5d6513d85d62eb289dc57b227644f427184e50b2a166c14383a70a6d44f689d857b0c4e44f489fc2810b3102e605c840ca27b138c272858f074e14dc10c9104a27744a4313913996ae44de5f584b517e544d6182854b08f544ce27184e90426076a789c56106a23c4a898cbdb08962fe2897cb4f08962d52896c10f06a22c0a895c2890b35447627184e706c11e1602f806901ce03b43c247b1874e44a23d7c7af0f6201ca888d1110c4e29bc271857b223a23f427184e5224a449c29b806b00de0e9c1d281ad22532fe45f884b516bd449e034806d050e08640d68b98a24b138c27385950b2e30341288b7509de2f6c891c3dd22430e741af511d8af60c6453791110c4e068488e8b5ea23f0a1c10c8596a22329bc18b83190b6a15ec317864f2222241c4538bc9864a2f22888d11d22213cb62dd85c71e5932de0198cb6a23b2a2488dd113196a44660d68147222f16ec2e382dea22b2dcc58782a91755444e02f8061035944460d08b56a21f053c08f510d8f421b9c180510b97560cb45cb510984ae4412883c4e309ce0e7c1b0510596ae32ee5d4832d1721045e5ab8acf02fa05e4585811716752a2665d815300be06b24bdc5550b8a138c27289bd12f623cc54c8ee10f421b9c80d815b02ba12245444fd981ce10d20b6c16d02d23afa665c21103b5330631c8f3d14bd2e665af8bad065a2e6265dccb5213532de07c80831d7d32d603480e901c61e12657c069035932b639e8f0d060121c61d784788fcb0a042cb46718bce3f6228ac4a3135908361cd820c820300ec0808cae89fb19c423044f7871e12bc1fc836b1f621062161c57709fd040601e8cb7007e331408082d1197613dc2f38af3199613f41cd839519a20b0c66044fd8bce00f465b803f198a1fcc660820d19a20b0e2fd8871106a32d422582c3195913de01f8cc509ee2bcc66544f79cb232b401e8cb705a232ec080803f198a13f42258cc1072a13da27ec03d196e1f941548cb5059e13e466885fb106913de72c8cad020200fc662833d0fe613dc27e8cd0841b083428a48718bf613bc43847f3867a0d82380c7010e5d13f6080803d196e0b4465d85fb106a1fcc22582a9198232d427e836095e7052c16bc39908d9040601e8cb7007e33140218af315e20b6416b82d10202172c1a28445220a3e3c1be8397077a1032882c03d03e232da881c6af0d120442880c1b503ad43fe07286bca1fb0a6c87dc5f305bd0c261508237061143e6282821309fd43de2be8266822f054408b50f581ca03b41f74fc981d63f22879c42f01c60fc272ec45b0bd6397425c50f18b161572875c0430082066239ac16f0e6a43aa877c16f21db0edc2468486a1d705bc87583108e6b172439a50eb8ab608dc11c8776a1d303a47bd50e786a2430a3bec439094e1df285ad0b50f01439634186a2a1c715b418a9000a1c31e0430050df8652180286ec6530c95436e2b7842d0b294366754847aa1af3b4472d50d58c363aa472d4fab8c4e35ba39ac48b07861cd27d3cfab1d6d38367068fa71c4d434e71d8f049f7f3c343d48eb68ebf3efc3af45f18be21d523c1c56305d607143c150d182de11aa286c5fd0e9e1432867ceb70a8a0bfa224c6d70e7e1de415684490c0143361758f62a19714bc2ca50c98bf61132863cf4f0e71431686083cea18713c41e590c18e2e1d6285fc3a106c942f632a8f2ea1770c9410f9064a173087c17f50b7852a399c163814f02311e0e27985ff0ea71d4c3c150b59c7618fa72ece5d0c7d3f662bb8fd8a1670ecc84850b18e1e1a12857c44b07eb03c408a43ed87ea15441f650ad87d20f6c2ae50ab829a04620f2c50b03c942a601480d30cbd429e2a9855b07e1429607981770225428e26084bf0b3542862f38504a13f1c3c34d46d388960cdc1a9427f8cda1b4c13f509d896a389a84dc153035942661cd837aa12f0554847909580d606b2849c93508b6249a848c57d1fed1a3e378868ea11f0554237508d8de60cc2845c0f7023142260718f7aa10f0e1c33746518be2194432450858be607c428c50838aa2156c13043e58af6179431b42e387ae0f942ae42db85c616fc16d5081827a049283fc04b009a17ec178507d81e2044a83dc2930b9506e60dc81daa0f313e40ed50778222001c04e507581f20462839c4fb06c141c61ee835c8e831a0c3a0506f8106029a836c1130d0e1a44092506b8d821aea834c691024519fe03b80b3013e3cc433f5029822240a4091429f853e009a350c0f502ca048c34a86a08c8338ec73a86408deb1bd437986e71c761902170c5c70b760b82833c60d0b561d0c37587a50c8116ae2d285ab20cb3adc831ce5305fd41861de848aa0bf083c0ed505d8422076282dc133209e03d482cd04d0d013bf601b8efca0af13ec1b24ddd9bce37742598d50a0ab16a417f505381ea048a828c14f056e0bda827c07d0165413634a81228a3717cc28d504b871e2fba824c1af03c91afe35f866ca08f))) (q (ReplayFast.packedGroup 6 0x19c0729184963315ec08b81a322f2139c27185b50c6e07341b0916522da155c8ac8073025e45bc0418ebf01fe41bc1f1825322d632dc5ce8bbf16022ec458c8bb3040a0e3401d80d7229545be097857b022e068c27384e30b6a07341b0916522da155c8ac85c709d2099c0ed82a5059203e40a88ebf01122e745df8bb115862ed45718393040a00bc06785fb007245ba8acc0350062099a0e6d16522da068c2bd85b5022e18dc2ab85c709c613a402e806500d601bc038837f230245e40e69159230b099c0ed9075059145661298cb70b8e16d4163913b977e2e748b8913a839b45e411d8bbf173a081409f918504a6020c8378cb716d23afc1f383e322b245c407f8bb117662c6427780d7007607328c2d075225d45e62ab85c709c613a42da826504c232dc8bc5181a2da068c08b8b9d2302045c8b6918522ce01bc0d185b50b8e2cc40bc8ac304a60b1c08f5185a30a23ce08b916522da15ec2da8631177e19542c988f3176612cc5de518780f202728c2c11722da068c8c15165a2ca45b28c1cb9d23030cb45c2505f89c613a482f517f82a211c28bec119059142560379094a2f703640658ae8a2f30b240ed517785be422e0a2908aa2eb03a48b9c14d035945b6140916ca2e32c041548b68a2df3bec37082f0a2db15ec2da81170c6218dc2ab826522da2d2c264814d01c606b28b6c57b0aae045c13081a30b6a171c27184e90592076c034806d0b6a18c432a81ad169545962da857b022e18c42c79164a2bf04b475f41a38346139427182190a6e0e841d385b50af6045c31887850aae163c13082bb0736163431b915f22ca0b8227bc33709ed45965c2832b175d44fe1f180a6834715ec2ab81170b6a18dc318915f169645842bd85b5022e18c431b865522ca068c89f513b89c6139489d889a96c7138c273915a8d7f07fc0fc8b62839b1afc0e6516b805e00b45b5516987220e345e841a38aae164c1f180e704c241bc5e482bb054a068c8b3cb0102ee2cc20d1c0e7014e020483788f3034606945808b8516622b8c015820301e600e408886870d1a19f477d904f06fe0fdc7ec5165822e2efa8b1c14f20e945862bd81170aae0a0413248f7819e035c56548f391e623da83bc68920ed457e0a984c9035a03a40718264a2bb006c08c515b87ce0d8a8acc02b005e2c0a897cac302fa2c02170c55508122be45a98b51225e0b845ad515785762f228aacbef096a2fda8a9cbb3096a2ed28a8cbf516aa2d6c2578b5297eb2fd45f484b117d92fd625a84b317e9453e58484b5160d453677d86b3034d452e77d80f122931a5c091513d969e05dc59941178632045c4bd857b227a1f923c2c06f00e20bda170c3f9141d045e08b85b50af60b843c284cf098618ba896c4d1098e18ba3c2c78505c2045c18c85b5227a3cbc5fc911b09c6139c1b1912d22862f6c588913308962dd41548964a25b138c273836311c228fc53b8971225a27c28a3c8d3148e05744d2513d8caa045a892c18705bd446e0a6811e95331aa43764a8993c6278428f89de937f04dc0918f4508c10b8617087858f0a2eb2170c1170af62a6417085b50caa165431784bf22850b8654482e11532045c271857b0caa165c4df8b1104ae23f40be8ad485c32a2408b813f0caa0b82888c0f902390b8618c8117095a16d411d8f2f023e0474033801b01f2029c5a08ad502f2033c03c809d01fb03f40d3411b89d20b3c0ed806d02360b8254cc1170caa2a6427184e50a6e085c5cc4a99874a045c327c57b0caa0a042cd4117863215ec08b864f22362a264de8b5e8f0b189c5d4464f822e1e1418c84e309ca15ec5448bc9168625ec5ae864f153213bc5a789bd0b2a332e1ce911c937b189c5ab464f822e15ec18c8a89222225ec5ae8785062e138c28f8b5f137a189c327497b89c6139410c853700de0bda08bc3190aae15ec4bd8117179232ee14082629793138c2748cca937f16d42bd91250c5d045e8888785137e23cc4bd819b0632045c3138281173123ce27184e511ea147c47941178336045c8a249bf997645324bdccbb0f0a444418b83190af6095c8a6897b0c4e165a4bdc4e30b6a18bc4df851f137a193e3279047064a25ea4dfc4e5137e193c5e48a9ea24f39d436a51158c4e441265dc78522220c642aa84e309ca15ec88a853700de0e941d082f71976189c2cd825707de449c89e895ca24f2fc45ed83c915a932ee2da862f0b1e32ea88ad1150c4e449a88ac217043232ea65ac01b014d1e1627184e5196a44541d187851f9614da89dc8990a3e225a889c4ef169d442609981228f0b32d488a83a322260c6427184e90af611c4819806d02ae076c3c2862716be138c2cb8257175a2c445ba912515aa0aa40be88968f0b0c6427184e9196a44541d1847100da076c0ab814b222616d42bd862f09ce138c1b085550f0a44241f94b1d807e00ec58e47858f0a155c21a859307ee098c053808301022d5c5c88b3b16462bb406a905aa22b32d48888319222a01bc03883a505ee451a88accb52222138c2729115227616348938536a277116c89d859317f144ee2bd913aa22b15ec18c8cb50f0a444488a9149229645342fd806d00c6155c2bd82870b2e189c5d4820b04dd45365ff86271819452e8a58cb4a29332d48a48bf72297163489351498af61474143913b8b2e189c5f9511589ca) (q (ReplayFast.packedGroup 6 0x49be19f836283a30744013526d941a0bac4af526b92f20bac54a4ce799ce349c0bd8c6aa4d3422c165526783e209ba6a0c3291a8140462f99010811b023404183f0a4cb10e423d526384ca46cc7fc52618086497e0208196868f0d1c222525d825a009a790c0451e410d6e1ad83f108da1af407184d4a4b7030c0ca50f98a0a43e40eb517d8bd628fa85bc56f07663ddc20491990fe60fba3bfc3b30ade3ddc8cc83f08a9b0eb42a687431e1a1ce43bf505d810602aa733c295216e03e4733905d059142de14a90b703b201b4108917ca4b315c42cd525783e217cc84282dd0a3a0b9c2ff4e9f84663a7a92ac23103da06ea785cf6f0f1e39d471d85d70abe3c2c18185a90a8a3ada929c2790b393b3e2af85d709e517261db84868533172414c8ecf09154946242848708860f0c013524f88820f04241524d838a42e48939090a46b1e3c2a29234a49708a4924c5710ab9491e7199085248b0e6c1ba4f97875a3e5a319c6350aa218ca784c57b045a3c2279dc4311e7542e614690b8a09b04c4826523d8c1248f2380c38b0e013a8609c8ea09f4b0e047d246df826a1b7a3c1c5df0f053e3e0238f8ea42f0e3c90b51e581ea47928ebc13323ad145628a89aaa2e3153c8b845ab8a8216aa8fec13720a53cae0218f2aa33b12448fe518f8276463a8cdc0cd233944060669100a23f0e348cd50af826e048a7cdc571223d19fe063867e8da70e143694673826e42ba0f2c1f903c913862f68f9a836713840d944df89c219ca19dc4df0675474610991d0a3f70c548fd5079842641e28cfc3a1233d468e1cf91a2a07b07d481e51618a9e4582865c56b2195490e2f9902aa077083c81d476f8bde1dba3b6c5ef0ed946660409198a483053483a4101807204023f9c3950fe53f0e2f38fc29d4b0e547524e97806a3a5a91fc0c304ed48f626e8e431dc148ee18b8e54a4731bb4866c73b08f542462ea90cc87b342441ec82629e8704f47a1523783c20b727fdc2811ff548d673a82fea467057423c50018632400228bd1c10a2d48c6330861ca45f0c5c765522d894e11e2915c3b70922121a7dfc32502ba3efc181522981863dda832c6ef060914e629c853f20c9489e1f1859a9e3b085478e5181829e4602912c0e70159488e1d1846ca3a30e848e85181a30203ea910c03b026e19ba90fc1d71fc607620e4c1f909de06bc0e4521d86d6002600480b2a4370ffc05a52198aa2103282bc3a120ad485e25783ff083148560a1866ea42715c42cc521181ca47da907c55b0821483607581aca417039c1f1906ea4130cfc1ae520781d63dea045c08d01161572902c3c72381476e07391daa4070ecc2b7855c82e31ddc0b880269e57051c79547018e020d4a900c3ab079547fe1cb8376a3fb0edc2bc84830b6e18da8fdce9f0bca154c31b51f99e9e13d28fbc0830d7941b6078906ca3eb0e2419b83f906d541f6098907ca3e73bec39784648dbf0bc483486dea3e301dc8f84caf80da32ba8f8c0c7013d47be0908192a3db06bc0f151eb805e0e2477d51e9874601ca8f3c39900e5467603e919ca3cb00a406b813323b1478e261917e81fb03f404f51e18d5e069a8efc71b083d47761e38418a3b70f7c05351d980763d3289fc0e7227d475e0bb81a6a3ab130c23351d3a13e0dba839c02320e5465e0aa9196a3a313ec29b47018e021182881d103034d473e0bd91bca39b0e841b042c387360de20edc1d70586076a8e5c39f08d9472607191c787ce029a8e2c0e3014d470e07186bca3830cf41ca835ca37f0f7c21a51bd80f2027a8ddc21900e541b6098906ca37301dc8dbc0c7016546d62b58596a367020406d80a6a3630e2420c51af81061dd28d6c0f92315421e01f9086a357004400b8072857b003c00a807281f703ec08c42b3857a0acc2e551a987060fe420c50779e6241da8d3c06700d611c28d2c33f06bd468e1f3835c9f4b00fc19b8fa4a343086429b50a582724292747c2b71d1d4136078904ca33f13ec1af510187fe02ca839c3a120e5081e1039100a33b0fec059519b866e142c1b6512b8ae244aa8ccc0db0d79465e01880e300e5100e201855ca32b173c30d4641864a087c32043e586320f928c9c34106c54646135855ca31f03cc1548110a04300b409b803b07264082799c13301ea3ccc0914f4382263d0c230518d8992189c32b518b82a204628c4c1f5035e072a750c1a71d42044a838c39d20e1461603e80b0a3030afc887517984c2099c07280a6a2e3155c27184e922c2029c03480e503b60982603cbf70962301a8b7c0891d7d416e064905aa2c3155c8b0516d892e18da8b4d171173945960648ae8a2c3099c82f826496ff422c5894b1995f204f45aa412582620492479c5bb0b8e062c17246bfa2d22f641c48bee839b1afc5bf8b728347050409c8b08822f045c0d1916d230645842e381171632139c27185b5039a0d848b2916d0346094c16388f322ce2e748198bbf16d22ec45da84ef0bf629da58cc1170aae15ec58c916f04ce083c132516f8af6045c58c80690b6a18dc8b2906f07c645bc1078598a2df155c1438260963315ec2da81170c6e07348b6819b03462c6402b805922f241bc24983e308e245ba8bcc059002e15ec2da81170aae171c27184e904ce45f40ed516fa2a2211258cc4e30af616d408b81a30aae171c27491791632) (ReplayFast.packedGroup 6 0xcac6714ef78b5a1142728c0f1026240a26e7c3151d3d2eee85682648d4b026c77c86a4976f057494b87390e7a1b3c3558f0d256d1cce3998ff092f315ec08b8ff68a0300dc01a850483a30744280458589423d9a1adc5d30e461cfc30286010a3a169c79384fe85630ac43298a8485630ac43098585011b10b42b7848d076e3da41f88979249e023476084891d363a2c3bd84430462015c013408d891a15bc21683b707d60fc44bc924f011a48448fb859900ce0d6c8e64979891a15bc21683b707d6184c92782811d1a484c27191cc8b0b194c4fa858505f24a2430b8bbb06421594158865320061e64354878f1cea1e5436b87970d9e17643038dcf12f21324472893910b6217c95c821f1ca24b844ba81bd052e06540c99255017a49724bcd24f258e2edc92389789b9f194c0ad88e5256e24e25ddd2890b0a0ac432990030f2e3d3c3098281045215c42b282f90bb2185c78a926323660c7c13183d9037a3fbc53d4a9382ee440a4bcc93914522a0410f83ab255d161632989b7046649dc15842fb845a49da158c65314d24a242ec82b10c3a1e3c77682fb0ca6108447292d914510bee94482b10ca6176430e87950dae0bec54a858512f24ae447845858ca60bec4fe8a9525121764158861d0f2e3d3c17c8617093a23c45498a8d09c6373c2c2894306422eea6e7c57104520a040ea826323663c526ddce1306a24322549ce130a3a147c95245858b0a15ac8428a8d1f2a2a4a489c2290502498a17dd2890bb20ac4329861d0f1e3bb417d8a0d252e241a17dd2890bb20ac4329861d0f1e10e477687971e9e1e5417c86171b76127419082fb1176057496c8fc308f50bee21c85d90c0e4a5c93e8dcf05f6244c77b92a912063ea629790849def13747ff4dbba512176415886530c3a1e3c7768dbb11764b6478a80c313b136ee3298a0ba52e23924afc51f1415244e39185d90c0e136c70983510ef217d422642b18ca629a432989b72512176430b89130c3a1e3c7768dbb06460ac477b8576856336ec15886530c2a15bc2168a290766257c81b8237047239b42048f77216e059c02391991fe6009a6ddc2b125121764329861d0f1e3bb41168dbb14523b5e76b85769b7708b430a856f085a0ecc9019037146716ec14d8ebd02d63ce40b38ebe92270ac44898e6c92bf10b49434955a332102a489d2890bb218743c78eed0f2a1cfc3cb8763052a185421c856f085a194c0ad847b0aee0ea42a18e4504661574189928709ca138c2dd8a35146628bc2f692d28563194c94485d90c2e244c4aa8a0d13fa257c93684390c3a1e5439186d70e7e127445d810f05620ab46dd8453037a16a4191834b0bfe15c428e84ef0a0628124aac9132512194c2ec86170aca186c3ca86d70e7e255454a926b12f21274478810f05620ab46dd81bd0b5a16a41918fa90bfe15c41a583510a3a140c54652b382923c0a4aad2890ca6244c30b92ed13962554175849d11560c7c95952eda51217642b2861b0f1e3bb493e815b1226185c972878f1dda3f8e76b927c92274a243298913132627f477c84390bb218743c78eed08f615dc7e1c3a913b2109c77749138ca629a494485650bb2194c30e8617093a4bb4455929106a23f8c7e189c70b0a244c19084e31777026c5dd8c7d25df3a6c05552918f1e3bb493e84390f2a1c8c3cb871525213f0e1a583511f86271a976d2890bb218743c78eed1df249f2948d29120313f8e1a58351138e15ac7f152eb8aaa172a974c39323e54b9e75e92e588d60a661168322852f0a5c14c52e38872057423d52e1803e00941e08776a5bf446c678430d86220c3414a83229b2f35046cb45758aea0fba96ec17b188d49de0b78ebc8843108493b52db87561d0a96cc15d0aed4b5e28e9084a5ab056c3b252d389c2147c17392370a1d4b461d683cc9b430d442294d419a823682967cf35034d03f603c80cf02f203f2966c327065a3562881c0f30272440a364c02b005e114a255c4ab0d921c62965c32902fd4b2614e9254a58f0ef424352c5846a08c401352c3877a3bba76dcedb09e94b0613682daa57f041c22841598256056295ec44b1add4aee2b184f0a5730bac94e52b7843e090c04d876506560602766c229063e498a05bc195032602dc76650c1a182406295ac21f04854ace0878dbaa5631374957c5810e854ab60ae92970dde0c0a955c5810ed14aa647f815d15194a9e10f82411eda4242952d08515254a8e76886e7254311ec2a58302a26b44d436a529f877a157294ec28d20454a6e0f882dca26b3bb473a9134a53338641e48c9aa52f057493e529581ae3cca352d27d0d4a060a6cecd9d24e231f2949d08b032536ee6dd910f19e14196832927ca52305ec229528f83c20b9c16e44498ba61122939c39f06b915de21c83af08f50f6611485770afa08a42718fc303aa0f622bbc4e30aee3f0c93986708a03428494785008ce33f0c338928f87420d72946c3b307e13fb62f38feca5170c8c72252898ca619545434e8b8ade3a2a943d20309c642da121c09b0ad2090a942c5690e854a0e19f83c4a50308b414a8313061d3eee1898fbaa4ff338c691817b18bd49e62ee835124f249f621c927a9f273d3c38a8f92a4f70eb423d51799d36029a133d1790106099a93cd0c709e949de1d98eeea4eb0a547345273867e1572938c0e50159)))) (q (q (ReplayFast.packedGroup 6 0x3ed43764247848e09542ae41d18ad6179c0e850378a723e9a4aac3b312a93ffe2488fb39f6618ba7feceb11edd3fbe30a830f0b8e480a7f0c6e505fd3f3e36b82aa9f7f1c3c0064fb38b6e120a7cac7950f1e1de47768fe09f0b46cc1314f398dce19847fe82fe9d8f183410f83ab25093a762e98f949cf7022c0ba4dc98c1618fc3d18dc90f4138de21190b69bff3d647c34baf81064712539c1c5200e1d5c1574955884625543f983ea94e315e495243d1851a087c0e28305224e0aba121c09b06a2158c7a787150d9e384c1e882430a3a104c92949ad8ef21cdc23a493b81863bbc2ad82728a8f39d43a845178872043c2e9828d02ba145c23d854b0a8e39ec182491b8186065a47cc57104c522ce71d8e75219d22960f0877f8a3e1dba35cc4dd255515262bf85128a2f0a342e987370e7a1cec39186d71e1a114415683050bf2152435c4489851a3f3c7ee429f89120a7c17d8516853f38bc3bf88a514e50a7614e829e8eff23e424483190ba622cc48d88f909120c643bf8a6b052619c47c68fed00460bd408c48f98912145c17d8e2f0526174c5388a73135a1874192926a90d30c9481b480b8ac224ea244c8f909120c6c14d92af0a2d1ba691292710b35122647c85170efe0a4c3748315093e49dc0b785530ab608e424480ab0b6e16f4220844311b63ce40e88e37232600cc4058f7310d11ba647c85170efe0c8492e86e90c4e236c4f589ad1262026c1928baf2586489464546e9a4ba0a4c6ff89ad02b624c419285eb0ba61ba26ffc931135a145c963877f064a2ebe10f89eb175e287a639cc9b1803189c6504bb7865a36ba52fc569064a087c52f4baf8ad2297a0e8c50103a123e672289ad11f224c24fbc09b176a27da551c03500660b3247cd25d064a087c47c856d116615a452f85170c261dfc5d78a1f077a157411a88db015631ca52fc5830756419a47cd25d0c72195c3bf88f894030d446ea49f7a5de31ea4a2ce75217124ee17383510ba61c143918fef1c2606f42fd82c5020e115247cc49f1bd918f671786568a2f145c47c822d247618f247cc8f913ee1dfc459893b08ce125c46d893102b649f439c871520ba15a404d89451936112c80c49f79cda145a4bec57f247925de7c286429277145c3bf88f9092e25dc49d89f711ce026c0878e6d128b444482e8c2491f318f428b877f062a2eda31ed25d0c72145c3bf85d3092a195c4598a0108720eb496988f9062618f44be48f99166497431c86570efe125428b8a5f128a25fc47c4a5f8a2e22cc50083ad0872497431c86570efe12542e9863d8aca3ecc74387970f1e3bb493e815b1802182475e8dff043618f43a14a0191661dfc24a925d0c72195c28b8a0112ee0bac7ff88e6940337b418988e7127625fe04d8ca511eb417473648b38efe27aa44ac15b24e9145e28b89ac91173b1c3cf451792fe17ac1928449140222cc28b89770872297c44a45178a2e25fc50088b3064a17ac3bf8319111623d42b68e9c911724ec445843914bf057495692a30a8a49b247ac325043e15a452f83ad255a419c2bf858311ea2a8c461451794024b94452897e89ff14bc28b84fe92bb030c13a491b8ac20d442b6860f050225e411483a9210609940de8091218a3fba459c449064a17ac3bf895d13ee10e48b683191166246c0ae821f0eca3efc376854321994bb62b68630a2db1dfc224895d176f17942b6916c954707c484280c30b1e09d2500c97f0efe125419286390cae37fa4bfc77f154638bc5008a8b138a4bb44bf831911f62edc4a352ed951625fc972c56d0efe17948b64e9d8bca3a7285fd0bf06ca0e742ca52e18e761e7a551c77f0ba638bc5008a8b138a2a8c30e878f1dda4a5c47d529186a24a42969c77f092a38bc962c6571bd94ae66848e250896382a957c16f1cd14aa62538f66a54b124431b4dc98ef23b447f045af8c1216ba536d27702de4b923bfd25d14da18543bf896b108637242bc88db021e39b4722823302de444451992a525520ecc2ae52a99982342a952c627240633046834dc98efe25ac1758a6d1c5e195c46d810f1b9239ac24c52899d1a0c6a536d25d114a1dfe5368dcf24ba29b47dd85eb14e239b40b7849914be1df43bf8a1e9c4f4a24713528d8e7e495a944cde70c4e388a943c4671bf549b63d08eb694db497414985d3135a49b4307857911b64a1c1db849107ca24c41928845108617ac7fb815b0dd31d943748f0d0e7e1ea45364ff79d823fdc2445287864a297c21c815d25461e8480a9229198149b62e9829324ba0c94935861d14e149ae2f587950f1e1cfc71d8a6d9dc2495c536525d9c5e29ca823d047153d3fce0b481048a3317cc28c4955884625547f948a592d611244d64895914a112444a4e8d8c263a32671cce319ad337e66f862719b9112619285eb0c120bac14685ab0892495637492548b5f16ac2d787791e1a49563d190ce8b5715242d5474f8a3e13843a7876e9e4f043c684497f92fe3c9c47d50d7a1ae1e82779c0450c2a15bc736823303da059c5198ef2a26b37a46ec844b19e9440e2b38fa6a1930cb46d950ad89ba0ebc95550378b063e9a4bec97d093223e4814c2eb1fff043c6e4cdc9221e342214cc29906211dfe211877e9fef110422192c50ab93fce2b7842325193f0e21183b307dd3c9e0ae84390ba60a3489a92b899c7) (q (ReplayFast.packedGroup 6 0x99e2db816f0916156c93b4243857e38bc52d8aa10562272c2c38a95120e090c8778a0c8487152498c855f1c5e296c2e6861b0f2e1c547a783c706a240740de826712a2090c04d8e7884cf08b413345879c5e0afc4e593191c5e296c2a4855f0bce17342dc85b5120e186c3c78eed252228342c38a351dbe38da2c3d2ff0aed0afe71785492632157c2e6858714de0afc52d8a950c361e3c776890725b24a5c51a842114191df632286430a8a415215fd3190a920c9478582f9228e4c642a48f6f0f1e38ec77687971e9e157c19285cd0c321df415f8a8f0ee228c215fc5490b9a16e4842851d09e2398c72382b9057e252a3bed3190a923dbc3cd8667064a3c2c0ad84270ef9252e6e6844b19d524762ad840704ed1df692d80c31dde066c2ad833304f209ca2c3d3191c5e15242af85cd0b6e161c5508a4f064a18647858a9d02b6421428e81ef1f5a27fa2c3d3190a92157c2e685b90b6e49b419286191e163dbc0ad87970f1e1e6c38a86cf0cce161c245877d04f20a04199832f03360b9c48e8901256a252a48ece33210a43ec2c7859115e613623bec55b224e499c52a45878b6e1df419285cd0c32281c842858724ce16dc2ad848a8b0f0c942dc85b50b6209e41408587065e247417386411f16160c94f89d4a4db38bc52d82b1263215242af85e70b9a16dc7308907141a07bc30d851d0f2e42140f4926d12a1449e1d485510abe0d440f783cb0a3a449a133c57125020c4c13353218fe63f0a6d0c4391b414c7e1de9061031a4b4c98ecf770e2540162538e828e8718242c183ab0e861bac3d2900505fd4c662f28a82a1830d44860901ca62f28ac52a53138cca12ea389c49f0e254bfe0ad8e68a3271e8476892a89f8b10e486a41efa326384a05fc1ef081a102405f8fc48a9315242f38a76a5371e5439f87970ec617b42e685b90b62143c94785fe8a93179c2a48a3a9457391415c8e628a934c5c2a48a2b2536173430e529b8bd617342dc9237a51a1e52918c3ef093d28ae7178a2a9f5b0edc2454f25a4fa3aa476e4e638b7216c494d4e47a0222bcc7194a2b8bce29ea4cdc02b005e11522a4c54925fe0a7c989899a93f30ae416e499b8bce152453d41e9a10615c414081e90b2e166c1d28536924715bc77a477d891a398a2a4c549262e179c2e692310f423b8453a45498bce29d42f593170bce16e42a4877d246e4abc53048218652060c1e7844b0c0115262bf85eb0bce15244108325133520862f3881f10424c5c2e68fbb0e6a248c51585671e4a3eb22a4d2ff053e108497f829f0bce4c642a48325137224f621392c28a934c5c2f385e50b9a16e41198fbb1c8e0c4415c905d02b618743cb87990ec61aa42a483bd127a27e4474849d1c72026c1948c6a8a9316e42d884270a914c6698b85e70b9a16e491b82330622056c30e878f1dda49f421089eca46f179c19289ae8a9310241b392370a914bfe71793190bda4bfc2f385e5095a195c22d93170b9a400c3ca87990e7e199472686010a3a4c7425e84130b2a15442b78a05082e3bbc517531d895a0ca494352ffa62e17b425685e70bca15fc32b92ff263626ba97fc5b90bce4c5c22d85ed0b9a4bfc25685e50b6e16c472282b920060b743ca878f0f32078439f8e3b0cca3e7c3008f051dc21474252931d08260ca425e531d8b3a165413685510ade103424f848314554c6e1928eb71d62400a7cfc5ed1f3e1dba98cc5e714e94c5e2f285e714f14c562c184a70c7d4c4e158864aa62316c4326530f847a0f3a986c79f218e40723a3c5d908b617ac3a3530b87320de28ddc3a523754c2617585d50bfd4c1e1de925ca60b17ac31f53038ada18ba049c1b1079e026c0498227838e089c35d530184624a7a97fc4a31f7102c603b80b0a5fb095c90851d78fe637ca06fc39f006e010406f8f1c9e6b03248eb8f3523094bee6d78ce50896369a6e1c32b1b854be63468114a5ef15bc2cc8597085a195a97ace1306a24302979c2b10cad0c3e1d9842307d508e6055905d04720c3a739c56f1cd2171c7398ef49f9f395c0e28fcf0f293abe2118eaea5e3457487f52e59d9e3d1c7b74871894221c27c2c22905023e1413852ab8ade4aaa96dc3ad0e8542b630590ac9deb185477a529f8c264a7a745c6131d154b4e213840ca42f033490b521b819a486a80ec5dd203915262f785489f8715bc7e14a338aae28ca709c5dd1c25401e2b190069e130c5c78450e9899e43a2963c03d1e993d862b19007038a3d82956c5630a3e401c3a9c75309c13e562b092529eeb3dd46b94e3f85020f6248cc9192002256a29dc4391f2a186c29d853d0ef21cdc71f43b5885a0fc41f683b5239a436a7ffc3b70af23ffa955c42d0b3538d68cc8e351f854a962118408a54717947975285887229a291dd23b1edd49ee2b98500a4db087c121526b81363202929c35124a5498e0338434a477147c91d525d81861042929c41724012eee2b6860f022e0f94140822906322eea91dcf9d1c99464e7a3861aa2db0ef44bc47e58ae21f92893c4130b31435e24f92c69cdf129473750cf8aca4b6a866c73f24a925e630789789cbb160c2528e5c9e2f3c5c25390d6a18b08a493150b78ba2158427950018af64002319c48f0c65420e114828104dd419e0ae927a9f6b0be418d4f178b06129c3234487890a121c2db8f1684ab) (ReplayFast.packedGroup 6 0x40741e781b1048614a403d82268573024c15c85490abe1d7c21d82fd0bce129c7b787950e7e17ac2e683250c32272c51145e785fa024c15c85490abe1d7c2f585cd10d2287224ac3251f4d0bf60618f7701260ae42a4820d0b620bf42138eef081e011c1df83bb018624740f081ed03e20de40328027025a066474c815b05ce1d3c5318f2513dd0bf60618f770126083431c85e5146a119c24a86571c490ae63af843b0bca215c78d843b0bca0ae453f857f01260834251829f0c12152426d84210bce1d844f987370ac20eb493e82fd0ce90ae68428e63018607c415c8275064a163c6e9450d8a3e143242bc5e514cd1d7e2f285b90b621d7c42b89bb1d3e39a415c8313128223bc43389fb20ba127404d8c6b19120ca44538c4690cf215c3af85e513763a7c2dc82b910ce16c477982dc90af22943af88570bca28ac53f48a58ebe215c049820d0876128c14f85490bca147c78d8e9f08420c4c4f9893711c6158404d92f490af17944da477f894a26623afc20d0a9216e43af8f6f0f2a1dfc734815b1e4a3a7c15c85b90b6228ac3b082dd13de212c779477f8a923dbc3ca80930bd61cfc3b0876d939626c23afc5cd012617ac30e87950e7e1d844bb47479e8e3b722f3c77f1dc108362f3820d1471179e452843b094a179c2dc92af0e8e265419288568e8f179c10685e50b6e27022f3c20d087628dc2518a38841b229404985490bce17343a384270186157c777840f06ce24741069085147a147c3af876c8e8f1d1c45285b9255e293c42bc5490abe024c2f585cd10ad22962f28a4090af3dbc7d386190f2a160c4528a148e8f10ec50784a7146d10ee04988570a9217ac21d85831ffa18fa21dc8570a923dbc2a4809310ae26943c78eed0f2a1cfc3a3843b0b7216d42d98a5504ce39a4119815b0e9a480c5084241848a034412047478126215c2a4855f0bd617344958643129a0a7c31187950e7e1d1a4a6c43b012617ac42b892b0c7e160c7dc894c92ef272c531494d8b6e39842108a1c925715247fe8857812617ac42b8325202a1e8c39f89cb13aa179453f48578bca215c4da843b0bca16e42d889d510f63bcc4fc8e9e914b1cfc4e548578bca28ac4da48059dda3eba125c42d0ade179c2da85b307663a149018e370812092c99045858b0a39c498a48039e0e3a7221dc5b908764abc21d8a450bca200c4ea8a2b14ad200e21d8a450bca27544018a2b1411200e2f2843b1f7629142a4856114ce24dc471879f075a3ab4780443b948a17944da880308760c9404985eb0c861e8c39f8a450bca17342dc89d524ae28244bb8a909007024c52285eb0bca17342dc89a7064a190c3d1873f100910ee0498a450bd615242f285b710060c9432187a50f421d8c373885720c2056c21d83030436229491f443b864a10ec42b83bd0a92179c4958351084e475c2044857948a179442b89f29257179452289f290af024c2f586430f461cfc42b8a450bca289c04985490bd6190c3d28f4f1c263a741a88a4509b6160c763851d0bce17942da85b3210a37cc4a6926f2495215e52280930bd617942e685b9100b275492b8a568877024c2f583250c861e8c39f87a50ec629142a484db0bca16dc389843b13ca28642c18ec710ae24aa21dc0930bd60c9432187a70cca0a7c51a84b90342024c2e685eb064a190c3d1873f0c020bbc2a48e4d0a52147c293851d0f4e199452285e5054a12dc25c81a508764214504443b8f461c8c3d287151e9e1584929843a900729142f288a90bca29144d38991012616dc40189c30e26068472e899e900717944d38549012617ac401899f0b0618fc3d28f4f1c263a7428e90851391200e2f28805100616e42db85b120c20ef498f842702d2275417280bf139129162a48a451edd295604985eb0b9a16e44ea92571361291652282670a92024c4d287950f1e1cfc71d8f05136217ac4e54a45948a295404985eb0b9a16e472592ff0e9929165478a5513aa28ac5224a8f94aa024c2f58fb90a9227fc5158a6294ab152404989a50abe17ac2e685b914aa27fc7dc89b1131a48dc76e49a58bd6269252ac5eb1fca293e19289a0946b116c14f4a079d3a29fa4ffcffd1e092756782877f8f461d8639f8761012615242dc85b10efe4a3c27049cb8b9a16e492b49a59ede1e3c71d89d4914b07840f8877f14ad215e04985eb0a9217942e685b924ae420c4528a568877266c42b866b08361a241a88dbb08aa10ec08847478bd6116c86f8746857f17ac4ea4093a632024c15f88e10a923dbc3c78eed134a26744e58a64933b05744ce49d5864a190a4e5d3190a920afc04989a51ede1e3c71d84ad0bca16dc4e08a25094a0c9474149a59366024c15f89a5094612942db8a6502de418451249a59366269498c82bf0a923dbc3c78e3b1e0a3bb42dc8a2b1cd24abc0ad8ff1151d269698c82bf0a923dbc3c78e3b1e0a4c5c4d249c181864c724cec4a30e99263e192877c92973ac432248a7830e3a6215fce2f1509090e2a5930e81270afc4d980932632090c2a4855f1daa289453785492632109c7b7878f1dda16e47348eef02b60ea49328a3e8127024c53245878136323a049d31904860afc2a4855f09b60a942e685b704ce26944e088a70c3a1e5c7a7858706a240747098093127a2672049c1ff0e2a181c2c183ab0126433a2c3ce61131d))) (q (q (ReplayFast.packedGroup 6 0x138c27285b5058e260c1758b9c955f29542728aaf17812aa628f8a84954b21f428f888092bf257c5064951847e2b1a43bc51d0a9e33442cb45238a3a153c27285230b2e2abc43b494f92a2147c4a748778a3a153c29188738b2e138c67545239b76148c28e854f0b2a2f0452a8b7509de332c5ed45238a3a153c6dd8595042a09e455484e309ca21cc43b8aa5154e148c29285cf1ba62f9c2858b8105a209b459387e515e225247aa879b0cce0b9c5e09051162203c409881230d2e3bec06483349ba716ec2e385c109ca16d41cb8f8e9b77138c6688ceba5e6294a671c4e310ea28ca668c4e5155f4bcc556ca590a3e296a554c4e309ca2aa4556851f155d333e8898b42999b454c5a54cbb8aae153c65d4cc994660c7a623cb73047e2b4a5dbc76d09392e7e1548b6e970f2bfc2258b88969b2e143138b9095432dd45d682a916212a7627184e723992a561588a5c8363139427381b09523442c5ae4a8f8b8e16d416584e309ca30345ba8bad16220aa44c14a57a3062d2a52ac4e309d20944528c20f03b1293e2ab9117031609ca522c5bb0b8e0b72515c4cf1ef5286614685df043e07147c38f6d055528465b884ef17a928262aa84e30a9e139c1ce8a0787e20d8a4fdc0ff22dd27e65cf8b87065a2d324ebc9cb14dd26161d2875e930726144c0851f1305275648388ff0a3e240a4c3c9871212043c52e49d38aa6165a4e5c29f14a127261d18f1e93870a7c53749c1821e338a4ddc5672329269e6ba8e1f096638aa14cc299061520b614f882c933f17ac25185d3146a2014870499b946a18024cccd590c4e35324cad1932629264670e8ccd07f638524c4ccc9080238424bbce211c2e0fec667446980ba0164234494d808e01041d98efe9283160c982479d9dde1e7492e493da49e39dc928426b84d6381a495c16f090d161e1a88586904b0d4441248ef814e02b42b88e9a8cff0ffc33f48a78656374a452c04723cd095604d82550ec921a6822909a90cf0c9485c48578afe087c2b4923c904f17848114825821e33ea3b7cee11d861dba401c6d724a91e761cb83788edb184c975848a8c8f17bc323476182ba3f02372c6e506091d7e27284e30a6d1d3e2b292d08e8f087c192879d0e8e168c83147479d6e167c3ce46758ac23ef2311c73b0f4e1cf4786898e8543084c0ec4237854208dc18845e79d3602922f2cfb71cad16de0f8923e8b670ebc91645778bc2043c15745498aca3f72189c31325020a547f691631f1914e6041802688fb157c81c443b837a40721e7c5ad0b4e16841928539206e48d430d4303946a2a12162c085006a00cc16542b99e7a29a2135c6271ba9092e1d992a4817f16b423e4085a62202fc0428a42848715c47ad41b187360dda080c5711ff5024e2b7842d076e12341f540858362024c2a485e50b9a16d42d9824b053e28d415c855f0c461e5c3ca87991e9e1c8c39f86651c263b3c278899b0bfa18140de81fd06960d3c2d382e708a2041c16282430ade0214080826b0b223a2c2ae83b9093202941f642fd87aa1652135c24b0362179432b8093146a119c71441018126092c51a829f057215242af8623048615bc2f286570f32199408084bd0826166a080c24b012628d415c85490abe188c0d885cd0f2a1cfc17e8604810b179432b856f0362156c04283eb1c5a104c2c890c9097902162ad85e50cae15bc09d81b1010a0fbc20984bd05fa09ac2c88101195233440be91f1019e3d0217ec5e50cae119c5db40858ade021405292268497092c15cc5e5017e2a1a125c0bf0bca4bcc17e80bf04860ae412585cd0b7218743c78eed14524b642bb92ff136d0bf62db80bf0486398453442b9817e2392133c7471c25090e2a4855f036202fc2e681ef13e9089e2ca859701da10d2106cda709de35e20d8c0930a9202fc28f92d7150102fe04982b9041a10ec2f586090a920a942e685b90b6e02fc2c184a5053e3984113855f092a3dbc3cb81b1255e262a113c43b01260834252829f0b060fdc1138243064a024c2f58eb70f4a0ae42db848b0782398410685490bca3d3c4f99247140d090e2db82b9044e122c2ad85e524ee26d2113c2b90bca05bc4da82b90b6e024c106843b094a0a7c73085830bd615242f283251d6e1e943d18f4f0e7e27cc4e58a06817f0ae42f285b7017e089c12189f3057205bc31c85e50b6e398432b8267064a26d2133c093041a0ae42db8e61146a4a1a121d06109160edc4eb4227857217942db822705f205bc2458485076e0bf424f42278a923dbc3ca873f0a92024c10682b90bd6089c121829f24761db2121c5b71cc20bf2113c5490abe024c15c85eb0b9a16dc19286191e16056c830848b076e090a05fc093041a17ac2a482a50b9a15841a880bf1dba1e5c3ca878f0f363d3c38a87230e7e38ec73a86671d3a089c75b85450a860f2c1e780d304ce1db41818fe10b5a11346dd845308b62a4c198426784ce0ae2113c20d0a92024c05f8edd0f2e3d3c2f58e9d0f2a1cfc15c85b9064a4abc3b640bf857217942db80bf044e41840b789b4844f20944138735133d02fe1068549078e024c15c85e50b7216dc2d88325044e179c1de9061263e1c4c9698169084e010442a8a7f017e0b922f3c5e5144d0bf62dc893d255e2622121c9cb13a5089e4018ee083631c547a7855f09b60d441d590cf1c26) (ReplayFast.packedGroup 6 0x151c85c4145828a0c7411e895105ba21d44a342dd828a08f44a8888105ba0c7443a87530b1a2e5c5ae832b17991d4e2718145022e223c4a888fb0a9e13a42cc82a10f62253c3a987dd0c4e33323d8c14512a20b7e1d38fcb0ebd08f616e82df028a045c4e3888105ba0c7411e88fb10ea30342c887b11291117e1d38948847b153c0a285b50c5e045c27184e509ce12b485e848f06c6235c3e18907111e23c448188bb11fe1f142ee83ad087215a41a88e131e264bd45b590c30ea20e3c22f8099047a07048568f4a91030b740a284e309ce16d444090bd06c62544441859117b2290c53d835113e9220e0a2888112a2153c2da865509ce138c85e8363063a045c05686310b2a085c4a483a7110641444ded08b222d257e554817d02f22bda4a8c6550a9e16d44a3912d0b35253e4a389510289220618e88751102251c0a289bd13ad251e2a785970b362e6410c898491030b7444085930b223032440c2dd028a153c44089471293085c3af4881863a0b7443a854f05be16541d3888085bf05142c782de85bb0c740a2811709c6139416e89c713aa253c4fc894910ea27340d08ccb199d25260a281171292139427189d509ce16d485e8aad24e20d8c4af835101362b1a4fcc4e314f5253e27284e313aa051428e831d0a9e165432a8875137a27324a4c4e309ca253c4a449cd89c61394823495f89c613944af8a04938f138c2748a5085bb13940a2851d0a9e165c32a82dd138e0c7427189d510ea26f60d089bc938f29bc28f8a9e90eb426c88c42dd828a14742a78599063a045c16e8875138e0f8c05649c7863a0b7443a84e3028a14742a785970caa2a6c2cc8117015a47dc2118ec1145e2a342508bfc85bb138c0a281170b76171c27481d91d2e084416e4951a22a295a43ac54f0a3a05142cb887516d2189c5b84875822e138c4a488751586189c5674875847e2d3218ec14509c6153c272806b00d214dc18e89c70b32039c2178a7b09c6139c035835f09d2045c03481d909ca253c4af887512a22aec04d89d492a313bc4a849c780d6139427180690a6e13a40a2811703b215542a780e501da16544e3911d21ea257c5088627139a13bc5d849cd96da2aec1e48b6a938f01ac27284e300d214dc2a780ed0b2a03a40a289c7137b26f45a549c789c6051403584e500d214dc2a780ed0b2a195454d81a113a90c7603584e509c601a429b81450a9e0c74076894785be165218ec06b09ca138c0348537028a045c2a78599172e10cc075831d16ba251c0d0888e8fbb15542a783eb226e02b44e3431d89c613a403480e703b2311a16fcbff0c4e2efa0a2c31d0fba0b7c0a28c0c85bf0c7416f84e309ca086429b8753074e27342c789f910fa29724fcd0511781273610c89850a9e166c3eeca950cad0c7616f8145063a0b9c4e68219130a4144547854f0fba166a4e6c54f139a08542cb92f3148527368288bbe8ea7138c272821913f10c763a98a97063a0b7c17389cd04ae4bf4527ce6d064127362a787dd0b2d1d4e18e803114660b7c10c831d05ce153c3a989850fba3c642cd47dd89c6139497989cc8ea70b7c18e814504320b9c2e384e30a9e139427485b512f6261416681bd2076166c9798a5314b21d4c52d431d85be155c271854f09ca13a43ee831d05e6293c15d81d9056a099455291d115212a9616f87dd063a293c15a8a97828a2efa548c4e309ca14dc4c2858f074e220a527c2df0fba0c74179814509c6139465d8a4f20a22efc29b8985074215542a783ef16d22b0c5d88bb30792247c11f8a8f1709293e65d87dd063a171c2da8f5e93f30e8429b49cd94a6296452d89f91edd220e2aa854f07de2fc456a8bdb10fa2732440d12913ad21f68988b10863b0b7c0a285570a9e2f244bd8f57063a2efa3a9c7531d9d1f7643e8a331eba1f7243ec2df05ce338c51984e5110621f444085d71eaa27e67ce84e0939b0f244f349c795722d1c11f8b428f1b076415a826485bf155c2e3854f0f1a293c5488a5705be098c1918321058a28ca16fc9c700623cb42dd85c709d2139c041802701fe0b7a4e3ca4f15222a944e385c70b6a16ec2e2876c938f00c43c68a4f1522295c2e385b5138e0b2c66449c7949e2a4427184e5020e2a5c4e3890911fe240c7b787950e7e273455584e1120d27365a48b47064e27e24e3c0910062293c54884e302ba2abc0c286ab0f3628cc4e68f6f138d2abe5558b83065627e2555c32913f12a965968b2f065a2ca254bc4e3020e02445278a9117322a3454b88f11ede1e64354818503422a2c1588a4895230514548878d154a095c65d4aa99eca2be2553c3a70ebd2a9688b878d0b8e16d49348322949f293c88b8281154a0c840c38e6c954b293c0a28a91977e2a3e2c78bc0930701ac034875e8f1b05143c6905f2266153c4c1478d89c613a43c6820f050207623c6c78d149e295a3c6c14509c6153c2748a550f1a0a844c1c5970cae442c43b8b5c8f1b29540a28a4f1522074c1608a550b8e138c2a785b50ebe0e942cd92f314ba1e3452948778a9e165c268859890eb2d942778b8890e70f7c1af452389ca139c1bc41458a3a148c0a2854f10e5148e141852309c60514553887509d20a040ec898314660c820a2c877050613945548aab0a3a148c55288771e5a445c557854f19a21654547914101da05148f449838b8e)) (q (ReplayFast.packedGroup 6 0x42541b049cd800a253c50f84c9139a138c2a78a21144e157c2eb861b0f2e3d3c278851d0b2928b64fc8039015e00142aa84e309ca2d6c57c802b145a10345a98ea5019a0ffc74a8b57220e2d548a8813d143e288451184d91696189c513855f0bae3dbc3cb8f4f09e214847a54a4589c6139c04183e71f8e471a518c04301fe14e2516c94f16ad106e27184e5146228b4290841a93f303e4002452389a2300a07cc0f904e34474037811884130ffc2008bdc8397139c00284e306c50596872816480ef0e64291400597aa01dc0e58005160609c45998209000a2c0c0d8819b0242065a138c0051606422c4fc8bd302b6171c2da85bb0b8a1db41388077095a2c6c82986970e1a2f6c2628bd1071e035c5d88627093a28161e3841e93f327e403b4271800a09c458149f989822f6a4eac0411fbd21060fb82f08e83098c19146e187c6127a35fc0f71d7d12a61f19224824f457435e407797aa049c0028b0300ee07061d1917e80ef01dc0938bd7000a2c0c5e984b1169e025e0a6920c80ef049c0028b030b7617142e385b5012e11cc3b6920b158e06c403b8ae4836301044ea407797ae13942738077143e0df42008bce80ef2f5c1fb80770e8212a204bc1b117a6049c0028b0309c613a484584990d7e2c6c5028117158e00ec09b800b1082236c53589310e5e025c77d81f3038207645b541b1824e001458185bb0b8a171c2da8151235a1db40d8920d169d06c60028b030d7e2b1c8d68b330362033c79982088d7f0f8c24b41b182f2125c1f18ac6824f001458185bb0b8a171c2da8bd10d7e1b845a780d7024e2ccc3b689f9163604cc8298f330d3605e43988ac7176206c45e9918b09321d4c00d81170c4e43fc5cc49f9800a422c58141278dc22d3c35f8bd117ae0014581803301f246b45e9814103621ca433e8691024e010c4fd8ebf15ca01d4880412797a605040938b1a8dc31afc5e88bd7000a2c0c2aa814d035a0374572840d07fe287a35fcbd117ae001458185bb0b8a171c2da84b3095e2d3c5e991ad0eda15542a790ab0932125c00d811707de3f2435e4271826608268458b1a838f3cc48c341b197a20e3c005c461146a1192002c1b11742071c5c489f91536001456380e310e900160d8800b000a05ec599817d169e16ec2e3912483971afc5a741c7801600140e38ac702fa2d3c5ea80e90d7e21d20e3c1b1174200c407281cb148a2ddc0228209038e445c54f814717a201cc55590948397002c0028b2f2279071e07281c703622e840838a5d16d60aa4005813b00562f1488b81cb1df61b841788329169e051c52d81ac83972a445a68bd90b222f420e3c03d00722e02005c1b11742041c10081fd171229745b540058362445c5548bd103622e8409d81070056171c27285b500862d3454686e10d1a2a7c0028ae5007219ac001827116d60b2c154918f02222ccc077800b038e072c29c8ac7047e2e2444c82f114b22a5a29cc4e909ce00c429c427195522f4454f802b169a06c45d0813b000a2b9401c866b1e622a343468043020e155c27184e909ce00d452e8aa5054a0444077800701e6009c5998083158e027411d8e9704e12a960d8810714ba2e2401c8ba1027600ac27184e903ba08ec13f400595522f4454f8a8d0d1a2d3402181b1174204ec01584e309d22e1c5c4800516d600d44fd8b3301e6044415282cf226607745d88b7717b208ec12d8aa5158e3cc457b4005951a1a345c38b8915522f4454f8b4d008606c45d0813b00560aa48c781111666001400589fb0cd600c40018ac7047e071a5c3c1b11742041c52e8b6b231e06345994a9f819a035c572818b169d2a365548a9f15192e06572826d16ed2a365548bd1169a06c45d0813b0056153c77d803f007a00e45e78b7715ca2a341cd826d0b312a360158aa917a22d340d88ba102763bec01f8a8c969b0dfc1c18a8c95ef01e4068809c95532aa45a780eb155621d2554c1b117420ca45e241b195ee2e240d88aa8955f158486141b1836203ac5574b2fa5fa2ec257bc1b10b262f6a557d09b1557131c5ea4aa9969e0cac5e24a9b97aa1afe2648bda83631afc0d8855704ed1afe0d88b77153e2aac35f8aa9169e04e45b581f515352aae5558bc8955306c44794a9f97a2036406680d317122b945638a51176106c635f8bd1036203640668b8904da2b9235fc37f0d7d06c60d882d1163604c454f802b229506c627184e915521a5c3418aaf171209b457280b1016a2b1c1fb83fb20762f3c5b581b103fe2f62557c4e303f62dac1678aab856a2ec2502c37f0b76171c2e084e50b6a2f4c1c28a048d7f138c27291a10d7d2aa6168812516352a9601e81f90cd52a7e01e803b16ee0b4458d4a4583c20b9c5224a9b807a2dac8b581af1f312a5e28f8bd895230dfc1c38a8d8a462f3a52ec5c70b6a2954164905e94b729645ec85fb17a6133c5ed4a598b1e2f6a528c081014901de03b84e509ce44048db8bd107ee10048ff8bce940b3e3c5e749f9865a2d3a37cc6f91dc1275e06480d515c1275601984e909ce022407c8026939b138c27385b51e5e0d8a440c88116a125464a8839307222fa24a8d04b17ed253e27184e72245220e0a98ea291032d142858b5c8fbb30345c0850b17cd1ec631383228ea70adc8874547981a2f6c2778b74863b059c0b58ebe85bb2e1c5c7423da00e) (ReplayFast.packedGroup 6 0x2c8433c866f2116068a003c005014a253c4a880010d7e2b3423e82e70a4224040e583c70112066c8948be901ae01bc83a81a3229e19ac0be8f310d12027c05080070476044415287b122a50006516800509c6139c5528005014a253c044884f014a00144a7895108fa281c0008901011205041738a8d15221484525866b00aa3cc438f895f0f262c148b18b348f27253c54e814f083e1e4a54ecb0707f22c32525c90101120504173852100aa1c7c5254a9196c60012546c0a5000a253c4a8847d140e2404044814109c6139c01580550cde1c7c3588a0522b6292e002894f15962b248d48ad0940b02240be81a680032404044814105ce00144a784e309ce44741b1806f07ce23dc290866b00aa3cc438f841917ba2b2c4af879302fa000404f495f82f246f2290c02b005a00a42908ab2920329341688b1c909f031446388f70102471a35fc00516c6029223ec005014a138c27386bf08fa213c8ad8ad2909f001405286bf08fa0224525894f12a2138c27383630fe60f9c5668acb158217ec25a80d7159200fc566884f23e51afe2dd85c70d7e080c10281ff17062d9c8bb8a5c8d7f2eac10081fd172e2dcc4de8a5c88fb28b400280a5129e254423e8bf717de2eac04480cf0052001427184e706c61fcc1e38be5007e257c8ef40f9811200140be8179161e03e459f447d800a02944a7847d174a28b404480cf0052292c4a88a8d1746421c38d84e309ce28141b1447d945a0224067802914960014052894f12a2138c273847d12022c2488e83630fe601bc1e38bdf20ea421c59c867902f21afa480c089019e00a400284e30bf61fcc8f9803f163a422c5824793960e41d459b447d945a02245258005014a253c4a884e30a9e1394273817d151a1e4c2fd8a6f06c6124c48088fd120a16543298145065211f23c9cbdf040a02240be80cf0052001401f90870cf200a4335868909c613a4273911d06c601c41e3809f0f26001c11d811103b22e7a516c089000a02944a78bf4940f2a3400240a5800a332c052487384323bf235fc09f23e201e457581b11671148655d91571581029600284e309ce153c0528555140d04ee10281ff174a455c5b640a58112001443980a501ae2faa052c13b17fe1afc2718005014a1fcc04481a310e604ec4a8913717e62c2c5f0802b007e138c27288df0a42237235fc005014a04ec43980890d7e2cec0bb8b0a8a43148428f91f28d7f153c5dc92fd0b310296516811f014a0adc5dc427180861afa052ca910276001443985c709c6153c27485b50b3240ec16380a5003609c2548c11f145b28b40024a6b81aa033c55f4a4d807e00f45bc4857875a0c9442b4a4b828204fc5d348c781ae459243bca4d0a3e292a0a1cb3f17de4a545924089800a022409d8143145a03740d6887706bf09b44794143800a050c1af808915da1324463413b953a001206fc0f5137d02260a1800509c6139c56e91cd199628242738b530112034c55c84e322b62d5a044ca6b04da02245a2803d16ba2d4c1c88b4303fe00b406f866d0d8e2d145ae81ff09c61fcc440904881bf441c5aa813716fd02265ae8b5307222be45488ab901a62824044813b027a2d2406f8b54811329ac5a1826d168a00f45ae81ff005a00dc27184e70cd63cc40448b29154a473a044c26d168a010427484e7011227ec0138b1301de4b1a552c3c706c52a7e1368a978b76171c1724a91a3660f9c5ab4a6b9996282452a8b4a9413153c2cc435f96be0014504835f220e155427187f308122f9c5f88bf918120fe4535435fa20e134c51684e309ce27341d0835f035a15542a790f294b713a427380410102009c2e285c7031606240824a09999600124fcc54f1292166a4e6c54f0b29050e00284e502860fdc752911d073a0822463d095223923165f783fb17c91f761fb84a51981106e564840115a10d863ee884c8287050c1b080051996138c2738005239a02bc2aa8a8d08162f9427184e508350d860a180af000a155427184e506ce0d8454e8ccb08162fbc20dc8c7083623124afc3852429106e28f88c886c3050c1b38555015e104c20588be828700141b089cd02862d8c5ab4143807202bc2aa84e309ce2ae4014895f018e441c5ab8b4b16aa253c54687531aca2d4c2058b5106c647345a483fb078e2d740a185fb083527361b080af000a15544fc8a09129e2a342058a5b223a2a44256820913992a46035917294b700140578a09151a296c2aa894f08162a5c5484a9b80b206b254bc005129e441c54d817b159a2b2c54b8ad0953700144a79107160e2c345848a9787f629aa548cac902f62c12546c4e30fe5296e0028a09129e2cdc0578b3507f6296a535c4af1399296e2aa8005129e102c59b9107167227342578b3c94b312b40d649f9815e00142aa84e510e627e42068ea493f30d844fc4a2d80de44724fcc00510e627e427184e7145a441c8ad8b3b14b20f1c0e54a5994b62f745ef8a591c92485a52dcbeb23361a1438f921717e52966066904e945b138c273915b17f927e643984e507ee3a94104487389c6139c1ce887286c327e451683611462001404191db148a2c2c5fe8beb1646049434b868324350d8600283611413282488e4a1f899a481a33bc67719810d8605780050aaa13944a7840d1d4a0d84104c20917da0fec5f14361939a12b4271800509ce))))) (q (q (q (ReplayFast.packedGroup 6 0x216c23e86bb018620ec2518ea710851aee23e8e2f05ba01cc35cc85b10761486253881888fb38bc16e807308c2216c304801306f24c1c40c884710960eac2b08f5d0fa211f435c87511d3a214223ec21b043e49dc3fd44618026421471981f1248e24740618eef0b2209d220dc3511c9d10162f1927a86df02141498aa286bf08a42bd915885bb38bc16e885e85cb0114020855b04ed0b760238e33008a010402182dd04ea065c8758279103a066c253884d107e05bc3fe83250df10b7602380450082483c13b427182ce0a8c73441d9819a47aa07dd033010a03ea051c9c311a102262b090e680a3127c7d6849880970224024804b162601440628001069615542a781d9163e033456d91b323320fac0d6814d01450766044804900962c4c02881d907c640b408b849e83b3012c59140898092012c589805100020d2c2aa854f06be2c7c0668adb23660fac2648b268097012c04481cd018a21d402540f99722032c5764089809601440628089039603e48fb8198839700c452d40f980960144044911702a6171c27184e90b6a03e481d8257059a3c0a0d8c001069621f2051c0590b8e00c42e28117014612647f98ebe8113445c02592410096022485540f9a2f62b840668b8c8113066406280510aae455c00d87530eea09b4479804b80a201242e285c709c613a407c8b2901ea012c07c808900a2050e03a818e81f30124028814301f22d4a0a1c049019a036456e8a9f168d03e69058b5681130124028801b227e2d5a025cb53019a036456e8b4700ea466481d8105047602240248b4304da2d1402582a5207a41a435d4089a21e445a03ac03109d2139c4ea405180a203440e5814300ea374c0ec8b8b162e03440008337018e2b842dd85c50b8e16d413881b1165a03d404480f9172909c606880c715c201245a3800106962bfc16e88cf02f6062459641d9a22e072c02880c70092031454b826d21362b720a1c05101a6050c5f880d300922d4c06890e91719050e0e580c51ef6014406880c700922b745a3814300921644136888116ba01041d180c500020d2c27184e514ea212c6678f1d041e29740a889c88397014402481cb03b2133425f8b5683b3034c0248b53099e2fc20e5c0510092072c03a827103b20b921afc4c716450b965aa84c717e509c6000834b0aaa153c1f984c7098a2d7a0ecc4ad01a2031c024804b009e000427184e5039a2b745a38b510b2209b419b888106de27bc53a870706a21ca423041cd89a2131c601407580a2034406380d3009201d20e5c05101a2031c06980491ba601d65a98ae906be2e32028c0511592155427284e71ba63bbc1be4051956a014455980f115a201d4000833706ce012455c85bb0b8a171c2da808908362ac40c480f98c9a1db43ee814480eb2acc0788001066e012455c808907f22b2c2638ace80a3000419b8ab500a22b2c0668ab103622adc07a8ad107f20222028c0511562032c55f8ad10b222b4c55883670aaa138c272840108222884511851f144901460248ab900020cdc55a85bb0b8a171c2da81b1156e03d40448ad10eda2b3c26387dd0c9a0512024c04f0002033c064805101f223dc558859104da2b4c55e814315920cdc2858049156a01d455b80f506de427c88440758002050c564833703622acc8e981248093033c07c805111ee164456980c9156209b455e81431592142c03a804113f6012203ac00109c6139401a886d09de2aea024c049006609c407c80cf019202f45584049819e03e455b805101922ac41368abd11ee164456981431592142c020800109c613945618a55157613bc024886d22bd012607c80cf00a20324558826d157a2aec0d7800111ee16445698ab301e6050c564850b066e0124027802f00ea0034387836e81f3014406b80f9118e29445d940898096013c04440f980a2032407c859315e1050e202813a81f303e42dd8a3100a2171c13682e48277139427391fe81f3020402080311d7e066c09681928113022409140a5866e0daa044c6970e160daa028c0d501ae275c5358b8d010244fc5c8400783e6080c10281ff039a2e0a002c0f31d4100060029107000a138c27391cd09c613a400081f300a22fdc0038203171e40ec0a14051800a029427184e722b6000409d81f901f211f400280a5129e02240e58b7b096a01420e5c0f9000204ec0ff847d03e6080c0e6804d05a2072a0e6c55709c6153c2748b650f1a2f220e5c26d02862bec55d8b1515be02c473281248287138c27481d914aa0402028c051009a07cc27184e915fa2af40e6817d17920764152823b028504ee07c800108fa0014052894f01124554587813b17920ad45df4143a0ee478209dc04d011200140e68b7303f60b445cb8b2504da049457786971e6a1a0c59f80b1148a2b4a07cc00108fa0014052894f0112138c273915b22ae053c0e6907505a2001c09d915515a603e40a1413ba2ae0734168804d03fe04ec55d8b15165612d4050c1791e65001e5fb81ff16dd000623e8005014a253c4a8808909c6139c0008be9000e456c0a78acd20ea2ce48f2908b1641001e0008a0717be001c0448005014a253c5f480d717ee138c27381a3161200ac84386b106c60f9c5028acc800f001427187f308fa0b9c35f852100022b340448005014a253c5f480d712a224040e583c7223a001c59c91e512be) (q (ReplayFast.packedGroup 6 0x207a01ac035006e3ea485087ee806700d401b908510da15ac28140319eba140400780110b9e17ac030805f006a00dc0318065006200cc3ea85032142147429787c70fae0bac2ff87810026434a019cf5d0066140400780110bd6018402f806300ca004c4d28fb90f9239ac3e940319eba00cc00780110ad615bc01887cb04ce147428f90850fad00ce7ae87ce80633d743ea4011801e20cc2ec850100c2017c03180651eba1f647aa878f1c7639d400980110466263c40040118a02003c41985d91eba1f647aa878f1c763bb42b38f0510f2139400888110f3e21940188823253e15ac43792d703dd00c62c1864124ee2002008c5d9006200dc7e18e8b10463f14432400f8a0200c401a800f002200cc30782a7106620443ec8453045243dc08b847d10ca0c6485987bf100210e43f8882302ba0c9414684a70f190a9e007801100660d7c1b7806300c20bdc28085eb05d60a9c23e87cb00221f3c0198501006200dc22987d31f861f3425385851b9619544e142a780661014008835f06de0a9c7ae87c8854f140422482a7105d0dbe7ae87c686bf00cc2028011001e0dbc18a83190f921f3c3e585870fa900ce3ed801190aa003c278801100c601841af82a505ee071401a803305d635ea019c03505d635fc3138d7c80230d7c0e28033006a20cc00887bf021e337a1afc50100c2017c031806506be20cc40887f106de0c543df8801064a114c432815d0eca1bb439d80131fe1114e2bc8031006e114a1afc35f06de1f842708e450fbd138628085eb00c2017c0318065064a004c32187a10dce1d940ad8e5f0fd605743d7435f8ba214042f5806100be018c03285210fc20c543fa832500260a4c32182c50f460b9c39f85ff09c20d7a290c06100be018c03286bb0eea1ae43d7852108e220b40d68a3503423eac6b846b9862a02142e885010bd6018402f8031006e018c032801305261ae416282e70c023f0c85e87810fee20b471d87d08eeb1f8c18a87f88d7708ec7da82a70b0f0a4c16282e70a020c942c346b9946a124c403458780c6018402f80650026174428085eb0c861e8c39f8601146a14862498f6889e31014007850100c2017c0318065105e21bc40685d30bd613c43f6836f062a1ef43ff801305260c94162864305ce1e8c3d087a90e7e1b9c33386010eca0cc41978a3502ee124c35d44f1880a21bc280882f00c2018c152844905d60bdc3ff8e45080a00cc0188035006e1ef40878c1919b233a411f862719c2164c1f64453876e12441f9435f8a3a42144074011906600cc01a801119b5003e3e0800f105109ae2e885010bd609aa153c5d10a0217ac031806100be0194009850d064a190c3d1873f04d717fc270851d0a41003e031806100be019400984050a021824135800f06be17ac2e982a700c6018402f8065002609ac280800f06be101422987eb10c2198c7ae87d288a71014423806300c2017c03280130f3e1cdc39187391e9e174c1a885611d3a13c46d0851d021e42143f742a780c2017c03180650f7a1eec3d784db06a210e43cf930d0e6e1c8c3bc82a708a50d7e202886f0fe221942ee835108721e7c39b872308a6004608787be801f0dbc18c83150022003c0ba840500c2017c031806506be161c43187d50ffe10e41d6815d043e0c943c54587806600c401b83511ee6189c0198031006e33fc649817b1a610d7e3dd87b30c461e7a135c58700c6018402f8065002610140198037091e11c435c826b10de1efc3f88351021e33f2135c405006600c401b8a350eea09ac6828cf91846189c1a8809b06be1f52135c405006e043c13587ec8eeb101401b87bd04d70d4413546b980c201942478471006600dc1b786271c19161e2028033006200dc2c3886f0f7e0d4467d8c8f021e026c6eb87f106321f622c3c06100be00cc018803500ca161c04283e505260b142b6862f0caa426c2388a350eea362c64d8d030d7205f411f87aa8b0f10147ae806100be00c401b806300ca20643e387ed0b0e1eba40cc033006a00dc40c83511b1233ec0e2810f0f55206601980310faa1ef404d810f18491f6e7ae87da900f00cc01b8d070ff7112c70447c18ff63d743e087da8d7300cc01b86b92572164c6d647fb80c2019443f8837078e00c43fd8471146a127c64d47fb80c6018402f8065002620dc0198031006e1fec613844b19211fee031806100be019400987fb0062328a3fdc031193a00c42608ca68f83026c3e047e790f61f5c3f787dd838a4b922dbc2330b6d1f367ae87cc8fa312944a045058ad614123d8c4db1e6d1e4e2b28f968f1b32b423b4775806600dc383472999ae4b7468e47079ac64af466b46bf82ba0f4235dc033006200d4612823f19b91ae6018803725323812290d0851061143617382eb0fc60a4c16245019c5e216a23ec31706bd0b762e8850c8027004c16e882900e509ce061827304ea156c0f8879c81271774789401385ba01cc0098e2f0126201a230cdff200d024e42d8031006e3f0c290881910761294049884280270b740398013057a46ac230847d0a020ef47d4879c8a0310141e38013006a00dc717924710b6206442a884b0b063d742b581d10fa2140428188510fce147494d8e5688fb38bc23e86b88a43148442d447d9c5e216c41d84a310863ea4061801306f23a9a230c2dd00e6004c717846106f2) (ReplayFast.packedGroup 6 0x219247bc293059123ce11587ca80cf01ac033846c918b0cac6df46059ef2334c0bc8c2484bb2314577424d849a0972301c6030b3e1812468c2930595231e43686868fff1ffc193832d1ab51ffe6d183291a85076e015802f0052307a0dcc1db03721ffa452c40f07760de23ffc4e90b9519de33b87fe90f3031443c804100e50bde6928c6305ee369a43fc04500e51b7e07a86de90f732e48cd8da890f321e443d80d3019a303a43dcc45018e32c243cc0cf01ae0324608486f8082036c0394395808e0e5403947f7847e1fda1b7c68906dd0c3e2b7830e901b20344ba446f8732052c237486d8d2204921f7c54f0aaa0fba1fdc3fb233642c40524371a15e427c1b848659fa6009a431c4390d7d150e2518fe90a851016200840490c30e0c1fc840490b7387c65283c91c1521564bb83ff07f23312018c03118c5214625188d88a8315046e447f58fea1f42427c7bb1de9212e2f09016908f021427285f320f5210e3bc8eb8889f054c075844e801f010400741d7836e075a41dc0f5071e037c51a863e8743039c1ce91be848f06d402283a109f63a5c1238779234912263038488906f29ec33189f4906707147c38f59203920c62478486905f356467b81771a5920b631c8829926224e4251892e904f309c63682a91899208e6518d3902f6341a40fc2a90dbd206687581990326037403944b98e8a12e2408cd0b02ee35da407c041008e1042406c96b094625a2403c5dd0bc22602400c4a7117d1ffe84e8e208ff331fc679817d1aa91d5e01a87571c9d1fde2778932858b259c49682c5135119de25984b11c350af679e867682eb0af48d581748cef19dc15c8a8a8067087c2b480328d77043c35d47d38dce3b440ae923308ee152c3e947f58f4e199473747f188ce37e23f7c42709b11e4614682fe8c3f12ec3c8861e86171954871423d851a08f2151c2a302ce0c2a3f6c5d313351fae2e887050e7e13cc2ff81bd05ce0b1a399ca350e651f9e21c83ad06a24074986840b0eb212bc38b83ca88170d44787901c817710a414280bb0816166a3f1c79d0fc3156c3c581ed247d1f7e2bf87868f630a343d8429d83e20a723bec3251d6e394c80d463f826e11947a290ae8a8717ac251863e8a83150c2a089ac8023004425192e08def17bc2f58a7c8c8f209c08792ca8c87128c00886430c8a1cec806451b85260b1a14ec51b06e6030c13b823504620a74013812d2021004625187a7202a191c4708a7d0f4e128c376877d202a1bdc0d0833304f200444d947db82ba1d92180c5ad0601191e2bf86468fb30eb486c8e868a6338bc3ec45198c1e15b42ae40b9885202e20f5c1eb0a6214623ecc4a315023cfc139d0851c6607c41b98273018624742c8840c8faf182c96d4787864a3adc3d086e70cc218742d187868d9300b401586c88fab147486d41ab835206ac03947d38b5a0c120b5c16b004d1f3e1578f6d04891b2639186d70d9216b4157400f801e272218ec00f06391f3600788a48f97003c49e47c9801e39ca3e3c00f1fcd0a76007829c8f83003c73b47bf801e3fda3dec00f1de51eee0078a328e6b003c39a40b7801e02da14bc00f052d1ece0078f3a8f5f003c7954171801e05c23d5c00f1e3905b6007816c8f1b003c7624767801e1d9a3c5c00f1dc51de60078ec88eef003c3bb420b801e082a3bac00f1d11009e007802680e7003c039475b8a7e15144a5861a8da304d409146bf895a267a29dc6070a75018e1c780628d77177c35f42b9895a0ae235cc5db1f9d170e2ec8fc48b4315c47c2400582ee001207dc5c301f5076601c81d88b0f17746d0454d8ac24bd2297c56121810efe2f0929c8703158493c40a587020292060c3bf018107d60fa91ec8163031c05842c7810a0b1a166c08505990b2604282c88a43021473343b58ade0ed228bc56f12a9143651a8a3687a3177c1e845038c16145a27fc56b09fd14069668d4089f300bc7d244f1a20212cc96744e184a6484217bc3c905ed101609880f1080a4522031c4af00c5102e2a8840a88fb050409f860088c31e7c8638e1285970214165445587060e3c64a445380022b141e48bc6889f003c8dd44478982195a002c0c900091016341870b24390ace2e582b320f213e492191a086df0e2401780d7027e19aa1afc0cf01ae32621a1c0c31ea10bf687691b285ef033c4af40fb82a203ea162ca53038a177c2b1828d043e0b148038a730ea21d6c73a86d1060a09140bd88d6858b294c28e9085155908f62ef821f08c23d84193823c854f33d40be8c8084d7007c0118174844f089c6ae83271a95089e1968dc2818308d4060808e83df11542d0844e80cb1bb4786873b0f3611ec29e861e80c704f40058f45024901861a182c280bf176473f9264806f18bc2bd831a806b177c7fa40338c161532018c17b1a49004e17e8226802308cc933400f801e00cc00880350f2a1cfc286826a801f00cc280800f00c2017c0318065002627fc018851d210a212a018c501001e0044031806100be019400985eb006a1e5439f87971e9e00cc2e789ff09b600c411d86170c124aec2ff85fd05ce111c3bc828b24ae0b143f34035801e00c42b39195002100ce0188501001e00442e785eb00c2017c03180651eaa1e543c7873f1c76004c782901512820c94019851d0bfe0bac01b856b006900de3ff886d0b6e))) (q (q (ReplayFast.packedGroup 6 0x108406183f7050a3bbc9619219081e230c49d855907762294030849d017e24748e082790fc64c2c035807106fe07b40969179033249040ed8f150642367490f8cbd1b0634546f58ddf1bca034c01c8137151508963e08776817f030c9308195017e065a111c0611d4d02fe13580ff0fc5003651c90dd14720f640068a87136a299c0ae8f1b144e160c1d780658c4602fc548400d87b200344db849513550036180815d00ca28a41d7800d150a407c3cb878f0ec63bb473a847b0b4e16b4182821b0a8a087c49c82810fca420c933851d03c2143c540400d875e217442c815d05622a142e7901f08ee1e5c3c787150ec63bb473a847b0b4e16b421e843f060a086c29f8545043e08941118939001a0a0484186f124ce078454085130a1e0da41fc851d0a3e4bdc1ab920113e90c0603283d914d101962c0815d079e0c9403287731d520c022c0c3d9143a160c53285eb0dc915ae2f58a64892b18744cb43d9892a26d424a8a87011a12543098a27150627cc2c185eb14820c942e984490b563adc4b987a50f460a4c7a78ec70e7e495c49b8a7f05020f6474e8a788a7b15c414087e50b3614742098aae892b12544db808d0c26181c4cb89a1131626cc1d585650fbe46543cb8f4f0e2a14f44d88e9d256226bc10d84e30ad615747188581121e0c84977809b079a0fe463b45818ad62b0229ed0851f52147413389ae892b023424a89f50aca290c2ec861b0f2e28a430982b114d62a0455e84dd0b023b1c49c4495811a2afc2b284950bb20c9430c896d14fa288c2f5853c92db184c2729085248e17cc7d4851d088228b4133896d089229da560ce3f05023b3224aca0f0b06125255fc9d113e2276c2c185eb26352af62b8828103d2431471f831e94d7421492381f11f52147400f908304ce02ac190926b12650236309808c922b38fc48a47df92823ac480f46e58dca187498d8a368bdf17bc3ef46e5a636283a13bc1ed04de29ac13b453d8b061e1a02fc05f1485125651f917d092911de740847686030c04950447782ba11dc29e847888ef186c3c78eed02ba11e423b854b0b5a1b923c9c5db0f252aee91482bc9573026c55bcca71946189c63f42378f7609c411b8ef487870b943bc4237846e0f0a55ac7bb04663a2a559c31521a12ac61d9884e87870f0c1e082e5004d2ab614e87e2849715bc7bb8e35049528e64e18a38955707844ae44958b9e1252554d0b3057912262ed8488890b01442424407880e38c2552c7c703da0d0a2c4c3d50b112a8e8b38b4a953f0a0492c496799ea259c6ab4a9d9efe351254bc28d0c8e406a548c325221a1912546c3251e2d2a2e0ff8f4a9023204469f416d8b8a16ec0b647f99eea189c3fc4a75857a37ba539c19714d70634960416d8b8e05b43b64a5d914a3bba35ecdb1064e371a1f4c5510b29097e1f4825f01590fa61f486bc87df00041a583ee94b7171c4e382cc88b7276c22d89f094a3259422d89708cef296c33b8a5094b719dc6b84235873a4822047c235011d18d62b6863494a7108c8da912094a335dc2578d6c822304f408848a7914e367a525c38508c929162868a4683af081c0eb923e9467039c8374a2d810a41ea436c86d0d59281e2f590b50bfd020e8b8808322c11afe21c82eb0d7d1ec64b4844914c9183630687b086070c0c52148f38c260ef447992488e8f159c3a3423184623a2a217c42f140e12c42598e18885f35bc6b984af1ad510ae217842b00e528860379262940f387425a8e22940b195c715440d9aea38942588e2a810f46640559225010e10324ffc4a51e461f423beccf71a5a05ec64445018a021df46a349fb8a9e27e42ca4541894615024c0c5eb064a0a348668e408a8310e42a048c582ae3c0a2c4c5890ab91df628088c51b2d0a263d08644850b0104023840e85070a0c1428072850f0c84143828900e5187e2b284170c3d1dc60ad877c8c3b3b4c30e878f1dda38ec3b847d3882e40d23a2c8050e89190e3e983250f42190a3a1c5830ad2087c85c87431e1a16947c8418fa332063a1f8c49907e100c60188ce489e301f42784445888a33924afc0f5221113c606b84f085bb17b416e40a1819e0282364c5e10d910fd609883f492ab038c4c0451989ca146247dc4c9195d03ee2de80fa8f7f184c3df423f994e08fc6c746bd9d361af2201d199049e100a473d08b0321089e11389551b49230e2aa840c8b9718547f543078c2a0c1c18e85ca9183230c47388cd09462302473c4a1094a23c2461c8fb1186129c47346bd92be1af23ffc7ff1b3237041958d4893af239440088d893ab2a1453284a714492146472885111b527266788d5302ee34a24d6cd391a0e05dc6b94989994634e40bc8d72930332d485549779302383a498c9311a89215642a898912ed26a6190831f04b60b2a4d2c0cd01b232e24cfc0d101a636aa153c2a71aad00de01b831e93370be40b149818802331a4b5cd3d1a1205ec652444582fa318a1a0c3410889259e0bb8d2a92bf15f4127855c8a77176429d49559a8a0ca46cd495182f631f24a7c17b190124b64968d5284bf029c12f8e9a9297095c9384729841a36da302c6050e5124f61868320926333940bb8d248773340464b817b1a6502a604180a8811f0ee4047492d98fa05e469449019dce0c821f5c54f0aaa0faa1f9c54f0aaa0fca432c3090546) (ReplayFast.packedGroup 6 0x283c3e88a3e887b287451b8e5d14c901962568065094611d418d919d087911d603284ad0c1e045c21fce8d15510196032831b095a467421e864313661afc4d0443d93561ec421f4065822e183c9258e8d21660ea421e806508721afc23a86231365019603289a0887b045c746843d0f6226aa21fca47148a26044d1443d822e3a344d183251ba2380220ac5791561103e40284b8875f0ebc2c187d10a861e9c0bc931287b324bc04d89e8879b05ec69b43bb9bc212d46aa430d84660bec18643ab8c4e34e20cfc3ab051a087c18286ed1e1a1aa43cd8181033e026c4f943ab931626d404d85e4874b026c1a1cc9b180231ea19ac0c31e290c76211894d045a3b7c18e83ef04ae3fba13bc95b013624320c1c1831285017e0198259066a3e8c0068a39044648bc1a183a507560eec1e684a725521cec3d3805f128209da1e6ca252052258a1ddc3ab1f4645f405f85b90b9a0eec51f896514760bac98a92ad0f464a3451e43bba2fa285c4b08a1305d61e0c956851d210a28521d5cfa300be0a6614c8920874b3e8c110805f125e28dc4f4896906c7198c5304343947200340198259066a3e8c917805f00cd0cd6019800d147209641108223245e124c31686e9066a0d0c1b184a7053209dc4a087a11da23be42d9427793e228fc13b89708533129c2c1829886c724bc51b89e912d209c404d810f023a30aa1a1ca691272290c4ba827713e90cd64908a0f144a27444b1809b021e0bac638910f18550a6649a8917124e0a162f5888a84ef043c3524067948624e441b897480bf10b41da805f23ee019c26942598066195451c42239472076c0064221891e24aa043d1991eee021a019ca39001a00cc0edc7bb0c2a109c142823304e2030c1a181ed24321f1a0c1c09b13f902ae019800d046616dc79080aa821709cc055c29b0532059c3dd8eb31c8a1f8c19183bb04b23a42019ce2f00662a1c00680ab0066076c01980ab08e63c6c5138973001a391419a832280bf10b47748ebd214e43fc955403381560034019810b052a39a45148fbb1272056c1d7856700bd042e0c1800c806700340558033046625d4514885d10b2176c1d78a85203e1e543c787990f361b5c39f8eed0d52199c76b8ef9021500ce00680ab00664a2c30e800d08e6258c7e887950f1e1cfc7768e6d02b61d344ea85eb261214743f241bb82b64b9a0cfc5491cae245a055c00d015639ac0cf883f0375067e0068033015639ac24e8fbb13d225fc49740ab8066003451c80ab033a4a2a055ce6b13d23ba40cf80ab064649ac497419f845a39ac4b48ebd093a44447938a36833b0a049554033801a28e4019819f033a2a540edc615144e088498a81db1f0508863d08ed1255229020ceca3906c6067c00680330307185430e8a250b9e060c2bf81db1445060e14a861d1f7624843ae87971cd2056c3cc86a90ace207440b881b054a18540ed81bb1446274426e87d91e4a1f5c04d8e39087a10fc10e82210306067432e92f8833f00340cf8e6b14cd067e0068033052a28e40cf82b1255e29220cfc00d1cd615ac111800d00660a541d285831cd624bc2b3883f107220f430a8e6902b629944dd85cf0f2e1e543cc91030e2a1cfc35481db14c606ec4f483ab013638e4410819e83770a547348e9f04e208cc3dd89230f7a1de40dd82b504ed067e1d5809b1c720f340cf819d0652105430085ff0a4a13f21d2ca1d103a1cd2111c0331f760032019c033064639140064033947200341118a9512e600cc2398f1b144e0cd62c1822d1d7a056c52092a90e6e1cf439d86d70d561e9c98a86450b52191a111ca3904460d8a085c2eb08f6169c2d693091c820aac156839303fe042c27e819f0302034419a4223801a00cc30e896314720034019861d045a11cc2ed8fd10f2e1e5438a86d70e7e28942b885eb05d64c24720851d08ae1eec1408f151dea166497b80bd2506104c26284d113a21d3c2808223221e1c1c5074033a51600cc1b4c7bd210500ce11680331d79088e048817d2016098a019c2fb05023c548d98189093a44447be8969138228da006c033001a088c51c43638562290a1abc31b1d75088e213856d0caa3d4c061827304463bba046d1ad1a4900ce0068a390ca200cc4db8033001a28e404689a1132e26cc180c4a7039f4aa439d87a7128102364d089ab0caa123c9278fff090e02fc7d18363131605a404289af023a20944a94033801a28e4328800d147202340e780330caa40049518a29148629a40ae92d90e721cf436786ab1e1a24e495b89f48067073c046806506ae160c32a9001254600cc180892f14be27a21abc0850c1e287432a90bd03b640044e88a2310ae2482180c439151901960328a0e839f0234042848f017f15b432a862e811b023405f90431452290c5428a6912ea4a1428192d9021e1cdc39186d708a217e41df40bf811a02fc03287b102ba4b64253873b0f4e073c4a08970839f1cf478686ab0e6e1b5c54b40658b060192046c48f249e15b432a808d0c6a3ecc31784871f460c6c2ad85b105021f9492c8f89074a28cc3e5837504c640ac0e7853684d72894224896280cb019451b40bf941e258c51280bf143901960ae83af094e01920edce33248e0d1442340338b4a17ac53289f1006624d205fc5eb0a0501866ab8c8102f234aa006c00d1472109c51c800d04e6)) (q (ReplayFast.packedGroup 6 0x3b9218ec38306da3ec420e430d803a005400d822f0f8d09661f18fd8833f09640cf43039d260dda0b5c16b10c90bee8cc819d23650ab690582a6853b36ac6d48cb91b4e0fec6924299a432166a144c695215d0a16657909501c61d7c477427784ea420c8cc410f9bba043c1dd426b808e0cf43e04259896a0e241c18e0284730ffc82740bd98fa02f469441ef9a0e1fec71141cf92ee0fe41ff8cc2837717ec974419f833e35a41c58d5e833f0e3c1c48d6082ff304c0bf8cb2830b44bc5a5417f82fa32aa0b7c4b502fd023e676816f011d05fe677817d18f505be0be8c7882bb0e3c232410f896212bc6a7410b88ce35c2080c8c707e902f60bd8cf08157023c209842f0c4e35542578d50811f35ac3138d4e80bf38bc02f40659442483202fc06512ea019402f80ab011e29a45438fd1017a176c23b89b70f1e3bb40808a29037621c2080c06500be02ac0d0808f14d22a1c7e880bd0bb611dc4db810113ea1e6433284bb08261aa425681ef064608e2080ca8703761e4a05ec05f01560194543808f1fa21e64354878f1cea29a40d080bd063e26dc0ae87610302087c0488101127102f6032805f0156023c15c885f0215023e032885f0e6a017c0558065150e3f443cc86a90f1e39d43ca86d7034212b44db828d10be290c0878a970aee06140ad81bd01221214964844108861f2c013849f017a023a041c4ad0605019e0b7830c80cb019402f80ab095a019c406897312d219a430e8f0512c609cc4b7406780ca017c0558067094a258c4b98965010639ac4a94083a0061e3c71d87e9064a3b8414e896e80cf017c536805f01560c7c25686571bdd019602f80ab095a01941918083039e017c032832321a2020c02f806501560684256817f1fa21e3c73a8067094a09ac86b815b033e243c192901a80cf017c0558065010605fc7e887990d521e3c73a8e3b0bb60684256898f1316243c30f8e3900ce056c86b417f834212b40bf8f81126e435c0ad819e82ff068425689f3136a24dc192819f0e86056c86b8a268107019402f80ab095a020c251817f10520af441f8a671cae1e3c73a810b10ce14520bfce6b00be02ac04184a500ca068412c8fd10f2a1e3c3cc87231cea1aa4135817f1342219c493417f821e05fc0c2815b0122418421b884b06963f0a135c99710ce248212cc05f015606844da8479150508e62358e5502b6154c2ad818101220fc2111c1c50ac60912041c05f015612b432b805f00ca0c8c6f7406580be02ac25680650c2a020c11184a3057a15c413542238106088c02f80ab095a126c502422386d201920f7c31d0cae3dc2041c2fb00cb017c05584ad063e019404181cf89364b12041c05f015612b418f865700ca29d45e08bc321650196032805f063e02ac256865717823a32032c05f063e02ac256849f00ca0ef486b880f010623ca032c4ad093e0c7c0d080651aa6043c96f4067944e265c7e883250f1e1d6c73a879080cb283c4d08a41094a160c14683250bb63ce4144405f80ca096451c805f1d7600349178e7d00ce019451c825900be3aec0068221044648bc0e7856d0c6216e411c81ef12c625644b889650b06129c14241ef84ee32020e7c0651472096402f8ebb1cfa00341108223245e15b431885b9047207bc14c8c81039e026c25389d0839f320404d89d113b6073c4f8429993d20d8c51b41ef853224ba032c06512ea019454282eb03de2a142ea84ad14860c0c087928508a21c9c39286dd0f120ab42d487ec83df39ac0f743a980ae2a6a172c17b1a0507be032897505ca01940d089b713ea2a1417584ad0606290c08783bf0db619943548725097a06141e481ee85cb01944ba82e500ca06844db8a6902ba2a1417583af07520c6a1d7c4ad0606119c6dc88691aa10ea65348145095a183c21f873314850b9603281452512467210dcefb0d2e1b42032c06505ca086c11b84ad101a11d447a89591572242a172c21b00ca1eec4918ab5082a0ea417287c902b625c44b489630b06150a10dc065095a0ebc406821a875f12b403283af094a258c4a983bd064a29442338979063637321d7c4ad12a60c9452887f08437254c321896880cb15b4256860f043608dc03284a3057a09ae41f87bb04d50196032821b046e15b430787bb04e208cc77a83a905ca10f423a92ef154a2adc1ec809b124224d420b83ae88eb15b418b8912887b27a44f88e6d02b6150c2bf858313de16dc4e8426b846609c455242378ada05bc11b421b80ca086c25284a30ada0684256826b0a2a11e4532426b834212b4307826b131626cc4cb83bd08ce26844bc8a35063627dc487426b88f227c451283bd147e25e40878935205e2a64433421b84d606840328609087a030c23a82eb0baa11e44c587fd13560a741d68f151362243c26e857f1e0a4ab42b48a070f4226bc3b5851d1d6a086c103923e88f317ac175828d064a22cc846447594ca190c4d9443d834210f417584750fea265c3218a1c84d7019425684790636119c1358087156e379c23dc45b0136424a23cc60f022e492c1de826a88eb262c4e883251c7a1f4221ec1a1087909ae0d0843d04d61fd472e89da84d7265c1358a0e887b27c44d98a25064a160c3e94065895a019421e8ab5082a0af221ec0650f76248c55a841507520b943e4815b034210f423c873d0e761aac3d3817f021e) (ReplayFast.packedGroup 6 0x15542da858f0b222524324839b081205b42214075800a012c03a80970a9e166403a804b024d01d603a81710c4e045c0a184a901da04120b8c0ed031d050e0768a088237012c23340ed800a012c13b80750a9e16d41b786310b1a012c1be40a3800a15542e281b080eb001402580a3012e01d421e40a380ea03b40518105800a050c2ab854f04ca05c2076c0050096028c0c7807509c6114432b80ed0582046a076c0750a9e155c1318900814701d402589470b1a11d203ac04b000a171465b8050800b001403a804b06d901d6002804b014603b408b810500ea012c0938004820b153c08b84a9024e1662076c0a30aae153c082826500ea0414076858d087903b62a78005009603b42cd41058a9e05cc2cc800501c6028c02585c50aae171c13782c9226646bc02840a3800a16ec051818f0c9a4632051c0050096028c076ccaf1309028e2a781dd0b3500160258105000a084c051818501da045c4e38a5b2276045c52d84e309ca0a844629151053e2efa076c04b020a00140518bc10b2611d2051c10514aa171c07682cb014616ec2e285b506360c1c2ab85c7062103b608280a30096084c2a782150c4e05f42ca80ed041108562dd85c50b6a0a1c18383208427117c2c8837c8147041452a85c701460b2c08b8005009600041a584e3042608542c9817d0a8e2a8444b4215822e012c2dd854f04c21652051c04b020a08542c980ed02fa028c166cc0916be12c45fc4215822e001421e42138b2211d2002c10509c613a481d8213151e171c16684e5084648442549199154600148b488971132226c28f8bbe800b085475580048847012c0828213151e153c08b81730c7a1652109c105009616ec2a782570952084c2ca82e18c4e098632686568427117c1be41058aae153c082836f0426099403ac07502e1084e082854f02e61662082c36f128e163410983ef020a0b82109c9470b1a012c27184e504c2084c29b83a706fb454451c426186de260c02585bb0b8a155c2e3854f0b6a09848d780870eda2a8c24c875511822ef21b7c9470096189c31e42a18a9e16d42c9863081db03b41504173809605ca1b6c0e910e90c7e211849685430e8c3d542878aae24f213bc3a722fd09be27184e5213601ac8d041dd89c6139447d90950a6d068e50f859880eb171c27184e900ea07720c7c54f0b2d00165a59153000905c62328b84824f4254657875e820b045c0828a568097012c2628bc102e2049c0c74171809613140b884bf098e068c0c2820980020d2c43e88ce8347012c262854f0b6a05c4318818f0b22436c2dd85c50b8e482c5db4171831e012c26285910a9e3d4c25f85bb0c9205c424782092286068a104c04b031e05c408b843101da085403982f50f760c6a0b8c18f14aa012c262859121b610c42aa85c50b8e12742458171063e0a1c17a82ca836341d424541a393aa30220c7c04b098a131c4a3404b809613042a7818f08be16520c7c54f214504162e384e309d20a84166897a80eb10fc164400580022d2c5da8b0116622b8c22580048097153c2da804b092601d42648631090a0414093c487137904162a785b50c6216ec25685c5020a0c1c0d8800d119d04162dd8649028a045c81684ad0aae171c08281b1062222bc44f832508a504162ab85c70622003203ac04b0caa1362025c43d00ea012c2648bc080eb012c2648557024e01d451881051279049e07184c9029a049c082c257090901d603a92fd090901d62e2842f095a00042e384e509ce041403a88c306fa063c1048aeb15b62b6401980f108963d0a0c7c001069621f4507404b887a012c845804b196e09dc0c781a309c613a481d85571db1068e13b804b196e063c2ab854f04c2050e8ab8a56809709dc2e384e309d2012c5188aa30286068c2c7903b059a4acc8b48477112d068e52b82d10aae09ba0a1c5c714622a8c27184e9090a40ec16689cd13f20e6c21b897b06dd012e0a1804b05024842025c277028614e40778a09034612b427284e70586295c27284e3009610bc000897b23420a94035906f078e0db420f871b0d161a540918b2107f62bd213bc277087b0fbc170c5b502da127213bc277196e4a4a13bc55704ee4bf412b893c84ef09dc17085c71462155c18889a885c3445c13bc43d034610bc25680010696153c27284e704ee28c424a83c70b3225ec16182a505c20db420f871f0d6a00cc0d34495a0de417403580690ebe484a13bc14305a209da0a1c5c70b8a04140a14487842a4142228c2b708a112162a7859a88ef00045b484ef177d0dbe0008b5f17e22dd45888b41175a07f41b7918e88eb00041a585550a9e48c221bc43704da2932163c2c71cb2445a0dcc001069616ec2e285c109c616d410882b50371119600084e315862da43fb8bbe88a3155c2a78bc90e81110e15e8c08887f00041a5854f09d2084490f443d80922d4c06c8b46886f00fc01c8ae6885f00041c4838b17d1068e0d18b18882b2ff45f584b316ad0fee225811482e71b8408b84a882e3155427484e702e605c21f8c4ad00650db60008b1f17ba2fa41b68b06865b0cb45d4429f94de0a7c43b4017802e016408c43cd8a1621321dfca3513410eee02e805b0ebd05f65af8b1102ee05f45a092fd15a90ebe65083cd1a090dde93a832086db19cc34786d286d30f7424f42e599360b9469a43638c5a)))) (q (q (ReplayFast.packedGroup 6 0x27fc08189d08567116c4f542b18946190a156c4390946103a081c2f902060a86256800d1161040e4f5845b020627cc4ed89f10ba638bc4fa827325864c1c4f78367238215fc16e89ed1e9214742c88aab1f3d040e404861721ae127c3898103249e2ab214fc5eb202a40fc726419f8ada183c85e8ebb09264aac2f1819f07690a1e0a688f680cf189c22380670cad0a1605188e484df09cc0618a5c842b07fc6c241278ae2049a07cc21501f2123c13788d884cb147484288ea842b03e4328826f01f2124c10a88e5119e19543f788a104ca22e418088ac84cb028c32a828508721fbc3cf873b0f4e2a3415f88c8842b03e410a86271c89085613780f909263c24472828511623ba4185856d0926123c467879f0e721cec7a787a704e239b4722884f0c560d1c10a85f3050e1f841e29283004a43e41328301117d0a1e7828898850b1fbc400426f84de09de256800c84df017c6e780f884c3178c1304265911a106c47e42618be613fa12fc2ad12cd03e607c84c50c96019e1f888e301f2109c256825f0066019c472425f81f210b424e400180020c3212ec0010b11096e000825e849b00049804231800208c2123c001145908d60008402842b00042e54213800245e2104c00125dd07ee000824c83bb000442141cd8002091a0e5c0011cf506e600089228363000415940fb800203ea0d1c00111dd067e00085e6831f00043e3418580023a32045c001011505f600090b282e7000494f41718002492a0b6c001230105ae0009202829f000474d4145800246420a1c00121e104ee00082e2826b00043bd412780023a42082c0010ab903e608283f101f2123446c411f8842275a07cce2f07e2041407c890911aa047c45483250842232c2538f671ce2401208fc8d5121224140938301119503e61f88105091a03e408f84210146275c7dc4127800215bc1d98ef4823f187421088bc81f30fc407c411d8956107208dc5530b29007e00f802507821dda08bc11d023e008c037835c820b041432984d8820b12741f880f911c64b0c033c0a3117e160c3c38067114103e603b84d881db407c801900f13c50346184816a816b17b417685250bfd028e2f588e080ef0ac446b40758826067a025ca530b39012609a8840808b0f4c11a40138aa2004a01cc5dd0fcd001e1c28370800b17742054001808a00042a78005009643a40d1400580920b7c000c00500920114000834b000e0fac01c8097000a2ffc000834b07e60fac1e38bf3008a15542a784e509ce2c2c225813d061e0c0c5f0804b0b2604140e580f8807300041a5800501d9001e0028049008a000403a8bff000e2554567811b0792025c5f54007800a2ffc0008bf3071601140178b0b089604f40518039159e0f245f580eb0096164c84d8b91000e45140688835202500e60028bff17e60004585844b027a0e2c022802f01c646cc576803900ee012c2c9909b172203e48a28203202501de002854f0b32252c5dc4075800a0124022898300ea45cc5854075800a01d4567800100ee0f2405a8bea80ef00145f980010896116c4ee40758b820a140224049800a00041a5807517fe01dc024842d07d501de02284cf009501260008045000a0124567811700ee046e0028045223600041a584e317721d4c16091451422280a08bc00517e601140008b0b0896028c03bc3c90a462faa03ac00500020d2c08b807707d601d208bc045099e13341d389fa80eb12b4002800117e60e2c0248acf00ee2fac1e480d3083e1c6c002800117e60e2c022802f00ea42ac88d80f7164648845dc875305822ea40fe8b7080eb00145f980011616112c09e807480ef0734022407589ca12b427382c3000a2fcc0008be1066e1c02024c00523662bb401c8bf3008a2554585813d000240b411d838b005e2ee44a5825b172203e45b881fb04fd0116022800516ae012403b8075234e3f3408b8073074601d427284e3000a3f345538bff082a0a7a08bc001000a2a9c5ff838d005e04bc0a8815702962c2c5d48b2301e208148ec4105800a000427c859304062e4203bc00500ea13942718077053e2d5c5f984b117f901de03b800517fd03b61f580b58b1a300a03bc0770b1a012a03bc005227201d451c40458776011c022800509ca2ffc5be83cd17c101d600285b5017e01d403b84cb009501de002807516ae01240768077000a2ff45ff800117d60e24256854f17c20cdc1fc8599083a0c7438c850b0cfa2df413680b515d903b600284e309ca117c1d38b9123420cb2051c4e309ca2a2203ac04b0ca605140028001005e0d2c2aa85c516ae2fcc024838b028201d42c684270b26120c5fe8bff02762e444ea8f1b17c244141958203203e00fc5dc866d0f1e06e437e8e3b14223b842954075800a1352025cc03000b012c03a800500ae426c7964075800a012c1dd8047008a138c272846910a62114424884d0a3e301c440404b800a0eec023804509ca012c2628360809700140208555008e10441dd84e309ca214c424884d103a147c12e400581da01d408282a100ea041408b89c701da00142e382c700ea041408b80050096053c05192f107de125a082c105009616ec1304105978203b603a8005009645d403a8005090e03b408d804b020a164c8a182cd14dd041603a8005090e03b42dd811b0096454453782e1228503b603a804b0b76) (q (ReplayFast.packedGroup 6 0xe7c6d391f50e1e1a6c0944031815e018c0008daf00620e8c1cf8399053900c60598d1300c634940008daf02aa000c003803d00e6287c0628dab07fe413c3408695024a00c201ec0630166344c69280f5000e011c02b8da9080201a434b803d2136366a034c6830e1646e48cd80a518c636ac0738da680c70c340c48cb900c636ac1ff89a5000236bc0598d13000604c407888611b52011c1cc919718c641648dc4063831200046d78155000603ac1d18068800302cc6898007000234940c48cb900e20534672812500c61a5c6d5868301620b8c6314071800234949208070800302cc6898007015236ac0598d1301ea42bc349868901d6056c22b80072136425404b8d9b0002339483e8e51231e36cc6cf92fb054a35e41ee905706c6165a054c4af107501c60c48cb90166344c001800719ca03c40318dab01d6038c034c87f04e9000e003806900da06b4001404b84b236aa01ec0b30da2344a001c00305ce089a001c06d00d201c46cd820b042208646c88d791b6e06bc0b28d4505ee012c05480031b5200f41e38db307ce369c394833706aa1c0c36381e4807b36ac10c804b042235e4034807100da082c6c881f300d241bc692803d026604e411c8d12807b035c016803d0cbe19f48cd83068007366c0b28d45015236ac06b821905ee012c1088d79005a01a4038806d0416364401e81f3034619ac001820d238236dc6bc8da7039208ec056420d9b36084410c82f71b6636dc17d83e704190bee6cd821905ee012c1088d79005a01a4038806d0416364401e81651a8a02a46d580d703e6068c335800323120a9402f914d04b312cc6da41a3800e04cc0a082fa81530bdc0388007015209646d940a99b360bdc07381651a8a0fdc10882191b4e012c6bc802d00d201c4036820b1b2200f46db81f3000e3dc47cd80a90346409c6928cb9209e1a0437d866f223e04cc0a08da905f7344c2378dae809736dc0038391071a0e1c6d58da71b520e8419e804a85ef366c0b282fb05ee36d217dcd45088a2a747478d9e85ef366c0b28d4518c6033c1088d79005a01a4038806d0416364401e82191b6e07cc17d82f71b5d0bee0a083930962453217bc07100da001c2384165800e32ba018d17f19c900060038b9b000200c2071cce506fe0e8c1ce83971b5e369c97d8da9027a0cdc200836b0e121a2408982a107f502ce003818b1972051c0d680f719ca061c69280f31b6a001c07180eb18c600c46d580b30cfe11cc6d983c7092d03de07b90aa8167062c65c89a500fa0ffc0b280b28473422c6724007800e36ca0d1c0cf0192318c8138cb8800f08e46d784c3097e36ac0038d13211633940d18cb9031a24c42568d4501ae04e40d386af1e620bf4359870d1b6a0bdc04080db05f60fdc32589d685ef001c68982391b5e130c25f8dab211633940d18cb9031a24c42568d4501ae04e40d386af1e62052c8e582f685fb12fc6d584c31a8a001c6898043003e0bf4246927305ed0bee8d991c7078e46c46d341a39a8a36d417d81a31a490c46006803321c6017a0d1c0071a26068c11342fb827205dc2784239800e344c021845701f2061c69280071a26010c22b80f9098e36ac1c78db5095a062c65c89a502430ffc03e80b30d0a1c7c20e40078242001c6d982391b5612fc92f80f884730bec11c80071b66005c07c42fb85f632e411c80071a8a46b46da8d2507fe416a17dc239000e351406b8db3095a010417d919901f240cc8d692811a4a0034799430f8f9a36a217dc0410472001c6d9830f05f62a72187c239000e351406b8413095a1364799808c85f746b407c4239800e351406b8133095a339411c844504b721b40d3423999ca36cc6da8b9b024a1a5c3418d9f0472486c65c4239a366036c1ed825a8013218418891a8800f12b41878dab0012349407a8db3098636bc1c789bf215e1a4c34b8f310d3e1a0c0038ce525f608e463191c907ce02048e0887a847303d44cf807902f6461c0b18e5104760be4152831b1b3d001e6d984c31b5e36d40048d2501ea42bc34b8683095a0c3c6d5814d002e0bec631899f000e037411c8cb8800f0e3c09b803b215e1a4485481f30d2e1c3431f841f0792369c1ca8efd1b5236dc1fc8525000d0bee6d984c31b5e002469280f51b6a0c3c6d590ab003642bc34b870d238a0f1c90b82fb19710c4665c83c723650c369208ce4801336cc9208ce50012369c1878dab098636d46d7838f031232e44d28405024a36a434b91c10e1a0f1c90b40098696490400492fb098636ca004c189061e36ac188830d071212b465c89a508321c6c38c86ff0cfa00241a94311831232e41ff8db4861b0f1c1e4830c861f131c6d9430d975e318a183d1b319710c0e06b80c91b56003c65c41a385a2063413a40e79736039c1ef81a285c701bc5cd80019b6644fc25482590ae20002170c56d109d0b7e3d982830b350b76219912a859b017c25684c9001a409401942c781f2135a161c47d05de0cc2107c70d0d45075e0eb8207041e2572081c103058627cc1638dcf12b10a86152805e82070a8408142c7854a017c45842c38c2e040c256803311610afe07c84d4820727c471789f5020622c402f82bf1b9e22c402f8295255e126a15fc05f23f6017c14a89f513d6195c71592af094627a2159c9991ab9040e4c589eb11620ac44f481a10566) (ReplayFast.packedGroup 6 0x461c04e807b20c9024e0b7819101263bb450540939cea3bb44f388bb0ec2152c97140398126152c04f8eed0072279c97188ba8073027c049854b0a7e064414680290476002c2ef816f1dda136c305843906a200e41c0901d0a5e4a5c35b81410eb217d438b87250796063c06980ed02b9027e0c88751013e40740b74093812610e40b74093812606443a8809f203a235c83386ef0ec1027e36a828d13ce15dc45d4093832239d43b088bb032239d43b0800b09b6182c1d685610ed2235c1a88039203a14bc98680050eb20e4c38b83cb01a60ff408e4029801606442ef84eb09b6182c04982c5087200a440a8813123e264c2b181c5051a087c35d817f03463e1c12082450406058402a809f021a19e415783d10d8a1b6436a815f1e9e1adc27a834d0357196c0d584de83470a340e284390bbe1b3436b860d055617dc50641618d76087c14681c50ac610e42ef866f0cbe19e4360818d0212068c12286cd0d961c143068e75060a05840d584f503660d3432c41ab8a12079a0d1c6bb00aa027a0c6c21f051a07142b185df07a21f3c0b0809e82ff10e41c9838d0281015603c83b102fd00a62758093058a002c0c8818d095a06ac33180550f8a00a202ac203040a2864455402988361d6439285870212177c0c78561075a0d4438b83cb0872071400283930a5e02641c0807900521d44986866309b642a402a869d0e3e068c20e41ab80be223a0c6c9390ac2071401c818d1389024e0c8805f11ae22ec44781c51df20e02005c16f0016022602f88ba801710e40c885df09b6182c1d683510ac215342308e13012602243a88759071e12bc776872524fa161c0c7884b00f204240d7886b03561cbc00541af8322384c3ac87250b0e04242a687511dda49f403c83510872212c2308093075a177c04484af071e158426d860b0f8a06ac35181af0caa058c11e853d111d06be133898683473bb493e83ad0c16068a0d5c0d300521c3433d841d013a0ff41fc87690676087432e41a387fa058c10f87688323017c44e418f88720d442c3813d0899063610f828d06a2106c41987570ea20c9c4a2417f8872087c1469239060905de6e7805f119d05d66b98eeb1aa905be02f88d68277093c09d416591260bac476415786560002025c04b119d053e24b83e500bd05062ee8edb089903b60e3872a803b38bc00e407580be214200ec9e701da01d428e801d210a278200ec0ed00ea278c28f801d13bd03b64f185eb064a1e8c7708eb713c2160c13989ce80eb1cfc4f1801d13be17442f585fd05f2116c00688ae804317442f58325051a0bac23c8981249a22cc0a781410de61e040e1832f26120354293827e803b0c9400e87a100ea00844f24075864a0f3c77089e10be613fc2e6808512ae278c14685eb0b5d0076330801d01da279200ec15704c227841928ee10f421b9c00e402184c23b844f0401d915e0c94307801d146e1f6c48a401d82ca023c927801d004201d20b2c3250c72123c51c81a108b6119c1598dfb231a37320abc05f115d053e146832510063d8a0a4c5a30b3e42ea099c655200104a626284c9098204a200ac015058d04a600a82be81fb005416f40f9802a03e200fc015003d034600a80d081cf005422740e3802a0892060c015035502de00a87be8167005421540b1802a0a0a057c01503b9029e00a8872811f00543e5408d802a063a03ac01503a101ce00a80b680e3005414b405d802a1eaa02dc0151df9016600a878c80af00543b34047802a1e2a021c0150eed009e00a802680830054039401984be37b200bc4bf1bd90056038801507e21ee200ac0af0162123c1d4848f08d21ee451c801900ba12441ae8017002a015c0538059008e0104021805b011a06440bf8481101e10d443c86770c4e1fe4047816f00ea335468784051acd02c63dc805f010a02fc03840af8f72017c04280af00b2015c020804300b601740ba80b3017e02c2059c05700b2016c057805d02ea02cc0218041032102ce3dc805900ae0b340d640b187520642057c7b900be0c2c03840ad8e8a12da050d18920d607d2046c82b146a214a038c3a924c101a62508e5a80c7073c4c8404b946a2382018c05f1135003e1f38954801319540cf4007829e0302001c2bb040d00060018daf1b6a00046a284b1000e28e2001c0011a8a00240258001006232e4001800f02ae089a004c0311972000c0048dab001e055c6cd80011a8a0ca46d24009800235140318d13026600c465c800301ae01a46728db51b4a0ca46cd8157024a1a5c348870d0d5a069c22280db00120c3a034cdb5011a05440008d4500c6344c03480a118c501a60318d13006232e40008d450006036c43787cd073e36a46d391f5213e257a031c2391b6a00046a2800700c601a46d784b1147101a60008d450006052c181406380c600c465c818d1a4a00046a28177027236d400181a7044e12c425981491b5e003c6d540638002351409c8107006232e46da818d1a4a001c35786b10d121cb485280631b5e4bec2588a351b66292c6d491c1078e0f9c07e8c6280c700c465c818d1a4a00046a28689214a36d400180070296003c6d584b3138500c600080af0062065a01ec3dd092d00c6018800105a2089a018c0af04e900066da80b31a26000c0008daf02aa018c69280f5006232e402080dd001e1f340398dab1b52))) (q (q (ReplayFast.packedGroup 6 0xc6de405b92aa005201fc1f3002a053401f83c70792376408b80ad00b60aec10a8df0807f01346f4838f005e345c00d8d2b01ea00fc20f82890e3500fe00a814d14b1008e2578dee8037490400a4003840607fc0fc8d9f1b0a364c1298002802b355c6f78015095a12cc2588de3038237a200acd57016e00546f78151005e345c6ab8119235a008c00d80ef1a560b5c6ed8f3300c244246f6913f0d2e468c6f1870b23ea3762017c07d1aae37bc01784b3096203446f1402f819e37a457980cf1bd203546f18ddb070600fc03e8d57016e0c440a58bc308da472c1d38dd91be200bc050914d027e04e46de8cf505aa05b2050c20503f2028206ac0cf01a337a40a59222819f01f422b8015802a28e205bc0cf016e3202050c0a11b7901f60c38d2b01a237a46f7818b197e03dc67a8ded01aa035c6f180eb008a01f44a7805f07c612a40429009093d01f667a80f31bd204f403e81130d0e1a740b182f90041011689a8045073a0f7421a91c10821035e2578a3881ab37b426384ad1a5637a465f8de3071e033409040d181a2130c6f640d1825a061c06890ab19e903468448d2b08d6253c01040c9819237b2056cdbd03fa02b46c240c981f228e205dc1fd1b7902de5e180d701aa03246f18d9f197e46cc8cc857d07ae051205ac3c30ae902b66de8bc303ee08041028d931b3e37c483981cc814b062465f40a185a2364a04fc3850716376c19e8dd8813b131c6f64093898e025a044c21700b501fe0d08325206901ee73589d680ef421445b4069908e42147198273068a4912005c8ff001623c2010c0550023238403d888700ee15b44508069064a008432a8011077a01fc31380b702b61d9478687a91dc2022203fc3250096119c6e6402191c201dc2b688a10f6a1edc03f86311cfa021446e8021112101fe03d807711420c6c03f88dd01263ea446f409380d2237404982a5110e0c9447080a3043e183c3da87b70afe3b84820876f0c82052437a87a106ce1e0416186e7016a17f417f838505220a3c04e80a10582361a04ec0bb03c604d436186c10d12197c088827d1856033c37c409391c215b428e8f490b2e3abc7a98011210a05cc8e084670096237c1348d9480ff2384443806907ee1ed43db807f011309cc46f407f8ac61744192821f0afe147c770897d0c8241043d083390ea21b9c7d084f30eca0bfc05281bf00fe0a447df407b914201dc19a806880ef01ec03b88e30c722384051818511b2004408f809c80f7238c45088870ace0c843a3857f11be228419285ab079e238405185cf232a16bc2448fa9210a1e5414588910112237203bc8e3020601dc46e85d7114201ec4438f550f1e39d471d8795043e159419083250e8e1864433898f05fe237c448863b0516421447080898a3a1faa03dc10300ee23742eb856511420c9430c8f6f11be1e5c84281f11e9e238428e85a1037a42da03bc8a10aca0c947d488df0c32173c4704069917e160c0348293064a23840518eb70f4601dc0818a5f110e04cc03d801080ef0c942c18eb70f421b9c3d18293010a15b485e801100f612441db888725aa02da034c069112100460448011114218e442888d90c120eb403b88bf0126221c2b4821f04e6237c26e857f1c863c12008c8d9013e040c46d85eb119e012c431801106520ab204fc09f0af201dc55888be80ef236446d85eb00ed027e31c88510bd62364471809d9f72233a049c335117d022631c885111b217ac46d87b50f6e233c025858510c610e4156832905da0bbc05681a51fae0a7a03dc73f07ca0c6424888cf02061fb4173880b1f1a237203bc585119d01a6467844911c1015671788e480730a8c0684035898e03e2016c281048500a6140822911f20b3c841400b80be00d401688ab113a05bc21c84eb100e002c4838029111e00e43078055147228d403b8eed00d205f4466407785d61b54390878121221134277860280ab10b4327403991562274484828d050a14ea014c9070f8a1f0c1e381c50ac600a49534035805a22ac44e828d02de10e427588070016182c2398035111e38dc46089070072242432a83568073136c31087dd0d7217dc35b4035801648a423988c100ee0672016c00b08e6185402f802d006a08b40b589d6806b00b402f8473001613ac71b89d6805b017c01689090abe05bc44e84eb100e002c02a822d111e00d401c87dd02521f5202ac9090c2a10e40b590d5119900e601684730932017c00584eb0a2e230401ac05f005a24242af816f001613ac28b85c3119900b602f889d02de13ac48382eb005a195451a922f111e0714956890303d6077c2338d8b0c4e3602016c05f120e05bc005819f146a48bc44e890705d613ac44781c5255a240c0f581df1afe3aac6c64029847a087c146843909b6182c13d827d00521d5c01a834f069a1b6436a81610d9e39d435b810d04460c140c6805502be19e436281aa805309f413d823d0ac60c9c17490b902c21bac1a791f8801705bc005802900be22aa014c08906a20eb40148191045a00e439c87370e761c8c3cc807b0cea00b44844039805208b47f18088805b0c5c2bd8f928017002c0c8803909de024c390802d13ce22ec03dc439109500b604987210e22002c01c84ef0322070c276802d051a00a411d85df075a05bc21c90191096063c22683cb01a60e4c3e2866b1e62) (ReplayFast.packedGroup 6 0x45461a858d0d1a0e2c61f871d0bf613bc296403b828e00ec035808b007601ac1c780d902a60534097807c80d70e3c06c814d009e051c0a9812f010100ee0aa8153005731a41938c868047051c0a9814d02aa04bc03580d9011231a461c8c23040200ec07a802b04360e241c88455191a008c64f408980d60364027814702a60534097838f01020224045c0d718790226097814d02a6051c027806b01b20e3c040807d815203d401d8c6d00fa309a040c4c9188230ac638803b01ea01f601582011e9901ae0a9806b00d901e62648c9880db319c1938c8480d7013c02e8279028e05340aa8c41194230ac035806d0ada165c00c844b20ae324a036c04f098e127a035c04f00ba051c620814d1856055465083dd19260186225801880bb131c0368627093e163402e8611231901761ea83e107ba09740fd81b7243d016e225849f07ba30d2029c0f5009e0534029801900ba17ec02d405d825e42bc34d873108c60e4c00c805b8b1a30a2029c4c7093e0f741938c1d0896320a027c14702a606a40278c6b1876328c0548c97194a164c62f83271911013e0aa8c9a809b017c448404990b6276a022c0852605003e0c4800e807f11041a440358bba063a003c08b000d00be25f8034803702ac33b40178c161502007c00f2332006c12b802f031600fc00b8b5906562e4a00bc00f236600bc2e491990036017c0c583e50afa422c4d68017095a38bc15e8657046a269a01fc00f005e466400d805f0316095c41782b70a0100be0079199003646cc0c9802f1a5a2f2c68c8dfd002e12b401f813b1be900be0618193001e46cc2e491990036017c7dd83e504ae036c01781ad213605344d485bf0c9a0af435e403fa11202a46fb403d89461dfa00dc01b0316422c4e4401b801e036c0c9805f005e06b484d8286801f006c01e8d1d001e017c49682b71a4e0ca4696403d807a003a00dc00f003600f60a680dd005e06b200dd1ef0036422c007402f895a005a00dcc3b02f2344200bc05f00363f54006400f8c0a03744b5800f017a28ac1728cf71046006c25684af2136339c1dc83270b2649fa007c01702f6181406e896b12a228ac1728823003612b4257909b0772164c007401b80be00348fd928106ed005e30280dd1886334c0c58d0d0036005c172402389f61fca00dc1070122181406e817b00be04943be82a50d321b8c080801b02a606a46738a35064e0124691826d1a41006e0838091054a049434986890ce634bc34c86e30d2e00ec09e80bd0c0a05ec01581ad095a006c67382b5014e347c69d82f320420104069839d1a65006e1938d23011234ec102907f0375005e515896a802b017c4cd831a801f317c644832718d5000e00a8003016e355a001c015002e32fc0658d9f018e32040668de3018a003c0178d17000633d46f684a9098e094c44180451ed6040200bc015009e03140078de9005e345c0018017031202048d98d2b1bde37b41f191c71bc644d425780de802f0054007802f1a2e000c67a81311902034c6f1809d031234ac4a780791bda41b4350913508e600f200ac015001e37a400b80231bc5005e00b8015095a003c6f4802f1a2e000c67a8def0962355c6f680eb008a006683682a10201005e0078de9002a37bc2578de301c212c46ab802f1a2e000c67a80f1026200ac01d90af0d261a5c34480171df600646ec91350ce60a840894019873a006200bc00f1bd200bc68b800319ea03c40988459002e044a00cc1f3015a054c0204015802a003c6f4802f1a2e000c67a80f1002e26fc00a8017007e1c6c0078de9005e345c0018cf501e244d46f6863f146a03e42638def1bc6006465f8189059900660078de9000633d40178d17080a485c9028dda802f003c6f4802f1a2e000c67a80f10262014c1c7838b0726027c6f18dd91be200640738dbd02461a6434986e30d12005c7b583f508ba0bc200bd19f07ba37b200ac00f1bd200bc68b800319ea005434a9080802b000c67a802f1a2e04c4358871b002a069c6ab40159bda00546f184c7147100560078de9002a376c1c28def07f2107200ac00f1bd2000c67a80151bda44d40178d1723820f1c1f38c81002e006c695803f0cf247c4052403f805e345c001904d19e9006e07891cf1e5242ba00bc00f019100560178d17000641b467a400f805e345c0018cf50262119c256800f1aae02dc12d8015002e376a00ac467001e000c6f780191bc60a9c00a80531aae02dc256802f1a2e33d4078813107f221840918cbf0d2e46cc38691dc802f000c0078967054e00541cc801709c2039402e80bb1b09005e00788a71aad005623380150036005c6f1401b88ce003c6ab80b7095a00bc68b800319ea04c41c183891bb6376419e825b001e000c15391a31bd900560078d57016e00bc68b800319ea04c4015803b2295000e00a80031bc6024c6f64003802a006c6958003018a037465f803f0d2e1a0c8c2403f803634ac01f8de9005e47f468b403f802a000c03591e31bd9000e00a8003001f47546f640039bd20e3c0178d170076000c09b800f190242a4348801b20a634aa007c003002a37b46f4802f1a2e04dc00d8d2b01ea003c6ec803f197e07648a4403f9bd2006c8cc90311bde0084257800c800737b46f48015029a07cc026803f1902003c6ec805b078e000c6f887751bb613dc6f74003840a)) (q (ReplayFast.packedGroup 6 0x17c00f84910029007e081800700be020c0028467034200a401689250526354484a80310ce23fb4920801e8063286c5178365140100b602f8083005206840428417097a1d2c3a48715150a290c49c8f950af629ec0ea835b05ce146a014c319127100561f28938800f00b4018862d046e00a40cd8015009a0ef4307800680630054026808525da08dc014819b002a00b402683bd0c1e1894003d2c3000e10943ce8441006d00a60188035005a38bc0148067000a119c0258d50805300c401a8005005100d601680051c5e005402683bd212e02e414981ad2136051c0a682c9231a00140258d1b1ca23412018d16d077a02e42b6860f020a00c401a8169005a11fc0ad8087000a28e400a804d1c5e124423380450312061c65790ab2136483c126836704d6091c46888f705b617a490f918d03c209a428e805108f63712028c18119161a9c3b1851113620144192808280a331a41938c5c808b00b43078031006a11fc00a804d2586109401bc0c3048e065c16c812b0162257201ac3bd003e1e72018c56d0c1e001a016c08f0ada0932014c04b0215008e71782a5002a001402f8a3900460bac00888d910c605da011c2a500a1005673582a50017017c01040099472001632a864b001200b4002803700410016011803100160c5c00280371122221445a88b905d64ab42f580770a3a1e0a002c03100be008c46e8031112200a40bb83ad062e002c256856106a2001439c87371e9e1c5439186c91c9e384c1e59019006a1eb444683910a52034c1808f4a800b00c4448802902ee0c5c00584ad110e4aa493e83510ac20eb421c81c5083614bc00287590132025438b87250796161c1c78109083a083c00a400b806200a4239802300be002a01bc05f00630c2c010830b04ed00b632a80028053008c32a860f005a3ffc110848f0c66011418d857b05ba084c014402d805a12b4018800d11e100c6016830b00be23c2016c0230caa00b4110830b00be23a432a822100be224c78480a311da059444492ad04ca1e0a016c655005a160c018805f00a6123c319889100c200dc0478629049a232422488bc80a700c402f805b112500c6016857f0caa183c022848f04ee01a4475402d806219540168045091e12b400688ec806319540168045091e28dc01792a302660a9402e8325004617ac2e98eb70f4a1e8c3d087a91e9e1c8c39f86e70cce15b437480310bfa115c07c819b00a60cca018c5d30caa12b428e811b07d2167428c827906660cbc1af85fb006224cc48c8e9d127d00c610f876505fe2a4c77b402d80be0174192802300d623b42b6805f0caa183c7ff8633006222e418d88d311fa20c40ad901b05ba1bac1098f4f087600b2035c05f0caa17ac03588910ee220c2035ca370892013202ec05d00c3017c450405d8046195402281332546123c4518911131a026c51b89b906a219542b686e9217e324a029c2790b35008e32a8fa3004615cc01785950a6a166c29980c101fa01cc17a812b14e5008e02986550bc6008a02dc8ed146e1124451405380a2017c32a8fa3091e05dc44885e11cfa0c5c01790cb0926178c02988ed02ca23ac2bf82e107d214742998a07241214140eb807a80a719547d1802f0caa432c7d18e7d062e1bdc0bb84930bc6265417083e90a66482428281d7117d014602f88e4808303ec028403980be47ec871805f052a01048688ecb1dd211ac8e18309054600e4290849706b202d2027c3ab1a7d005e51a8016809301a44d84007877a0934983800706e6038a00bc5d30bd6128c00b843910c60a2c40282e705921c8495f404189a203ac04b909b059100ee24c840d147100ae17982f50081008e05f856d005e18c454f831a80334ae41f68048802705340098c1b0056013c01184c70026056c0aa8c7b0032112c01d8c748057004c0a38c328047004c0a38c3302aa004c0d48c7b18f202a463f40138352008c0278147029a00ac0098c2f182e016c0ad80190896316401dc3dd20e2007c24b4013828e004c01d8c370b26310201dc1470026022c01540138056054c009803b00c2319a01dc14d02a6013c015805300260174035815b0076094407a806d00de207c625406f8152209c36f406d984202a4613406b946a163c00c8c190bf630a2009c5930b2232a40a9801303c2051c16d40138a3a00ac027815b00da17ec009803b00d63152009c04f02a6053403782510492164c56b814300260ecc1de8e2f093e40040188075104d01b60ad815318a601ae0a3806a80a700ac011815b028e054c0298c3118ae0184633859118de07e4629806b84da0662030c0a918d9014e011804f02b6051c0fe8053185a30bc128803b1881014e102802b0046014c0008ca90b22017664c80a9194d014e0fe802b0046013c0298c4900ba016e62d80a918c1014e02781fd040a056c01d82510b1e313a01dc627149d00ae0aa804f18e632840ad918d00a216f4326402382a60554015803b009e008c26380788047054c0118c7102a6008c0a68c1900b6013c01d806d0c4e127c1ee806118c9008e02d814d02a6013c01d806d0046014c0358c2b02b60064728844b00be324c16583dd00e2125a029c05b02a6013c01d806d0c4e014a035cc2b0552314202dc153028e00ec0368023186230b41008c4102a6051c618814d182a0aa4079804f025e189c24f805b07ba) (ReplayFast.packedGroup 6 0x6007c005805f000a000400d8007052638bc00e8a9f01d6025c84d8e99059617cc0184007995e42543d781471d4638bc00e92588003001402f8fbb1dd2470c0058e6b1dce185484a801d211e00340c381670002211c87e82b70056004c1a080eb00310006773801d001a059c7358001007200ec15e800f1c550006002800b1dce00740068189030e425402f8fbb1dd2470c735802506f200040f682da80030ad4015805701d600dc0008855057a08fc4904005800a39ac717801d08ce00b2002c00b003638bc02f801d147200441608005000e07042068029005a002401183b71f860054117822b0492274c071802f007a211c84c40158ae2050c131401188ce002c51c8e2f003a19dc206801b00be005446881d302b219dc008840c802b017c17a82f3002302cc004400b803e005a002c01d147201040028c04800f19dc00289a68007005402a800b0c72007400180210146001c2e78e6b10a2236444a8fda8017002c0108011110d002e01388d900aa008400389bb0f1e38ec01a81db117d000e001800a804f39ac01f4003800600467178fbb00be08b472a803304a23af4759807b24ce0a6c30a90831e2a05c40da8189080e016400887ff004e1e1416981b0806708b475e816725920a0411680af1ff246cc47c40279dd208b475e8167004e00cc00e8fbb00be15c40938599067e132c88881ef119d01066058b6109622fea01fc01f004100be23f8042805300bc0144023805e008a01ec3c1007d00ee1e181b8807308cc1388615011a3acc023858b1ddd00de07580e901ba0a6201ac4a7128100ce094801c803f12b400f403183aa07a200bce2f0061003677892750005001e470801f00be003414a92af14ca3b9c54284a3000d003600680171c5e001a00bc9b3002e00347178a85094a289413985ef14f9001e00b8a8500be00cc4d980070f1e3bb471d899d1e0a299453e861300d100ce02f801700661e843308f6f0eba29dc1898934806718545428f0500d229f2003c017200628fa001c007000500c600e8002800b46b40028040805b001401d4029800a0da2011c0050dc1007e0028032803b001432b401b800a0c8200bc0051505005600288e28027001424c400f800a126a004c005093d001e19180058be20014009800f0012001c233810e800f005c02f80850ada003c31b8005000e0c7c00780150026005c02f8007000a28e40d08d551b9e00f41928d4c801f005c0098007000a28e40d0800f057a05d2007c017001e017c18a80130ada001c30781cb01fe246a007c017002a004c00e8007000a28e40d0800f094628dc51a801b08ce35ba00dc01d000a001c00b8a39002a003c2518a37146a068400986270215003e00d8013002e003c313804f02ea20440bc8023194d006e00b8013001e262401189ac802b00546e7801a802b005400b81a1002600542b680070c1e007c15c80c3032e065407f81ca80474664473401f802605d200ac00513960072009c01d000a004c4e580230026003c00b8005002a007c0039097057a021c1a192290305008e009800f002e001400a801f000e12842988507212e28a4414824b010e0e94081401f800a425c71340158106004e00e8013000a005c02f801f077e005c002805f003e425c00385151c4d004e011801d0026005400280070a1a389a009c005002e003c0038029205a42540cd882d057a040c1ec832504aa004c0d6842904dd00a600e8005000e008c84b8a37146a389c00280071575008e00b8005056228e200fc017000a0c5401c401d803a17c4542401d803a001c532401d803e001453784a3002e06840ba80390039007e00d8315000a29bc00b801d856226ca00dc05f002f233c0028a3900362384011889100420c5400b80548037001c46c40119c02055c6bb400f801e00440038005029d00460078bbb00bd003e470802311223eec01040078036003c17c8011003a00140148a3508ce006c0078325000e040c2488df6800f001c007801d000a00a451a8009034227fc00d832508ce15b430783c7003e248404d8209190d007e00d801d000a00a451a800f003e119c19283191b9900a6007801f0036002417c800700520f9424889f1002228942528583082e01fa014c00f0036001c014849113e2289452f89348053003c00d83250012001c51284a51bf90076007801f00360c940048029094a3a0c3d087a70dce199401688d3034239bc00e849107ca00c4494402d8036003c19280090052129474187a70cca1e843738005003e00b402581a11cde040c24883e5212600c696a922a805b003c00d82f90022003c0048029034227fa014c007141d007e02f801b001e0be4008401b846e006c008800e8037007c003801b132e006c01487a70cca00240d0800f1cde040a014c60f000e003c02f8009132e1294782804880372acc02f400f800a28e402a8e2f001d00560029096801f005411d81a100be021400284670106003c5388d51205a31ec04d8102801f020c0028467002a0684003800f003e08ec4ec809b18e640b4912801a801f001404184670342007c00786270216068400284670106007c007862700be0054003860f212a0194014837b1e22211a014c23b205a0014657909510aa06240c58819029a0eba007c007000a493c6b7909500ca003c1ba8062803f1244118808e802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27123 : (runProg 6 (evenMask 217) (s27123,get4 s27123 0) p27123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h43 h46 h64 h78 h79 h87 h91 h96 h106 h107 h111 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u91 (R u87 (R u79 Z1596 79) 87) 91)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27123 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4410 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z987 4),Z5692,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,(R (R Z6697 u46 46) u64 64),Z1995,Z1995⟩,⟨(R Z3075 u64 64),(R (R (R Z7795 u64 64) u95 95) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4726 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R Z5810 u43 43) u107 107),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2330,(R (R Z6847 u30 30) u64 64),Z2330,Z2330⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R (R Z4895 u78 78) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z6130 u30 30),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2608,(R Z7159 u46 46),Z2608,Z2608⟩,Z3637⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5407,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u4 Z1822 4),(R Z6446 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2818 53),(R Z7526 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4532,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1033 53),(R (R Z5719 u43 43) u107 107),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2058,Z6742,Z2058,Z2058⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7841 u64 64) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z254,(R (R (R Z4817 u43 43) u78 78) u107 107),Z254,Z254⟩,⟨(R u121 Z1279 121),(R Z5851 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2403,(R Z6877 u64 64),Z2403,Z2403⟩,Z3445⟩,⟨⟨Z493,(R (R Z5139 u43 43) u107 107),Z493,Z493⟩,⟨(R (R Z1550 u78 78) u96 96),Z6214,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2670,(R Z7328 u46 46),Z2670,Z2670⟩,Z3707⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5542 u43 43) u106 106) u107 107),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u68 Z1860 68),Z6502,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2917 57),(R (R Z7656 u46 46) u95 95),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4593 u43 43) u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5759 u43 43) u106 106) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z6763 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u87 Z323 87),(R Z4851 u78 78),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1331,Z5986,Z1331,Z1331⟩,⟨Z2492,(R Z7015 u64 64),Z2492,Z2492⟩,Z3498⟩,⟨⟨(R u4 Z564 4),Z5170,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1694 65),(R Z6290 u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2726 53),(R Z7430 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3754⟩,⟨⟨Z877,(R Z5569 u124 124),Z877,Z877⟩,⟨(R u117 Z1914 117),(R (R Z6566 u30 30) u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2939 121),(R (R Z7702 u95 95) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4626,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R (R Z5790 u43 43) u107 107),Z1124,Z1124⟩,⟨(R Z2264 u43 43),(R Z6826 u111 111),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3331⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z4873 u43 43) u78 78) u107 107) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1391 91),Z6054,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7107,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3585⟩,⟨⟨Z619,(R Z5363 u106 106),Z619,Z619⟩,⟨(R Z1762 u106 106),(R Z6348 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2759 53),Z7463,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩,⟨⟨Z917,(R Z5667 u106 106),Z917,Z917⟩,⟨Z1964,(R Z6638 u46 46),Z1964,Z1964⟩,⟨(R u57 Z2956 57),(R (R Z7756 u30 30) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4480 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),Z5700,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z6706 u64 64) u111 111),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7812 u46 46) u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4760 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u120 Z1224 120),Z5817,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2346,(R (R Z6852 u46 46) u95 95),Z2346,Z2346⟩,Z3413⟩,⟨⟨Z450,(R Z4903 u78 78),Z450,Z450⟩,⟨(R Z1495 u95 95),Z6150,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2622,(R (R Z7169 u46 46) u64 64),Z2622,Z2622⟩,Z3644⟩,⟨⟨(R u79 Z733 79),Z5521,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u4 Z1831 4),Z6462,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 Z2899 120),(R Z7542 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4554 u43 43) u106 106) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z5724 u43 43) u107 107),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u120 Z2066 120),Z6746,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z3202,(R Z7848 u64 64),Z3202,Z3202⟩⟩,⟨⟨Z277,(R Z4824 u78 78),Z277,Z277⟩,⟨Z1302,Z5862,Z1302,Z1302⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6883 u64 64),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,Z3456⟩,⟨⟨(R (R (R Z519 u15 15) u27 27) u43 43),(R (R Z5154 u106 106) u124 124),(R (R (R Z519 u15 15) u27 27) u43 43),(R (R (R Z519 u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1612 32),Z6234,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2681,(R (R Z7358 u30 30) u46 46),Z2681,Z2681⟩,Z3725⟩,⟨⟨(R u79 Z791 79),(R Z5550 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1871,(R Z6518 u46 46),Z1871,Z1871⟩,⟨(R u57 Z2922 57),(R Z7672 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4600 u43 43) u107 107),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1104,(R Z5767 u106 106),Z1104,Z1104⟩,⟨Z2140,Z6794,Z2140,Z2140⟩,(R (R Z3259 u95 95) u119 119)⟩,⟨⟨(R u4 Z339 4),(R (R Z4856 u78 78) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1337,Z6002,Z1337,Z1337⟩,⟨Z2496,(R Z7026 u64 64),Z2496,Z2496⟩,Z3517⟩,⟨⟨(R u68 Z580 68),Z5182,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1706,Z6306,Z1706,Z1706⟩,⟨(R u53 Z2732 53),(R Z7441 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3760⟩,⟨⟨Z887,Z5579,Z887,Z887⟩,⟨Z1937,(R (R Z6586 u46 46) u95 95),Z1937,Z1937⟩,⟨(R u121 Z2944 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4134⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4650,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1156 87),(R (R Z5795 u43 43) u107 107),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R (R Z2290 u106 106) u107 107),Z6834,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3341⟩,⟨⟨(R u68 Z377 68),(R Z4877 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1406 32),Z6078,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7127 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R u79 Z638 79),(R (R Z5382 u43 43) u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1771,(R Z6362 u30 30),Z1771,Z1771⟩,⟨(R u53 Z2763 53),Z7474,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3801⟩,⟨⟨(R u91 (R u87 Z948 87) 91),(R (R Z5672 u43 43) u107 107),(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨Z1970,Z6654,Z1970,Z1970⟩,⟨Z2999,(R (R Z7762 u30 30) u64 64),Z2999,Z2999⟩,(R (R Z4280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4502 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5709 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z2029 u111 111) u119 119),Z6725,(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7822 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z228,(R (R (R Z4790 u43 43) u78 78) u107 107),Z228,Z228⟩,⟨(R u57 Z1254 57),Z5830,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2382,(R Z6860 u111 111),Z2382,Z2382⟩,Z3422⟩,⟨⟨Z461,Z5107,Z461,Z461⟩,⟨(R Z1499 u95 95),(R Z6166 u64 64),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2637,(R Z7198 u46 46),Z2637,Z2637⟩,Z3671⟩,⟨⟨(R (R u79 Z753 79) u111 111),Z5530,(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R u4 Z1837 4),(R Z6478 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 Z2904 120),(R Z7577 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4570 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5744 u124 124),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u120 Z2073 120),Z6753,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3206⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R (R Z4840 u43 43) u78 78) u107 107),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1314 u30 30),Z5954,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2461,Z6940,Z2461,Z2461⟩,Z3471⟩,⟨⟨(R u4 Z548 4),(R (R Z5158 u43 43) u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6254 u30 30),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u120 Z2699 120),(R Z7376 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3732⟩,⟨⟨(R u1 Z817 1),(R (R Z5554 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1891 53),(R Z6538 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2930 121),(R (R Z7682 u46 46) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4610 u43 43) u107 107) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1113,(R Z5773 u106 106),Z1113,Z1113⟩,⟨(R Z2159 u46 46),(R Z6805 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3293⟩,⟨⟨(R u4 Z346 4),(R (R Z4861 u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u91 Z1375 91),(R Z6018 u111 111),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2500,(R Z7036 u64 64),Z2500,Z2500⟩,Z3534⟩,⟨⟨(R u68 Z587 68),(R Z5191 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1729,Z6322,Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R Z7448 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3775⟩,⟨⟨Z899,(R (R Z5654 u43 43) u107 107),Z899,Z899⟩,⟨(R Z1950 u46 46),Z6606,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2948 57),(R (R (R Z7738 u30 30) u95 95) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4154 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4683 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R u87 Z1178 87) u119 119),(R (R Z5800 u43 43) u107 107),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6838 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3355⟩,⟨⟨(R u1 Z389 1),(R Z4882 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1418 u27 27),(R Z6098 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2581,(R (R Z7133 u30 30) u46 46),Z2581,Z2581⟩,Z3613⟩,⟨⟨Z644,(R (R (R Z5387 u43 43) u107 107) u124 124),Z644,Z644⟩,⟨(R Z1790 u43 43),(R Z6386 u46 46),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7482 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3809⟩,⟨⟨(R u91 (R u87 Z961 87) 91),(R (R (R Z5677 u43 43) u107 107) u124 124),(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1974,(R Z6670 u64 64),Z1974,Z1974⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7768 u30 30) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R Z4302 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4518 u43 43) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1016 68),(R Z5715 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2052,Z6737,Z2052,Z2052⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7833 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z244,(R Z4794 u78 78),Z244,Z244⟩,⟨(R u121 Z1271 121),Z5838,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z6873 u64 64),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3428⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z5130,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1544,(R Z6194 u30 30),Z1544,Z1544⟩,⟨(R Z2661 u119 119),(R (R Z7261 u46 46) u95 95),(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3689⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5534,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u68 Z1853 68),(R Z6490 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7640 u111 111),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4589 u43 43) u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5754 u43 43) u106 106) u107 107),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2089 57),Z6759,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨(R u79 Z316 79),(R (R Z4846 u78 78) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1327,Z5970,Z1327,Z1327⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6981 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3481⟩,⟨⟨(R u4 Z557 4),(R (R Z5164 u43 43) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u1 Z1672 1),Z6274,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u53 Z2721 53),(R (R Z7392 u46 46) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3738⟩,⟨⟨(R u65 Z845 65),Z5560,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1907 117),(R (R Z6554 u30 30) u46 46),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2934 121),(R Z7692 u30 30),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R (R Z4016 u43 43) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4617 u43 43) u107 107),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1117,(R Z5782 u106 106),Z1117,Z1117⟩,⟨Z2253,Z6821,Z2253,Z2253⟩,Z3317⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4868 u43 43) u78 78) u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1387 91),Z6030,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2505 u111 111),Z7084,(R Z2505 u111 111),(R Z2505 u111 111)⟩,Z3568⟩,⟨⟨Z595,(R (R Z5354 u43 43) u107 107),Z595,Z595⟩,⟨Z1744,(R Z6336 u46 46),Z1744,Z1744⟩,⟨(R u117 Z2749 117),(R (R Z7457 u46 46) u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3782⟩,⟨⟨Z913,Z5662,Z913,Z913⟩,⟨Z1957,Z6622,Z1957,Z1957⟩,⟨(R u57 Z2952 57),(R (R Z7747 u30 30) u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4178 u124 124)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4698 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,(R (R Z5805 u43 43) u107 107),Z1182,Z1182⟩,⟨(R Z2319 u46 46),(R Z6842 u30 30),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3375⟩,⟨⟨(R u65 Z418 65),(R Z4887 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6110,Z1447,Z1447⟩,⟨Z2601,Z7147,Z2601,Z2601⟩,Z3619⟩,⟨⟨Z654,Z5396,Z654,Z654⟩,⟨(R Z1815 u107 107),Z6422,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2787 117),(R Z7511 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩,⟨⟨(R u4 Z980 4),Z5681,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,(R Z6686 u64 64),Z1982,Z1982⟩,⟨Z3062,(R (R Z7788 u95 95) u111 111),Z3062,Z3062⟩,(R Z4382 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4414,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R Z5695 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,(R (R Z6698 u46 46) u64 64),Z2007,Z2007⟩,⟨(R Z3077 u64 64),Z7798,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4730,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R (R Z5814 u43 43) u107 107) u124 124),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨(R Z2342 u111 111),(R Z6848 u95 95),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R Z4897 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),Z6138,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2609,(R Z7163 u46 46),Z2609,Z2609⟩,Z3639⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5411,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u4 Z1825 4),Z6450,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2820 53),(R (R Z7527 u30 30) u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4542 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R (R Z5720 u43 43) u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u120 Z2059 120),Z6743,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7843 u46 46) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z264,(R Z4818 u78 78),Z264,Z264⟩,⟨(R u121 Z1280 121),Z5852,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R (R Z6878 u46 46) u111 111),Z2404,Z2404⟩,Z3446⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z5142,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6218 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2674,(R Z7339 u46 46),Z2674,Z2674⟩,Z3710⟩,⟨⟨(R u32 Z777 32),(R Z5543 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1862 68),Z6506,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2918 57),(R (R Z7657 u95 95) u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4594 u43 43) u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1100 u30 30),(R (R (R Z5760 u43 43) u106 106) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2128 121),(R Z6775 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R Z4852 u78 78),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1334,(R Z5990 u30 30),Z1334,Z1334⟩,⟨Z2493,(R Z7018 u46 46),Z2493,Z2493⟩,Z3500⟩,⟨⟨(R u4 Z566 4),Z5171,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u65 Z1698 65),Z6294,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2728 53),(R Z7431 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩,⟨⟨Z879,Z5570,Z879,Z879⟩,⟨(R u117 Z1917 117),(R (R Z6568 u30 30) u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2940 121),(R (R Z7704 u64 64) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4045 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4628,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R (R Z5791 u43 43) u107 107),Z1125,Z1125⟩,⟨(R Z2266 u43 43),(R Z6828 u64 64),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3333⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4874 u43 43) u78 78) u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z6062 u30 30),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7114 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩,⟨⟨(R Z620 u15 15),(R (R Z5364 u43 43) u107 107),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R Z1763 u106 106),Z6350,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2760 53),(R Z7464 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩,⟨⟨(R (R Z938 u23 23) u27 27),(R (R Z5669 u106 106) u124 124),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z1965,(R Z6642 u111 111),Z1965,Z1965⟩,⟨(R u121 Z2977 121),(R (R Z7758 u30 30) u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4274 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4486,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),Z5701,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2026 u119 119),(R (R Z6708 u64 64) u111 111),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7814 u46 46) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4761 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,Z5822,Z1235,Z1235⟩,⟨(R Z2347 u111 111),(R (R Z6855 u64 64) u95 95),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3415⟩,⟨⟨Z452,(R (R Z5079 u43 43) u107 107),Z452,Z452⟩,⟨(R Z1496 u95 95),(R Z6154 u46 46),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2623,(R (R Z7171 u64 64) u111 111),Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u79 Z736 79),(R (R Z5523 u43 43) u107 107),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u4 Z1833 4),Z6466,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2901 120),(R Z7557 u46 46),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4556 u43 43) u106 106) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z5726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u120 Z2068 120),(R Z6747 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3203,(R (R (R Z7850 u46 46) u64 64) u111 111),Z3203,Z3203⟩⟩,⟨⟨(R Z279 u78 78),(R Z4825 u78 78),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1310 u30 30),(R Z5867 u124 124),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6896,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3458⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5155 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u32 Z1614 32),Z6238,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2689 u56 56),(R (R Z7361 u30 30) u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3726⟩,⟨⟨(R u79 Z793 79),(R (R Z5551 u43 43) u107 107),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u53 Z1874 53),Z6526,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2927 57),(R Z7677 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4602 u43 43) u107 107),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,(R Z5768 u106 106),Z1105,Z1105⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,(R (R (R Z3261 u95 95) u111 111) u119 119)⟩,⟨⟨(R u4 Z340 4),(R Z4857 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1338,Z6006,Z1338,Z1338⟩,⟨Z2497,(R Z7030 u64 64),Z2497,Z2497⟩,Z3527⟩,⟨⟨(R u68 Z581 68),(R Z5184 u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1712,(R Z6310 u30 30),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z7443 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3761⟩,⟨⟨Z888,(R Z5585 u124 124),Z888,Z888⟩,⟨(R Z1945 u46 46),(R (R Z6588 u46 46) u95 95),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2945 121),(R (R Z7731 u64 64) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4142⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4671,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1158 87),(R (R Z5796 u43 43) u107 107),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z6835 u46 46),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3351⟩,⟨⟨(R u68 Z378 68),(R Z4878 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1407 32),Z6082,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2560,(R (R Z7128 u30 30) u95 95),Z2560,Z2560⟩,Z3594⟩,⟨⟨(R u79 Z639 79),(R (R Z5383 u43 43) u107 107),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1787 u43 43),Z6370,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7475 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3803⟩,⟨⟨(R u91 Z952 91),(R (R Z5673 u43 43) u107 107),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1971,(R Z6658 u46 46),Z1971,Z1971⟩,⟨(R u57 Z3000 57),(R (R Z7764 u30 30) u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4509,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1012 68),(R Z5711 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2030,Z6726,Z2030,Z2030⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7826 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z237,(R Z4791 u78 78),Z237,Z237⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5831,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2388,(R Z6862 u64 64),Z2388,Z2388⟩,Z3424⟩,⟨⟨Z462,Z5114,Z462,Z462⟩,⟨Z1531,Z6174,Z1531,Z1531⟩,⟨Z2639,(R Z7237 u64 64),Z2639,Z2639⟩,Z3674⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),Z5531,(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨(R u4 Z1838 4),(R Z6480 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 Z2905 120),(R (R Z7596 u30 30) u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4578 u106 106) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5746,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u120 Z2076 120),(R Z6754 u30 30),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3207⟩,⟨⟨(R Z303 u15 15),(R Z4842 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1316,Z5958,Z1316,Z1316⟩,⟨Z2463,Z6941,Z2463,Z2463⟩,Z3472⟩,⟨⟨(R u4 Z551 4),(R (R Z5159 u43 43) u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6262,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u120 Z2704 120),(R Z7384 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3733⟩,⟨⟨Z833,(R (R (R Z5556 u43 43) u107 107) u124 124),Z833,Z833⟩,⟨(R u117 Z1900 117),(R Z6546 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2931 121),(R (R Z7684 u46 46) u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4612 u43 43) u107 107) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1114,(R Z5778 u106 106),Z1114,Z1114⟩,⟨(R Z2161 u46 46),Z6807,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u120 Z3298 120)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4865 u78 78) u106 106) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1376 91),Z6022,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2501 u111 111),(R Z7064 u46 46),(R Z2501 u111 111),(R Z2501 u111 111)⟩,Z3550⟩,⟨⟨(R u68 Z589 68),(R (R Z5331 u43 43) u107 107),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1734,Z6326,Z1734,Z1734⟩,⟨(R u117 Z2741 117),(R (R Z7449 u30 30) u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3776⟩,⟨⟨Z901,Z5658,Z901,Z901⟩,⟨Z1951,Z6610,Z1951,Z1951⟩,⟨(R u57 Z2949 57),(R (R (R Z7740 u30 30) u64 64) u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4158⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4689,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z5801 u43 43) u107 107),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z2295,(R (R Z6839 u30 30) u95 95),Z2295,Z2295⟩,Z3357⟩,⟨⟨(R u1 Z392 1),(R Z4883 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1422 91),(R Z6100 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2582,(R (R Z7134 u30 30) u111 111),Z2582,Z2582⟩,Z3614⟩,⟨⟨Z645,(R (R Z5388 u43 43) u107 107),Z645,Z645⟩,⟨Z1803,Z6394,Z1803,Z1803⟩,⟨(R u117 Z2784 117),(R (R Z7483 u46 46) u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩,⟨⟨Z970,(R (R Z5678 u43 43) u107 107),Z970,Z970⟩,⟨Z1975,(R Z6674 u46 46),Z1975,Z1975⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7773 u95 95) u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4303 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4519 u43 43) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5716 u106 106),Z1023,Z1023⟩,⟨(R Z2053 u56 56),(R Z6738 u30 30),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7836 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z248,(R (R Z4796 u78 78) u124 124),Z248,Z248⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5842,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2398 u78 78),(R Z6874 u46 46),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3430⟩,⟨⟨(R Z490 u106 106),Z5131,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6202,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2665 u119 119),(R Z7286 u64 64),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3691⟩,⟨⟨Z758,Z5536,Z758,Z758⟩,⟨(R u68 Z1854 68),(R Z6492 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 (R Z2909 u119 119) 120),(R Z7642 u64 64),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4590 u43 43) u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R (R Z5755 u43 43) u106 106) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z6760 u46 46),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3228⟩,⟨⟨(R u87 Z317 87),(R Z4848 u78 78),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1328,Z5974,Z1328,Z1328⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6991 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3488⟩,⟨⟨(R u4 Z560 4),Z5165,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1680,(R Z6278 u46 46),Z1680,Z1680⟩,⟨(R u53 Z2722 53),(R Z7393 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3739⟩,⟨⟨Z859,Z5564,Z859,Z859⟩,⟨(R u117 Z1909 117),(R (R Z6556 u30 30) u46 46),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2936 121),(R (R Z7693 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4018 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4618 u43 43) u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1119,(R (R Z5787 u106 106) u124 124),Z1119,Z1119⟩,⟨Z2254,Z6823,Z2254,Z2254⟩,Z3321⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4869 u43 43) u78 78) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z6034,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7085 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3569⟩,⟨⟨Z599,Z5355,Z599,Z599⟩,⟨Z1750,(R Z6338 u111 111),Z1750,Z1750⟩,⟨(R u117 Z2751 117),(R (R Z7458 u95 95) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3783⟩,⟨⟨Z914,(R (R (R Z5663 u43 43) u106 106) u107 107),Z914,Z914⟩,⟨Z1959,(R Z6626 u64 64),Z1959,Z1959⟩,⟨(R u57 Z2953 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4702,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1193 32),(R (R Z5806 u43 43) u107 107),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2320 u46 46),(R Z6843 u30 30),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3376⟩,⟨⟨(R u65 Z421 65),(R Z4888 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1459,Z6114,Z1459,Z1459⟩,⟨Z2602,(R Z7148 u46 46),Z2602,Z2602⟩,Z3620⟩,⟨⟨Z657,Z5397,Z657,Z657⟩,⟨(R Z1816 u107 107),Z6426,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2788 117),(R Z7512 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3840⟩,⟨⟨(R u4 Z982 4),Z5685,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R Z6688 u64 64),Z1984,Z1984⟩,⟨Z3072,(R (R Z7790 u64 64) u95 95),Z3072,Z3072⟩,(R (R Z4386 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4416,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z990 4),Z5697,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2010,(R (R Z6700 u46 46) u64 64),Z2010,Z2010⟩,⟨(R Z3078 u64 64),(R Z7808 u46 46),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4756 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R (R (R Z5815 u43 43) u107 107) u124 124),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨(R Z2344 u111 111),(R Z6850 u95 95),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3390⟩,⟨⟨Z436,(R (R Z4901 u78 78) u124 124),Z436,Z436⟩,⟨(R Z1472 u30 30),Z6142,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2611,(R Z7166 u64 64),Z2611,Z2611⟩,Z3641⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5416 u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u4 Z1827 4),(R Z6454 u30 30),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2896 120),(R (R Z7530 u30 30) u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5722 u43 43) u107 107) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u120 Z2062 120),(R Z6744 u46 46),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3198,(R (R Z7845 u46 46) u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z275 u78 78),(R Z4819 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1288,Z5856,Z1288,Z1288⟩,⟨Z2409,(R (R Z6880 u46 46) u64 64),Z2409,Z2409⟩,Z3451⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z5147,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u32 Z1557 32),Z6226,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2675,(R Z7342 u64 64),Z2675,Z2675⟩,Z3713⟩,⟨⟨(R u32 Z778 32),(R (R Z5548 u106 106) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1863 68),Z6510,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2920 57),(R (R Z7659 u64 64) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4596 u43 43) u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5763 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6787,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z334,(R Z4853 u78 78),Z334,Z334⟩,⟨Z1335,(R Z5994 u95 95),Z1335,Z1335⟩,⟨Z2494,(R Z7021 u64 64),Z2494,Z2494⟩,Z3501⟩,⟨⟨(R u68 Z574 68),Z5176,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u65 Z1700 65),Z6298,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2729 53),(R Z7433 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3758⟩,⟨⟨Z882,Z5571,Z882,Z882⟩,⟨Z1919,(R Z6570 u95 95),Z1919,Z1919⟩,⟨(R u121 Z2942 121),(R Z7726 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4047 u78 78)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4638 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R (R (R Z5793 u43 43) u107 107) u124 124),Z1126,Z1126⟩,⟨(R Z2267 u43 43),Z6831,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3337⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4875 u43 43) u78 78) u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u91 Z1393 91) u95 95),Z6070,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7117 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨(R Z621 u15 15),(R (R (R Z5373 u43 43) u106 106) u107 107),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1764 u106 106),Z6354,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2761 53),Z7468,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3797⟩,⟨⟨(R Z941 u27 27),(R Z5670 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1966,Z6646,Z1966,Z1966⟩,⟨(R u121 Z2979 121),(R (R Z7759 u30 30) u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4490,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5706 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z6710 u64 64),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7816 u64 64) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4765 u78 78) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),Z5827,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2376,Z6858,Z2376,Z2376⟩,Z3417⟩,⟨⟨Z456,Z5080,Z456,Z456⟩,⟨(R Z1497 u95 95),(R Z6158 u111 111),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2634,(R Z7184 u46 46),Z2634,Z2634⟩,Z3647⟩,⟨⟨(R u79 Z742 79),Z5524,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1834 4),Z6470,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2902 120),(R Z7560 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4562 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5740 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u120 Z2070 120),Z6750,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3204,(R (R Z7851 u46 46) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z280 u78 78),(R Z4838 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1311 u30 30),Z5868,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2454,(R Z6900 u64 64),Z2454,Z2454⟩,Z3469⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z5156 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u32 Z1623 32),Z6246,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2692 u56 56),(R (R Z7366 u46 46) u95 95),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3727⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5552 u43 43) u107 107),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u53 Z1879 53),(R Z6530 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2928 57),(R Z7678 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4604 u43 43) u107 107),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,(R Z5769 u106 106),Z1107,Z1107⟩,⟨(R Z2157 u46 46),(R Z6803 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R (R (R Z3263 u95 95) u111 111) u119 119)⟩,⟨⟨(R u4 Z341 4),(R Z4858 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1339,Z6010,Z1339,Z1339⟩,⟨Z2498,(R (R Z7031 u46 46) u111 111),Z2498,Z2498⟩,Z3530⟩,⟨⟨(R u68 Z583 68),Z5185,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1720,(R Z6314 u95 95),Z1720,Z1720⟩,⟨(R u53 Z2736 53),(R (R Z7444 u30 30) u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3762⟩,⟨⟨Z890,Z5586,Z890,Z890⟩,⟨(R Z1948 u46 46),(R Z6594 u95 95),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2946,(R (R Z7736 u30 30) u95 95),Z2946,Z2946⟩,Z4146⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4674,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1161 87),(R (R Z5797 u43 43) u107 107),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6836 u111 111),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3352⟩,⟨⟨(R u68 Z379 68),(R (R Z4880 u78 78) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1412 32),(R Z6086 u46 46),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2573,(R Z7131 u30 30),Z2573,Z2573⟩,Z3595⟩,⟨⟨(R u79 Z640 79),(R (R Z5384 u43 43) u107 107),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1788,Z6378,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7478 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3805⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R (R Z5674 u43 43) u107 107),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨Z1972,(R Z6662 u111 111),Z1972,Z1972⟩,⟨(R u57 Z3001 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4511,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z5712 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2031,Z6731,Z2031,Z2031⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7827 u46 46) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z238,(R Z4792 u78 78),Z238,Z238⟩,⟨(R u121 Z1268 121),(R Z5836 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2395 u106 106),Z6864,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3425⟩,⟨⟨Z464,(R Z5128 u106 106),Z464,Z464⟩,⟨Z1533,Z6178,Z1533,Z1533⟩,⟨Z2649,(R (R Z7253 u30 30) u46 46),Z2649,Z2649⟩,Z3675⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z5532 u106 106),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R u68 Z1848 68),(R Z6482 u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z7626 u64 64),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4579 u106 106) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5751 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2078,Z6756,Z2078,Z2078⟩,Z3208⟩,⟨⟨(R (R Z306 u15 15) u23 23),(R Z4843 u78 78),(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1325,Z5962,Z1325,Z1325⟩,⟨Z2472,(R Z6958 u64 64),Z2472,Z2472⟩,Z3475⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5162 u43 43) u107 107) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6266,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u120 Z2705 120),(R Z7388 u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3735⟩,⟨⟨(R u65 Z840 65),(R (R Z5557 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z6550 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2932 121),(R (R Z7686 u64 64) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R (R Z4013 u43 43) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4614 u43 43) u107 107),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1115,(R (R Z5780 u106 106) u124 124),Z1115,Z1115⟩,⟨(R Z2162 u46 46),(R Z6817 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u120 Z3304 120)⟩,⟨⟨(R u4 Z351 4),(R (R Z4866 u78 78) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1377 91),(R Z6026 u64 64),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2502 u111 111),Z7077,(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3563⟩,⟨⟨(R u68 Z590 68),Z5339,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1735,Z6330,Z1735,Z1735⟩,⟨(R u117 Z2747 117),(R (R Z7450 u30 30) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩,⟨⟨Z908,(R Z5660 u124 124),Z908,Z908⟩,⟨Z1952,(R Z6614 u46 46),Z1952,Z1952⟩,⟨(R u57 Z2950 57),(R Z7743 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4166⟩⟩,⟨⟨⟨Z175,Z4690,Z175,Z175⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z5802 u43 43) u107 107),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨(R Z2316 u46 46),(R Z6840 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3359⟩,⟨⟨(R u1 Z398 1),(R Z4884 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1423 91),Z6102,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2585,(R (R Z7136 u30 30) u64 64),Z2585,Z2585⟩,Z3615⟩,⟨⟨(R Z650 u78 78),(R (R Z5389 u43 43) u107 107),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1813 u107 107),(R Z6398 u64 64),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2785 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩,⟨⟨(R u4 Z973 4),(R (R Z5679 u43 43) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1976,(R Z6678 u111 111),Z1976,Z1976⟩,⟨Z3060,(R (R Z7783 u46 46) u95 95),Z3060,Z3060⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4520 u43 43) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1030 53),(R (R Z5717 u43 43) u107 107),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2055 u56 56),(R Z6739 u95 95),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7837 u46 46) u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z249,(R Z4798 u78 78),Z249,Z249⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5844 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6875 u111 111),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3441⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5135 u124 124),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1548 u96 96),Z6206,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2666,(R Z7303 u46 46),Z2666,Z2666⟩,Z3692⟩,⟨⟨(R u32 Z770 32),(R Z5539 u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1857 68),(R Z6494 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z7648 u30 30) u46 46),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4591 u43 43) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R (R (R Z5756 u43 43) u106 106) u107 107),Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R Z6761 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3231⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4849 u78 78) u106 106),(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨Z1329,Z5978,Z1329,Z1329⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6997 u30 30) u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3489⟩,⟨⟨(R u4 Z561 4),Z5166,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1689 65),(R Z6282 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2724 53),(R (R Z7394 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩,⟨⟨Z864,Z5566,Z864,Z864⟩,⟨(R u117 Z1911 117),(R (R Z6558 u30 30) u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2937 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4619 u43 43) u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1120,(R Z5788 u106 106),Z1120,Z1120⟩,⟨Z2256,Z6824,Z2256,Z2256⟩,Z3323⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4870 u43 43) u78 78) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z6042,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7091 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3570⟩,⟨⟨Z609,Z5356,Z609,Z609⟩,⟨(R Z1760 u106 106),Z6342,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7460 u64 64) u95 95),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩,Z3784⟩,⟨⟨Z915,(R Z5665 u106 106),Z915,Z915⟩,⟨Z1961,Z6630,Z1961,Z1961⟩,⟨(R u57 Z2954 57),(R Z7754 u30 30),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4706,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1196 32),(R (R (R Z5808 u43 43) u107 107) u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2321,(R (R Z6844 u30 30) u46 46),Z2321,Z2321⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R (R Z4891 u78 78) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z6118,Z1461,Z1461⟩,⟨Z2606,(R Z7149 u111 111),Z2606,Z2606⟩,Z3629⟩,⟨⟨Z663,Z5401,Z663,Z663⟩,⟨(R Z1817 u107 107),(R Z6434 u46 46),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2789 117),(R Z7518 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3841⟩,⟨⟨(R u4 Z984 4),Z5686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1985,(R (R Z6690 u46 46) u111 111),Z1985,Z1985⟩,⟨(R Z3073 u64 64),(R (R (R Z7791 u46 46) u95 95) u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4388 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4478 u43 43) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R Z5699 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2016,(R Z6702 u111 111),Z2016,Z2016⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7811 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4759 u43 43) u78 78) u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u120 Z1221 120),(R (R Z5816 u43 43) u107 107),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2345 u111 111),(R Z6851 u95 95),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3412⟩,⟨⟨Z440,(R (R Z4902 u78 78) u124 124),Z440,Z440⟩,⟨Z1479,Z6146,Z1479,Z1479⟩,⟨Z2613,(R (R Z7167 u46 46) u111 111),Z2613,Z2613⟩,Z3642⟩,⟨⟨(R u79 Z732 79),Z5417,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u4 Z1828 4),(R Z6458 u95 95),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2898 120),(R (R Z7538 u64 64) u95 95),(R u120 Z2898 120),(R u120 Z2898 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u23 23),(R (R Z5723 u43 43) u107 107),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u120 Z2064 120),(R Z6745 u111 111),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3200,(R (R Z7847 u64 64) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4823 u78 78) u124 124),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1296,(R Z5861 u124 124),Z1296,Z1296⟩,⟨Z2415,(R (R Z6882 u64 64) u111 111),Z2415,Z2415⟩,Z3455⟩,⟨⟨(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z5148 u43 43) u106 106) u107 107),(R (R (R Z518 u15 15) u27 27) u43 43),(R (R (R Z518 u15 15) u27 27) u43 43)⟩,⟨(R u32 Z1611 32),(R Z6230 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2680,(R Z7349 u46 46),Z2680,Z2680⟩,Z3715⟩,⟨⟨(R Z780 u15 15),(R Z5549 u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u68 Z1864 68),Z6514,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2921 57),(R Z7666 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4598 u43 43) u107 107),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R (R Z5765 u106 106) u124 124),Z1103,Z1103⟩,⟨Z2138,(R Z6789 u46 46),Z2138,Z2138⟩,Z3237⟩,⟨⟨(R u4 Z335 4),(R Z4854 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1336,Z5998,Z1336,Z1336⟩,⟨Z2495,(R Z7023 u46 46),Z2495,Z2495⟩,Z3505⟩,⟨⟨(R u68 Z577 68),Z5177,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u65 Z1703 65),Z6302,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2731 53),(R Z7440 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3759⟩,⟨⟨Z885,Z5576,Z885,Z885⟩,⟨Z1924,(R Z6578 u95 95),Z1924,Z1924⟩,⟨(R u121 Z2943 121),(R (R Z7727 u46 46) u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4126⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4642,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,(R (R Z5794 u43 43) u107 107),Z1127,Z1127⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z6833,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3339⟩,⟨⟨(R u68 Z373 68),(R Z4876 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z6074,Z1394,Z1394⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7124 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R u79 Z637 79),(R Z5381 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1765,Z6358,Z1765,Z1765⟩,⟨(R u53 Z2762 53),Z7469,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩,⟨⟨(R (R Z942 u23 23) u27 27),(R Z5671 u106 106),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨Z1968,(R Z6650 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2981 121),(R (R Z7760 u30 30) u111 111),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R (R Z4278 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4494,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5708 u43 43) u106 106) u107 107),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2028 u111 111) u119 119),Z6716,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7819 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z225,(R Z4767 u78 78),Z225,Z225⟩,⟨(R u57 Z1253 57),(R Z5829 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2377,(R Z6859 u46 46),Z2377,Z2377⟩,Z3420⟩,⟨⟨Z459,(R (R Z5106 u43 43) u107 107),Z459,Z459⟩,⟨Z1498,Z6162,Z1498,Z1498⟩,⟨Z2635,Z7197,Z2635,Z2635⟩,Z3651⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5529 u124 124),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u4 Z1836 4),Z6474,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2903 120),(R (R Z7565 u64 64) u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4566 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z5742,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u120 Z2072 120),Z6752,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3205⟩,⟨⟨Z281,(R (R Z4839 u78 78) u106 106),Z281,Z281⟩,⟨(R Z1313 u30 30),(R Z5872 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2459,(R Z6916 u64 64),Z2459,Z2459⟩,Z3470⟩,⟨⟨Z546,(R (R Z5157 u43 43) u107 107),Z546,Z546⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z6250,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u120 Z2693 120),(R Z7373 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3729⟩,⟨⟨(R u1 Z814 1),(R (R Z5553 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1885 53),(R (R Z6534 u30 30) u95 95),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2929 57),(R Z7681 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4609 u43 43) u107 107) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1110,(R (R Z5771 u106 106) u124 124),Z1110,Z1110⟩,⟨(R Z2158 u46 46),Z6804,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z4859 u43 43) u78 78) u106 106) u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1340,(R Z6014 u46 46),Z1340,Z1340⟩,⟨Z2499,(R (R Z7035 u64 64) u111 111),Z2499,Z2499⟩,Z3531⟩,⟨⟨(R u68 Z586 68),Z5186,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1726,Z6318,Z1726,Z1726⟩,⟨(R u117 Z2738 117),(R Z7447 u30 30),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3763⟩,⟨⟨Z891,(R Z5653 u106 106),Z891,Z891⟩,⟨(R Z1949 u46 46),Z6602,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2947 57),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4682 u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R Z5799 u43 43) u107 107) u124 124),(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R Z2293 u107 107) u124 124),Z6837,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3353⟩,⟨⟨Z387,(R Z4881 u78 78),Z387,Z387⟩,⟨(R u32 Z1413 32),Z6094,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2576,(R Z7132 u30 30),Z2576,Z2576⟩,Z3596⟩,⟨⟨(R u79 Z641 79),(R (R Z5385 u43 43) u107 107),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1789 u43 43),Z6382,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7479 u46 46),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3806⟩,⟨⟨(R u91 Z958 91),(R (R Z5675 u43 43) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1973,Z6666,Z1973,Z1973⟩,⟨(R u57 Z3010 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4517 u43 43) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R (R Z5714 u106 106) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,Z6736,Z2032,Z2032⟩,⟨Z3158,(R (R Z7831 u64 64) u111 111),Z3158,Z3158⟩⟩,⟨⟨Z242,(R Z4793 u78 78),Z242,Z242⟩,⟨(R u121 Z1270 121),Z5837,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z6870 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3427⟩,⟨⟨(R Z487 u78 78),(R (R Z5129 u43 43) u107 107),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1535,Z6186,Z1535,Z1535⟩,⟨(R Z2660 u119 119),(R (R Z7256 u30 30) u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3677⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),(R (R Z5533 u43 43) u107 107),(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u68 Z1851 68),Z6486,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R Z7639 u46 46),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4582 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5753 u43 43) u106 106) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2083,Z6758,Z2083,Z2083⟩,Z3209⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R Z4844 u78 78),(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1326,Z5966,Z1326,Z1326⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6970 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3477⟩,⟨⟨(R u4 Z555 4),(R (R Z5163 u43 43) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u1 Z1663 1),Z6270,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2716 u124 124),(R Z7391 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3737⟩,⟨⟨(R u65 Z843 65),(R (R Z5558 u43 43) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1905 117),(R (R Z6553 u30 30) u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2933 121),(R Z7687 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R (R Z4015 u43 43) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4615 u43 43) u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1116,(R Z5781 u106 106),Z1116,Z1116⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u4 Z352 4),(R (R Z4867 u78 78) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1381 91),(R Z6028 u64 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2503 u111 111),(R Z7078 u46 46),(R Z2503 u111 111),(R Z2503 u111 111)⟩,Z3566⟩,⟨⟨(R u68 Z592 68),(R Z5353 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1736,(R Z6334 u46 46),Z1736,Z1736⟩,⟨(R u117 Z2748 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩,⟨⟨Z911,Z5661,Z911,Z911⟩,⟨Z1954,(R Z6618 u111 111),Z1954,Z1954⟩,⟨(R u57 Z2951 57),(R (R Z7744 u30 30) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4691,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R Z5804 u43 43) u107 107) u124 124),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z2318 u46 46),(R Z6841 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3373⟩,⟨⟨(R u65 Z415 65),(R (R Z4886 u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6106,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2600,(R (R Z7141 u46 46) u95 95),Z2600,Z2600⟩,Z3618⟩,⟨⟨Z653,Z5390,Z653,Z653⟩,⟨Z1814,Z6418,Z1814,Z1814⟩,⟨(R u117 Z2786 117),(R (R Z7487 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩,⟨⟨(R u4 Z978 4),Z5680,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6682,Z1977,Z1977⟩,⟨Z3061,(R (R Z7787 u46 46) u95 95),Z3061,Z3061⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4530,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1032 53),(R (R Z5718 u43 43) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2056 u56 56),Z6740,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7839 u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z250,(R (R Z4816 u78 78) u106 106),Z250,Z250⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5846,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6876,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3443⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z5137,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6210,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2668,(R Z7316 u46 46),Z2668,Z2668⟩,Z3696⟩,⟨⟨(R u32 Z772 32),Z5540,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1859 68),(R Z6498 u95 95),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2914 57),(R (R Z7651 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4592 u43 43) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R (R (R (R Z5758 u43 43) u106 106) u107 107) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z6762,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z322 79),(R (R (R Z4850 u43 43) u78 78) u107 107),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1330,Z5982,Z1330,Z1330⟩,⟨Z2491,(R (R Z7000 u30 30) u64 64),Z2491,Z2491⟩,Z3495⟩,⟨⟨(R u4 Z563 4),Z5167,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1692 65),Z6286,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2725 53),(R (R Z7396 u64 64) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3750⟩,⟨⟨Z871,Z5567,Z871,Z871⟩,⟨(R u117 Z1913 117),(R Z6562 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2938 121),(R (R Z7701 u46 46) u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4038 u78 78) u124 124)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4620 u43 43) u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R (R Z5789 u43 43) u107 107),Z1122,Z1122⟩,⟨Z2258,(R Z6825 u46 46),Z2258,Z2258⟩,Z3327⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4871 u43 43) u78 78) u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6046,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3581⟩,⟨⟨Z618,Z5362,Z618,Z618⟩,⟨Z1761,(R Z6346 u64 64),Z1761,Z1761⟩,⟨(R u53 Z2758 53),Z7462,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩,⟨⟨Z916,(R Z5666 u106 106),Z916,Z916⟩,⟨Z1963,Z6634,Z1963,Z1963⟩,⟨(R u57 Z2955 57),(R (R Z7755 u30 30) u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4258⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4722 u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R Z5809 u43 43) u107 107),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2328,(R (R Z6845 u30 30) u111 111),Z2328,Z2328⟩,Z3384⟩,⟨⟨(R u65 Z424 65),(R Z4893 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),Z6122,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2607,(R Z7151 u64 64),Z2607,Z2607⟩,Z3635⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5402,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1818,Z6442,Z1818,Z1818⟩,⟨(R u53 Z2817 53),(R Z7521 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩,⟨⟨(R u4 Z986 4),(R Z5690 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,(R Z6694 u46 46),Z1986,Z1986⟩,⟨(R Z3074 u64 64),(R (R (R Z7793 u46 46) u64 64) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4398⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27123 ok27123)
