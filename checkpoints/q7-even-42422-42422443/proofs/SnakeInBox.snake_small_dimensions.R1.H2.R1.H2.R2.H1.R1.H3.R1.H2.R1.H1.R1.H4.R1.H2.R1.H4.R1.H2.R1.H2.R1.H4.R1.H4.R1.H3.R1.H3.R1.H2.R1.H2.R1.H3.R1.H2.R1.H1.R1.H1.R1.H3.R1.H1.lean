import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s31724 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227993) (lf 90117) (lf 90117)) (node (lf 8191075032088930599054) (lf 12080037940) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5436416071) (lf 140752723771472) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 936852087592583204) (lf 1941707) (lf 1941707))) (node (node (lf 7379454317793767374980) (lf 981871589245796382) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 139651667968076) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 855771899660337166) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 958547) (lf 972881985465417784) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1144016568994218042) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 1022405086275698708) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788950) (lf 936853186030469140) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832141422) (lf 999917878491414608) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738740763) (lf 9298140884738121613342) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 124809469263908) (lf 12685107381) (lf 12685107381)) (node (lf 1144036915530023070) (lf 846777895350632474) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3490079))) (node (node (node (lf 1597575) (lf 3375461) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 6493893502061884063756) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 140750106181670) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 119855827861548) (lf 1155085) (lf 1155085)) (node (lf 3959791659) (lf 138553095848026) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125297806) (lf 846777894545326094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023603) (lf 140749837140024) (lf 2023603) (lf 2023603))) (node (node (lf 10182836929063844724740) (lf 1035945571099918422) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 1022407285433204758) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 720658409925640214) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099197104318)) (node (node (lf 102815008776331) (lf 112155286749228) (lf 102815008776331) (lf 102815008776331)) (node (lf 21475295264) (lf 1022431476434206768) (lf 21475295264) (lf 21475295264)) (node (lf 1859747) (lf 999889287967440928) (lf 1859747) (lf 1859747)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 810740302977712260) (lf 981902372551442486) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14698504331) (lf 828739303424589836) (lf 14698504331) (lf 14698504331)) (node (lf 2089199) (lf 8560118009296671146032) (lf 2089199) (lf 2089199))) (node (node (lf 113810124972175) (lf 1135002772669693998) (lf 113810124972175) (lf 113810124972175)) (node (lf 11142049619144025096206) (lf 1022413881831981068) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 941365585509941392) (lf 882783598464761870) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16443547829) (lf 127558248530024) (lf 16443547829) (lf 16443547829))) (node (node (lf 84022336846697872777953286) (lf 1135033558995271782) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512781245968695318) (lf 1022424877887946778) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191374922) (lf 103364160094230) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227913)) (node (node (lf 87971266199692) (lf 981902372551442476) (lf 87971266199692) (lf 87971266199692)) (node (lf 11953940561512800755716) (lf 140752723574840) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 104466222415904) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 598041) (lf 3359103) (lf 598041) (lf 598041)) (node (lf 127004935774371) (lf 117660227125306) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724033677) (lf 7674512145478718750734) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906709681) (lf 999917876343930928) (lf 15906709681) (lf 15906709681))) (node (node (lf 2214731789) (lf 125353386082358) (lf 2214731789) (lf 2214731789)) (node (lf 131403384938639) (lf 1022408384407977998) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564352149) (lf 6789077440436839301140) (lf 14564352149) (lf 14564352149)) (node (lf 2072827) (lf 140751985426520) (lf 2072827) (lf 2072827))) (node (node (lf 3825410069) (lf 98966650126366) (lf 3825410069) (lf 3825410069)) (node (lf 1414197357163462682) (lf 1022431475360464928) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 68725718605901) (lf 1153030366324899862) (lf 68725718605901) (lf 68725718605901)) (lf 3227925)) (node (node (lf 88521357582479) (lf 102266258800686) (lf 88521357582479) (lf 88521357582479)) (node (lf 98531217785703672605851654) (lf 1022431477776384068) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241449) (lf 936836689597956128) (lf 15638241449) (lf 15638241449)) (lf 3457357)))) (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 8191210140077751713934) (lf 9371783757939645825076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5973286981) (lf 140751984681048) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 122056797290532) (lf 1958091) (lf 1958091))) (node (node (lf 1812062219) (lf 10604290078) (lf 1812062219) (lf 1812062219)) (node (lf 12416524455) (lf 9298140911126400680014) (lf 12416524455) (lf 12416524455)) (node (lf 122609573945543) (lf 1153009475066789902) (lf 122609573945543) (lf 122609573945543)) (node (lf 974899) (lf 7674728341350577111096) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 13691297868) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 1022418280415428628) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1153035863748902932) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884832141422) (lf 140752388227152) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10404369013426501148690) (lf 138549069316126) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 138551150198964) (lf 1022418281623388198) (lf 138551150198964) (lf 138551150198964)) (node (lf 6241787937) (lf 140750106083354) (lf 6241787937) (lf 6241787937)) (lf 3162407))) (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 126455917625396) (lf 12013854883) (lf 12013854883)) (node (lf 5302231115) (lf 999881590043754508) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 140750240399398) (lf 1941709) (lf 1941709))) (node (node (lf 9887797121270329483268) (lf 1105964) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11745452195) (lf 138553766936676) (lf 11745452195) (lf 11745452195)) (node (lf 5436465229) (lf 8560117990604973473806) (lf 5436465229) (lf 5436465229)) (node (lf 1859795) (lf 936856487249707076) (lf 1859795) (lf 1859795))) (node (node (lf 12147925139) (lf 14630821978) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447573) (lf 124807187447830) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 6789149499130388987926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162371)) (node (node (lf 8043618172539877081226) (lf 12482723884) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 97322144410151951708749891) (lf 1044959919931719728) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 1153012774809681952) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473717))) (node (node (node (lf 581639) (lf 3539315) (lf 581639) (lf 581639)) (node (lf 1026919682362613892) (lf 1135026961187029046) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 51132727140421) (lf 103363489005580) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 122058408591408) (lf 16040911055) (lf 16040911055))) (node (node (lf 113811198697611) (lf 927840488345157684) (lf 113811198697611) (lf 113811198697611)) (node (lf 97318524510375) (lf 1022424876948422668) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107586627) (lf 1153030365788028942) (lf 6107586627) (lf 6107586627)) (node (lf 8523800663) (lf 140750643249220) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 17046741118) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 124809469181978) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 972881983183716374) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178765)) (node (node (lf 103364831641740) (lf 14630469676) (lf 103364831641740) (lf 103364831641740)) (node (lf 15369543875) (lf 15235252316) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 891817190561988640) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522881))) (node (node (node (lf 1384583) (lf 3473791) (lf 1384583) (lf 1384583)) (node (lf 1035920284480454790) (lf 125356808634426) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 936861435992506508) (lf 6789077437138304417806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248886993) (lf 1044957171152650288) (lf 17248886993) (lf 17248886993))) (node (node (lf 5436088337) (lf 442375) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 124807321600014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16443285653) (lf 855771900062990356) (lf 16443285653) (lf 16443285653)) (node (lf 2072701) (lf 140753059168360) (lf 2072701) (lf 2072701))) (node (node (lf 5973155865) (lf 10603642910) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1044959918857977888) (lf 105016045559987) (lf 105016045559987)) (node (lf 140202699612375) (lf 1153040261929697302) (lf 140202699612375) (lf 140202699612375)) (lf 3162391)) (node (node (lf 122606352326799) (lf 113261375242286) (lf 122606352326799) (lf 122606352326799)) (node (lf 127007486189767) (lf 1044959921273897028) (lf 127007486189767) (lf 127007486189767)) (node (lf 893003) (lf 1153040262600785952) (lf 893003) (lf 893003)) (lf 3440975)))) (node (node (node (node (lf 548883) (lf 3539291) (lf 548883) (lf 548883)) (node (lf 270361) (lf 9298077846437966217268) (lf 270361) (lf 270361)) (node (lf 7047159881) (lf 17180680284) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6789194543922755797030) (lf 2056363) (lf 2056363))) (node (node (lf 11476770955) (lf 1144001175831429150) (lf 11476770955) (lf 11476770955)) (node (lf 15637749925) (lf 119861129461846) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 6789149494732342476814) (lf 113813078204559) (lf 113813078204559)) (node (lf 111830139851395718072385586) (lf 1153030368606601272) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 981897977524863054) (lf 10403111059) (lf 10403111059)) (node (lf 837768498751226002) (lf 1022431474555158548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415303) (lf 6789095455934860443670) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358887647) (lf 140752388292696) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12550660251) (lf 11677319212) (lf 12550660251) (lf 12550660251)) (node (lf 140200551768223) (lf 1022431475763118118) (lf 140200551768223) (lf 140200551768223)) (node (lf 193520221159456) (lf 122058542628890) (lf 193520221159456) (lf 193520221159456)) (lf 3309863))) (node (node (node (lf 106501) (lf 3260777) (lf 106501) (lf 106501)) (node (lf 29140078338083) (lf 12482723894) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893214411) (lf 7674584201973245181964) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 999917875672842278) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 810743599498428462) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550758539) (lf 139654889193596) (lf 12550758539) (lf 12550758539)) (node (lf 5436448785) (lf 122058408312846) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 122059079778374) (lf 2007157) (lf 2007157))) (node (node (lf 1253525) (lf 1035953267681312868) (lf 1253525) (lf 1253525)) (node (lf 9002857885867424759972) (lf 1022435872735952918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1153018271696814102) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 10403094669) (lf 981896874993221676) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 140754334122032) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 999895885037305888) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473719))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 30239724199971) (lf 15435874358) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132458639373) (lf 999906878811570188) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 972881984928546864) (lf 16040714415) (lf 16040714415))) (node (node (lf 7600842263877932630150) (lf 12080021511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 124803965747212) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728707) (lf 999917874062229518) (lf 1728707) (lf 1728707)) (node (lf 7986667575) (lf 122059079794758) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664902) (lf 963857187447603230) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716906541208) (lf 1022407286104293408) (lf 101716906541208) (lf 101716906541208)) (node (lf 120410684874907) (lf 140750240268310) (lf 120410684874907) (lf 120410684874907)) (lf 3326221)) (node (node (lf 18144022421519) (lf 16912449580) (lf 18144022421519) (lf 18144022421519)) (node (lf 15369609413) (lf 124807724646468) (lf 15369609413) (lf 15369609413)) (node (lf 13282128667113555558440) (lf 122058542678048) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973))) (node (node (node (lf 1384581) (lf 1105925) (lf 1384581) (lf 1384581)) (node (lf 2751782949) (lf 8043708269816829296716) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027648652) (lf 675618015605342222) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153052362330144976) (lf 936852088934760504) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 11879456911) (lf 927843786880041018) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 1022431474152505358) (lf 1450033) (lf 1450033)) (node (lf 1098997070428668052) (lf 999890386673778708) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1711436586065756252) (lf 999913479773749318) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 14563877015) (lf 8043699237328807100446) (lf 14563877015) (lf 14563877015)) (node (lf 103916399583387) (lf 1022413883442593828) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699612319) (lf 140752387751958) (lf 140202699612319) (lf 140202699612319)) (lf 3293463)) (node (node (lf 105014032031887) (lf 125356003328046) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023109831) (lf 124807858061382) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 6789149506826970382372) (lf 909355) (lf 909355)) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 88521290481808) (lf 8486430114392524308532) (lf 88521290481808) (lf 88521290481808)) (node (lf 15638012103) (lf 17181728990) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 999900283486535718) (lf 8389501029) (lf 8389501029))) (node (node (lf 13624270987) (lf 102263641554988) (lf 13624270987) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 139652339056726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131406606491791) (lf 1153012773601722382) (lf 131406606491791) (lf 131406606491791)) (node (lf 2007219) (lf 999917876880801848) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 13825531982) (lf 14161240211) (lf 14161240211)) (node (lf 11363716797751741530148) (lf 140752723279892) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631447) (lf 6789122477532624715798) (lf 122609976631447) (lf 122609976631447)) (lf 140204310257855)) (node (node (lf 12550627467) (lf 981883680853491756) (lf 12550627467) (lf 12550627467)) (node (lf 1144019321196232862) (lf 1044959919260631078) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811075) (lf 6493992592248802672672) (lf 811075) (lf 811075)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 88255274414891845003001860) (lf 1135019264605519926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893198019) (lf 846777894411108364) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 846777896827027504) (lf 8523735119) (lf 8523735119))) (node (node (lf 81605370651179753903570950) (lf 1026916381612605486) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11068532859376786292772) (lf 1022401787203895308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 122058542530574) (lf 14027448521) (lf 14027448521)) (node (lf 16980549861) (lf 122060287737944) (lf 16980549861) (lf 16980549861))) (node (node (lf 30238650343447) (lf 1135032459483644004) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 140752723296278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384969) (lf 999900282412793878) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 12684894357) (lf 1144026463994478636) (lf 12684894357) (lf 12684894357)) (node (lf 42336097181763) (lf 1022431476971077688) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731273252903) (lf 828750298540867616) (lf 57731273252903) (lf 57731273252903)) (lf 3440955))) (node (node (node (lf 598023) (lf 3441021) (lf 598023) (lf 598023)) (node (lf 88859811084653856798556166) (lf 112162668904506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 140746884349964) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248936145) (lf 999906881227489328) (lf 17248936145) (lf 17248936145))) (node (node (lf 1140973581) (lf 112159246352438) (lf 1140973581) (lf 1140973581)) (node (lf 105015105904807) (lf 1022398488803180558) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 1044957168870948878) (lf 14430134419) (lf 14430134419)) (node (lf 1024123) (lf 122059750883408) (lf 1024123) (lf 1024123))) (node (node (lf 2214797335) (lf 810734797969588254) (lf 2214797335) (lf 2214797335)) (node (lf 12416516248) (lf 124807187529760) (lf 12416516248) (lf 12416516248)) (node (lf 1126020317460381850) (lf 1153029266813255702) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260687)) (node (node (lf 88521357615255) (lf 98967723868206) (lf 88521357615255) (lf 88521357615255)) (node (lf 56630151028807) (lf 15235530942) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638257893) (lf 882793494069411872) (lf 15638257893) (lf 15638257893)) (lf 3211591))) (node (node (node (lf 1646737) (lf 810734803405406238) (lf 1646737) (lf 1646737)) (node (lf 3288670245) (lf 9371927886321861476428) (lf 3288670245) (lf 3288670245)) (node (lf 43435743043599) (lf 855768601125404686) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153052362061512880) (lf 140750106329144) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 14026940557) (lf 12483338298) (lf 14026940557) (lf 14026940557)) (node (lf 11879702697) (lf 1044959917650018318) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 999900282278576148) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606975724) (lf 122059078991942) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416458905) (lf 8043744273325080887326) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 1022425978070679588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699514015) (lf 999887088541499418) (lf 140202699514015) (lf 140202699514015)) (lf 3244315)) (node (node (lf 122606218043535) (lf 918833285130797108) (lf 122606218043535) (lf 122606218043535)) (node (lf 8486466157489772093574) (lf 1022435876628267088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 1153018272636338212) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473751))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 155653) (lf 155653)) (node (lf 8191210140627843104918) (lf 1135006070465806388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5973286983) (lf 124809066020952) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 122058408493092) (lf 1941675) (lf 1941675))) (node (node (lf 1138699) (lf 1026907585519583262) (lf 1138699) (lf 1138699)) (node (lf 7046897705) (lf 9372081008709192351820) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 7674566188674247294990) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 958515) (lf 104465953423416) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 927853682484691020) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1022407285298987028) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419007622332438) (lf 104463537504276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1720444884832141422) (lf 1153040265822011472) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 50031738707979) (lf 8486529181489698734110) (lf 50031738707979) (lf 50031738707979)) (node (lf 139100906021045) (lf 1044959919126413348) (lf 139100906021045) (lf 139100906021045)) (node (lf 1144036915261587614) (lf 855785094605373466) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3227941))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 9371927873127721943092) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 7674485122781442850828) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 936853187238428710) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887652990688889487364) (lf 126452897726508) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3020251147) (lf 139652607492186) (lf 3020251147) (lf 3020251147)) (node (lf 8781650092566125265038) (lf 855785093800067086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056419) (lf 1044957171689521208) (lf 2056419) (lf 2056419))) (node (node (lf 1243022085866012676) (lf 14362402902) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 103915996995749) (lf 1022408384944848918) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804116066455) (lf 999887088273063958) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 120409073901723) (lf 442412) (lf 120409073901723) (lf 120409073901723)) (node (lf 21475229728) (lf 1022435874480783408) (lf 21475229728) (lf 21475229728)) (node (lf 1876069) (lf 6789149504627947126816) (lf 1876069) (lf 1876069)) (lf 3522863))) (node (node (node (lf 122887) (lf 3359091) (lf 122887) (lf 122887)) (node (lf 1026913085091496068) (lf 14362001462) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8043708269824413548682) (lf 1153022669072302092) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958095) (lf 1153022671488221232) (lf 1958095) (lf 1958095))) (node (node (lf 113811198713999) (lf 98965106638900) (lf 113811198713999) (lf 113811198713999)) (node (lf 11142328842871013457958) (lf 1022418279878557708) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1728595) (lf 999906878945787918) (lf 1728595) (lf 1728595)) (node (lf 2007221) (lf 17181687996) (lf 2007221) (lf 2007221))) (node (node (lf 84023517438318590189256710) (lf 16912523388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104703966975552176150) (lf 1022425977399590938) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12765696388745191374874) (lf 122058408378390) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3260681)) (node (node (lf 103364831690900) (lf 1026938369496236076) (lf 103364831690900) (lf 103364831690900)) (node (lf 13490495683) (lf 124807724630084) (lf 13490495683) (lf 13490495683)) (node (lf 135805189808295) (lf 936852087324147744) (lf 135805189808295) (lf 135805189808295)) (lf 3375425))) (node (node (node (lf 79791760605869320014184452) (lf 3383707) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323533) (lf 666610816350584846) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248919761) (lf 1153040263674527792) (lf 17248919761) (lf 17248919761))) (node (node (lf 3288473613) (lf 126452763508790) (lf 3288473613) (lf 3288473613)) (node (lf 131404458745999) (lf 1022413881966198798) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443449541) (lf 855766402504769556) (lf 16443449541) (lf 16443449541)) (node (lf 2089211) (lf 14899724380) (lf 2089211) (lf 2089211))) (node (node (lf 5972893717) (lf 837756396002263070) (lf 5972893717) (lf 5972893717)) (node (lf 1414197357163397146) (lf 1022435873407041568) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 8389369933) (lf 936831192039817238) (lf 8389369933) (lf 8389369933)) (lf 3277077)) (node (node (lf 105014166282391) (lf 8043699246124900122670) (lf 105014166282391) (lf 105014166282391)) (node (lf 98531217821732469624815622) (lf 1022435875822960708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 999913477223612448) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490125)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 8043699249423435006004) (lf 1318945) (lf 1318945)) (node (lf 7047028805) (lf 140752723837016) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1044925280483508260) (lf 1958059) (lf 1958059))) (node (node (lf 2885902347) (lf 10603446279) (lf 2885902347) (lf 2885902347)) (node (lf 15637749927) (lf 125358150811726) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 738668410388643854) (lf 114912858267791) (lf 114912858267791)) (node (lf 811091) (lf 882806688208945208) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 124807187431444) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1153040261795479572) (lf 122610110881991) (lf 122610110881991)) (node (lf 141304358953199) (lf 1153049061915164752) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10404369013426501148682) (lf 139648580960286) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105015911243935) (lf 124807321796646) (lf 105015911243935) (lf 105015911243935)) (node (lf 5973352481) (lf 936853186433122330) (lf 5973352481) (lf 5973352481)) (lf 3211559))) (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 138550545711156) (lf 12013887651) (lf 12013887651)) (node (lf 6107537483) (lf 1153003977374351372) (lf 6107537483) (lf 6107537483)) (node (lf 16980484325) (lf 999906880556400678) (lf 16980484325) (lf 16980484325))) (node (node (lf 13758472331) (lf 138547525812268) (lf 13758472331) (lf 13758472331)) (node (lf 12550791339) (lf 139653278580836) (lf 12550791339) (lf 12550791339)) (node (lf 5436465225) (lf 1153022669206519822) (lf 5436465225) (lf 5436465225)) (node (lf 1859763) (lf 107764756742212) (lf 1859763) (lf 1859763))) (node (node (lf 1220755) (lf 14630838362) (lf 1220755) (lf 1220755)) (node (lf 101716973625493) (lf 1022424877619511318) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 999890386807996438) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 10805797013) (lf 1135009369000722476) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 140749300326448) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 6789194540624220913696) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522869))) (node (node (node (lf 1171591) (lf 3252619) (lf 1171591) (lf 1171591)) (node (lf 1368103) (lf 1035953265466703926) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 122058408296460) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 140750106263600) (lf 16040911023) (lf 16040911023))) (node (node (lf 113811198828687) (lf 963869285364187188) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015240155307) (lf 1022425976460066828) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107586579) (lf 936826793993306126) (lf 6107586579) (lf 6107586579)) (node (lf 8523800631) (lf 936857586895552582) (lf 8523800631) (lf 8523800631))) (node (node (lf 711652314142883974) (lf 17046757502) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825655849) (lf 1044959918455324698) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 104463671722006) (lf 122610245066955) (lf 122610245066955)) (lf 3195149)) (node (node (lf 1302559) (lf 1135026961187029036) (lf 1302559) (lf 1302559)) (node (lf 13758963909) (lf 15235530940) (lf 13758963909) (lf 13758963909)) (node (lf 9076870067985174806694) (lf 936853186835775520) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3547567))) (node (node (node (lf 1646727) (lf 3506559) (lf 1646727) (lf 1646727)) (node (lf 1035923583082487942) (lf 126456320278586) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8707800064226900869260) (lf 855766402102116366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248886961) (lf 140752387964976) (lf 17248886961) (lf 17248886961))) (node (node (lf 5436219409) (lf 1105974) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 1022424877082640398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 134154915823812) (lf 7305631310497920057364) (lf 134154915823812) (lf 134154915823812)) (node (lf 68727329366109) (lf 1153035866970128452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893333) (lf 1134993975837900830) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559979) (lf 140752723378208) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245099679) (lf 122055857766422) (lf 122610245099679) (lf 122610245099679)) (lf 3211543)) (node (node (lf 122608365609119) (lf 117659421818926) (lf 122608365609119) (lf 122608365609119)) (node (lf 118211393151171) (lf 140752723673156) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 122056528855072) (lf 892971) (lf 892971)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270353) (lf 9371864822732938641460) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 17181728860) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 8560081975002093977638) (lf 1663147) (lf 1663147))) (node (node (lf 13624254603) (lf 95666571690028) (lf 13624254603) (lf 13624254603)) (node (lf 12416589993) (lf 125358687682646) (lf 12416589993) (lf 12416589993)) (node (lf 122609439694991) (lf 7305658328797149446158) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023669) (lf 936849883737489464) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 1026933973798649934) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 124804502618132) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 855768601662275606) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887615) (lf 127558247841884) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14698143899) (lf 918833285130780716) (lf 14698143899) (lf 14698143899)) (node (lf 105015844126878) (lf 1022435873809694758) (lf 105015844126878) (lf 105015844126878)) (node (lf 193519952724000) (lf 140750240301082) (lf 193519952724000) (lf 193519952724000)) (lf 3326247))) (node (node (node (lf 172037) (lf 3309929) (lf 172037) (lf 172037)) (node (lf 55528894341157) (lf 1144016568389681206) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 738667310877016076) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 122056931508262) (lf 8523735143) (lf 8523735143))) (node (node (lf 43432789794827) (lf 95666571755566) (lf 43432789794827) (lf 43432789794827)) (node (lf 837765199679471754) (lf 1022395190134030348) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 140750105985038) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 140750777450566) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 15301910628) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759956) (lf 124804636835862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 846777895082197014) (lf 5973401673) (lf 5973401673)) (lf 3449251)) (node (node (lf 12684845205) (lf 1035940071326973996) (lf 12684845205) (lf 12684845205)) (node (lf 14161633475) (lf 124807187726392) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1153018272367902752) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881))) (node (node (node (lf 139271) (lf 3375485) (lf 139271) (lf 139271)) (node (lf 56628540137507) (lf 1135033558256894006) (lf 56628540137507) (lf 56628540137507)) (node (lf 59929625468941) (lf 1153029266142167052) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248936169) (lf 104465416552496) (lf 17248936169) (lf 17248936169))) (node (node (lf 7600842271574581174406) (lf 12080701492) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 124809469067276) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728659) (lf 1153040261392826382) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 140750777466950) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 10603560990) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12416614568) (lf 1022408385615937568) (lf 12416614568) (lf 12416614568)) (node (lf 1126021967331868874) (lf 7674728322658879438870) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162383)) (node (node (lf 17044242358287) (lf 17046683692) (lf 17044242358287) (lf 17044242358287)) (node (lf 8412634141899923931268) (lf 124807858864198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 1044939577892864032) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260741))) (node (node (node (lf 1646725) (lf 138547525812229) (lf 1646725) (lf 1646725)) (node (lf 3288670247) (lf 113263388508236) (lf 3288670247) (lf 3288670247)) (node (lf 1695823) (lf 999881590177972238) (lf 1695823) (lf 1695823)) (node (lf 1153052362330144944) (lf 103366441795640) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 14026940559) (lf 981886982408585274) (lf 14026940559) (lf 14026940559)) (node (lf 3288719405) (lf 1022435872199081998) (lf 3288719405) (lf 3288719405)) (node (lf 134154513055892) (lf 1153018271562596372) (lf 134154513055892) (lf 134154513055892)) (node (lf 1711436586065690716) (lf 1153035867104346182) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10805780629) (lf 112160789856286) (lf 10805780629) (lf 10805780629)) (node (lf 105015911276715) (lf 1022418281489170468) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202699579599) (lf 6789122479731647971354) (lf 140202699579599) (lf 140202699579599)) (lf 3326231)) (node (node (lf 122606218076303) (lf 138550143057966) (lf 122606218076303) (lf 122606218076303)) (node (lf 7896134315035445444742) (lf 124809469542470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811083) (lf 8560036937906308562980) (lf 811083) (lf 811083)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 1335331) (lf 113261777895476) (lf 1335331) (lf 1335331)) (node (lf 14027399365) (lf 17181925598) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 8560118003799113007142) (lf 7315693645) (lf 7315693645))) (node (node (lf 11476885643) (lf 112159246352428) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 8486529214475047567450) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 855780695753490446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056439) (lf 1153040264211398712) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1135020364855738446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 140754333892628) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 855771900197208086) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099734106334)) (node (node (lf 14698111115) (lf 12080021548) (lf 14698111115) (lf 14698111115)) (node (lf 139650795946142) (lf 1022418282294476848) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876195) (lf 6789140497428692369440) (lf 1876195) (lf 1876195)) (lf 3522861))) (node (node (node (lf 1220741) (lf 3457387) (lf 1220741) (lf 1220741)) (node (lf 99517145063587) (lf 963883575726948406) (lf 99517145063587) (lf 99517145063587)) (node (lf 14698537163) (lf 855785093665849356) (lf 14698537163) (lf 14698537163)) (node (lf 8523735087) (lf 855785096081768496) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370723237347941498886) (lf 1035923580867362862) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11068532859376786292748) (lf 1022405085738827788) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027448465) (lf 1044939576684904462) (lf 14027448465) (lf 14027448465)) (node (lf 2072821) (lf 140751985410136) (lf 2072821) (lf 2072821))) (node (node (lf 47830836387863) (lf 1144039658134208517) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796951) (lf 140754333909014) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 8560117995003019984918) (lf 14564384921) (lf 14564384921)) (lf 3383707)) (node (node (lf 12684894349) (lf 981897974504865836) (lf 12684894349) (lf 12684894349)) (node (lf 11953832472922519257092) (lf 124806918537272) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798918) (lf 999900283083882528) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473723))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 88859811120682653817520134) (lf 9371864826031473524794) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 140752387670028) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040730801) (lf 1153029268558086192) (lf 16040730801) (lf 16040730801))) (node (node (lf 2214731791) (lf 113258757996598) (lf 2214731791) (lf 2214731791)) (node (lf 96218744414351) (lf 1022399588314824718) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569923) (lf 140752387686414) (lf 14698569923) (lf 14698569923)) (node (lf 1040507) (lf 140751448555600) (lf 1040507) (lf 1040507))) (node (node (lf 3825410071) (lf 6862999530218191224862) (lf 3825410071) (lf 3825410071)) (node (lf 101716906541208) (lf 124807321747488) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224371956382669815962) (lf 7674737329858134196246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293455)) (node (node (lf 88521357615247) (lf 918829986595913774) (lf 88521357615247) (lf 88521357615247)) (node (lf 56630151012419) (lf 127558584090728) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257865) (lf 891800693324169248) (lf 15638257865) (lf 15638257865)) (lf 3227975))) (node (node (node (lf 1384601) (lf 837756401169678366) (lf 1384601) (lf 1384601)) (node (lf 3825541157) (lf 125358016593996) (lf 3825541157) (lf 3825541157)) (node (lf 61028197523471) (lf 1153006176531857422) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153051262549885104) (lf 882809992917844024) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 11879587985) (lf 12482723847) (lf 11879587985) (lf 11879587985)) (node (lf 11879702673) (lf 140752723230734) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 1153022669609173012) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606975676) (lf 140750776664134) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563942553) (lf 117658348077086) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 1022431475628900388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1144036915530088654) (lf 1153009475872096282) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3277083)) (node (node (lf 122608365592727) (lf 927840484519755828) (lf 122608365592727) (lf 122608365592727)) (node (lf 8486466157489704943750) (lf 124808529150032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 855785095276462116) (lf 1958125) (lf 1958125)) (lf 3490135))))) (node (node (node (node (node (lf 90119) (lf 3342681) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 1144013269854765108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7047028807) (lf 124809469689944) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 140750106165284) (lf 1958115) (lf 1958115))) (node (node (lf 1006739467) (lf 1035914784774340638) (lf 1006739467) (lf 1006739467)) (node (lf 11342766245) (lf 117661569302606) (lf 11342766245) (lf 11342766245)) (node (lf 122609573945547) (lf 720654011879129102) (lf 122609573945547) (lf 122609573945547)) (node (lf 974947) (lf 122058542874680) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 963882479503720524) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1022408384810631188) (lf 3959873587) (lf 3959873587)) (node (lf 122610110882003) (lf 122058542579732) (lf 122610110882003) (lf 122610110882003)) (node (lf 210015244730486) (lf 122059750080592) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 10404224882845061103626) (lf 125354929586206) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16980091067) (lf 140752723410980) (lf 16980091067) (lf 16980091067)) (node (lf 6241853521) (lf 828747000005984282) (lf 6241853521) (lf 6241853521)) (lf 3260709))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1152999579327774732) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 104464745463846) (lf 1941733) (lf 1941733))) (node (node (lf 9887797105876965343236) (lf 1089580) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959808043) (lf 9372081016405773746266) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092016033906830) (lf 828740402936217614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056403) (lf 140752388030520) (lf 2056403) (lf 2056403))) (node (node (lf 1243022086067363844) (lf 1135024762902249558) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 103915996995733) (lf 1022413882503069718) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571270) (lf 1153009475603660822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249067261)) (node (node (lf 120409073868947) (lf 963872580610506796) (lf 120409073868947) (lf 120409073868947)) (node (lf 1597507) (lf 124806381666352) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 855775199403229216) (lf 57731139018789) (lf 57731139018789)) (lf 3375413))) (node (node (node (lf 188423) (lf 3391859) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 1135024762163740726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 882808890453426188) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 104466222546992) (lf 1958063) (lf 1958063))) (node (node (lf 96217938911371) (lf 837768495797583924) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328842871013457934) (lf 124807187365900) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6107619411) (lf 1153029266276384782) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 140753059151976) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546404981246148614) (lf 16912449543) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512780695877238806) (lf 1022431474957811738) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388745191309338) (lf 140750106050582) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293449)) (node (node (lf 103364831690892) (lf 1035945568885194796) (lf 103364831690892) (lf 103364831690892)) (node (lf 13758931139) (lf 124807858847814) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 122058408460320) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408193))) (node (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 783718705347707014) (lf 9298140900131284402234) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130305886822541) (lf 1153002877996924942) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248919729) (lf 122057602596912) (lf 17248919729) (lf 17248919729))) (node (node (lf 5435957261) (lf 126452897726518) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 1022418280012775438) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564237461) (lf 1153003977911222292) (lf 14564237461) (lf 14564237461)) (node (lf 2056411) (lf 17181425756) (lf 2056411) (lf 2056411))) (node (node (lf 3825475609) (lf 963857187447685150) (lf 3825475609) (lf 3825475609)) (node (lf 11585104749883086422042) (lf 124805307924512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1567320846287716428) (lf 999913476552523798) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3293461)) (node (node (lf 122606352326807) (lf 112161863598126) (lf 122606352326807) (lf 122606352326807)) (node (lf 98531217821735768226848774) (lf 124807723843652) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909421) (lf 1153035864554209312) (lf 909421) (lf 909421)) (lf 3359055)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 2214846489) (lf 8412634130898297126964) (lf 2214846489) (lf 2214846489)) (node (lf 5973352521) (lf 15235530844) (lf 5973352521) (lf 5973352521)) (node (lf 1859787) (lf 140748494962724) (lf 1859787) (lf 1859787))) (node (node (lf 9597722763) (lf 10604306462) (lf 9597722763) (lf 9597722763)) (node (lf 11879653541) (lf 138552290541646) (lf 11879653541) (lf 11879653541)) (node (lf 122609573945487) (lf 999889286759481358) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 999906881764360248) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1135019265344110668) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1022424877485293588) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 140747421220884) (lf 135804653084887) (lf 135804653084887)) (node (lf 141304358953183) (lf 122060286951512) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10671579283) (lf 918829986595848236) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866543) (lf 1022424878693253158) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520221225040) (lf 972881983452151834) (lf 193520221225040) (lf 193520221225040)) (lf 3227943))) (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 139650057355316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214723) (lf 6493974566855176880140) (lf 5302214723) (lf 5302214723)) (node (lf 15906676941) (lf 1153030367398641702) (lf 15906676941) (lf 15906676941))) (node (node (lf 918813498284261508) (lf 139646432804869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745452171) (lf 138553901154406) (lf 11745452171) (lf 11745452171)) (node (lf 5436465169) (lf 104466222268430) (lf 5436465169) (lf 5436465169)) (node (lf 1728691) (lf 122058945560644) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 1135026961925505114) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 1022425977131155478) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061472918) (lf 1153012774138593302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227907)) (node (node (lf 10805797005) (lf 1144016568389681196) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 140752723509296) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132933) (lf 855780696961450016) (lf 130307766132933) (lf 130307766132933)) (lf 3359031))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 15301640246) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140365) (lf 140750105968652) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718415) (lf 891817191635730480) (lf 17114718415) (lf 17114718415))) (node (node (lf 6420178585566483398790) (lf 981883683873701940) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 97318524510351) (lf 1022431474018287628) (lf 97318524510351) (lf 97318524510351)) (node (lf 1761491) (lf 999913476015652878) (lf 1761491) (lf 1761491)) (node (lf 7986798679) (lf 972886383914582086) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 1144052852877934716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655833) (lf 140752723329050) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 122058542596118) (lf 122610245066907) (lf 122610245066907)) (lf 3244301)) (node (node (lf 18144022454295) (lf 15301640236) (lf 18144022454295) (lf 18144022454295)) (node (lf 125907840344261) (lf 127558584074344) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 972881983854805024) (lf 1908841) (lf 1908841)) (lf 3424579))) (node (node (node (lf 1187973) (lf 3539327) (lf 1187973) (lf 1187973)) (node (lf 1035923583015338118) (lf 138550948364346) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062963875027697804) (lf 7305586271203111387150) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15638077617) (lf 1153049059767681072) (lf 15638077617) (lf 15638077617))) (node (node (lf 9731956877) (lf 138547525812278) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 1022425976594284558) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 118761350267028) (lf 7674566191972782178324) (lf 118761350267028) (lf 118761350267028)) (node (lf 14020088513050675347548) (lf 140750642446404) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10805780631) (lf 1144001175226859550) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 140754333990944) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 140747555438614) (lf 140202699612367) (lf 140202699612367)) (lf 3227927)) (node (node (lf 105014032031895) (lf 119858445107246) (lf 105014032031895) (lf 105014032031895)) (node (lf 127007486173379) (lf 1022431477910601798) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 140748226527264) (lf 909411) (lf 909411)) (lf 3490127)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 10805829785) (lf 8043708256622689763380) (lf 10805829785) (lf 10805829785)) (node (lf 14027399367) (lf 127558584352872) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 1153018272770555942) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10403045515) (lf 98965106622508) (lf 10403045515) (lf 10403045515)) (node (lf 15637815465) (lf 126458199326806) (lf 15637815465) (lf 15637815465)) (node (lf 122609439662223) (lf 7674593210272011567118) (lf 122609439662223) (lf 122609439662223)) (node (lf 2007267) (lf 999913478834225208) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1035941173053407310) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 124809469132820) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 999883789738131478) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358756543) (lf 17181687900) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12550627475) (lf 927840484519739436) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044462) (lf 124805710577702) (lf 139650796044462) (lf 139650796044462)) (node (lf 827491) (lf 140747823874074) (lf 827491) (lf 827491)) (lf 3375405))) (node (node (node (lf 303109) (lf 3359083) (lf 303109) (lf 303109)) (node (lf 88253503491431971867082756) (lf 981896874993221686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 7674638245168773726220) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 1044957170481561638) (lf 7449927759) (lf 7449927759))) (node (node (lf 43433863667727) (lf 918829990555516974) (lf 43433863667727) (lf 43433863667727)) (node (lf 24741897609229) (lf 1022398488668962828) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 936853185627815950) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 114361826508880) (lf 8389566517) (lf 8389566517))) (node (node (lf 1482901) (lf 15301640199) (lf 1482901) (lf 1482901)) (node (lf 9002839869819446395028) (lf 124809469149206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401625) (lf 855785094336938006) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 12684845197) (lf 13690830892) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 124807321944120) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 846777895753285664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035))) (node (node (node (lf 204807) (lf 3391869) (lf 204807) (lf 204807)) (node (lf 56628540203047) (lf 16912449590) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947140) (lf 999907978323214348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927441) (lf 122058542809136) (lf 16040927441) (lf 16040927441))) (node (node (lf 7600842271574514024582) (lf 1135006071204577332) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 1044959917515800588) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 122055320895502) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 972891881472720976) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 783713200205316126) (lf 1253401) (lf 1253401)) (node (lf 12416614552) (lf 1022413883174158368) (lf 12416614552) (lf 12416614552)) (node (lf 1126021967331868826) (lf 882787996511272982) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211535)) (node (node (lf 1288047087694594070) (lf 7527082325669036064814) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 1630279) (lf 124808529952848) (lf 1630279) (lf 1630279)) (node (lf 1621353597059530792) (lf 140750240350240) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3342661))) (node (node (node (lf 1253521) (lf 86870478651422) (lf 1253521) (lf 1253521)) (node (lf 3825541159) (lf 117661435084876) (lf 3825541159) (lf 3825541159)) (node (lf 61028331806791) (lf 1153003977508569102) (lf 61028331806791) (lf 61028331806791)) (node (lf 1071986469257216176) (lf 122058408656952) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10805715085) (lf 1026922978682372154) (lf 10805715085) (lf 10805715085)) (node (lf 3288703017) (lf 124804099964942) (lf 3288703017) (lf 3288703017)) (node (lf 134154915709076) (lf 855785094202720276) (lf 134154915709076) (lf 134154915709076)) (node (lf 14020088513050675347548) (lf 999917877820325958) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12416393365) (lf 9298077834343338311710) (lf 12416393365) (lf 12416393365)) (node (lf 105015911211163) (lf 124807187562532) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976598687) (lf 855771900465643546) (lf 122609976598687) (lf 122609976598687)) (lf 3162395)) (node (node (lf 122608365592731) (lf 139649654702126) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486430125394151096454) (lf 1044959921408114758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 6789194542823244169252) (lf 811051) (lf 811051)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (node (lf 14564270277) (lf 140753059471464) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 1153022670817132582) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624369291) (lf 113258757996588) (lf 13624369291) (lf 13624369291)) (node (lf 3154485291) (lf 125358956118106) (lf 3154485291) (lf 3154485291)) (node (lf 8191291231262545068174) (lf 7674638246268285353998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023651) (lf 122058139467832) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1144027564110495822) (lf 1220629) (lf 1220629)) (node (lf 11363716796102272647188) (lf 1022401787874983958) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068487) (lf 7305631311597431685142) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099734106302)) (node (node (lf 14698373275) (lf 1135006070465789996) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 124807187660848) (lf 3825606689) (lf 3825606689)) (node (lf 1892579) (lf 855774099891585056) (lf 1892579) (lf 1892579)) (lf 3408175))) (node (node (node (lf 1351813) (lf 3506539) (lf 1351813) (lf 1351813)) (node (lf 125905424130211) (lf 13825065014) (lf 125905424130211) (lf 125905424130211)) (node (lf 13893197963) (lf 7231952416195958210572) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 828759094633889840) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723245044590043142) (lf 11678031918) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1433647) (lf 1022407284762116108) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 140750240202766) (lf 14027432137) (lf 14027432137)) (node (lf 16980549813) (lf 14899707996) (lf 16980549813) (lf 16980549813))) (node (node (lf 30238650327059) (lf 1144039658134208519) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 1022405086678351898) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 1153022669743390742) (lf 119311374549144) (lf 119311374549144)) (lf 3178761)) (node (node (lf 12684796045) (lf 13825065004) (lf 12684796045) (lf 12684796045)) (node (lf 97926681079912863791333380) (lf 124809469427768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 8560118000500578123808) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506491))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 88859811120685952352403462) (lf 113262180548666) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 5903624714399380570126) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919785) (lf 1153030368069730352) (lf 17248919785) (lf 17248919785))) (node (node (lf 3288473615) (lf 117656804573238) (lf 3288473615) (lf 3288473615)) (node (lf 105015105904783) (lf 1022405085873045518) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569875) (lf 1153049057485979662) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 118760007237720) (lf 1007707) (lf 1007707))) (node (node (lf 5972893719) (lf 7527082316872943042590) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1022424878290599968) (lf 1531963) (lf 1531963)) (node (lf 6241869901) (lf 891795195766030358) (lf 6241869901) (lf 6241869901)) (lf 3178773)) (node (node (lf 105014166282395) (lf 11677384750) (lf 105014166282395) (lf 105014166282395)) (node (lf 56630687948871) (lf 17181925566) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257833) (lf 999907979665391648) (lf 15638257833) (lf 15638257833)) (lf 3260743))) (node (node (node (lf 1646745) (lf 918821194462494750) (lf 1646745) (lf 1646745)) (node (lf 7046766629) (lf 9371972922318135263308) (lf 7046766629) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 6493974567954688507918) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 974965) (lf 891817192172601400) (lf 974965) (lf 974965))) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (node (lf 97318457376912) (lf 140754333843470) (lf 97318457376912) (lf 97318457376912)) (node (lf 65426780905495) (lf 140750106034196) (lf 65426780905495) (lf 65426780905495)) (node (lf 1139548161054703804) (lf 140752388145222) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14564139161) (lf 8412697169198452523038) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 1022435873675477028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 855780696558796826) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359007)) (node (node (lf 122608365592719) (lf 963869282075590708) (lf 122608365592719) (lf 122608365592719)) (node (lf 1646665) (lf 124809469624400) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 7305739405685070168100) (lf 1941731) (lf 1941731)) (lf 3178841))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 8191210140627843072142) (lf 102266661453876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416069) (lf 1044959922616074328) (lf 5436416069) (lf 5436416069)) (node (lf 2056431) (lf 140750240383012) (lf 2056431) (lf 2056431))) (node (node (lf 1812045835) (lf 10603446277) (lf 1812045835) (lf 1812045835)) (node (lf 11879653543) (lf 8412697195586731589710) (lf 11879653543) (lf 11879653543)) (node (lf 114912858300559) (lf 999887087736193038) (lf 114912858300559) (lf 114912858300559)) (node (lf 974931) (lf 140750240546872) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 981896878013235276) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 1022413882368851988) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 140750240251924) (lf 119311441748167) (lf 119311441748167)) (node (lf 210015244730478) (lf 140751447752784) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 10404368998033136959498) (lf 126454441230366) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16980091061) (lf 1022413883576811558) (lf 16980091061) (lf 16980091061)) (node (lf 6241853473) (lf 1153022670011826202) (lf 6241853473) (lf 6241853473)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 9371972909123995729972) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 999880490532110348) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 122058542727206) (lf 2072813) (lf 2072813))) (node (node (lf 9887797121270128132100) (lf 360455) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959775267) (lf 126459138850916) (lf 3959775267) (lf 3959775267)) (node (lf 1712209) (lf 999900281875922958) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 17181425852) (lf 2056371) (lf 2056371))) (node (node (lf 10268876947) (lf 1035947770123173978) (lf 10268876947) (lf 10268876947)) (node (lf 103916265447589) (lf 1022418280549646358) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 999889287296352278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249059068)) (node (node (lf 120409073868939) (lf 981886979388424236) (lf 120409073868939) (lf 120409073868939)) (node (lf 4765294659) (lf 124809469362224) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 7305658338692754096160) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3424565))) (node (node (node (lf 319495) (lf 3424627) (lf 319495) (lf 319495)) (node (lf 1026919682161262724) (lf 14630469686) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458688525) (lf 936852085981970444) (lf 51132458688525) (lf 51132458688525)) (node (lf 17114718439) (lf 936852088397889584) (lf 17114718439) (lf 17114718439))) (node (node (lf 113810124955787) (lf 918833289090400308) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328842871013425166) (lf 124807321583628) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5839151171) (lf 7674737325460087685134) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 891820491110137924) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 16912539772) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 124804905271322) (lf 1515577) (lf 1515577)) (node (lf 104576584816600607743361050) (lf 936853186164686870) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326217)) (node (node (lf 103364428988556) (lf 14362001452) (lf 103364428988556) (lf 103364428988556)) (node (lf 125907840311491) (lf 124808529936464) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394278) (lf 140750106132512) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440961))) (node (node (node (lf 1253511) (lf 3441023) (lf 1253511) (lf 1253511)) (node (lf 8486285992611741450374) (lf 8486529196882861523002) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062963875027697860) (lf 5903633721598635327502) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906513073) (lf 140749300269104) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288604689) (lf 1089590) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 124807187382286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443449493) (lf 6789122476433113088020) (lf 16443449493) (lf 16443449493)) (node (lf 2056379) (lf 17181687998) (lf 2056379) (lf 2056379))) (node (node (lf 5972959257) (lf 981871586225602590) (lf 5972959257) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 124809469231136) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245099727) (lf 1153035863883120662) (lf 122610245099727) (lf 122610245099727)) (lf 3326229)) (node (node (lf 105014166282383) (lf 9298077843139431333934) (lf 105014166282383) (lf 105014166282383)) (node (lf 118211393167559) (lf 124809469526084) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 999917875270189088) (lf 893027) (lf 893027)) (lf 3408207)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 270367) (lf 112162266251316) (lf 270367) (lf 270367)) (node (lf 7047094345) (lf 127558583386204) (lf 7047094345) (lf 7047094345)) (node (lf 1859755) (lf 140752387866660) (lf 1859755) (lf 1859755))) (node (node (lf 10403029131) (lf 1134993976576671774) (lf 10403029131) (lf 10403029131)) (node (lf 12416524453) (lf 139651802185806) (lf 12416524453) (lf 12416524453)) (node (lf 122609439695047) (lf 1153011674090078222) (lf 122609439695047) (lf 122609439695047)) (node (lf 679987) (lf 999907981276004408) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1144026464598868044) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1022425976996937748) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 140752387735572) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304358953151) (lf 140751984623704) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10671579275) (lf 963865983540641836) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 1022425978204897318) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520221224992) (lf 104463940157466) (lf 193520221224992) (lf 193520221224992)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 963872580610506806) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 7674566187574735667212) (lf 6107553867) (lf 6107553867)) (node (lf 16980484301) (lf 999913477626265638) (lf 16980484301) (lf 16980484301))) (node (node (lf 1171471) (lf 139646432804871) (lf 1171471) (lf 1171471)) (node (lf 12550758563) (lf 139653412798566) (lf 12550758563) (lf 12550758563)) (node (lf 5436448841) (lf 936852086116188174) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056518695862450) (lf 140750643232836) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147957909) (lf 1144034161180262490) (lf 12147957909) (lf 12147957909)) (node (lf 6936804533563976614036) (lf 1022431474689376278) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 855780696290361366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260675)) (node (node (lf 12684894363) (lf 927853678659469356) (lf 12684894363) (lf 12684894363)) (node (lf 13624729795) (lf 140749300523056) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7674638256163890004000) (lf 128108474179749) (lf 128108474179749)) (lf 3424567))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 56628540153895) (lf 1144039658134208566) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468997) (lf 140750240186380) (lf 59929625468997) (lf 59929625468997)) (node (lf 17114718383) (lf 936853187909517360) (lf 17114718383) (lf 17114718383))) (node (node (lf 7600770206283894702214) (lf 12080685108) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 1022435872064864268) (lf 105015240155303) (lf 105015240155303)) (node (lf 1794259) (lf 1153035863346249742) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 108864402587718) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 810734797835304990) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 140754333941786) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245001371) (lf 1044939577221775382) (lf 122610245001371) (lf 122610245001371)) (lf 3260685)) (node (node (lf 18144022454287) (lf 15435874348) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576645) (lf 17181925564) (lf 15369576645) (lf 15369576645)) (node (lf 57731273498665) (lf 104464342810656) (lf 57731273498665) (lf 57731273498665)) (lf 3195205))) (node (node (node (lf 1253509) (lf 126452897726469) (lf 1253509) (lf 1253509)) (node (lf 1384489) (lf 139650460008506) (lf 1384489) (lf 1384489)) (node (lf 1062962225558880396) (lf 7674521152677973508110) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248690353) (lf 104466222612536) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805715087) (lf 918836587625283642) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 936826794463068174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134154915823764) (lf 1153009475469443092) (lf 134154915823764) (lf 134154915823764)) (node (lf 1711436586065756268) (lf 140752388128836) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12416393367) (lf 102265185058846) (lf 12416393367) (lf 12416393367)) (node (lf 103916399648939) (lf 1022408385884373028) (lf 103916399648939) (lf 103916399648939)) (node (lf 122610245034143) (lf 1044957169407819798) (lf 122610245034143) (lf 122610245034143)) (lf 3277079)) (node (node (lf 122606218076311) (lf 9298140893534214635566) (lf 122606218076311) (lf 122606218076311)) (node (lf 127008023044291) (lf 1022435875957178438) (lf 127008023044291) (lf 127008023044291)) (node (lf 909387) (lf 140752387833888) (lf 909387) (lf 909387)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 10805829777) (lf 8412643138097551884340) (lf 10805829777) (lf 10805829777)) (node (lf 14564270279) (lf 17181687907) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 855785095410679846) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 9060139052) (lf 11476787339) (lf 11476787339)) (node (lf 15637881001) (lf 138552827412566) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 747675609643401230) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007251) (lf 1153035866164822072) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 13825515598) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 1044959918052671508) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976631495) (lf 1153006177068728342) (lf 122609976631495) (lf 122609976631495)) (lf 140204310388959)) (node (node (lf 14698111123) (lf 963869282075574316) (lf 14698111123) (lf 14698111123)) (node (lf 139650796044446) (lf 124809469280294) (lf 139650796044446) (lf 139650796044446)) (node (lf 843875) (lf 140752387784730) (lf 843875) (lf 843875)) (lf 3391789))) (node (node (node (lf 565253) (lf 3391851) (lf 565253) (lf 565253)) (node (lf 88255274378863047984037892) (lf 13690830902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 1153018271025725452) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 140752387883046) (lf 7449927727) (lf 7449927727))) (node (node (lf 81604190059559036492267526) (lf 981880385338818606) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 1022399588180606988) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858316945) (lf 104463134851086) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852564533) (lf 140751448539216) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1044959918186889238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549287205854838808) (lf 828744800982728726) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3514795)) (node (node (lf 10805747853) (lf 1135019264605519916) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 1022425979412856888) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 855785095008026656) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 335879) (lf 3416479) (lf 335879) (lf 335879)) (node (lf 88858040197222780681601030) (lf 17046683702) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939109294114947084) (lf 1153035863212032012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040927409) (lf 140750240481328) (lf 16040927409) (lf 16040927409))) (node (node (lf 1187857) (lf 102263641554998) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 140752723214348) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 140747018567694) (lf 14430134467) (lf 14430134467)) (node (lf 16577781975) (lf 114361960726608) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910037) (lf 95668115193886) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 1022418281220735008) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331803290) (lf 999906879482658838) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3244303)) (node (node (lf 1288047087694594062) (lf 7896017207143898185774) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 47834058006599) (lf 124809066823768) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621353596925313064) (lf 7674728328156437577760) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3162439))) (node (node (node (lf 1384593) (lf 783713205641134110) (lf 1384593) (lf 1384593)) (node (lf 7046766631) (lf 119860458373196) (lf 7046766631) (lf 7046766631)) (node (lf 44535523106831) (lf 6789095451536813932558) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153052362329948336) (lf 1044938479991849016) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 11879456909) (lf 12482723845) (lf 11879456909) (lf 11879456909)) (node (lf 3288702993) (lf 124809469083662) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 828743701471100948) (lf 1761367) (lf 1761367)) (node (lf 141304224653501) (lf 1153040265150922822) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877013) (lf 113260301500446) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029098) (lf 124807321780260) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699579551) (lf 720660608948895770) (lf 140202699579551) (lf 140202699579551)) (lf 3195163)) (node (node (lf 105014031999119) (lf 837768490630168628) (lf 105014031999119) (lf 105014031999119)) (node (lf 8486466154191170060422) (lf 140752723689542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 792723700545093668) (lf 614443) (lf 614443)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 8412697181293080428596) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 5903597691702104670220) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 104466222465062) (lf 8389501005) (lf 8389501005))) (node (node (lf 7453250302387237781643) (lf 117656804573228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251171) (lf 126458467762266) (lf 3020251171) (lf 3020251171)) (node (lf 8781587041621250719886) (lf 1153018271159943182) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023635) (lf 1044936275599786040) (lf 2023635) (lf 2023635))) (node (node (lf 1243006692703223812) (lf 1026938371845161046) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 103916265447603) (lf 1022405086409916438) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 7674566193072293806102) (lf 122609976533143) (lf 122609976533143)) (lf 9445881521099733975230)) (node (node (lf 102815008776339) (lf 1144013269854748716) (lf 102815008776339) (lf 102815008776339)) (node (lf 21475295280) (lf 124807321878576) (lf 21475295280) (lf 21475295280)) (node (lf 1859779) (lf 7305649331493499338784) (lf 1859779) (lf 1859779)) (lf 3440943))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (node (lf 125906229436579) (lf 1135020364117164086) (lf 125906229436579) (lf 125906229436579)) (node (lf 14698504387) (lf 7674674273965792755724) (lf 14698504387) (lf 14698504387)) (node (lf 1958119) (lf 999900284157624368) (lf 1958119) (lf 1958119))) (node (node (lf 81605370723245044522893318) (lf 11678048302) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 26941189316623) (lf 1022408384273760268) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027432081) (lf 7674728318260832927758) (lf 14027432081) (lf 14027432081)) (node (lf 2007269) (lf 17181409372) (lf 2007269) (lf 2007269))) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512781245968695334) (lf 124807187480602) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1794139) (lf 104466222333974) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 846764701211852940) (lf 1135020364117164076) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 11953940559313576148996) (lf 1044959920468590648) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 1153022670414479392) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 96218610196643) (lf 9298086856935755857978) (lf 96218610196643) (lf 96218610196643)) (node (lf 130306155323589) (lf 855765302590472206) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906709713) (lf 1153035865627951152) (lf 15906709713) (lf 15906709713))) (node (node (lf 5435957263) (lf 119855827861558) (lf 5435957263) (lf 5435957263)) (node (lf 105015105872015) (lf 1022407284896333838) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 5903633724897170210836) (lf 14564352197) (lf 14564352197)) (node (lf 1007675) (lf 122060287754328) (lf 1007675) (lf 1007675))) (node (node (lf 2214797333) (lf 7896017198347805163550) (lf 2214797333) (lf 2214797333)) (node (lf 1414197357163462698) (lf 1022425977802244128) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 8389369947) (lf 999907978994302998) (lf 8389369947) (lf 8389369947)) (lf 3195157)) (node (node (lf 122606352326811) (lf 1135002771930923054) (lf 122606352326811) (lf 122606352326811)) (node (lf 98530627489893313900199942) (lf 1022425980218163268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1153030366995988512) (lf 15638241481) (lf 15638241481)) (lf 3342663))) (node (node (node (lf 1646761) (lf 927828393717252126) (lf 1646761) (lf 1646761)) (node (lf 3825606697) (lf 138552156323916) (lf 3825606697) (lf 3825606697)) (node (lf 12322785372643846045710) (lf 6789122473134578204686) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 958563) (lf 936853188446388280) (lf 958563) (lf 958563))) (node (node (lf 14027202705) (lf 1135009369739460666) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1022399588717477908) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 891817189756682260) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 1153049061244076102) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 119857371365406) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 124805576359972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144036915530088606) (lf 1153018271965249562) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3408159)) (node (node (lf 7010483411371519295630) (lf 981883680853508148) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4899528773) (lf 1044959922079203408) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 828752497564123172) (lf 2056429) (lf 2056429)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p31724 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184c37383851e6e06441be4f378c021b9c1f7c6990df9097e37388d307de009415881a12006097c79b900d0716280439389d90c4e18542ce8fc2a01b0fbc15881a104be3cdc80186e720210fbe37383ef0322400c12f8f37201a40461bf837b0d56185437b8726a01b0fbc0c8825f1e6e400c37388d30716280439389d90c4e18542ce85a11f8728a41368255172d3cde8018a2d202228843738ee7071628044ec86cb1832185436e870510c21cec42986171fb6283c2ae8f371335097e3189003145a097c1c58a0113b21b2c31f8a2904aa09844cd425f84be2804322863f1f85400e373838f06fe1a8480a8a0104be193c3238fc393b2406451447a18d7613ba1f7c191055627644cd82af0c1e182c301829b2022288436e88d3119e406c516863b2026287480e8a010d961c2443487350f421fac806837305e609847e182c504aa400c0578a2914361b5c2e5842f07aa0fbc23e802f094e12a426c81490236283c1009021836e11b2806c2ab13b2406c5168a010d9618ec4cd860f0c160a6c37383790d420bcc1308fc31caa3b9c12a866b2019407680d901ca027406c809901d86d63b9c1c28726a0274044510901d0a62406c51684c5055627644cd860305361b743738f271456157c809501da036180c373901d1e4e28ac2af901f8e4e3c5280ec2ab13b2266c1b582f31caa3b7c7718ee70b0a19bc76c501b85562764157860b11a60e3c80a86d3140228a4136901984aa389a80bc4d109a600ba80ac6e7071e1c8a809c6c90c760bcc383886110ce21a439d87330e6a205c3fb87a10b1e1404162820b026e02bc10050118dce068c2ab500f852a0bf2806c5c7145114b60ce8a208a4f14b434f8526a01718ec7bb5009887a10e401750078db61bb43d186c78db61b1c3198702a007092c12a9003145140162ce864920070fc436b85caa0031e8c3794fff871a1c727fec28b050a16ca7fdc59d0b42099a7fcc73b106a17e27fbc5f9058620dc42b879c9feb17e442988631069203e39b880e9f87092c7e18fca9fe7187c2b08ff18db63fbc3768f5b90a61cec40388611eb53fbe21786390db619f434087011ed615027f6c85710113fae2208fe9887e00ba7f3c437086600ba7b5cf6b10110ece04e83b3023200ba7f2c30f005d3f4e7e988669fc71a1c3804fe18b3e16840174fdb8c5e18b45158fdb14493f2e7e587009fbf1b243804fdd90821f827edc6b30ddd3f6643287311012218439d88530ac21bb434085409faf166c35c862b0b653f56114826c9f9f032c155838b05d53f26310899a8f473eec43047398e721e8a7e2c6511435098636d8fc484bf3f3c12f88d3057a18fc136425f8c8228b436d8fc904be2764500826114521b3c318824b1f8a266a7e9c84d10513f4615282c29f933f247e7c64513b10d561aa85f88b7b0f742de4fcd830235e23fcc82b10821fe27e5c6cb14013f2615e88d30c7e09aa7e2c29d1f893f1e420883a9f8b1c247e1c8690e6a1e8417982c29f830c141af47018db61c027dfc6bb0df13ef64038fbb90c6214a7dcc8410f413ede41f87429f6b0eac1fa4339807e024c22e80ac865f00f414282210489062e19786990671062626a8554821f062c0048188821b043c08686ae9f670c1c1bb4fb18d421ab42924faf8a0a14343574fad807605d40404fab8b7e10647c64fa98442090a7d3c2910bc53e9636183329f4701441d7843107e53e8624284c09f3f2d7c2008b60891f123c1d783f29f3b0b641ba8f9b844e0aca7cbcf971f320fe41fb84890756119a7ccc413082a119a7cbc48f1e353e360278f8c9f2b013c14480809f270e4c32783969f23153c30a4f8f886a18527c6c269005a0fda7c5c51d0a2e1aba7c4c6e7072d3e1e2ce86e30da61aba7c0c04f1f013e0e1428f829f0b05e410c4f83809e08841344f8184d2006404047d7909e1f5a7bfc6d90f6a1ef439d873710a6203c7bec5430a8a1a042f486f49ef702d40eb4f798d1e151a7bbc6db0d961c227bac4230101179e2f386f510a61cec3da884306be17d434845e78bce17ac348835f1ee7211c42687b88fc71f8c2fc873710793dc632884a49edf218c3da43678db60c1436583671e921c0a7b6c863102d3dae39888649ed312a421484569e3b3c742ad4f67895216427a0c5950d6e18747a04f6586920e827b1c6e10df916c62cd85b09ec31db442587569ebf133c7aec6e5086a15627adc6db0c7210bc38086870a813d663178f268f931ce43e44f5783020d9a7aac13f03a93d4e37985eb06bd3d4637284d50ace10ec2a94f4f8dca13542b3843b0ab53d362cd83d10b693d2e35a86210ddd3d1636d8f4a8f6f1b6c7a2873b10a63cec3db873110ca3d2e38287070cfa17943774f3b86c21a0c79d4f4990ca3d1e42b87b69e8b1b6c3da886106c21a243824f4386060d7a7a0c2330b553cfe254858c9e7b082c2c94f3b86c617ac3774f398db6201c404873b0e62214c43286ed0bca1c0279bc6db0e0a219439888090856188c79a868b0a813cd636d863b053a1c0c2fc886506ab215c41b435386aa01ec1a94f33860a0d92798c6dd03020d8a797c2f30c760e7c3818f2d8f863cae43188609e5318843794f278d761bf2792c73710d53c8e2ac86ad06f93c8626785589e3f156478ec4db09ba00ba78dc3af07f53c6621483dd08f93c5e15282a11321) (ReplayFast.packedGroup 6 0x180c2fd86630cca1894379899b0712216c42982a11082218c3f087b51e62258439982f313b20e4417582e701960cbc50d90231ed20adc70047339c8e12a450d85791c911c4e2af855d145618bc50744579e66280212fc6030c021c4c15a8a2b1442157c30182b51442115c50d842f03aa408c30086030e2628ac36c82b51442185c379885310aa218c42b8807103215042c884c5143a15dc12f44578c06075438a85ff11a615e42b98961143a115c0bf837f061e054c500813f1a95115e30182b5144207542b98a1d098a18043898a2b0db2185c2a1880710c6115a389c6270e251cc640b85908e270e142968a2d03aa1b9c81287150e2218543558376856b0ad451581d511a6233c389854f070a4162389c2b5200228aa23fc85710310ad6373847f17ee3cdc30082b50e263c82376c8550e622064813445790a61bca15ac52d145a07542b68a1b2046185c2fd86d90ad2287431486251336283c51284290b2a1acc376885310b2216c39d87330e6a1f9441a88230fc211f478c85f908ae0f5451482b50da616a42e685c4a04712a4803c629141d2fde2968a2d03aa15a450e856d14361b9c469859d0b3e1aac51483fb07ba2fdc38a837f0e262fc279bc47f0a5a28b40ea856d143615c44b086e711a6233c7f289d9016a3cdc32086149e6f1b640ea852d145a15b450d84271e6e10d4507861f09521bcc80384809fcb1b9c1c6864f1fc911fe0ea852d145a15b450d86e711a6233c2f285ef0c6218f431a89d914520e342ce86d30e3a11fc7f2c6150a9e110421f8fe506fd11fe2ce86d90c5219743328a0f0b8a0bac2b184a907aa02bc379847f200f214c43187e48b7b165c2de452d8a5a20243988865106f1b6c811452d8dfa28ac36d9007141e14b47e585ef0ac620dc51085410d0e1c1241bc52d1f9618e450d86fd145607542b3903f143914b68038a0f0a5a20dc30086fd14561b9c7ec8f211441401e31488369f8b03c406748378dfa28ac296905f106e166c2ce8a2514521acc30c9006906f1b6c296905f20ba2884373883713b20aac7e285410d0e1a0437e8a2b0de2214c39d88610e093f961868fe4a0bb1bf4515883713b20aac36d86e720ca3f2c430873b10a64172835c60d0d521562832c6310c72185421d8a1aa0bf417c51086fd14561b9c2678f370ab1418e17883a2a0c30f742dd505f8dfa157c515452d82fe1bf451587130a5a1df47f15039878a00ba7e2c427085e3f1430a5001870a1b9c0ce8f229efb0a4c1ad48378db618ec8328f7d0c761b6c3cb883710aa0e14515899b053a1884179900105761bbc050867f0d6617e45128427088e283c7ed83d108dd3df67be852d0c761b6c37390391456417c398883720c1417e31d86db20c5416e25a849ea07340e47be817f0c761b6c3be8706a07318ec36d905b0c2e417c5158561141e18b451286b30e0e40e4430505fa0b618ec36d905f106e4196398906390ca1c1a82dc6e720b63c9c515505b8e263df67be906314553df6832905b1ef941a617983a2a0cf107c0405065a0b6288431d86db0e0e218439d885320c628ac7ec8a0f13361b6c3108ff10dda286c35990578862415c51250638c761b6c38388650e6220dc82d8a210dce4186793905f8c2e18bc3158a0f13362894215829d0b2a17e282ec6f30c3e283c21a8f20a0b7234c46790598dce3c7c1be8f23061a0c3c7f54f59870a3d6282bc62d20ab0f44829c4b508cd3d663738f588eeb213c3ba4fb79f6e018a78fc6e70c260abc1588f1ea0a3109404047b3902a1eca280c4c50a01413e373838d0e411e5639d8794a09b18a4338504b8d420dda824c6450ced20ee41d85f8a08f190438d50458c8a0b9a821c13f1ae1410636a871aa07f1b6436487049fd31b9c356830d061e3fa42ad503d8dce1554356837ea0771cc442a4fd98dba10ac30f8fd8a0731cec42986eea00318848008706a06f0aac30a5035886240ce06584a0a0630f44233502f8d321ab4277502d90c6201a7f1c6dd0a8a150c2f78fe2a0571b6c383502990321642813c20f0b2140961c286e70df71aec37d41d583aa1bf61c286e70d76189c37e5023903a2802809c6390e0d07563738a2b03aa1c4c80941d583aa3c52808c6410e41097e107896083ab1b9c51581d52026097c4b090110e4e083c1c689d9203b266c80dc6d90c420bcc37983a32033215442b87c4a027157c79b8557144140460ea8a2b0dce1c9c32087230d420dfc30985571dc63df62af8a2083ab28ac38981d51dc5305e09f8d4c903b1b2c382477d8db22184432873b0e62214c4048f7c8e6f1cdc40e47138abe14b20eac72703aa05fc515825f12c20e3438989d9041e305c29686d90a8a17a4217842b0de6286c5078853096a1cec250877d015e075a60bc80710121cec39888170efe16440eb84a7015e02d42508a1a83ab05fc51586d904be25842138f37182e400c516870f1402083c0ce8a210a8a201c404873b0e62205c3bf858f03aa14c409b813f143a40362668528a0071bfc3934c17982e1c9a79bc55f0ac6288421a8a0e982f182412f89610dce234c39186d51402287409f8d4d07df04440a9425f84be184c60b8f3707de1c9c0c8900287df0e1430986010dce0fbc1bb4f379dce305e12f8427071e0e2c5168a0113b21b2c79b8a2b0e4e305c4cd86211e693f0e179899a9e6f)) (q (ReplayFast.packedGroup 6 0x4e39780128e5b1cb4009472b8e56004a404c18106c21a3c36d83630bee1a242f8870110ca215c4048548a0271b6c80943618dbe0d821b2c6df06c91bd636c86f48de71b6437945458dba15122a4c6dd0a91150636e85408a871b742a145478dba151a2d4c5950b5116ae2ca85aaa16f012c85b5071809a41c2844c6e321113f160258fc4a10f16748434ced896a33b23dfc6290f7d13d602884f4a0231b8c80850478dc6411a7edc56d1fb5413e327904ea0831b8c8204fd5809e3f5237dc6e10df53ff62cd8ffc9f6b01447da4fcf8ca23f3a1f7c04d07dd3f7e31c8fde83131b940c44fb38dce3eca247c051091d3ea61428fa89f3b026c7ce4fab85163eaa132c04f04c9099e027826684d3013c134426d809e09b21fbc05107ed0fee02883fa87eb01441fa43f380a20fca1fcc05107f13c6e0288f1a8e3f1b8c38f471d8dc61c72390c6e30e411c6e371871a8e471b8c391426b809e09aa121c03d0485155e37285568aab1b942aa437f8dce0dfa2adc6e50ab5154e37285528ab31b942ac4f338dca3cca116c5a104590ed62cf83b481a3012c06840d5809603522e5c59d0b950536026814c829f01340a74153809a054a0a8c04d02a1034e02580d2819b012c06640cf8096033a056c0390159052e026814a8b67166c2d945c98b3a17222e3c59d0b8d17162ce85c4848300f41204249807a0922122c03d0489091e01e824687a700fc1e943778dce0dda1bcc6e706f10dee373837a86fb1b9c1be4f4b8db23d2a2dac59b0b691be637086f8a173012c85c4d21807a3482835c6e520d53fee0278ffaa193083c6ea47298e52004a863c0cd012e431604c8614a1870fdc2cf83b10d5d4306357811b213542fe30782b1055e1abc85ec4d709b200ba85dcdc71d6e162c75d509b8c1e183404f8fe09e4b371c73c839d1c9537f60e481c3011e02b23f6c349213608cc6fe85b91be11c2636d863909021c2479287eca17303cc24390b78132033a85ac04b009e0ba2859c61d04660ae2858c0510a4d42be21484a9090142b6752839d1bdd427665e82bf1c5141be013843d20dd35de21e80c7013d33b63218ceb8862128262ecced18ba11dc6754d2180d2007c1224d0198be340423b8cfe990b372464084771b9521566bb8d2103a632123dfc643096a19da3dac7bf0f96427223fc47f10a91c4e36c87128f2b1e543da50ab8d661864377c6d90ddd1ea63d4879990821e62854ce0519fa0c5473c50a78f5e2162852cf2d0741428e3ba8184a1430a943f246f18db21bc27a1c2a51e853eee31f86728e271bbc7dd87128fd721043f545078a0e1aba84dc2332135427e1818318a13b21b4363509b8c3a165435b8301069216a418c8825904a21043d4509985421f92840c2f32101425e1808349067d42563058676a1273ee43dd4f739ee61a42848c23316e9423e1388b98a11b0b34169837ea0eb018c83a80a8a11701b403882fca113190438e50878c7e171a842c577208d420e7b787c2a1030a741614829905221343f4507f841e37ba83ec84110491d06425874100c51fce3f98062a0f7208c4268858a0f30b3c1334769909e1da283bc73b101941760bc905c908b215c42286909fe3157c7f847438e86018a3afc8510ebd41d63a5873ea0e7040c0a1507182e2052a837c3f7094941b61a088670f5f21343d750658d6e211e42688470d21200642588008ea7213c3a947f98d9a13fc3fc85ba8e9721443a5505f82f6417607d8080a09703f4040503f8e9621443b547438e86047c41f87628fe71d0442587f2a04f012c177478390961e0a812c0f30101408e796839ea00f05f4040500185420d8a793c6e11e4d3ffe1b188070a9113d626a83b107e513b6276869709e93f6e372864d08761c8c34f855294531b942ab85550c1228a27e3c3b1075613aa7dfc1af1b9d3de6187830d1fcd3db6371864f1ffd201e3df87cb10211c1e37186d30c8e1c72382c6df1039185e7b6880688af1b947df42a785420a9c11a42b58dc23efa12fc6dd0e0d075612f8457140e07548128a2a83ab0ad451086dd08ae281c2968a2d03aa18a430b8a0f10a621542b1842b10c6215c40388190e0a3de44b04fc181f608627bcc2b514421b7422b8a070a5a28b40ea8541098a28742b98a1b2046409a79bd04b0e391fde42687f6856b115c50386030569115e22b862714553cce26785529e43207c3f648618f961efa22bc457133520ae3d8873b908220aa30bc6170c5218945078a250d66158c37a445788ae218c42986df0c2e1cec7ed8563141d20d62fc8fc70f750b1617982c48e0b15dc2bc8a1d1436157c217873488af0a843da835f8dbe0d7c1828a0084bf189c515825f145a14b450384570e76214c43187048e2721843da87038db61c0c344835e8e0b218412f883714591bb636d870488af18a43138a0f0ac628aa12fc25f0e4a28aa12fc7131442097c50386df0c2e18042ff86ed0ac6283c267899b0ab20a840bf8fdb10a6218c3da84568ddb1c4c5108f210ada286c811825f140e20d44b086ed0e753c863898a21099e18042ff85529c033dbc42948358ae220d25fbc6df06bd28a634f8722906b18042ff81930aad1f9636f8fc08fc31b7c0c08f3106c217dc7bc47138e26401a39dc6df0c2e1bca39ac4c50a811cce36f81810a891c4e38987251456097c50386df0c2e) (ReplayFast.packedGroup 6 0x1a6e8ef869b0d3e185404b82dd1e3a0e540f882af23c3046c01751df8a521a9430a82dd217e0e528eec59b08621c5439386e10d7218548eb85751f160dcc1cb51db80fa0d6279dc4131e750f9e14980510862474c1f3808102de40328ecc61505960bf28ebcf3b08cd475616980f105f9270e30c86211385474e01f803908d547462cf86a907ee15d425081f70a51473e1be913506f147360b68150a39703bc06951c98242471e3af876aa38b18ec3804c8183a632028e1c7a706351e5e3cb87c4a3830aac8c951bf84fa3eda8dec38d05563db4350837ea3770de41bd86a10c161c728dcc74f0ec546de155837ea3673edc8d951b5827e1b441a05163871a458a8d9c8030a6d46c630f86f2a35f04440a651ad8d0e17bc2a0434186920c041a051ab90d6217481586ed0bca19f437a51a98302215a8d3c60b06fd469636186aea33f2044407886110d6467a8d1c6490dae0fc42e245a984661adc2d451a18bee0d92421c8651e8e210a8cfd02b0dda17c43448364a33b18ec815519b81c202a28ccc2330631465e327838d0e4546561c09137860e44dc8c8519387023eca8c8c38122f5463e18390bf1f65463609a8fa4a31710ac3995189a01218528c3d0bf06f9459638f87210d4245928c2c6c10b6117ce2f98540a3071ad48c0c6210de945fe31c8f76a2fb0954161482b90560cfa8bdc30706f145e63be86eca2ef17dc2a24f438c7a3d0a8bac6c3026a13c28b9c2b106f545c635a86f09a9307346a4516f82a60fbc0898378a2db1d1c4294501827e1b44280516b860a0d823d5c17102a11a463d58690a2d310c42be5167851209aa8b2c60b06ed458e32782ab1099458603c83d2a2bf0bcc732515d833a0e5a8adc07904314566361813509dd455e27784ed22ab1afc1e951538bee15228a8c2f3073d453e26684eea29b05e41ac514b89f23be28a4c3070665451e0b6814aa28b067482c5143833a3d728a0c6510c2944fe277913d89e605ec20e853ca2770c1c357513988fe163a89bc37d226b0aac1cd47f38fe612ca87dc13121f544ce30c86b30de944c60d78db6a25f0abc896c2b1202d44ae21a8f32a253157478a51278da6191c38d51258c421bba79ccf390a8217a42f786f50f461c02891cf490dd944864078542a23f133c275511d8f461bba88dc225048144661d583f2a22f133c8738fe507a2109429e817709e544562b190d909524216842885ca07304d4184903909e5444e32386d3082e10942e25111899a13aa887c1cd1aa144366f28ddf08ee3222885c28b04c944260ba8350a20f0eec3e08062a20b3c7424f51039bd2377c27c8d24879b18b41e685b0a203211443250ff85560bba872c62b21c943f604a80cca1f704240a550f9851e0d62416c16f02951fee0be853c8a070e041be4483885e1314413882d1fda3c843fd85490906074c28150f785d60bb41548268a1eb13fc879c7f7101543c61558376a1df0c0c1b050ed812a03527f2c62d1fc942b68568e6aa1d71f341dd50e988763cca873c4cf07a213aa872c6b90b6140c63169030a1c7025406750e18aba10ac39a50df8c9e410286ec55d20e9436e3278720a1b3158c86bc61f0de93ffe3168ffea1ab1ccc869cfbd0de121062548840a1a3187c2b09079219f3ef437a50cd81e6034a865c7eb1019431e3269040a11b142c29e50858e6e163283cc4c50ac241d62158540a0e71ae431586f8a0df083c2c75061885e150282ec1110295400621585449fff1afc7f2c3d10b613e5e15283649eaf193438d47e98fd21fdc27f4f5381e2034a7a1c29d10291276304849c9e770eac1fb47298e521cba79bc03120e93cbe1558fe49e531b7c7ff45e78db2179a791c6d91ea53c7602590c69e33006c83747f98b2e1fe2431c6e51e39215e36c8f3a90a31b6c797484f8d9a4182426c6e31e6d098631d8260909701447cb48498dce3c8a421c6df1ead210631a8f18907f1b9c846483d8dbe3d0a41dc04520e520e637190849067013c83c483185264172153c035054d208e36f90008e6b1b7439a481f8db23ca240ec6db10390d8e36f83628b4f16542d345bb8b2e16ea11bc035046d08e601a8238846b00d411a43bd806e0ef21ddc03707750efe01b83be814f00c405340a38062028a052c031014902a601880a8828b01140a24143808a050a0a0c045028104860198120816f010c05b40bb808602ea05cc043017102fe02180be817b010c05e4259808e096212dc04704b5095e023825684bb011c12e4125806604921e0c0370781048e0198122823f00cc08f43e180920f821f1c04907c50f7e02483de87cb01241f2479790ae1e5a3a3c8630e8d1eb643187ac802720fc00947d3907e1f4a3c7c83f0f1d1e1641f87848e9f20fc3a747f5907e20c23acc83f0eb11f7641f87f48fb720fc3ee472d90961cb23e8c84b0fa11e36425878c8edb212c3b6476190961d823e5c84b0fb51eae3e587aa8f371f2c3cd47fb903e1fea3c0c81f0f012056420883a875321341d447a7909a1e9a3eac84d10451f063e087d4900b1f0440247df8f821f7a3e7c81510651e4640a87908f0f20543c3472b90a21caa3e6c8510f9d1dde42887768e53213c3944789909e1e22348c8490d211d1e42186908bf320f42fc4745907217e21d4c7cd0751018e3a380628e7f1d14031473d8e7e018a397c73d00c5))) (q (q (ReplayFast.packedGroup 6 0x1b0c0238c990092332457e8afb0a4517060b681711912170466940558092332402a805909ee144c29b8cd2a55304d40248cc9082e104c03e86c309e21334269814ea54f169449a52a58fa6200a291c14f005648ec2e183f68a37146c29186ae9f1b01f403d8f8ca3f70a2413445c1808e32640248cc915fa2bec2c58ccf19b6105424491fb0a3e123c1fc802b005a16fc2e0814f00f601d413284c10c5219cc164929aa547088412052a1861a0abc1bb510b8b96442c2e24e498b6a0a442d84c4b9896380c15b8e48a53f03dc07f846aa53b12fc07a846ca537199c32d8614a533013402582088bab17543e787649fd31ab47f448638c260abc1588862a52f0a3c12452938eb21dea8d2c4cd234919ee36484c50cf5447688e87008d2308cc3484f39898a4a4a33dc55f1e7119e633d85fb0cf1213e2cb884ea52b1ab42a68f1f06fd4a4e2af92918dea3ef4830528f8c9a15e480a474786021b443a3528d9f7a1502945c3f1234649fc29785cb20e20a2c0148264a51315a43915287882a0fe2942c13f1a454a0e0b781509fd3156c2208fe8a5031354292527f87e21b5c292527da0761bba82cc54d20b149ee214847ca4f31e8c8095277876e169a7a6c6bf1e9949d614682fca4e71c042f88bf6a4e3176431f8670a4df190482046919ee60c04348526d85220922935c41f07a549a61ee8fdf10d21fac23e52678abe4184932c80f10ba1bca931c3dd0ff14986841839ea4bf0a845fb525d8442099292dc29706b144b63569239225a0df292cc435087e0f4a92bc3c507693f961e88fe509da13cc2129255899a14f2929c17b24a303f410c4129861604a4199524f899e4562926cf2b0e01492e35a86eea49306747af524787a213ca922c19d248713547ae518f8dce463a920c1d323cd48fe18a8234a47b053c91dc11502261aba3c4c7890e5d11c6081812088d311c43008468a4730c34157837ca4370ffc1d3811f24360eea00cc297003148de2dc82588fbf0014052435782de0a241ab47938fbe1e4a3c4c7690f12050412b81cb057a033291ac0e1006201140818742a467180c309846ca0a305e407786c08033007c00c817d20a1195632f86550c2916b620f86290b5948c631285e289471f7c3b9449d893a128a917c6470e451d461dd87c10ea1476e03f91daa45b01d429e522b80fe01ec29e400f8282003c12b5229a436047a913c4cf03261552912cf110b0a3c52911c41907f133ae3268ceaa4431a4c34f84eea43f193c1c88720a43b05cc277521b8f821d9a90cc17b0a79485e0b191fca42b3dbc909c7c3074148460be8358a41f0444838520d880a1d0235ec6bd1ec5482e22d84630c29138e13d8035008a056c7db44df89be138c35745ad8b5a0f4a34dc0ed0d3548263b08756a40f045c35752058206047a901c22504894806289853ca3ff46e408f51fd820a047a8fdc4890a3e0fca8fcc83b23ef1dac8fac75f023d47ce3c38764a3cf02148f351f18242471c0a151ef80ea13028f3c0b923ce1d528f6c107030e050c3b68778a3cf1d2c05251e38eea1d228ecc08d01da033a8e9c6df0d0a1c0e40a87bb10d21c0a342c6850d1a457e38091019e922fda833c28d04894036361813506660cdc14782429ee70c041a4831893e303ec7c249c383a205648ef81070eae1db40a146c1807e419a34dc08d01590e0e8ec83828bcf0e54065839687cf135429443838c8612d421883e7094218a41c1861505ba126c8f18675052e10642f385e30d36270c04b86c107ee00b415949c38e1e0e52360c643096a18a41f391e30cea0a5c806469b80a210c48e9837306a61a6c360870f217e430a2f3c643096a10c41f384a10c520e0c30a849b23c619d420c829700a20fc42ec85e708d91e5e361901709e1179e04b82dd01da03340f88fad01420a6c31483470aae179c39386bb1e4e13bc1b584c3070e27c43cb89c293e31b7436d8aa293872a4c4e68aab13e21b2442847978b2a270c3cb89d3138e26a44cd86c9107a0c0c35b8f72938716544f589e113ea276436483030d6e440437645e785ba0a6c1a3872506a60e3c36184ef0986179c4e88aa913e61e5e30e91ec8bcf457c4e191e70c421e5c17989dd13da179c4f849c393d6271c4e191ed85e61e5a8f3c9c9139a268c2f3c55f0d661b4418285e68f2f0aec3cb839ea2bf278453189a90abe457a344c68917ed478e32184b508620f9c250829323a9476637086e30e4d0f9e25a86430c520f9c33a82930e2a0e0c218835900ea4764370872687cf12d4218864307ce127c02882970e2a0e0c31491d30e4e1b8435d861508da3d8c048836b23ce478a8f5c107028147a606e80db1b5d479e0ba832906b5478e277901705520e528efc0890171474607480df18f93e263b6814087cf07f438a83830c5210c43218f88870710c431484b50b3a166c8ef84b50c52190c33a829323aa190c25a86290cea0e0c2ce869d0862127c7cc91d08707478c1f382930862128438a85a10b36090c39386ab0d2a0d4c1cb8359070647960ba833687cf1a742ce8431092a03c416983e7019a3cec046846aa3c70a4c21891d5093d477e14b85e3083e119a7c4cf8903fa1c5430a82dd0735477603b807506b5403680691d782de0d6234dc43123ba12842cd805123a60d4c1ac86c100ea05bc0ba91d707d61a6c35086ad0a51) (ReplayFast.packedGroup 6 0x4f5610b821501014f4e7b78bf6879b177c1e653d1886a155a7b5c5451ed61c029e7c5e50bd6457a803c293200d4f3632585c8a7970f4c01380aca54b05741d384f9077e4a9429b53c98a2a053a417c7cd105d4f1e20a848907f14d6620f9358a78b07e486653c3808a05743a051858482461412153c184ee16949dfc21d046d0b8615682e121894ef6079848d277707cc87153b98c0212829dbc651093d4ed62d78244a7670a0c9d8c1690e81001e01b87d10e82001c1dd53af8c16184c25253ad85ba18529d5c1cf25ad4ea63b091fca74f03cc0684f75852a3dd29d2c09d013618529d1c6bf240d4e86184802ea73f00b4121539d81fe13029cdc48d01e613029ccc64308624e5e3148614a72b069401744558c3e10ac2b08454a09705b482553938daa422289dc6e722754e4632783910e394e3e184830b20114e36314843119da4e2e16b938981e23c729c3c42908a94e162cf859d0d521a742929383882a0fd27b0d2fb020e3d82916c7530ed202e4004814085db01e491642e585da182c17245238c56148a9c0c86d20554dfe2ab855909aa160a08ac16d022a053426e8552a6f74dec0eb52ed81de438a08ac16d022a4bb42ac537d89aa15a42a9537b8f0221aa77accd11e0211dc77a53798c7e17129bbc55903be154a9bac1870eea1d728fbc10323ed4dce0ab9204a6e31d2c9a152078c4a16ca8fac07b00ee08623d9d1f50fb10d3e1a787b30281046608c9206a6df11349b6c08526d93d363168f4ca6db0364052536b843a095a9b4c037080e3eda9b3c3a707fe0eea00bc01d002e05dc2108080a6cb105c040536381124bfa967c087006203a40ac81cd008a1cbc39e87690eea1d2c0a08143030e061496780a5098a426440390dca6c3113492052a783f24a9a9afc41509160fca9aec49503d247629adc48d01e6033a3a8c44b0ea24d22900c17124011e5e011801d002e00a43cb4f619ec205023ffc53723ea1ffa9acc5af0bc54d5e20a848907e54c660be9318a6ab05f49a9c4250a794d3e0bd934ea6a3040c0ab84f723f14d3e077934d83d208629a5c46109814d26072844b01494d1e0ec814aa68b03942269343810e02929a0c6d50ae64bc299fc29701014cf62678558a67705ec99cc0ef04314b2e0bd82188f671ecc3b851f782ae47dc96553378c02129299ac1d9235d4cce0bd9316a663077c10c532f810a036405c532d82f603f4995c1cb04314ca63128672a64f1c54393532582e214f2991c17d1f294c8620b83f2a63f47641c592c0a63b133c2aa531b8c9a1c8298cc29706b54c5e210853ca41b01249065315802e00740405313802a006c04052f783de4bda988c45101494c3e21080fd09814c361d683d2a6171084244850b07e54c2602483a7220d4c1e14b85e2a60b0eac79d83f3260719242e3409382be47f2048c0910126185297bc50f25ed4c062d783d2a5470a1495152ff88ee02e297ec1d3057e02da97dc1d323bd1d0e019874287c30e9c2dc83e0a5f307c487e52f782e246ba97ac4cd0a5d4bce1ff83a707be0eec3e687d8a5e3193439152ef8ae6465a863c573218d408e365834920461c0224bc56f0aa5124624884970c290b5e16682d70c294bb60f791aea5d713e40a152e981f2116c04980aca5cf05c4287814ca5cb08743c88787046a0bcc12b425b808e10142dc873f0f22096a8dfc03502ba011420891be822b146408a814ca2b705ec8ad9218847309c410e8238a5c70a5c14785b2a5c3125487152df89824b76314846ea5b7104c24a91189eeb03fc7ba52d985a2099c01280d0a5af022405b4bb3973a0e745d952d5812a3f824e1c0db13854b4e02681111fc2063c0a54b0b96162eca968c0db15e14b2e0818140a11f4b2c8478b82a59f038404380a2a0cf166c2d09066a59b07a41774b0b96160c545ba51e586a647941ac52cb84fa09dc5b752c988e6229a962d2c50e794b1e07080e915994b163af8124a5870cac3fa52c1811a034295fd2bf175209cc5cc52bf850209dc5c34cdd882e337295ec07d00fe0d6a95dc0d91f6d1fd62cd85a10fe94ae67b787a4a56f16945ae52b582b2050a959c7d30edd4ac6024804516594abe34e86a90b3a167c295852909120fd2956c4250bc54aae06084a097f32fe42c5858918052fe65fd858717f14aa62cd85a105220912953c48d23b13e36262854299bb16742cf850b07ed33167a38bf6980b106c1e945bf807616fa5e0cb83162e0c545df493580c61f041e048e990ca3d1c1b048d196ca2eec1ce8ba4914f03e426047f5851e09122e9cb5716a20c5458045c396d62f041ce8bac8b832fcc60284f9166916fe085808f1fc1168e39290468a471ae47b143578336065c017432fa132016684183a280ab011402a8c7480af17ec30182ea80ab0cbc2d1804719322bec57e8049199223a42e18357247616fc66e85b700b2015c2e987f5100601542e0814e865f148c0238c99065e323c46889350466229a274c22906210d5e0248cc9008e326447485bf19ba148c35f8357065e32ac2748c8e91d3011c64c804919922bf457d88e904d200a41148cc50a363e340a74cc5809233240238c9911d23e0c64785230d7e0d5c65584e919ba10642f144e98d7e4a9c66288d109d20c5463248e9808e32641448cab0a4623441a488e88a47012466485230a3e336a291c5c12552)) (q (ReplayFast.packedGroup 6 0x712a80c0ab086e11b20b5c16b029d44769e7911ca9ff18fc36b85d90b8953f61828364a83715b421d941b295153ee0898152a9f353e45fb4f718dca10ec2b38f4f287e0b741548f7107d60d5aa7cce010de9539e31f94e6a9ef182417454f58f4e0c628b7c1ef22dd53ce1f583b4a387470c42c484784aa1ee43d7833e8be721644298847205a17caa78d23b02a553be8ec93bd08d953b60b7814ea9cf1894a7352818ad24a02a12c6df054210a4a1254eb904a0c728afc63b054a457a410cf6f104153a6944860926f9539e2ec8672a933191437286292931516621794588b6318942d843c7878e0ed29fed3fb27fa154a939cf2b1ede49caa72c19b0882156a8b6c30322da492a96cc28725b1538e07780cea95b1b549c894aca9b7064ca6d54e1a6fa1824a5054df8346536aa6ec6d50d5d52b6a568f932941155e21d85568adf189c39286f88aaf15bc2ab54db8ad60622a6cc6392971474e31191d2a9af1904391517d853a0bcc8be54d58c261562a69c03d00760cda8e9c6390852474aa68d01922a1533e7b793b2a5131b54944540382d6500a6d6cdad1a5e074464d54cd86fe1a8439154cb8b2e18dc12a8ff6a993189c7b145438302467c2a154c78c8612d433a54c5a79e4fb2a61c0cb19d9512e835944b0ab1530617f8bf68beb1ee443392728bdb17d42f654bf897e3e52a5ec2070406025406853d7a7ae20f2a5dc645206d52e6310911ca96f14a429384d707e952d614382fc9ff3165c2178ff8a71b4e343df54b38dc6193c81b54b1833a4642a57c43526f952b636a85690e3d52ae66981d11ad152a62b68f56a94f15dc38f54a5a0320e82a51c19d1e3d52862b49040a83b15c41c781a32839527e2ec8674a93b1b542bb9014a93715c40c993d0a93310d47ae906b2897136c26e944b0c29525e31484b5286140d63208579096a40d2a4ac307070243c2a49ccb71a9607446e7446b896a10c4235549183fe1c54100548f872252362bc92f0a917082c0e050f1871a43c2a44c6470b891f8e3f19386a8ef1b543279476a90f15dc39154858af248baa3bc57728ed520e1c7946aa9031b54292547f841e0e82a3ec0ef1e3951ee2e691a2a8f3193ca3bc3910e4551d69ed871528e736dc65181d11a6951c621a846ca8df06741558502a87b188489282f3053a50f442d546d833a0e040e247298b2e18d4217881487b70f6c394546b83224642a34c2b71bfd519e7b7868ca8cb18343574feb86123faaa31d3a10d5d1a362fa868d17ed518621d85568a070c1c281545f87160deaa2ece012249516e2148814a8b318f440a545786920c6a3c7c04f00a2172a12bc2570f1e1dbaa2ac7770309514e79d849aa5031b549405451873a373aa27c1050241513640390eea8970ab4154802ea8930a941b154478b2e18d440a544589aa1aba7fcc6351ff1510e01683c7281151062a385f706c550fe328843b0c2930fe31786bc987b30fc2248c3ca87b1e6415d5261a4c24ecaa1dc6470da6171a241c3dd0906213aa1cc181085e3ca2a1bd1d9038950d690a916aa8670aa4131822ca86310c4236542f805606a2a16c119035147061c591c09d273a4c2258c409f1f18a47c7542b8dae421aa14c07b00ea0bf2a13c0f7015950963118814a8470a4c17e43ad875a110a658cd4303a232c29edcdbb27b634e2a10c1cd1a69507e03b807506b13fa6515834914a9218e4318fe906f950761bf860b0c261c8ca0dc69f0ab5119622e84650c2946de1c691b6a8330a4c1ac541787165012a0aca2d0692295aa09c6090ab5504617382e50ca2438a882c60b0c1e184c882503da07a184c2ab4fc585ce3f14177540f9ffa09a2a06c3590669502e4318fe906fd50262da8e49048140ce3289032a80f0aac1c5837e8f630cfc1618fb90f6150161558fb28183030424e540382120532a00c6cb1e563dbc38085f10fc913d627a848f0ab13fae356830b1fd6156a9ffd3fb06ae15542ab84dd27fb110401753fb89b610fc2a953f9a3ca0cc29fbc02d07624f729fac2f3053a42ca9f9c3491cdd4fc615290ab27df38043f253ed8dde214c7b786cb0fca17c488e53d390a617c49e953eb830240ac37685f10bde1a1c79453e988320fca9f3c7a310394f967a587a323394ece181925ea30f1b9c8c352e584f64b923ffc1630ffd4c261ff9308869f056c1a7425b84ee096a7f2c6bf1fc942fe37390bea187014486152a588064a929b0c41127653d860e98f60a59f041c96752fd81be4d82934c08925f9490606c9240a46b056491a46858c7249a22f6c5ed0d09445e35f9116a7bb191c9ee504b809a412a9b1c0df26c54bfe06f92fe87c3102c1f0530588264c12975c15d25d54b6607892d8a7c7057c08f51e781b2479a828c29720a148de13b9236a47f09ec91f4599884a48c21d4c59907514f260b893c8a6b30a449ac53c5891a4f129dac29127691af61c386bc8f2f04b43cb531f81da4c7a980c41f2601125e21d8496a5df1b5497752e183e64b82427c635109d49c63129270a7c30a3412151e981be47a28e8c0eb23a1439e35f90e69077055c41d48398daa20e2419c28710654976142925c80ab010c02a52c181da4b02917c6d3245d4f7e3178f26a233104c88c4fb588263ed27d4c03d1f514f76369910aa7b7074465353a186164e829ecd26110794f5e430885f0de1) (q (ReplayFast.packedGroup 6 0x3b40404bad8bfa1a540dd8f62970b2e145d682b715ad57de0f18218abeb0a2c7fd55f386ae41aaaf8c1b3025606f484d50b38b3616849f0479585420c0c1ce8795216557be5bf85a517c957b635486952bd7107427755e980124f8a96ac11125a9579e21193eca9a7180c3058672a31f1b0ca69918eabcb03eca11502588424092af1cded1e1e162c78353b98bf64ee2af0c5891e07161c78155df899a1e82aeed1c30de94cde2fd9336abb73c1466a84771df157667848efd08ee336aaebc6d509aa5072ae0c43b2b815756033806b2baa14f2a97c4a92a5d575636a84cd283954be2af952f21af3fb481d90dd0d02435a42ac20f10a9416e3218051009610c482d4de180ce01ac29e46478c8e1b4c3c74ddb83a2376c23b8de098e311dc63855d38c8618042428670858b0a7416255d18d96425aa0ec04d00a214baa09c1a3283a1a843569412ab9f0b5c78e55cd89f235c2ae5c15d23d94d960289364904f09542de88271e8e4282ae4c43108c2571e1d5849ea46703dc07f9232ab8b15a40c455c383da483a83bc42f0e6a41dc2de42c7841e3d92160c2c70be20b02161c6370585186e31d861aa1af158486b55c18c9a1292adfc41507ed53e618186b529f156f634186ee8b7b1b342de54638d861b94306844128c5519637294650ab556ee21d856d1e6556e634f854d0e350ce619c81c0908f1b3c42355b78b3a1b5c1f886492a1e1abc2e5923b09d156d6055846ea8cf1b7c377885b10a6519cac24ff58b2a18647fa90aa8b5716ac3ea885921554fb62ce859b0bc5440635993ec8e270a8430dc7130c361a0c880461b8e0219f438945f98b2a186c21485f8ab67203c43588112b63218434443af8b96171c1d793e88587428412a9093058556be1488242ab5b0c34157837eab571ad4a68524d8c7641a4acd87c30cfa4932656ccad1b82074469f55a98d860cdc199828f2299569e6a281d11965569665081d11a65568e14e82f3299556861e484f28b7b18d42de4c33846630caacfc42f0a895116047802ea7a71b94a22511d8d1e1a1c34093cf223a4f4c37752ab8d8600f401d8334896f12dc955559d8322140aa06c6c300e200f401d806f281954ce218953292cb083c4b2504d8c824132a09d4130e45420e80c947e9f2f208c70090aa9ef74264841947e8a9306042178f7b0efe3fb47a385490d1e3e5aacdd125203241a2acccdcf1bda1c546f5510b8c7e442aac8c5952b21565e11182b2a73b19c49ce8672ab2b184c23355939cb616946fc52ed83b64bb2ac8c61d1e85563e1f5849aa9ab0674a6a8502ab1b551ca4b87bf01ee403aac5d01314b956263638a6a8d1340ac37685f10d11561e2b89478ab0b0a94a2c558380f2560603e8218a393040c0ab91c88e071b6c31c84290e051e8e3d190aa89071b34241557f841e406aa62c6cb29895346a689124aafb19147c7557b90ba46a2945c649251555e63308614aaef0fac29750a3a1461d72abac629297555cea148fc080b3208c1798058aae303bc066414d80fa0532ab7c64d09353d9e1078f66aadb10ec2b68552aad71aec31793df09e606f42375515aa2a1632867c61f0aba1a1c33e90cf21b946ae2ae8fd923561bb4407868721b950b69d2942caad306e42775567a3724dcaab2c3cb09d94cfe211933eaac7336c0e88d70aac3189c39282b4aabf133c24b555d83263d7a2d9c6bf0b654156312843120a9556e1158310a87f0aa4a1f555982f6020420b84210939555e34086f4aaab19d433c86270e4d0b26143822705920992007c76d0f1a003aaa9c085016d554607893890c86034aaa7c41d007e012c0789006a9470c3c1bf50538862414a424d4a310915536009877b0309517e155819128bd552e31494070d563de4a5d54f58d860cda8c1d183046653d442c5549870204d48a4c6c32291551e25a8643209945061559140aa8b131483044558812103422a5543876e0474279554182061d0aa2ed45d213154fe1c394c8aa7b3f5c95185c6aa630e1c37d4ff98dba3fe2a5dc6e72975510e3169442a87f1b94a1f4f8f8dca3e3a934c0dd24d1527e312949ea94f1b54a53446b8c5211aa2d4c61d0b514146025905090930e140ce837d0d3254c44244789808e1e2281cc699207154ee31382b4aa7318a433955378bb23ffa423c305108e42821d6c099075954d621084c0a9131b4ca445533896a126a3cac79517ed1f8e21487e2a70f12a49c355318c023d8aa97c8190b1954b670090a0aa430224a904fb18dc61b54357852f1f6205c491d814aaa570f542989480a3e3040c8f85529854a2fdaa87c6d72a1d532635d94c8aa4f1804793507ba0f61bd2a92c3ab07a546867a38fed2341542ea858394a59b07ac96655239d423a5c2c48dbeaa43074c8f6551f8c86127aa8ec2ed098149ee254927aa93f18fca4f49b18abe158c4d852778cea119c2e69276a313190c8c453eb8d8613ac27783cb27d5546e31484bd079619d421284eca34346842a4545b8c3e516aa8cc3d309e5545e304846eaa2b14c42754f6b883a13ca1b2c3650be217dc7b54599852e16629f5c13301010ce61768338901320247a493eaaa273ed42785511a132218443687049e7f1cdc79f550f87e214baa62c3052989543630086090ce5542e36b864b0b8d54263ca82baaa0f18fc2e45505a2321722a81c0ab031e) (ReplayFast.packedGroup 6 0x1db45cd8ab7009a426c41881091586058455a40bf97be03f401f80bf057a2e7455f85b9158e57dc55c8b93015e1a7435486ab0d46167434a8ad303d622147e0817321812e1e5ef8b8703be2b4a05fcbdf015e00fc55c8b93011202fc3ab87610eda2e6c55b804d21360404084811f15692e4e07e81d3158e57dc55b4b8781fa424205ec0bd01b203745c98bdf0cda2b0205ec59b0b3e107c1e98445170e1d343ab936d172603f45ef866d1582300c05d80bd0112072c55c90918d521a5410c81ab1ff705ec2774c03857a0afcafa8abe970f166c2cf841f07a611145c381cb23ce2e4c5ef8beb8cd22b5a5cdd373020e2ad49758b9a970f1d842cd85a1170e0024042808917262f7c55c81ab035e2ad4b0a81232b5e2c2a5c3cb870b36167c20f83d3088a167405d87550e9602945c980fd043201ec2f14b9b89ca2b3a5c9cacd03762f1a5c3c59b0b3e107c1e982bd2bea2e1c5c882bf17420a545c4c60d0bfa11b407a82fc970f0af4afa8bdf0cda2e1c0188abf057e2b025c3cb9b01fa0af4afa8043170e2fa45c4827f14be4b2c5c94be981fa3e125cdc0fd00860afc3368be91f0a2e6a5f4c27514be4b2c5d14a5f88064ec21f2c59b0b3e2d8420d8bdf07a62aec2228031010a036405291e70e9a1d240e5875301760af41f295f516a60afc3368b5487cb1d843e5804316d2101452f8b6309ca2c049b98b1f07ca2d5c0b082830e810f968fd8b69080a0f54b1183e509ee4a0a52fc40500861aa434a853126c213bc5ab92c316a209f49e190fb163d26ee52f89bb16c9297e4dd8a5f10dd2df660184f91665297e05784a714be2a1a59fc269211d2cae0578a8694bf06ec5e449bb815e129c43789bb14be2a1c0d681bb167d2a26354859b0b3e1a54af583d2950f18342cd85fd0b3e11b41e9806b2bda29c609595f294bf2cf452f84a70c1a166c2fe859f08da0f4c20e858516c5297e0da8b58937718341ea8605015e129c24f803f0d5217f42d0859f02fe02242ac858514be158c2af8a71122211b4a80802f020226ec0dd8be916564bfa4ddc9bb0b362a1c35585a1201a2854123909094bf1614354860d02fe15641ea8605015e129c24f859b0bfa168434a8a5f150e2a24b078f6313762854123823316a22df40dd961094bf1614354860d02fe156420080df0aba12cc044817f0c1a0f5430280af094e127c06f87ef0fe21d4c3a59363014a072c0c08be914be2b1c5698ad7175b1c542c04a5f8c1e1aac0dd8bad06fa297a5f4c1cb2c662d8c5b38be78a1e15f25f0c71d0af52f7e2cd859f0836580a5e8cbfd08ee2fca2d3c6b30c32169a5c6c16d26692d7602681111ff52d06354869509dd2cae9498186961b105cafe486f90de587a575c69d0d522b2602680510a5521be5e884f717ce167466e850f17be4ac45958ac90096013c5758b8d161a2d740ac965301b62f845f484050b7209dc43788850e5e595c3b48b4117cb041c0a14be195922f0e034806b27d92c36564804f171a01a40358be717ca33745ef964d161a183435485fd0b3a1a540d581b90ab23d8c5f185b927da2fa2564d64d161a2b245ae81b9178526de4d889b695935934586803b02563f840418bd117ce143c5958be509ee0564b298beb1682041c8f681430ed61d2c5f08ac901c215740524be197a22f9c2878b2b02b213dcb29964d161a00ec0958fe117d62d0408381430ede1d64ada853919ba2f7c0468aeb26c6270c9648be097d759345f58b0c97a359345868bd120d62fae0d98bc297c7249c2af894097a32f9c5f1857f17d61c545e8565797ce07d45e84be397ce2f8c0f58bd097c72d745f2964d161a16242c38be117c659560bb9316aca7593458681cd03a22d04adf8aeaac6304247f055bf809658c2a22c59d0b3e56fa7fdc5a10b3e00e4a2242d1850e0b447fd5651810e038c05152f985a64be2b27c75f0125593608e9600ac7f0414b1f564b85264532b24c1e10431591e02382770e79590e02681092c8657cab22c0fb2bef05b4afb563d83560424b1e564383c23f02b20c60d0bfa119c34d563f82be0482b1ec04d213558ee0c78fe0ac73036c0738ae2abe700ecaf955f1807657c2af3c28b2bcd58ceb1981cd039e2b6ab1bc6050c1e58d6025804f05dd586e2ce85a1050e09a2813d61b009e1814307838b204e586e355961aac672c7c0e98adcac6300ec2d0859f012a042c017562f851609a2b16cb23166e16e4596562b869208cc5b9562996ce2c54569923516695896b128becac47588c5af4c07880a100c60356278d524562b12cbff0b722e42b11cb530b722da2b10c28f242147ee2ce85a123f5586eb0d9406ac3f1aa434a84eaac3b0ca41a9561b833e06847f0561983ea0df2b0bc1e71f0920862d488212765584620e9610ac271094b0945c38c0a17f433986770b86585614b95e6ac270a549f656118c1a166c2fe859f08da0f4ab07c6ab0b3616841c3900cac1b166c2ce8297083e178ab05cabb16aa0adc5a85609884a4fb25cec2871ff52dd603c807727d92b165ba8b9d056e2b12b03cba516fe0adc568560584f609fc5b8560388c20f4ab00c6a90d2a13caaffcbf10b122fb2afec59d0b3e144c1fb55fb8c3e158c37952b7a56e2d42af9c1b70356426a552c55d154929e62af856314f156d630685fd2b6941ee2d0859f2be5169e83d85a6abf3))))) (q (q (q (ReplayFast.packedGroup 6 0x524a2947f596d21e145a8827d16c2103c3fa804b0b3e168401f808d005e04043a18b008feb1aa434a8049008a2d7c58f84132bfa13ba3c2cb690f0a42cc4424785809600fc354859b0b3e106c07983d30f0a0a3c3fa808102fa4faa3c2c59d150e2d7c2028bdf157600c42cd85a116ae42cc1238fa916aa0c4c5a980e316b20cb45808161024a1d7cb2340a78b36167c20d83d3088a2f7c55d86a90b3a1a545b184ef082205a4adf8b3d1ebe021c053874d100214dc27b8b671e7612345af857d09f207e458f41d9817607645b540a989ca2c042cd859f07a6111455d803f17121d8c3a787850152029c071800b16aa48fcaa78b5697132c040259373163e4b540e04b87852e3eb25b2cbdf083619b45b28abb16aa038c2cd859f07a61114272961516022d5c0b080a90e9a1d8409283132552174a5b2c59b0b4256bcb054b2b87a628ee30685fd253922e62d0859f0096023445c41d990de076451d80fd02f64ccc10c8afb0d3a1aa42ce81e903c214bc543c48b1f6928ee20e84e5151200fc30685fd147611b245cc8b9005d28ee07a86050c1a1aa435585a10b3e486457d804b011a00bc45c80cf035a046cafe850f093522e635486ab03c2076c08d41d990de07645438b271172414457d48b98b3e166c20f83d30d521a54277817301fa00fc2ce85e32bce12d40348fb514e2086445c81e1270a170459a8a3b177a0cf45cb4b27883e2c92543c86f150e2bec60c81e901de5604592c60d0d52166c2fe859f0d2a0f4c81084ee950f21bc0ec841b0d521a5427781730b36167c1e980fd007e18142fe859d096a19cc7da8afb00960f9445c96430b822a120ecc1d9150e2bec20d80fd08e6166c2cf83d30d521a5427781730b3a3ed401f804b11723062543c1d90b3a11cc7da817b01fa4ccc1f28afa923f1674025804f15da2be457a8ae10b722f8a1f2c69d0d5208640f481e10a5d0766239803f0c1a1aa435585fd0b42167c0ec84e5151211b457d804b23b202340f081db23c1076657d80ef0d521a5490e821903d2306205dc86f017607641f248b98d3a1814354821914be07940f58f5d0a562f820ecc86f015e076448a86a90d2a13bc2ce84731f6a22e45e848cb97fe11dc5fa48b98d5217f42cd859f083a0f4c306846d035a1aac2ac891f023603d40bd803f0b4254040178069009e22e410c817b0aee14f245cc6050c1e166c2ce8581259a178c5c4955483b321bc46586a90d2a13bc0ec80fd17be2a1c034859b0b42090c354869509de05ec034835901fa05ec10c81cb009e22e40f58b35162a2ef45cb833d23ed22e63558695066a03f445c4ac382ae47c245cd637009e01a417e88b9173e0afc5c548b98b36224c45c88b12c5622ca543c6a90d2a13bc0bd80af007e1a7435586a32182297e419821883b3106c07e817b17be297c0ec821894bf01340bd80af007e426c90c81490431247e0f28be6919721bc5ef80af007e58f443784e50b36167c20d83d3088a2f7c2ce84731f6a02bc34e860d0d521a5429588cb0e9a4db45658acf156e2b4427c8ad30356156455c857b0112074cae5856f0abe249453848cb90de13942ce84731f6a297c2e086a90d3a14ac057859b0b4229c409a8069123e0914465889f04662e0252fc76d0ec213942ce8fb50d521a74295817308362f7c057803f0c0a18340d585590af615f40f5871d14e204d4334806903960d6c52f8ab915962e6c55b4a5f808600c406c8bd714be2edc9b08bf494bf0364018817301fa010c05786050c1e100c54393c314be2c9c9618f9516422c8c10e8ac30cda0a5c1748b2501020adc15f889295872c8c3c68b37246e0afca0c8b24950f05cc07e859b0b4209bc040804f150e423c09a8244950f09bc9f643e58b3a11cc7da8b5f08ee2d845b3859b0b3e106c1e9844517be2aec9b6874d0ec21aa434a83e5160213bc0e0937325ee2c7a1f2cbdf15760364018841b007e166c2d084e5026a2d8c20183e5163e4f0c137824516a24fb413e8b6887cb04ac09880af009a4b4c84d40bb90de167405d83e516be3ed4543848916cd2a1e2ce8fb5015e18143068b61094233745b189bb8b0a2d921f2c86f0b36167c1f2841b17be0f4c22289bb1596479c0e580fd150e2cb40b68218950f4db43a6876124824dcc5a181ab161d26ee20d8bdf01fa02bc01f89bb1433014434e86a90d561a8c34a909b025613bcafe90c0937701448488833831a58ea1f2c86f015e245405780bd165606ec5e240bd8c0a1834354859d0d2a3ed42508cdd09dd02ee057886f13760f9405e80bb106624560db8a86906702f405d83d517aa2c443068605015e127c355859d0b421a5444288332c4a24545dc90b316f60cd418a8a18922b167448a803f2bda20c2442c6050bfa19d2416c1e3105902ee354859b0b3e1a5420d80fd07a6111405d91e70396221496584ee910b02ec2cd859f08360f4c22291e7039603f405fc173043102ee5ef804315aa101405f8ac101ba0a0405d888502da0764928488597be2adc0d58ab50eb7055caa040bb81ba106c5ef803f157202ec55b81d325f61d5c3b0876d173502ee55c80890502037420280fd008602bc026904b02da426c0808109156a1d0c0b08ac31f2a0a3c55f8abd057e087405d92370f221d6a05fcbdf15aa106c057803f170e2ae40448b93017e016c05c87570ec2) (ReplayFast.packedGroup 6 0x5242728a890c1a02ec236866f18310a6614c886f029210742fe84e51512183405d846d0cda03fc053803f19ba4bdc48f8ab315f22bb456d8405246a0a0c13b8ae526462b8248fc29910de05242fe84e51512183405d846d0cda111405380db123e4db43a6876126e619bc59c491fa5622b545658ab7080a1d6c13b8765ac362afa14cc5fd10de05242728a890c1a02ec236866f163102ee437814909ca029c5ef80bb123d084e2c48b10817702ec0da886f17be052405382130532162457a8b47181a024c66e875d2bfe1d4c0b14299814e21bc5ef8213024e057c05d81b50b42166c9f0814916f62bc45a2804317fa300466e866b2bfe2ffc13e84050ec9084e053815f017606d407b886f17be052420e84e5007e1aa4355804b011a0b447f08101023605c4afe8081053257fc137829504261d0c200840517fd02ee07b85a10b364f844378bdf0292107401f89bb0176553c8038051009e010402680a7024e57fc5e380a70b1210045bf8b33172a09c43ad40bb814e26ec0af886f029213942d0859b27c202ec58581250ec6084c51d858916fe2eec606827b19ba2fc40248a5f88023eda51dc86f17be2f1a50cc4051f6d084e10980a69377029c437814909ca2f7c48fcb110b122c4a48ac59b0b424afc9f0908e9173166c2d0824316e1221607892f890034dc439e478981e24eea3c2d5e901491d9608287428d830a0413c827f17064b0c5df45d3850609f45dc92c316f5091e026963082c7073c9b14149814e21bc0a48bdf17f105260a4859f10de166c20f83d3014e18342fe846d0cda058c5d185871749058e0a4886f083e17f42cd859f07a6183423686a90d2a13bc0958131007e091c437803f0292107c2cd859f07a61aa434a84ef0262456495485fd0c1a11b43b28163014e19b43fa84450b3a4abc3608f3b0ba619a460547658cda581413c827316e652fc5b745d38ba60adc2c38b7e8ba74ac479b84030b0e2fc20b1c785014d0526437803f0d521a540b18bdf09de04c40958149048f167c2d0804d005e4b4c0a5814f2136031c0fc93848293058c35491590b3616842e98247014e1674437841b255e3cec3b286c125622f7c3c2886f17be052405380db0b36167c20d83d3088a16742d0936d0e9a1d041378b3e8ba7058c354869509de04ac09880a710de2f7c20d859d255e3cec3b287850ba6029c07080310b3a21bc20d92af1e764ac42cd859f07a611145ef803f0b42012c079802f0102020c13787888feb039c0708ac08f131b0439e874b014a1e16567858715a11d966038bef08222fd2360c16702b22cc22e9caf30b0e2bd214cc049008e2e3a0eccb7d17e1058e5fc80a6829300d40188abc824f03a496840bb806600d458140a9873a2ee2053c86f03b2029c05480bb024e05240b980ef0432585c0f48bd8824f058c2d0804b01de049c0a481730b36589c123803f0b3a167c2e9808102560a640178219018a09b22e9c1630bfa181420d867482c7049c0a4866f164a012c0778173007e16842cf807f05fa04ac01780c5043105265a0812781de05ec0938218825b2cdc2028b2c824f05ec025803f01de1074040826f09ca2a2430685fd0b3a07840f488b908da2a1c958866f17e62cd460a8b1515a62e9c20280e30eb502f60f381e90e4502ee05480a7017621bc09385d3029204b401f816300a2104c05e8a5f17be28622e9c6a90d2a3fea0b1c12d15b208640e5816300d20134027891f15b62b84b0791f7067a0d445724163825a086401f869d0d521aac351869514be174c0dd81632181174e544803f0d521aac0e380ab1fc2046c0b1c1e515ed0526096803f0c1a1aa42d0859f20d64ddc1ab8067043104b62cd859f00f22caa093c03f0bfa1a5448a81b9035641ac0db841b1ec629c450c891e8153029c0ec886f0152049c3348914824f21bc05d80a701522d0420f859f0b360f4c0bd8a3b04322ba40f58af6815321bc20f859b0b3e0f4c053803f0c1a17f407780a9024e04b40bd846d11720862096c86f014e02a45934127883e139459240a98cd20762053c1d9017621bc354869515ba029c054866b2c1a049c5b284ee824f21bc0ec80bb15ba02a4053841f27da2d5c5aa827f16c203ac58081610066167c2cd841f07a6012c01f860d0bfa1684145829116a62d442e98047024e2d8c236808d005e040409087630eca3edc9728f9f067a57f458f41278a622d02054c59b0b3e029c20f83d3009600fc30685fd0b4213945b180a916c211b420680ed011a00bc0808109024e04b458f86c125520574137829705160a545a88b5716a62d5401a833d043a03ac3c440a98cd2029e0a4866f08362f7c3c28b510d521a54b0580a7015213ba053cbdf15762d5407187852c162da42ce8a8716be1014024859b0b3e106c1e9844501e62d4413e803f09ca56fc5b180a7167a2d5c04381751e6e02947ca815d0e9a2d4cb118b1f0f1a087412c82bd278a2d9a0a4c14909ca2d8c4dd8b6082932da45b0840f1602052455d80e5110a1fd40b0816316ae553c5b147f58f0a2d441688b53008e2da413e80350e7a1d7c3fa91fd16791fd607892f916b50526580814902aa055c0b18b1f16c6107429e850f16cd05265b087f501d62d540a482d316b50526025859f0b4200fc046802f01da1aa435592c1019a0524419811a82931814306859d03f2)) (q (ReplayFast.packedGroup 6 0x2be457685b915c1058e33684212c36592c0b1818382f610841f2921882c7029c2cd859d15b62be45708ae5067a239452588e30b4a417c1468ade825b02ec071801716aa19bc5b54127814e0edcb0f40bb81762b2c05383b70d521a542758cdd15a502ee05d8101814e0edcb0040bb956e02ec27b84f915a62b3c0808ab301be595456640bb81762b3456980df1566040600b8abb02e6035c9a640bb802e2aec05383a7156e016c02f80bb15660374560866d15aa06ac55c81071726050c3b787db07c616e43b240bb802e2aec05383a7156e035cadf8ab9020e02ec0808473014e0edc30686a90bfa1a54237930f09d502ee0b9932a802f017c06b80a701c2036c05d8017258e2acc33682d115aa2afc0298acb074e16e40938ab7025a2ae408381cd02c60f8c25192b482c7014c56580a7076e183427c8ad3159e123421092de825b4ef45694127802e038405d80db15664b1c56382d3278a2b4a00bc017024e029c1db9640802f036c00b80bb0cde2bea080c05b00be04b2029c48b04ad005e00b8695014e0edc02585bf0d5213ca00bc04b007202347f080bb05a219b42d0859b27c2014c06b86ab002e058c06882bd05a620fc12282570202091c5bb41018202029c30686a90b3a2c745908b23165a58b410e83a7246e29ac2ac81830f15095e2ce859f2705091e122808d0072091c9538b15014e16940258039011a3f84080805b00be035c056844524520f040534245817619b43378c1c82c7005c0258039011a3f8408080bb0cda16842cd93e108e6123424581628307029c01b859b0b3a08742d2872b03062a6a0b1c6ab0d2a1a74354946501760b4402980d7014e00dc307859b0b3a2e5c5c08b49166a2fcc60a821d02c60e9c2d285b907c2260c54d87d903ee1cac1bf818314cd058e0e580cd05a62f6200bc017039607348ec848d1691005e05d808d009600e47f082d101ae058c0688473091a122c00b8b96825b04b40a140178d521aac09b811b020202ec02d80d7048a4ad40a085c1067a005c1498bbc848b02ec3b787db17e6029c1f0866d1829084e1d383de82c702ec046804b00723f8435486ab026e046c1698163020202ec168804b00b64ad40a084f7288a2e2c19e8bd3176a4bac1498175204a2f5a0b1c0bb05a60af402582d10b42166c9f0805d0ee21e440b18b8b0b42166c9f0803900ba035c19e8b77176a0874149866d02ea09640408bdb082a16e45e941638f222ddc9b58b8a8293095c0a0412d8ede1f6c1ef40bb8fea58e40258039011a3f84054c0a7076e1aa434a812b09e5029e43780a7017602a43fa8bdf0f1902a6053886f0292139405485fd15121834236821302be02ec222859b0b420a64096826f02c628ec3c289bb0e9a1d84092937306262a1c1228669211e47ec5e0478584de0a0413e88b882c717f4437814909ca2a24306846d01762b041408162853302a4109886f029213945448445014e0a6451d8ad319ba2b2a14cc0a710de052427280a90f0a1dac2fe8a890c1a11b410984450b3a0a6455a810326e607443b192b50e9e13dc9b68f3b15952ad64378149083a2ad45f995fd16692ad666e8b2d25ee2d0a096c0a710de052427280a90f0a17f4544860d08da084c0af8033088a01241ea873d080a058c51d89bb0e9a1d849b98a870cd22d2c60a92f702592a1e60c8b3925ee2d324ddc0a710de05242728a89088a084c2fe860d08da058c51d80bb0b3616849b6919b137619a4ad78b8493772d2c57c93bd1829058e56b866915a902a60538213017621bc0a4841d17be26ecafe8b5d2bfe2ad402480930ec6058c2c480a91741058e43781490426029c5ef89bb16ba2ad404987630f0a1d5420e95fd2bfe01240b8804d02be00cc01f8bfb0802058c7db8af504de57e24ddc86f17be029c109815f006602ec0a48a870ec626ec5fd8ba5166601146068cdd2bfe10047db828104fe303cb068bba937721bc5ef8a870ec6029c05d81490b122e845978bfd008a3374aff80a98152029c109815f006621bcb068bff13762862543c213014e2a1c2c49373165d2a1e109937316651e1643781490426029c3af809309ca2a24222878526e62a1c5ef8ab516ba2cbc2c48b32956b029c5a28589168d2a1e0a48ab9156e4bdc56947858e961d7c3c249bb817616742d0826f04d24afa3c6c0bb014e03a40738ba0842721bc0a4821309ca337458a421390de052427280a716262c3c10980a7017621bc0a484e5160e1e3458b9615073a2c223c6c86f029213945ef8ab50062029c02480bb160e039c5448445050210144dd8b0923f61e3458280f315b24db415f874d0e921d043a9820d2aa526ee05d886f02921394583839d014d1e3620280bb10de05242728b0705022f7c55a80a70092039c5448445041600fc0be878d15b2012c812828f16060adc79b81c102b24b5457f478d90de0524272841d02fa00fc7ca8b050b722ad405d8b0715121114302860f0b3a02bc9b682bf05d21d3445d878d010248dc147821d16050a660a4886f0b3a26ec5438299168526ee576891f99ba2bda14cc59d150e4ef45f940bb90de05242fe84e51512183405d846d0cda029c105803f0b3a0a640258a8705a242cc84789bb277a4b5460a8bf3080a58a214cc91f053226ea51dc0e1012646e49a149bb90de052427280bb2916029a48fc5fd10de) (ReplayFast.packedGroup 6 0x13540268c6f00a2331c10f83b704ba3d7423481b118c20d560818157243509763c8821f0c7220d480988690fd612042fb842726fe23640bf8367033a23ba10fc7910c721c2436d8051009e0084025806b088a12a421483d310f6236c8578ccd198e32545778cbf0fce1fac2c1844f074e0ffc1aa886909ee087c8bf919d0d8e0f8c3c9825c91b712a402688db125e083c68f48db895221ec222806700ca074448e88db08a208646eb491d80ca006c05648db80ce019410c8c2e90f7012c026887a8f231c2441a806500360084035891311b621a4435907d0e6e1e4448d887d12060f4c0568913003e01a448e84cf0d7613cc09a8243113a23241198f4108a21124618491d90fe019c0328a871536086448e4a9b9226007c03484cf0d7613cc09a8243113a112c61988c8950f012c0268d63199607442c8491d809601346ec8cc103a2355243ec835086a18bc9bf9471036a4f7a3c8c8db10ca40ec01f8903099e3d7c0bf914311e23e5c44e47098e121e4443e88c911b6219481d8f4b1139236e40e88da90fb1c2441a879110fa2474809886520763d2c54d889a90f7358c43d8cca923b2a6c463487d8e12012c02685630952358c665888d10f7019c032805112391e46446870910fa187c2b1887b00ce0194028804b009a1e442548d631996247610c8dda8f2323c43c886f290fb20d454d890a90f720d455f8a871206247443e806700ca21ea543c9190e12158c41a8a87123b160c26a94d48e13166c41a804b123a1b0c544891b111e2ae41838abf121a12a4214946f118202d466687090b061b149e94abf906a10d40ce937e95732474544888f1236019c03280510096086410783971909247648e8523128d2ad627c8ef0923b24644a3838511fa234c80988651e8e4ecc454487b950e247410c887a953710d48184a898c561af2295c4d500a2013488f86930a5522460d89470906b160441a8890929b357c23b8d64925f019c0328218906b019c0328835043224bc43f89111236083c2af8dea925f2a1c43d890f123b012c0268589199a07446b2490f9102157c447483580ce019410c883512222204107887a906b007400d804b009a20d443f820f190e37ac3c2855d1af2240c7ac81a891070e14793483580960134543855d10f616246668d6503a220d443e487b80a2012c6f18c8708ee377241acc3f0c5e10bc31c86db003e01a4793838504823d34487887910ea21ec44193b3054217b430e8834921f202447e49018b0a378a448c58100ce019400e801b112224bc48e8a870aba157c487894d27be0e1410c81a91202083c7e64a8780a2012caed4a67a1c2432c4204a4b802a0abc9ca4a3b85ae554224dd5470f7e0a5425a86430862126c9c6841927d926eeaa387bf052a12d43148431292e119c07b83b7014e52ec17e49838932124c30a43358d860cd24a4c50f0f55250e8ee821892673d4c24c938890871a1c34788430dd924a62ee8fba923f42e406980cf0982025c3229396922f005499f4801806220023edc1cd02850f7e3ac87db017200341ef43bf874e0ffc1df4321851205d419083509053122c06745bb8b7620a423e4909819619441c590fe91f30e7472648e781c24d0a471c1710a1214f2467c0150d4e3de481b48bd9baa0e7474348a588120eea19bc6c306160cda437c16d02224d1a3fac15d02851d9615680c9013d151e3de8861101e217c2a383338bd21bca094cc7f1b460afc6d54071a05a3dbc3f0406f85425424850403b802a04d4361833302521ab481c4039806e112c2039106802b21bc452803911f21fd414e82f3007600548558932802b0054429885f1ede1f245fb839f05fe0d1c95540398072005201ecca3057e385a00ac8cf00e201bc1ad87f512661d9400a88bd007a229201dc03b128500f600a803d05e608cc8458df485870a9416148b98d6e4662444c30322bd21be00a88bc8c370a9430d479190a61e367b78f2b0d1101ce0a7820680db01143ad403f8d66436201cc3072819005600a86ff00761c9c01c803b128624242b1803d1c1a00fc45282330f1a233a01fc7f5126500e600a8039007e11ac01d8943007a3d34499861900da00e401f8073122e3fc4494843525be11a23c6c6c30f1900ee037803b007e01cc35d84ed24aa13ca3c6c06f007600fc039878d0f211fd601e803f0d7e16d631285b4802b00544a447d98b2a41923c6c4cd0f191e4601d803f09e5005600a879111111ed626684f28f2301bc01d803f00e651dc3c6c53d09d91e2e26292668f0b074c6914765919e0d24473401583960054037806d007600e401f807100e613b41ac8765043214f426684f30d760e240e44765807600fc36192ab0b7f1ab427940158c9e01bc036803b002a00fc038807305560e3427685bf1eda465c29e85730a16033c7e282eb0cd617147c045bf807600fc209c6930d3e13ca1f2cd750e2a35e21e0cd751902346a168c1830edd0a662b680ce84b31ed49d94257809e012c309860905dd091e2099524848b067c1879406830700c402192ba82c7138427386ae8177005c05d8101036e04b60de8b588177029c1db86a90d2a13ac05d812d01ca005c5b0817b01b22bc406b821903ce2f52096c0d7014e0edc306842125be04b405d80e301b22b8c2468ba6825b02ec06c80d7025a058c029891e82c7058c336961b0306))) (q (q (ReplayFast.packedGroup 6 0x1d0a225cc57089631642248c528897112c2268eec98af3bac62b84511e0d31c664f84771cb931be13d827f1bf100162038004947728ec7254c678c9a15ccac74c638aba462a630c3c5005d1a2e310829d0db210bc31e868b102a203442d90610d024602345c68b0cfe4a4262ec63524c530fe26290f52a8930ce15086212b7a2fda618c181205a3dbc8a98f308d4b207436586a510c914ae215852a9833449c38381f50725302e0bc80fd122d233e35588ce980f15749b64b3980962ce2601c223048130063068605093d2fe62d7939f26010006022922d017200043974bef81f2106c9a54be78b5e3ea25f1c4f917c3040c3ff4bdf8db245b25edc7af06811cce399818128991e160e7878497a700945e94bd9845209a25ebc303060a28125eac4570c024cf25e9c02306212f46027828b01012f0615094fc904b22e44128f40977b16944e64bbb8c0617ecb1a4bb784962ed6365833e974f04140818d12946736dc6ce831519d12826519830114111bae215855d0a8917a62f486810dd615025d2c6b529892e8e21f8441005d2e861848242973f20647b34b9da42a43ba5cdc4a70b9a41325cbd1cd1aa12e4e0c9933c971f15c49134b8b86062fda597c43f165d2df62b18b7c88ff164423f86f296e315845b84b898d5e13ac5c2c3b7014d2e0e187819f06f12e06117834706612dfe7fe826496fb1b2c1829401279e2dee42986f296d73ea45b58f8296ef0a4414b833496e712ec17d80c3043f087c33b4b718c3e49948704b6f8f1e24fa5b5c5d90b612d9e7b584ee96cb1c047a490ee96c74d6432985ca96bb0f4c35f84ee96b703bc9704b27a14a20720a4c10703a6061a05bc19d164d003e8908b4a80172d2c376902b101e46b2004c273001e1d5c05b8009001605225abc1e528052d560f58fc096a7080c2f3820096a30a341984b4d8a1615ea5a5cb51169a2d2c52a4b4d90d621742af8b4c96a35324435881d0f7a1a241c28a3086c31a3c1b04b4d8dda40ac40e867d0bca1bd452a4b4b90d620725a4ca69140e16a44d44b47a8aa1d525a2c13506692d0e04880ac8f4b1a7c8ac47958d6e08cc3ca909f299e1e925a0c20f07452cfe21983b495b32b644274b3da9d63d02419c6210abe1bca3f4c6cd07ba18d421784c50fd211f200ac01510652ce600a9024966b00548134b31802a41ea597c01528c52cb600a93d4965700549b24b27802a502a592c01522892c8e00a954a96430054aac4849802a212258fc01523112c7600a8f7090c700544314b19802a4ff258bc01528952c5600a9498962700549ff4b11802a3faa587c015271d2c2e00a93a0961300548034357802a0d5a583c0151ee92c1600a9294960700548974b01802a44b257fc01520b12bee00a918695ef005485e4af5802a40e2579c015217d2bc600a8dfc876700541d94aef802a417a418c01510612bb600a8f1e95d300547974ae5802a4022571c0151fcd2b8600a901695bf00547f04add802a3e52017c015005d020600a808095b7095456d4a3b989a0adc702409d813a110a41fc6e329b90b9e15586e71f8a0bbc17380950132199441f86ab14752b6e2de8ad99fa63f7a422c38106611a962ca86b70602211234bc6a90d3e1a9434b94f095af056c0a045438092150a4a1c17912852b3e183918e95971b647fa4ac78dba5612560c6b5230521ee308887a9497026c5254abf8dce450255cc619220120a60779616875f18241d744b7886212da241c635090511c60ab84708ecb03cc414421387fe084a21ec43d0ec92ad606d93aa95370e3ca094a8789ae53ca52fc56d2b81241606c955291eb1b0c89d43318d860cc246dc5692bad2246314927690fb07cca7745f38dba17ca43dc6032209210e36b928a906b1b64a2d48138d6a4f5a3c9c6dd28b11e46a288e528eb7108c8464709806e4c2201cc015084a0a5482f40058896001c3a680a5000a003401c454381d2297a227d03b1e8e0c0c92585eb17ed097600a819d252a502a106c04b00a2083424e825d0afe10eca8f425d911a08347a8892b04ba08344a5804b00a2087c22785431106019c032804b009a086439385659ada335c0e88dec8a8715742af8883121912066b681d319ad113e2278481085623f4295c181233e1cca240c8ef0302150c8cf91771085113e2ae880911dd0d9e1c2852284bb416c106421f8bf6180424f420d929622343c88709106a0144027801f00d2097425684ab043e10d49bf8367089e083424084771b4e090c6cf8271106a10d49bf80510082012c3ad8c5d0c522242240c17f26f6404a106c79104ba20d4384821f086a4dfc1b3844f095612b42c4820d03a218a4a38804f0096325c020801f00d2090c645803504e23edc3b181b126e6318a227c44f0b1212021b3c1ad06cd1206028804b009a319c23b8d1c889f0144025804d18e2357210fc21f1215097603587090042113c1e9879110f6087c41a804d04ba12046a9425d80d61c24010844f07a6097410f8791106a01440e8901310d61cdc2c985310a56160c55a8904890314fc028804d1ace356c1d383ff0e4e0eec37487d110261592227c7090f2220d421a937f033a05fc43e844f12721edc47a444f928e1e8c80943678c5251c212ec709106a0084025806b199a160c26a825d197e0f4c7ae862928e2012c0da8cae84bb20d40258ccd0b06) (ReplayFast.packedGroup 6 0x421684286f2a1ff44e43794d2f997a35440e98d92993734bc64d43e3874e0ffc1f150fd8fae0f8a41dc83b07be1dba87cc74b11cd1f6e08387daa1eb1d2c9a450edaac637ba7d6cd0f197e35c2245c3c1091a122c97a400581ca00127cdcccb22dd32c66588dc49b4f05b47d64bd780d2369a394c6dd0e5128265eb8a0896e719145b947db82b21f6a7c0c0971f350b7e0f882de828b055c0a24c6789a23e0221cc43918cd2fe61488bf8a19709c49df43c788660f1a862c6432a652a6e2b88a9a950f10e454350c18aea56da57ac6ad15e916ee31a85ba9003038440050a58d6a577258bc6e5162d36a666b8ded039e3652696cda91a5a074464c4b0f893a42942508051161d2cee58d8ac3167542468488f14a17f1b54a4341f78aea1b54a4681f725e942f60ff850f0409383e6878e0f1d4942ce0fa88bd917a395a852c49d0a0e183430284a0a13f15d424e4ffd9ffa0e520a4c0890291426e68793731ae142466f785891e11383e18a8e0ea11f15fc2c18dab88764cf26ccc6bf248d358e6b18d9904f636aa7cdc2db1f353a266358e84987b30f422684511d1142360ce857e97472e8c99e4f0780a24c0c1f68f0697432e84124508b81e643f283dc1bd1e49419621b846e9ab7037c0758c9e80db01b46298d3c8e3f356c38f4d1d9a3a3e926adc7210d42469a610cd5b1841417e0af815919c941661ae8184a0a7569c6e3505186564a5a601cc030c2934ee58594f4995332a40e88d3a85bf0b7c87649ef8ac615744f7504b863e0e22667cccf1bc940e635a8f38a06f10d48b45021a04239b2818cdc70b123afa813d65509ca11a26adc0e71ab540961c481c2a04338542dc8e5c993b13940de84688bf717eca8b47df993a1f7a004c0dd0011405e19e8e86996b362c65a81d31a8d40261a493d8a00f24342ae892c939715744e54ffd89d20c4411582e893cf279c2af89e2890312046ca42d385a63d4a7fdcdd5221e364a70dc4932b9d260670d898118f6074468b4ff5ab2639b24c0c1cf039a31d24bac98112ea157c4b843238646446a7f8c43120613f360ad8fcc811f023c0564feb886e027a2add0b70ab53f9e7c18bd906693f865b38f789ed717f4306846697432e847d24c6195c631847b54c79a5422e0c63c4ba19742062a7e9c71507813f3619e80089f7705ec9984fad83ca3f02636c04518d93ea618483349ee350cc1c94f0ba7f63c2a3c8c7911d05391e0be8f709b87391c6e14f9f850e2f627bcc4cf27f644aca8c4ce195c23de262bcce118ad3e5620b83f89f2710741e94e55869228f206ac09901a931ae72a839d1ba108f6872823d18d53e0635f95a0807b00f471d4f798d7e56840174f758abe1a2a508d315262606a2505ca110abe282a7b8d2bd0a793dae0178ae1076939fe2af856314ed393e6e58e4f073a39fa649c049008e010c6494e9f8c565022617c24124063a7a611cc23185d339e0e88cb499bf103c7264c6d809231b262bcc5719be056c6734f378aee15a40d44f2f84de09ac6434f1f88a2001a611c0e7184530be61180eb01c630ba785c027285d3c0e24e84171e05382e20b908c84fb09f413d82831c15388e73f8d47067a388a2dfc6990b7d26062ae856313013556301959481db03b40468d5523b1391e7238e709e0f08a40174f038c9a3bfe250849d08720fda64ec0e719391f7e3ef8c9c9b3707346c84ce182be33826b1c27904fe366a3efc0eb1ac5001e00387df001b00dc3a0874d08a24c4400691068fbf1d343ef4e9f8b421aba723c39d1c8d37fe5e981a8926b00d42d2840b126909f66ff827d1d3d35f60278287010134be6978d7c9ddb327c6bf81d31a6134be0e98d2e9dd732f46ea81d11aa1393601992c49c83482455a4e3d812a07c40d44daf880e1d4262bc16102be055c68c43c18782315a3c2c20f0f09320e2c28e6298fb3e4c9d68392986b30d478584051de530d620784011dfd30b69b78e669847308c07080e91869308e61680e51b5d30866108c7d01b230b260fcc231906039406f8c1e990730bc06c8c829847038407480db184508ee11d83349c3735ec64481d31a49333e66781d11acd33860b2815919c1385e2c48e669c271ab47ff82430669338e77285891db532768f491d11939317e6718c5e970b04d45c2918c9c23489478a8f031bc9308607080db184137f62c38e669bef399c6fac5871cc5378e7338ddb8b12397a6ecc2972299375e0be925a9b4f019c1ac4d9f8abe11fa6cecb43012201945854d799a7a361c0e98caa9aeb0ab486282e89ac703746414d5f826a07225c2c28f29e91e5e3618797170a48ea6a7c04f1a9d35760e7932e98db010c6364d5b81ba038c60f414582060512685cd0b0b0e34321d8d11907e60ec42794d55a8f203426a9c0850145353e585802f044253d2671c1d119c5347e0e88d4e9a3b43e4a7a4d13856e273250cc04914313336088814e999707b41f74cc782da03bcb244cc18c52414a65fd3510a7932be41d91c726e5325e20b9200992b00dc883416b821205aa645cc8b1c7a09e46ff4c8b84f609fc6fb4c87990e322c14082731c35322e6438e1104ee3902643c275050609fc7094c85a41602b2640c28704c931e68b9802e98d70f240174c579a2635d40e88c7887830f040e781cd18d5002615f80088f0b35e43c28c868147559c0514c5382c2)) (q (ReplayFast.packedGroup 6 0x19e26f9c28304ea09ec6f95243ab2e3ea415942278c06089c6254f918dca3e4280bc64122ed374e2c092430b0536f667281d118c9035630a898301a9346673b896098ff1894a044c7792d21b2c4c54c6998ee31a463f81d31a3131a60e781cd18d132a66548dbc9b6b38a480b8d509a3f56946da4cbb9976347c6e952319d7e3aec2c28eb6a3e319e4918867692db47c477049638cee19e431f85e292b3455c20f84ec92ab1aec96295de911325544b18959111225b2968c57d2726160295dc6410c8616027dec6931f7931e608092ba834331e40d0802e9657133497a8b2b0a514b3613b8a18a59307ec45e4377ac320dda563cac70f75387e7378d3f067a387a278c3d10d7e13c284ec9a31352264416189ce88db11b474e5095a13a395a625cc4b04c93b0630190949d5b190c9dc8676989724a4136446d99aa39946b58fcd1c6510de31486e7086e0ac42364bbd9d82380c7568c4b177937c613c827f04e637c2963c4d9061e046a729c02f15ee55da712ce53196e3a0c6a58fcd1c494b160808fae8a0f144428352bf857a0e5272ace551435124606882b3092141b6365906d1eed4af6266951329013ae626784ee98073ae427c8d428c5b49b4148862d18054aee23284ec8f630d2452146378d9e18dc3d846918d6e1a42923c3951dcd47160d192469e5b41a479691c4a55f05fc8b552ab869250d28b7c6b722dd44b689695289f8f3e547e345f3898a17ca954c4010fe54a9e71b8ea519b63f346b847b184aa0c041a487b0a53b1ad450e4fc79f8e0fea945ca9714562a344f98aad14aa3fa4945517d8c6e45f294bc2f3053a0ae27a1c6211e854a561a9911d1d0d495640f91b1136944765108349148d3b5e1548ed6999b081c66682049f7b1a7c27848578d9229822a3d11d0a8e215c7de9254a5271eeca944f999f320fe2945c3010b7949de46790f0a4cb11ac79d90c4a4c71afc2d8525586c25102415c62d24a916f63688255105616f259acb35071655d412b8b22a48f2cd4122838b248e52ea428c34910a1491ead69246a4ab0f4435f9408a48f110421f8257005d16ee1ee85ba87b708bc7a643d987b20f6a355c69d0d5548fe85586ef0c4227325efc6b517bd48de2b8931ca46b00b4312823f0c2a3d34221522d85560bf2233d21508cd48a631285b10b6a194c601502b82ee382a474c8e920550bee7e78909009e0bea912d12310454876157830d0459389e7428e271a9937363568dcca42750041a49212a093313c72b80e32091389e19e8e269f9b03747e652158c02182433850499cae354465e8e871f9a38a202bc0572091482eae9951ea413450490c4d159a2a3742901c1cf23cd39de1a489689b9b2c0c1bf4b89960a1562355c6950d561aa45c44d8f84fe0a0473b4d8b9b16372a6a4ccb71a96074c6c745e19a9237322efc5e10bbe0202900c087011230921b9d23906e60ac408d802ea3fb42e4333865b27153fae30086090ce936461568fea997332e46c881d31a993e8e88c8fa325b9349e6938e64a3f712d43219329180947c676d85851dc93c3e24c938a9ca33a046e6839d1ca1366e3b2802726bd34567878d9b1a2947be301860b0ce93e260829375289d362e6c581cd1a8d3c3e0e68d4c9cc3052494992fa9b1b03dc5a14d499a9236322d5d30d23dd000e30c86b30b55000691680010e5e1d5c0018f889b633c3c6b684f91df5349e73085871b6132366468d2703a236824e5c247293e3cea4d8c9b1139626da8f7c24709493b56a93933c9b9f3b546e785850b0e372a8f4c0f9011d478620d84150769441631091049dbb185404895969dab373c76a85891b993b5e13182e89b9f3b7476b858b1b9d47765f784eca33349ac6028674920324048cc51d1898a003a8e3c1930ab1460ea6491829bcb3794af15187a30e3c528dcc6330e27188438951ad855255f28d3cf47207630ca8ccd1991bd5467e25f84bd0101466e03e91eea31f19648c751999e0a162c7864f01899e37a684785549bcf3b842c38dd49bcb57846f485851bc9240678089011bcd3c062c385891e012d1e0838b46a31f198c8c5c0f9168546263378e64a30f37bc2c38f10a307460c3938ebea3071c9c75d85871b8d460607995349ae719646b9517f9e561e34ac54b798c02182433b4935814e24d43848b78961f1b54361864d161d44be32184b5225e1efa11dc309047545de9058676a2171b5c885446d88da196430a5173814e11442248acca2df219c3d3886920fa08cc18ecf412a860c7248fc0f3123d45b60be8f7c9ae7198c30a4c8581f232125b1d3b504422d8a4f7c247293e3ed24f3c9ef13cd3446314950115e931de6888c7703a235ca8b4c425084219d22eec63f0bba17128a9cdcf1a9607346c744a58c8612928a2c4212735450621284210cf144ee053840b07fe2fd289cc44f0f8a3d92897d38b093d44b64309380a243012c028849c86df0c3c1b78b1ea237083c6f5510f8c825272250cae509410bee17c82fb01010cce2af83329eb7187c2b184a908fd17a637985e90de115062af8f5a8667447400595b310ca150481d83329fdf18a4a634f5b9fde3d6c3784b2786922c9a7a4d3b31e92002a883c8650015441630c89cc96bf4bcc5af50b7a16e0b5a865c17b1f811e1e3c390ca85ab14e429d931285970b2c16a8614a20337ac6b581d119a9) (q (ReplayFast.packedGroup 6 0x2e261ee8c3e96f71b0c9fc4b75859619da5b4d42927c250641984b618bc619c25afcae52b1e00ba598c62516612d6633f8f3496870e048a44b37812a4e9a599cc031d6116ee36685ba96630a6c3024b2981e6438a000c0011f212c7e0008c04963b000496246558002195232bc0010cad2c36000901681ab000406a4af9800251f2316c0010c59141e0008506892300042484437800210da57ac00124692bae000922895d300046c64ae780023c3a56fc00123f92b56000943e95a700048d64ad1800255f2566c001225d2b16000918a957f00046b94abd80023b7255dc001231d0dbe000836e859700041654ab780023212559c00122ed29ee0008e1a94e3000491e49b7800236724c1c00118f925f60008d74926b00045a14933800224ca232c00108c924860008982923f000455f491d800255d248ac001123d20fe000883e82c700040b14903800250b247ac0011f6123460008b1e9197000458e47b1800252ea3a8c00127491b0600094b28d5f00047c742e180020b82355c00127311a9600088f48123000404842d780020b5a08cc00102311a8e000929a8a37000428d469d8002469234ac0012475137e00084de8c97000478e461580022ba2086c0010219183e0008f8a8c1b00047d74605800218522fec0010d5d174e1c589f48b6b1b0c11f85b48b87180c30586708943193425045c18c9a48bca668f3b0c2655ba2d5caad07ba2a5a2d2c3c904851686a0183c083434a840d0446f8dda4674237459f8d6a1acc506459d827e0fbc691407180e22dea2cdcf53000203c485b446f8d9227aa173c7b1143908f66408c4a844f18ec8964211a41612720eccf1b1f3104b6a4b8fa2824f2e2481e4117a3f619e2080cced0b55029603480a4817b0b2411340bb8c963b5a054c6dd0d49029e32282e6814b08f47eb406186162bd2029c6a11e0d005e35c8e9e801b045c6ff400788062f8a000c6950bfa183405383b7000200340808007037206ac0db8f6320d611bc483400d800217f434a80170002049c0bd80a7076e183430785a10b3e003407e8421020204ac0d581b7005e4b7c6bb9250801b003409380010d3a18142fe86710cea432c0808a71017a1c9a00bd2ff1ec500360008007014e04040db800d08a22fac8b9400d814e0edc30685fd024e000408081b708de06e434a8f63166258241489613000e2b144db4007800204040dc8bc88003029c1db859b0b3a16840038069009e01445e180012c462da44988243256d00060038bc300a2013c0208069014e0edc2fe85a1000200342228915230a0842006c00d000e166c00085c100ca012c026806b014e0edc30686a31216157422886ab020204d46f08d21002e45cc55b8ab325be2af40e88f510aea16944be4017923a001a006c00703b2003400ac4f71bc100060038bc300a2013405d8065009e01ac0538c0f166e2fd44658159000211cc2608445122a1c22000cbc3009a2cdc0258af903a205640278b9900a244ec05d8067008201a448a8001067a0d645df400d9786014489d804d0176013c02080a7006e2ccc5ca8bf1181e056413b83a70b7243f43974007814e0edc00395b501522b7a003c01516b2029c3a8800d002a2aec22881270202001cb2a84f7126a57c4239805316bd0056006800716621d440808127014e17f434a801508a2005c5698f63228a57c200ac751001a001c080812b1662049c2fe869500c23d8c0e280152b7e2f2c973897515ce074459440618202595427b80a7126a57c4239848d00a64bcc5f9400d824e1d4408080072caa13dc2108b310bfa1a5445381bd08e63d8c00680178ac61574550400d814e4bcc5e28cdd1795001e3a8800d020204d409381770b9a029c1db86050b3617f403091730cea3df48338007256e29ea003d173014e102c00b85890ba62b345dc8165000d01863a88101037a2d642c48bc6801b1d4409380a70b42167c080812d2caa170c5b48017025600bc04188d115aa1144052874d0fa2018460e8c150cde33742878ba922764ac4360800c80c3029c030815907762cdc1d38b0d17e923460de8bcc8b87049c09696130cd2170a096c12702021d4405388d116d22d84b09960908920a44096960b13692346468858917fd234600b810102ee029c2cd859d2c262dd4212960917a24c1c13789030b122ff45c88bb9159a3374023816511a1240e0de8bb291a32fb4006475182021d44481892111a1240e3378c1291a3049c0808903181e2b4496188d095a3029c1db95ef23011d4605381270202240c607840b0b42167c5fd812b005e020c6068cdd17e20e9c3a88ad1124306f45e449038b361674b098425260e23420eccaeb17860144027804d0b3a303c5ca8bf103b22482465c04b00a2300405383b71ed62f0c5ff8af90892232c48146a9925e15dc39345c180a2013434e86a9283a37842e08922a00f03fc2108b08920f401c2af8563120d4bfe0dc8100a303166cb0389cc97db029c1ff840717d924d621080a7076e183496f918100ca57c2108c017042224d297cc06b00ca1302972c29106612dae361804f16d62c2c19849218b72248296ec41127853ea692e8fa904c94b5632091f0a27b133c89e8eb8893f05c464b9317093d30163208c04a55311dc95452d396f2547a962c4930c861234602d38b0ced195e32b95788b5b189431485ad180a) (ReplayFast.packedGroup 6 0x984840872d07ae284c3cf842d098e0ee41d4428582fe02bc69481d9040215dc69881070112072c6d984f70fb61dac3bb818506ba395c95f832084a30c942fe424d850a33cc0828d291b66022406d81cb07c21d5c3bc80b9030a0934b27876a849b0c84152863d1a5204146d9815f0066022406d804303961f6c0b38305201258fc3b180131fa233143ce401389ee11cc12682511f6e004c1fe83d7074a0fcc72e43219a5236cc55a87570ec20ef41908e431a5236cc55a8755077e392c1948c6f1bf2150c69881cb0eae1db40b3833b0fb61b4408381590eee022406d8043029206141a484c5054d0ca619692a2854f1e0c01a82a70e822fdc29987b91cc61fdc27284ff07fe396a190c3bf008e0c84289832b06522dea2a1cd9d0a8634a40bf80af040a22f40848d291b6653b42878df68a8734a46d98ab519e61d5c3b08092881f0cf40b343bf877e38542078e43067a0a12207cd291b662ad420781350a2705d40238350881f1d5c1f0c7611a520ef46d943bf839634a46d98ab50eae1db40b382859a6207666ce8e5682cf05648f5406da4ba37e2024cc9f08e612248ef8d5b1cbd011e02381d91afd011e024807f0396059c03680471b66058469883bf036e04b42858e6a808f01b40b3817f009201ec10580470416399c0e08ddb09ca39ac2fd875b2a71011e0368047068e072c1428d3120f60efe03d807f197e33ca142c06d192e0122036c047068e0a14698816100d90a160238e6302ce11141a38d291b660a143a5875f11ce30dc90b907b19e50a160238d291b66041c022816904de072c3b58ad71cd6395c19e81fd1c2a327c145828501b639b46fc8411006a1cf20b3c1671cd50ef60498cf282cf34a46d9804900ee01fc73381670982376a0b3cdb30912378a024c0491a5236ca024c167186e038401881d9008e05946bf80491cba09bc03b807f0396399c1de8c9f1c2e397c26084732406477c3ab920d189639b21dece6b03fa395a0b3c3bd1a62011c1058166877b011c0ec8d7f1cba072c0b2820b068e09bc79281bd19e600cc04991f70ec60cf43e985431c2a397c145828518fa3fd41df8e5a83b307646c68db283b339ac0fa820b008e0d1c45e4049809205840238167868e01b69648e6a809339746948e6b0396011c1a384451cce34c40ad8db302ce35fc0248c9f03fa22f2024cd3104de036c02487db13861dac2398ddb0e961c244738e5b17de30da024cd31020e012413784f91cc61c2472d8cdd09ca1d74679875300da0f5c8ef4167808e0d1c8598e6a808f34a46d98de31c860a5c400840f1a5236cc1478df9006a01dc03f807b15ba3854023826f18fa396c7fa8167114e111423195391cce24a432292c1193e036c1f0938303b20e941de85870f9a398c39e851302b234c21f0ce6d1cba40841d385d1105e0ef20b3ce43100231f46948db3039611cc14782971cb6103c6fc803500ee01fc03d8add1c2a011c736826f0f7e023c6ba869b1afe327c8ef87570f961d041f0815902ce39746988c971cc531f65f7864318f9103e736840f0816101472f8e5b1cba2fbc1d581169003390c6948db3051e37e401a807700fe01ec56e8e15008e0a5c7368c371cae368c73581fb03ea07f46988d7f193e200420784110816101472f8e631cb639742858ca690030384137807700fe1cbc96788010ea6397c2228d5d08e613026d1cdb302b234c46cec1fb1cd536360ee8e569a53395c0f58e6a990b123448a4c2d82c234c408381031a5235fa0b0c16d1cae078c642816d198e395c0f195f724a2397c64f80f5186e05843a68c2c82c336346798e5703c647d48eb8e4302c24ea26c6d0fb03ca39aa5e8c42317a128661418a189aeb038406d8c370d36327a283c6c30a0d35ce03f826f07e60e9464a4d6588e64bea694c1ab19e5348e8ff936e99bb13949b98cf2994f122488c4c9983ea395a284d3c90a11324620d8914990b41746bf4c8182b2057c69890fb19e5142628485fc98fb2ec407c8461083624d649a86252795312e14a82911bf20a5c721816502fe02bc6258c9f1afe022467983150aba3e22625c2950416312c61b84511cb613946fa4c4b852a0a5c83d4c318fea40fc6034c1d994e3a5423b8e8e97332e6474c494d929a31ca60ac5851e21304e2c58e98981f01f47e04c0d8416333c2c594aa980b0f2c2344c03946e20744328f47213226d2241c88d1246120c4954c0190aa524c1ba8a1081ef03dc93a4bff833a2e8a5fecd651d2a0cf47174b2b82962caa5fdcc99067a31d25fac589199d2fce326941b2b7255b25f8c69520e12fb6815937897d7368c64881d11a512f8e36c8f42979b01348584bcb8d2a054a5e4c4cd0d7620fa3d4d3f50f5222e23c9cdd327a10d867b7818106c230c2341c2a528ce19fc341879325252f1e2ec90872546481a5e2c3471c9d179637e8a592a7e283c53a86c9136a448c9d94279a83e2bc211bc6cb0d6a0c041a48bc327ce449485586ef0bca1c04836886710da04f43d387af0f923dcc18d95d11eca09e410e823723e64f8a5e1c3490d6a408c1cf85e524fa1f125dfc78d089e214c4328f449703217c3e4885b0f320ae45c0839e977318fc2ec953c97671ad48e18f4a88bf52149a083f688b3117c22c860487bf037c23b83de9753057408191f8973313e47474b95a2824b525c8c6431dfd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x558437e8397299208d41c3850d0a1e189c06a92bb2ac21604103894322da4c642458674840f532411a83870a1e0354ab085810dfa081c99d81bb1a92525c1429415223a20242ae8a58840f532437086bb046a18341c3850b0a1a143c31386f901aa55842c086fd09160f04490849315ce08ac8f78f8109ee0c4408687b516c6081ca0a911d041e20245198d1b1b4a0cf44fb42358d76453c87d824d29921aec8a781b90c4e0354ab0858108e61bf427b86bd072e0d4c11a8d19091a360c69a8ca3138636da126d4c90d76453c0dc80d52ac2160437e8397078217848a9848d04990ade22892f2854f070c0e3826181ea0862103ccf503b334d46c18caf039a0a1499d8db681ab133435d86e11e9e3d7c98e85590ad211040ec820712aa1ed45b3930d01aa0c3c1868ce081ab2f542668559087e1b8422086bb1e9e3d7c98e856903b2081c3d08ed512aa2c2c1a987b516ce4c3429d850b0a1e1824309853f09ee0e5ca7f80d503764cec92982191f8247d463680d706462f641308cb5193637c41428e551a0212ac5d38c52850b360c69a81d3194509861cb8d1912a630ec6fd82b71c7503561cb83530dee1b840e080d50d362aeca13802907820bac5bf8d1918ee22247128e230b1236da103c4cd263a15a4103850d1daa06e487d8559070a493c1a98397046a42e41e08d191b6e3a0c2c38e80849b16146c54235872e373a103cbd51daa13342ac86e108821aec7a78f5f263a15a40ec86090c2614fc2fe810d17460c3419290fb0dee13dc37081b901a9076697c820c81ab0d4c27483971f8a03541e08d191b6e360c69a8ca302b254820b3d147239a1b5434a416197e214543d541458e4a115a08bc0ab1b2102fe35f802f079231fa05cc1cb125d005600a8bd71955015666b858719a50056027804d18ea2fec00a80b9017e015463240bf826a02e4027804d17f6230a05cc01f00d20c4c05c8241191d02e600a804d18ea056c18a8c65196606e40de81b31912309463d898119ae48043ed91ed0ed6157487c4015809a31d40288cc909f20054669406d83d624ba02ad1c90289012632188a6808713e446e401380aa010c0098db300da05840248eed01de02fa036c0131b6601b461b81bb1c9501b667980131b66058402480551afe39ac77680ef00862ec49658e670432398c90b807d0ec632143a793451cbd01567358e6700aa004c6d981611a62010c8fa81af035606b46798c3702ae047c3b1874f00da327c04280d91a464db405193111cbe111451d8e5b24a22fa48cd8bf917420f2408b406d802636cc0218e6726764ef473185851cbd01560098c2d1b6501260098db302c234c402a8e6302ba30b40368cf31cd6059c27c8e5d1cce01246bf81ad16b630dc0ec80b88093004c6d981611a620154731815d185a01b4679811f0eba1dd43a9816709f2397427b8e6b008601242be853f030e052404194e3193d012624a804882cf01b467980131b6601547318161175234c2036c0131b66010c0b9816700d907660098db301fa058469884f709f2397420a8489194e123c96f41679cce320c02ace67002636cc0bd804324a2059c0098db30086015472f8e6b089a07642858207193e31c48f34207802636cc021933a83b3004c6d9816700860bb47c241858e0e3e520b3ce4b002636cc0b08d311c86056c0098db302f6010c0dc81bb24a24cec6798c37185a02e672f8d23193d01b69288e5e80ab30dc07a8f848027378c6fe8e630842059c61b80e1006201b46bf80431902083c5d88baf1756399c73592f7190a34c402a8c9f010a0614679810326e632bc8fb80a30eba1d8c3a9874f017224149b6863d00260a7422384531fed06160368d7f0366392a0b3c06d1afe06d4725406d9bfa398c0368e671bb659547338e6b1bfa398c03684e51cb6059c64f80890086320410784f70a1e142c6988e5d020e050c8f683a707fe1dac2ae90ea82cf378c6fe8e6300862ec42108c851cd501b6679810501261d743a987751cce37f4731820f00862ec46ed84211cd6321464f8089156a061415e835d0726395a023c445074a2292021c0431cc634a46fe8db2808734a46d98de31a52010c64f8047167205f445e8043193e07f47354043808635fc03681f51cd501b60218d7f00da34c40f78e6a80db010c6bf8d29015e04dc64c82068087010c09a824c80870c84021863d1a5236cc72b81d91a62093402381cb046a0e3c8848e4304c21de43b68167069201b45034261808e09346948db303b234c414291091c860c84021863d020e02240e58149030a01b481f82a5008e442431e8d291b663c941538fd10f3a3fb47a382610fca20f44fe42a7839634a46d980472212390c7928107067a09d4153883d069d0a9e72187bd101e0b9c130d0e111ce06f461b406d82ce0c142078fd1212654a2021cd291b660764698810702b2093419082bd0112036c02181cb1386477c7b08e61098a1d5c3aa86d10eda1ddc0c2851320120c14721840f06963854153806c846b34a46d98e5703b234c40bf80af04020a140838321057a022406d81cb046a15ec23991df0eaa0e543bb9058846b34a46d981d91a6205fc0838159049a0c8415e808901b6010c02381cb0a7e3d7c0a48e6123da1de43bd863d0eda1e0c0b385130da2390c207834906963854132925d043637e411a803509c6) (ReplayFast.packedGroup 6 0x103e1d48a6c87c315e487443b987c210b44e8842d081e0f841d48a6d0af24bc434f934107ae42643de880f152e29fc87083b8885b103c1eb842d087a4264430885f103e3f6c73f443d881e0ea4223843d14b1111e9a08a60887b15e4978869f16e2125c531442d875226d44d483d7081e4d044e3856324aa2dc442989c91ede4abc2ab440f87520f5c1c8840f085a26d44d483051e2e2fdc430885f0ac64952216c2f3081e0e441d4857907ae278484c886113ca217c87489ed0ac24952207c39107c2103c17989f2881f27441f0c7250af2168c34986270df10f5e1eb857907c20a543928a54852b33b432695470e421efc14a91d487c355841f0840f0af20f5c51c91290859103e1eb8a390e1e0f5c2bc840e885b43a4524440fa1d229242ae8ee287c315e41eb85a314a90f5e1eb89dd07c2523c81a869f148628dc24b8b71148d0f861eb947713b90f5e1d483d707c256ec52343e19462157c36a86e3102600fc34e82ff2a52218442f881f13450f5e1eb8a4316e228dc25a86291fe250c452680a113461acca1e43d7971e291a1e9d52d0de10efe3618b0b0bf90ef62af85f28773125c55043a98c9a52741c7857903220ea4101820502d6070434d84b50b8233021d4d28f0d420e3c0c883790d3e1a4c326949d037244fa1b0d22b24210d7e5c681af16650c9632086ae864349e486c41d58b42070a01fc03f00e228ac0ea82b480e30c945038071144200fc1af8961041e0d840bf87b7145a0c84430885f21562894add8a1b29c23d6c88b8a0e86c30c94503807114420d84516878d10a63d7cafd8a0e86c3083c0388a21007e506c50d8f5b1ebe283a1afc0711442064c1af955d141e46c44298f2b1ede0d8491b8a2c86c30c943448a0686bf01c4510856306bd01c61b08a0f00e22dc450e407186c2283c2b0861f064a281c1d4807112c10ea601f83b9145a431c50d8361141e187c1928a0728ee1a0c4ec4361877228b401f836112c20ea441c8a1c87530ea42af84c5064a281c50083050fca3c8c2fb928c8753157c3de8861101e217caa290ab20ae286a190c3250642281a1b0c325140e0cee0c0836110a646a42af8f7e864b00fc0ea88d3064a27642968a2d209e46f48b18f6d0c2a1b040c883850daa28845158a1d206e2dc45074325864a28b431d86fd14560cec4b083a914420ee62af800b10ca40ec40f899a87533f2c432903b2bf60d7eaae8a0e867728b4107924d13350c960ea8883007e28ac192896115360e3c0c88a2113361c7c2af868b0af2286a192ca2b007e0cec1928fc300250c96192820f007e375438c81cb057a1b9c0ea8933191202d450d94a91442157c80e433b94560c940e582bd0dce00fc0ea864115f20cec2b490c71442286c2af868b13350cee50081cb007e28748e6813f1aa231d438c80b5143652a4510855f1ad90c9610781cb007e28049378a1d027e37bc8e68d70807f266c1928a07007e288419d8a0f06be28b43928a2b0ac2207c42e8b710e6e287488789612afe3d9c4ec92ef14350d7e1d4835f299228aa1afc33b141e00fc5108fd9106d0cee19d835f145a0ea61928a07070a400a1afc33b064a281c01f8a2111a61c943208a2b0c42157c1af885b10a61e6481683a912c2443c1c78191143a2c8c39a954513b217dc50d82f3057652142bc80a124c90ea60ea88d32afe083c4ec82ab071a233c7df837e86770c94503803f14420754469833b145a1c94320835f1456214c2af902d07522584abf927713b10ea601f8a210e4a28ac2af8325140e443c1c78a1d032255141bc8a1b0d4252321afc03f14421c944198a2a86771bfc9ef8726865306cc8db4325865228ac19d899b05420c944328f4706bd0d3e3dd88690d110cee3928a2c865300fc510855f067625840c08f7f06510cee19d89d9007e28842af8a0121421ef4430880f10be17a219dc33b007e2884a3b8a1d16e21314507903514363f24933433b8dd21c9a194c7e1101e55ea192c70514010c868b58a00807f00fc19483210ada1c9a190ca1b064a283c254803f1456187c2b1832112c20cb6107847e865300fc393803f14560c94507856306422584add8a1b09523c148cd925122350c9601f88d306520c945034329a286067412e932727a10c9601f8a2b0e4e52bc7af911702fe28947cb899a864300fc51587271536526c5038a0f0ac628048d888531ede42644cd403f91a621245038725145a00fc4b094db032628742ab86c914361bb431c886910ca3d1caae8321141d00fe4cd8725145a0c94507820f11a6212450381d50f1a1f0c83489d915a62c54589817f0a9a208c01f88611ec621b40da9013292e286a192c8d31092281c267899b0c460a842f68703143610ec7a88559143a05fc3649224807f00fc50d8853064a283c8a18a07202621947a386bb145630cc4cd43258d62214c192403f88761ac44298559007e525c5078325a1b21aec515403f83aa06d435f8f27144a28ac01f8a0f22863d74503832382fe1eda190c68d284a266a18acdcb19ce351a188c18118c6201c5e042b781de03ec25d864300ee01e48f883f1043d08d69ef852307a5081e03c807d00fe2caa0ecc20f1b81035637e9561072e558406a8581299208d42858387040e143c23984f703b10936048843c83b30d4c68c8e7d1d06076467a84e5037a39ec15b8c3a840f)) (q (ReplayFast.packedGroup 6 0x12c0208a5f218e087c01084a7096a0064a9d804b002a01344868925125a241c44790e11ada40b40e887308083087c323804b002a019c0328051009e01040269561123621cc4a0820d111e02c4059821911da083c6968d251bbe094c1278139027a0f62106c647128201440278839124a0f74716820d07223b4a10fc04b002a00842538051009a087c86388db0daa133456488390a62095c6b68efb0b1a20647f6892b123211e42a281d31119095e374804b002a019c032804d00d201ac2af890f122202d445b8f6d24a628444c0421f9246008403384f704ae4c5c10f425789ee008403393170abe00840338051009a095c6b08d690b0e573469282710c8e0084033806500d6130421e949b24a1095e2af86e90c8e012c00a802100ca01ac12b84fb09fa13e47888c0906e21304320843d2492439c92786af0536111c1ee847908f62b2c498444791e2244c464861917bd10f649383dd12210dc62b6905b120d095e028804d1dee161c77e8257220509c62bc925084af02e444685711255087e028804d1b61010e12b8bbb0d810086010804304e2087c09a8d06843f09c4189802100863b6c0288ed30802012c00a80df009a354410f837108e21d8c3ee8447096509c601080431db60144769804b002a037c0278e29009a354410f8041003e01a421e8d070066055c22392a904e2090470344478ac63b9221ec02100863b6c0288ed30802012c00a804d1aa20dc4223843d1d9213944b6444781be12cc3f787f10ea61d2c97d936d1b2606c4627443d88923b921b8c0210086014402580151db611dc76940218042087e1b88946841b2504460825511d90086106894b043e010c010806900d6191c96a891900ce014402595d90ae23f04223402180d2010c035864725aa087c033802110723f0421e8447911a012c028910d002a013466781d108ee358221ec0671f82010c025804d122221fc2af85648043087c48c8043043e01a4035864725aa00848268065087a0e4417e443d8b9a191c241893e8043248c485801b0042110c3238051087a244449383dd09523bca21ec6410c8e1b8c8689079123224fc33f86b3101a18d441a8b31126d087e106804300ce0144025804d00d64484321821f129615cc2bc8b550a7a248c4468c0d22050836021820d2a76251c82d804b00a2547c21d86431256242c7ec86c70dda1b145b7420d808654ec1064371808654ea106c919128e010c025801500a20dc45eb820c86e3404c432903b068e22a415c8f4b11fa552401f420d9d2e11dc7484043841a1ba4393804306e2019c0328571043215a438a806b0a7a373a1b8c0430e2a191c106804f0082013421e8bd706e215dc438893f1256248c47589190abe1b341ee8e2320ee551461f84ad0956093c406880f0a6a1cfc39d885d0f9e213c89985d686e31c54446806700ca086400e801b009601341e081a9088e0dc40ec44478036007403380650432012c02683c10352464c223806900ce0d6c025804d223a51d2223c06700ca0864025804d0abe524a21ec20d00861c542bc905b0dd2241c033806504322234025804d2925103e034806706b2012c02688eb070b0ee4a3a420d928e189c392894b11d620744328f47046a3c9c454803f070a4ecc47e40438096014424e891900960144026894d041a019c02780692baa149c77a8359081e3bc45fe8042881f012c02885852bb50836393820d0e4a252a106c40f041a10b211ac01f004201ac1c38a89026a08d42df900c885b53241c3803e841b014431c86ff041a013421e8447085a1b1436492f51245111e00f80690626090444b88d7070a0d9c701823311c110f6189806700a2012c034834906a23072216c04b009a0c0c5b2870124e605fc43287c304023d1c10593b307420d2444b440f8096014424e891887c3012c02683c113024c9c3c242b98c721c4a145c19d2639069e910914f09da149435f8246834b06ac91040c39e9e069c0d2843b0ace1b9432186250c0a247c52582af07d62d7c84584a48183468c212900505161b5c324878f099a543c0b880810572127406080c310850ae6266950f02e2468c36b86490f1e1094802828b0976020214aca5914c229b4115cb7114c507de53f8a9721c22a82063c5d9287500661eb85790c9a1b8c0fb84b7206a33b431486ab218a031c14a872507521244115801905720e2473a83b9869200fa00cc1f7206a15e467680c70dc6193425b90c50c520a541d48491005a508c8ed80191fdd0a560fb85790529006622f801907050ae6acb8331248606f4a4b41f7aac20ae4a3b83d705820ea41dc83e103ee103c430885f085a4272207d099214226420fbc2b903ee431a1f0c2b9218e51dc16083b907ae0f840fbc3f1234619a40fb909e87c327cc1618aac85730f841eb82c10af20ee478b87e50f761ef44308f6f0f32203c42f87c3073e0d1c1a4803f081e10b454b894714fe43843118aa10572064c588822f168910b640f95bb1cfd103e16083d707c23c5c3f2886110be26d4afd89d087c30f5c160857907721934a478391243e1b4c1f0820b065e26d44e88563074640648d843e18196333403e807b172219bc87b42c187c2103c36c83a907720f5c4d48a5914c6158c310842b085a431ca3b89e124aa568c42d8a6b1f7240141f891a3049619a416080af213d10b61d48b7114c1) (ReplayFast.packedGroup 6 0x304c74a40218daa1e9491592112a91007e1c083070dc6007c01086d50d39007e0048641060e1b0c31486e30ce619dc21184bf003e49bc36a8af3107e2bec30786051566116426b8751076616d401e8b6b0662172c7d3403d80120a5c8a68b870391007e00486410f7e18a4339867708461b8c00f901121121c1c8dd884d25421a7c911875100824c1c1e38a4b005e067c968401f8012190431486730cee108c25f83070d860e3c00f8f87007a01045c384f1260d010600483071f4a0cc4148812f233d00f61b096551f49007e004869f208e2bfc00f402180120c1c87886410c52008491c837d047a50a45b486132832031c198828d05fa467c94f93590ce1008601086c30c52190437183750ea21aac3028433007a1b4c1d78119026a353a01ec6e30c8218a41ba860508661d4418390f1001218a4a1494191f4a0cc4085828d005e0bf48cf823f00f22d82010d011290652c400fc6290dc615f481b8acd123a0e0437186ab055e02f4aa384190f7e18a400f86d31095007e18386c30dc6430c0638b68803b338c6ea401b8c82181200acf112b9a3bf2004c01f001201a411a82410d760084a9d801d0cd2481c00f80690482019c1a88051009e23ac01f88a9127e1fb449b400f81aa423a004c9470042002400d86ff0e4e00f40078041002a2232020c8eb174a00fa00ac009001e0104021801b0dfe1c9c010806500d6157c00a85571ebe130200ac04b002a01a4033835b009e23cc46f911d252a2f0c70e838b057e22da021c55f0ac623347af88c68083003c01f801b0dfe1ad437888531e5623f4475804120160e2c45f403d80ce012c02681cb24a22602007c03d001e0084021865b0c12181c00d86ff00420144027804b0caa18fc3228659072a3b4c7148ee9212a16e445d4043807a006c0108051009e01b485a866d2a0e02e4094804311d904a6a8888ab06662df44508ad1113502e600788fc80db00f4007800900361bfc1ca806d0082235a036c06d0d960c148af88c106662df445b8f5f116901b647688b30666186c46f861f0d5e2362020c067009e0134034872706b236d201ec947001e006c020803d11ae010e44b91b911c900f614d800f003620744328f47007a1f9444c4041801e182c028804f0b961b1447588a9003600f443286ec807b3d1c84c88fc801f006c03280092322140c034922d07020d7437f91370396003c0368727009e012c02680151b2e004c71b8d7101122d1c934400f8dfe019c0348727001d002600d86ff0042007c004803d008608d402084b511fa06740c8830707021604761900d0cd23ffa021c03d0012010c462819d119a157c2ae88d51eb2231a021c03d11fa1bf4004803d0082416c00d86ff0042019c00f804b009a01a41208043033a06449288581105602e44558939111e08cc64640b98d6a48fc4298f2b0abe404c4884043807a23f2020c907033a23fc2b188ee807b05fc021803d10c221b4020953b00361b1c010801d127d010e01080412a62198c35e4041928e0c8c00d403da1de208c44a400f86b23c92004c00f0322064c004817f0036010401e88f30f6e24b201ec03d11fe1df440e88d6807b151c5a591d1101e24942ba803c8083002400781f50082189c010806700d21af41ad87910cde0ad2007c00f1119010603380652661003e0338065039608640e5801b0dfe012c026800f033a0e5ca49400f83960024033806500d201ac508806900ca072c0268067009601ac60086e700361bfc0108581090a2afc2b240098012003c026804b2201003e05c800980ce01940048ee303ba0862004c00900361bfc0078881033a0e5c771400f801205fc033806500d201ac29f8a11001e0db4771400f8036003c34391792992223a004c19111fa064c0bf8041001100f6acf803c80832184436801b004201043638927003a3c52020c86110da1ef44078fe28013006c010804f009601340208043025204e47198d6b19aa37ac0ac8009231104e609480212a6241cc6908051009e012c0268e331ad6335477c8deb1c12056406d8035043a002412d8e650cda3c4a094c01b0d960c141b240438a8e251a020c823114100f62a3891a803b014402786692a0d006e4a580430082191c010801b003a04a409c803d027a0e4447583b9117e24fc42388fc827b019c028804b199a4a641af8922807b0084034806700360d6c337871511d6012c02782e5077200f445f41398aee2f32094c0670251007603380650432006c207888c80371c940108669027a1b0c010806700ca007c034806b249e04d400d801909820d6470984ee8037019c032801d003608640d48138827b1c94033801d00364c5caea8f370d5215dc09cc3e1111904a698b85772ba902ce1ac918c80870104033806901661c944a3806900ce0d44392804306ba00840328051009601ac09484c114be0b044838219027a04e4459957f112d04e6025804d070904a60218129041604e4207813d90ee21e468c95ab10e904e6025804d03225242094c021096a01a403383510e4a19bc0218647094e4924094889711be18846cf4129809e012c09e86b506020834451889302720ee412a81290d523862106c621224a216c7dc8d9f124e45f445b413d919a23244588f75112904e644f88a3112622741dc85bc81670d64aa44043871a010a058ce21067a39e2020c94b00a2))) (q (q (ReplayFast.packedGroup 6 0x13f42a185291d5e0e9c6a281071d7613dc03181b71d7e313423184510fea4acc45245438a523abc03185391d7e3b0c2858eb3035606dc6c48c4d010e114427d853589fe4c42294c4e51d8605646268ebb09ee018c29492310a4a106c27e8d4502ba2f3c08387f50ed61d2c29a8c851d7e32cc60395208a6b018c0f58ea68a5b06ac031452980c6118c292c1ab1b11118e0e5806302e613f46a2845b83a64ce465943ff835a36220acc1b700c73b0c6e384711d7605dc2728eaf1d7e162475b806308160ffc762875b1d65018e2388ebb02ee118c6e38ebf0b123adc07c8421008209bc2728eaf006e3b0c06d84fd1a8a0564022874100c61d5c3e0845b088a4d9c1dd8eb3074a4c2a22dc4711d76371c75f85891d6e108476180db08c613f46a2869b0362229c6598d651b11039e22d8eb281b703a406d8eb71966123407344639b8e3afc23185871d75118e761817709ca3abc6e38ebf0b123adc6268451038a4ef4659936d0e9a1f449b38e0b1d65116e27e8d4509ca04d4757840b1d8a3eac98c80b081a303840688c4c81cf2f3c07380e101b6392c6268cb30d364b0422d846305ad148e0db8c4c8a270d8473c44fd9d8613f40f2894909fa48c40f2845289fb371c27e8ea703f6252213dc39d002509d673c827b04ea381227fc74d0fa24d9a238c4711b8d13f675d84718b0e3afa1f1ceaf254a01147628eaf09f2057420283e30fae1ff429b43e388e2392c202803107c6084c2db85b90b9e11cc71091b325b203646594471880a00c40718281236500d60aa815b02ae010473c8cfd051e00d2068c0db19661a6c06d8cb3011a039c72580e91d6e035c5e7845b08c60b5c0688165891a3b0a019cdc71cf20594019873d0ebe1cbc3b481711a8a040c2388d451b8e39e40b28f2506923a9c0a0888520a509d673c8275050638845f38ec489f72f3c07280d91d6e32cc084c1e9190900d670282891c420a5c762807f00ce004c01a826f035606dc6c48c4d1476038cb28874d0f064f0475781091a8a139496e8eba821304244168ea689e3145434e44e382e60102251c02d0b490126230841b01f2012449a41a7899a069a143d2eb094613e41f14069850e01a2103c4cd0a5214bc29c83f482234a04088820707e9137687886290655135e352839689a7194430244c78d1e54a225bc4dd005d10e615091d283432e0c0d043e1836e11a21ecc19116690a5614a8bca865b1aec2b7800e852b1eac87d92208413082410180ef01a1093e3b592b480e31b2c428400d80e21c94006407194da12dc10780711eb62972038c295065a135425b800d041e131c51886d529ae158c32786e31e9e26a440f885f0f923d94038824f29ca065c2508663005a0f82196c4b7041e131c51882950daa158c3718a63065a435c52e87c510323d948378591099a01c429884a70a521a7421c879706120efc06483d8898f12dc14a8573065a297225bc29528ee25ba14ac29514c1128626a94e5077d0a5637484f7088a128414a422b8c9e1b8c012962f12f90036115800d146229b436884b714ba131c4b784d3224e29ac2cb89a917e6298c36e84c520e654c45348691007d134e2b68a6321c2202c3d79531236a00fa263c579243d12de23984a1096d08ae37484a1045512de52e8a63001a13dc5338a6b0da6449c9c8857c845729b4115800d801a12dc37d8a6c801b298486f94ad28ee12dc536838701aa00345e444b794c2158ca3b94ad218e25bc5318a5d21ae2e7a259d4030f56054c0a8869709de13b4015807d22a912961a98e9c89431284ab08a6c894356ec52e8b8f12de0cb625485630c3e0cb224ec09b1ebd125e6dd8db70e2a36fa249c55f0bd1124629891148917466c928448393e22fa4aaa403d807a36ea23dcdc31ca2162c6e044798952164a22fc6171ecd114e0b69250889f0e0413844478d860c1c035959c887b083c1d0844f0f890fc676083b329a503061f880c08833182c30180f30c95089e1818226818755342a240098012030a1dfc009077d02fe00480be881f00245ff43e180122d7a0d0c00903410f6600484a0878f002480343b38012302a1cac0091ca50dce0048372870b00246e643718012177a093c009024d0dbe004836e86db0024688436580122e8a1afc0091a750d5e0048ce086a3002463040b7801202da199c00914950cae00488ce84bb002412e403b801200ea01cc00900710c9e0048916864700245c342e580122cba160c009165909c60048b2484b70024590425780122122129c00911a1093e00488ca847b0024431423580122c6210fc009162d08760048b14841b0024589419f80122c2a09ec009161104e6004835682530024583411980122c1205ec009160502e60048b008103002457f406d80122bda030c00900c101ae0048af280d300245774067801220c2032c00915d901460048614809f0024572404d80122b8a025c00915c100be004802e80830024040401f8012007c02087150e1a1a945819192808700241c08ace80830c1c37180210d3a190401090150c52465c3719549283e192c67691db0d4a0c1c361804127ee0fcc2e585dd24ba0e048f240418c521a94a0f8f8522ce010400483071606134c3028ae3045a0c9c19581c880830024314941f0c9633b48ed83f922ce0d841838091099e2c0c2698c6115ea08b48288c78807b) (ReplayFast.packedGroup 6 0x93206ec6e302cd036e219925681b3184420c40d78c4e0512068c0c124fd02c61ba8372812715cc587406981e229ea031c6a7136d017e03683b480bb0f3c1b885b0808f45940ef91ba808b354419e8e28806f052c0a884d9022620fa01ac19f066900ce022803301a2371a019c04501ae00cc75d84fd1a8a00dc76184f91d6600d465992e126ba011a01ac0331d7613f46a2803709f23acc76184f7008a017c02e803519fa055c06f80dd1d6e392c9e3866d0b6e48142ea8ec4806f011427e8d45006e018c65980d903a60ffc6264063808a018c97681ad189a03940b28eb680c700dc0e580331d86011c8ec848d2461011e01a81c6806f13f401b8d44808b00cc9188ec300663aec238806901263acc20a80331d7613f46a2803519fa040c0ab8045179e03f42608445008e13dc299911907e64f1c2478eaf074a18fc6b98c95077601043e081790ece39e40908283062642a43168ec4808f024c759841500d203f42608445008e32cc27e8d45006a33f40818157195e047c0e987631b121d3c9b68062812700cc75d84fd1a8a13e4201803517c233f2034c04709fa00cc75d8d4501263acc27c8473196600d467e80b11076414c07e810302ae01143a180691d5e1ecc10940b180663aec2018eb3012712247614047808e3b0a034c41b0125011e01980471d6601a4918409384de09d40bc804080d300cc75d84fd1a8a13e45e793bd091a362403481e923b23214626841b08460f8a034c03519fa13f46a280931b8d011e019803519fa13f46a2804700d2371c85d93bd1b12024e0e68cae80d32f3c0f48069082a3212034c0332461011e24a80331d7613f46a2803519fa040c0ab84f725b63abc08f87630e9e1f4c0238eb721764d740f494e3189a020c9a4404781e610549af80470981018e0d68c4c806700cc761405b9c82024a019c06900c600cc75b84fd1a8a00d467e815701b605ec7058eb3269e32cc23b80e70396077c02d8d8901623d82073c03519fa13f46a290cb2596004c07a82f51aa6313206dc0691b8e00d467e84fd1a8a083c65791f709ee02c61a5851280d3018c0198eb709fa351401a8cfd0206055c022874307fa1004759850b243240c2031c0331d6e03a46e380331d6e035c06f92cb03d232ca02dc4fd1a8a00d467e810302ae13dc28581431d661dbc20083de806700cc01a81c324a605ec21084fd1a8a00d467e81cb197d00ce02d803309ee13f46a2803519fa4cb4657405b806613dc01a8cfd09fa351465784fd20a64ef476140339d8600cc07e8fba80670d8401a8cfd277a13f48298d4523ee108473c8f2500b60cf407f8ec51c4200cc6be405b8cda3c92019ce791b8e036c01a8cfd09fa3514022828300c600cc757840500b5018e73c803519fa13f46a2804508160a0c0194037806a32bc67e403580c61494031813b1d6e03f40b9932b09fa3514083803700d200d4757406982763adc22d84fd1a8a139475d92eb1d86016e6538eb2806b018c0db8c4d010e00c475f803709fa3514083813b1d6e03f422d8173008a114402d874d1d8601a475d8421008213ec01a826f0e120504073874080d304ec75b8063036e313475f845101fa116c0b984fd1a8a01140ae92eb08123acc20a8489008213ec6b9405b88a204ec75b845b00c613f46a2931126da016c0718cb30282392c0348ebb1d864bac0f48d9b1d6501a609d8eb700c613f46a28421078e01a4058403782763adc031876b0e9600dc75d842109ca3abc75f81b7189a021c0a49310806f13f46a2815d025232cc0848eaf08121dcc402813b1d6e00dc20a8eb309f214da01bc4fd1a8a05740948cb302123abc20480370ede018c09d8eb701fa05cc022804102b209bc7db415980c6148c0a4c4fb1d85042609d8eb700c62f3c20d81091d8504a6031812901b2148a094c08909fa35140ae876f0eb21dac083806302763adc07e8173008a4b5c15e81491c9604a476291bf1c0a0a34020841b082a3abc7598037074e0a1c966872b0b6e388410d8266829313f46a2815d0eb2018c09d8eb701fa05cc9348e2117a23b1420882810306148a09dc45b0a5a362409d80d700c603ec00980ef196603d4626803102923aec206815908e601e423b8eb307e600b427e8d4503a601dc0c292d724d20af41328e20830b018c09d80f5189a116c2968d8901ae03ec00980ef196600c40a48ebb081a056423984771d664464757920121ea1d520acc4fd1a8a074c08392fb0eae1db49e192eb050209cc7598ec51f5638820a4c52d1b12018c09d80ef01ea48046268cb3094e116c27e8d4509ca3abc225924108e611dc6d78eb3074a4c8209dcec31d7e04ec65980df0a5a3624044846309fa35142728eaf030a0564626931123c605220c2c063027632cc2968d8909fa351429f818525fa148a0c2c06308c604ec659845b08e611dc2be857b1d6607ac0c2413b88c613f46a2852d1b12041c253845b00c63afc76181e9036e13946268eaf08d2112c04380e5080e4d2453a87490e961dd409d81870a7e1bec4ba413b80c606dc626803102e613f46a2804502761cf4753826f16aa20a40208013084a363a231c4a72461116e03181ab1d8613f46a28d89020e150c2948eaf09ee018c0b984631d6606dc62680870a8a072c22d45459d7e3aec27e8d450fea1dac918874b082a13ec98844639b12)) (q (ReplayFast.packedGroup 6 0x3a4547436ba1b2216c7ee85630c3e4e1c1db849109d90d5e1b78f5106ae43644298f2b06ed0d5e1b785631ea21b94358867d0d661ad475c836b007e14c4185830906ca066c376835710d63cfc545437d8c3e536c7a884cd033a535498e803f0ad21ad4377856310a62174795873706e20dde809881d14790dc64c58f67151d0dbe7a8836f10a63cac1b89245033a29cc98e856920262a021b8c36f10a63dbc79586e506e23d7c89594af02fe066c1bb86c300c20daa1bbc8531ede3cac01f90ef14de0dce40e8a3086e33d445398a5920262a04074c569031203a40bf90ef007d0dbe26683710f6a0dbc1e88373136a29647a5803f146e544454083758ad203a21b9d4d5007e3d2c4da43718d8600fc35f910524950dbe37284cd0f6a2d9c92c8f7926fa15641b5817f033606741b7837100c21edc52c4371807e42ac5df8a6886df2a0455580610c320db6925803e86d7183475c4221841e08821acc6b521b2217c3e4885d0e6e3d9c1638a3c867b0c743a2405380a6171214cc57105310cde36b8bb886670edc6d79514863b08cc3ea87a706390cc68a889e08647179452d42f585da24d2171d2510f090b3e1e2956a852306045ce428785021bf4531428193922a74181911d148e22e495c909884eb3c5478484491ddd09ce3228b7481732b7c86680b926b5099e61e8e931d1503160c780c5022d0996a0181c084a31b345c4424d8abe158c4bf89731ebe49240bf87b712dd090e2b6897e847b42644b44221860a13140c091a10efe3d5210dc0ef25da156a0eac42301fa01020dfd403239a0fbc81241a19cea1c547374187801a2782074c6d527f603a20b7d43703a905661c081ab0251053e5cc8d38828f06cc91041339b0650846db4129860e56a2046c08d05c60b7455b41018d86094207fc087030d03de284816a81bf12a431a87e281b31ebc1a140d58aea035205ec29b0dc202f44da89a9137a18bc0948f16817b0a6c37082a1053a29644f08a5d0c5e04a205cc64502b102ce32880de816314c4927409d8ca61974302409586620a5c5bd4073808e0c1c0398679012a027409994f509da460c00f8bf8813b0c1c02380730cf202c403f8077013a2dda058c3070165025609a8094813b010419192e4812b0c1c7d2804700e619e45bb921080e704d4183807321e20c1c7d2824d012901ce18394f500e60df415580f7037d01ce1838fa5049a01cca028095a8520d62039c6c300e6453c183809480e70c1c0398095849a0c1c9088fa480e70dd418380471c220ddc8464047808e025404083072b3a02c4a698423008e03f41f895a900e60cc2023c047029e460a04ac0fd24a23e141334081808e09ca039c29109c501ae09a8d0e808f020418380470e1e45ec03581ab2b5101ae04080470e1e3ecc1588613254245ec38686630cd20c1c87886d30d3e007c035814f00e6036404a93af1e7645d204ad19b012a00bc08580ff06b23e9204ad1e1098201dc04a8b7a80e70ea45c18b37233601ca023d483026a02041838fa5283e53d487880470da61a7c0359423013a1c649e38fb32542184c15894d326b20ed40ca802e813b02041838fa523b6507c8788047211601ac3698641003e053c2608f19060e3e94a7a828f032a3ef408084a3047e00ba023c047060e190400f86e706fa180c05894d3158a108c792941f064606fa023c307008e56a4097925081030c1c00f814f0d861b9c2fe8081017202f42688147208e027400d86a30b5a05bc0d584ec813b121404e416f8dce1b0c18385fd017a007c04080b9028e05bc1788f25283e04d45784175aafe271a0b7c30721e21b9c36185fd017202f400f8081028e04d4a7a821b0025051e36185fd09a22afc04e8b85026a463425d914d15e1020604084db208e08f419986630aa2006a035c3070d860594035813504c903fe0858337051e3e92058c30701fe0934916409589464612036c9d305e627d2035c3070d8601ec03a8273012a184c15882af055601ac03686d702de051c0d0837516f648b4a69935904ce05d40bc80b1150e0ed49d3851d040106860a383070d8601ac36b82b1055e01b4155861300ea06841219149066205cc10d82208487051c36b861300ea01ec361817923ca508c110d4d326b22a1c1da851d297905be18386c3012a01ac36b82b1055e01b4155861304e601d403d816f22f6099c8f2942329a64d640ca802f076a1474761416fa26a0256ace809507363eca04ac30706fa09cc03d814f0dce505c5bd8221025e19147d2817902de025417486a325d2072204ad3bd012a1d9429342219f660b3c1108f8329ce090a139d4c90e4d099e097914884cb0c1c68e414f860e04d40a7424d85262d420a7cfa52c4253d202fc02f029e146c02f421b81fe49d2109cac31aa1061609a862907a23ffc6cc85b50cd2540402541839a32059e1a98ea082cb133441f400f801e4c720acc2ad12fa0b841754157832207120a4c40b1e3d05167518e691ade38d47e68cd8828715944428ee4828318a420e842508cd04ee53c8aa51505006e371801a8003065c0ce955b0001046608c86a4825310c426941138c821372084c3890065040e2e593e90b8d03ce816907481e31b2ca6c40e98dca1282058c36b0161024e371809281cf1a9c1b740e586160db2034c49900d1017635f805c808f0e3c02340df8ea2) (q (ReplayFast.packedGroup 6 0x43bc5c585f113460ee483692132ba232bc3ed831706361dc435b8786814b003c37e89a880db003c12b404193a6003ea9f80a901a25584007803e802f2b1ca94400f856a2a64a6484cd0d760a8436f8303017a01041db91110f6a06e400b8a8f001e2abc36b8bb9059e2aac4108795046617345f68da0802f532435d87b5037a06e488881b3025654ec1ae86e10c8611ac06a8a8108561574399898b16a60d4ca0a80f704ce3a0c33785e71ff9003e2cb953b0c4e532435d800f0dc211cc217863501822aac00b90e51c922bac01680250cd232742214041aa760ad454c80bd0606532426686bb05421b7c020806d151e10bc0528aaf0b2e18d40608aab01be2a046cc8fff0cd2327206fc6230aba037a060c61d0d6e0cf2052c3030dae2ee4052406d856a1b7c1508a99060602f40208627099a1aec1ae800f0dc2190c03686d701824304481832c80db0ad41818aaf00da2a0482a80a595565054412406d856a1b7c1508a99060602f4020842b0aba1ccc1a9941500da1394745406d86060a8452b806d17ee1b3c6578bdb0f7101b61a9941519ed0106a9d86272992133435d86e12222577cab4811d025604c40d982e915560cdc1e883cf155e2a04311855d01be2a3c32180d5120219a433784bb1fae349c02092a300da25f405240df8b2e037a068d53f0d761bfc05486fd01a22984266803f017a097c31c837310d2219c432886b10da3f743f587a70f5e3fb439b87c904b20ddc518834906021b2c1a088b928fe32bc53483db062d097e37e80d104be21a41b9425f81a21bfc37e8a5d017a298426686bb20fa0d4c518834906022c9c12f820f20aa25bc1bb85750aba3a7212fca69050e45bcac442598c46157486e9387215e3da426480850665034637f80bd05421bfc37e86bb0dc22024a88803f27660c0c12c8f490f7221842ae886d06ee097c37690130bde1a1c33e8f2902fe290c266831d05ea0cb406842f5947a133482a90c1154d0ba611986b716790b3e951926d210d0a1e52e8a6128f62d2205ec00f152200fc551828706ce298c12c8337153d02a6054842d2ac20b3c05e84c50dba274c06b8a56859f0b3cab08a81017a558418984c509ee003c55586b928860f34a9b8aaf07ee41547ff857b151e1734217863507ba16ec77c85850ff10b3e167956113a50b3eab080bd21c22aac408886114ae42641b38a6e856b1bf453740d78b2a035a140c2a11e61089e1dc8a4c817b089c00780bd06260a1a05ed53b001e1c9405e42278c560ad4392800f154502f6a9f8a22815302a405e8227001e0d9c531422789ee0d9c14082270bc90a061b395371ffe415453585cd15b22972113d0e1101e21ac1b940bd844e02a4140803f09ee1b2437688651fda131486e85e51ffe1734a9b8f4706ba4ecc5c580bd15b2273a140c2270d921bb44328f47007e4ecc12bc00f1391089e54480a9aa7e00fc36486db001e0c4c05483030bea1bb44328f47276627343ec84c5050102a611386fd098a29a40548a30823f0414851811e844f0c4c007828681af1b4434840bf8b522932038cdc11cde0e74722400f81ae01c400780bf04ae536c1138a850872271a113d53f01ae01c405f86c90dda21947a38227007e4ecc4de422784ae01c406b834f0fd654fc31c8439108242bc93d80af07aa00fc007819304ae111499e860905ea04ac1b2862708ae01c406b8227139e264405d82630cd64f3212bc25701ae003caae85e484af536c007407184ae54fc16780d70dfe003c05f94db03260c8c5308a5d1fbe18e421484a910d2219c34287eb0f5e29ac857863f015e4cf4309803f135228c4ae8902300e2092c17882e913c10bd626786bb001e064ca6d86e1227a1e842798b6705ea0702167d55d001d035e05f80d7151e0b3c0078193263a3b541c384cf238e10fc304842729b6095c06b8a09153250544e9862314ae29bc15086df0da2426401f92610f761ee417894470f4e1ebc55788b9212e2aac125949f0bb24d5c2e442cf801e557406b8a8080b306ac89e400f81ae0dbc107800f017e1e4c0bf843504ae0df453789d300b20b3c4fa437d86de083ca9f803f017e095c1be8a5d242628f21bec0bf06de083ca9f803f001e1e4c0bf843504ae404c432886b1e8e1e0487781d7016a2784167cad3041a04e42a682ce801f095c1b780bf085a083c06b8377099e003ca6481b30f4214c41be89d3137a45fc40b847886fb083c1be87c3102e0e841a48479151e297421c8a3c86ef0ddc52c437d9ede45fc9d98a6e86ef300c540436f81ae262c05f94c9070e25dc12b901310ca3d1c1b7894f12b610e4411895d02fe1e4a1b7c953276625ba1b5c17114e1087e21d8651043d02feadd955f001e43a421686bb0a9a53240d984f3076e05fc7a88257017e271c4e989a90d92448c87740bf832e066c0bf955f2a7e095c1b5898b14de083c41180590f7627d483e86271e822b5405f8aaa86d7065c0cd817f08763d44aaf953f04ae0dac42b896f0dda083c4348f2d20fa27843138f4115aa02fc534436b8dc20d3c181882320fa23a44308f410c62189c436860508de1bb415486c9017e2a4a1abc7270daa535a068c97701a2261a074c6e906de158c07486ff06ae407a074c36f06fa187c7a8856301d21ac435a8eb9007e14c41ba8a8f09524212074cf5121b2214c7b7836b14ba) (ReplayFast.packedGroup 6 0x8e01086d5078e101c10280230a620d8491582ed0f56456caa480290e1e02dc01e813f1a2a34e40bf911d0abe14048798f8c807b346401bce891b7619bc74a85891d3900a682782fd2159008e10284070042008c38780370052410a01bc023071a0814004c9530012255a014c70f0daa1a4c0b5803702a64a0c5a1807b00520904707803e8047081420386d30daa1a843498095007a00dc0a983ef00fa01d40158023236e0dfc06683f7275d00f6350803d084606941bc403d812a101c98d8205007a2404040866f06a601c201ec38106a6051c68a8d19007a19bc7444095840a101c3508415084a025432782ab21e2436c0d789010cde2ca41754095880e081420a8425032a06643698429012a09b48fa81af04d6387a04ac6d30daa1a7c350835323b60e048c983f925424594301860b0c2600bc1da80810cea4c1c2d7809484db1094369841904da051c9504419880e008436986d51b6a10641c0808108f510a61028407285240447e0866f12011096203820500421b4c36a86a123220de438f83530846345420c8d190cde00f2211c69f0d2655a220cc35318d600f4943814e882b1b54350869301ba00dc94183ef00f601d48db82fd1d11081620386d50d3e1a84349838f00320644a41871f236e0de41bf83530e16180c1588209081208140f093a708230ee401e4205832255a410244078daa1a7c349841102d6101c277441188220e041a9870d0e320f1c36986d51dca36d42b1855f082a09b413595ad2456051a20ac38106a61c3438b80210d421b8c15591b7036606bc0c8819d0826447469e9523027e11644b844118e1a1c6436986d50d3e1a8487892a106f23e6c1368db506c245641a9440796ce4c921e3c407078e1c3438c841129060d4c7434411a9060e22203c3c70e1a1c6436a86a10d26104420380dd006e0fbc03d807506fe48b445e440788220f1c38687190da61a846da8f83108a101a208c3c70e1a0d4ca0f8f8500e70e04039440b86a6101e1c48e86878f008434983c70e1e0e3c06a820f027e37bc06e8d70878f1b4c36a86a1080e00640c89483236e0f1a204d22b05da4c9417e9168880f008406a820f027e1a4c6a680dd1ba10d6e94e94d080431b5419986d500424a74173835b080e265ca6889d6880f1b54010835b080e4a741738301081253444f544098daa00841ad8409080e4a7417386d30d8a27144c7895104aa2a6c19f90a70809102636a8021253a0b9ca3f87c5207644944e344078daa290a1adc6d50d4243c48db838106a60b9c94e819d032206bc1f7840506b629044b2855f1b71101637891250abe27021add29d10b2217c3d387c928fe257c4bc835b0abe32bc69b43e38c7e189435f85b10b664974a15950486f70e0402e435b8602515a13ecd6b22963c32002c00500f205cc29e42499b2e35c40e98cda80bb0df4019400589ca06e40b9922b026a138427381b7204e4d4c99992cb0b6201741be8b8f02e60d6c0028e75071244742af8ebc800b0df4371817306b62d5c3868c2f000a092413e83e3188d09f622684511d51092673f833c80bb05cc9a9805d037204d499981ab0b860dec052400584fa35047558eb5189239cc0ad800480bb06e409a824900ba4b2c915837d05fa0e2c052424980ba4b2c1c8922b05f901760b981b7259607ac272853d24564d4c02e813504922ef21ffc13501490f8e2248c4487bf18a409a918d00761a9c07280ab0cb21d440e343db8c06182c57491ee87370e5c48e839a879f1b9425b83be86af152c172400f801e0d5a0dfc00f037d07de00781f6879b003c2d543c7801e4a2a1e2c00f13610eee00789e68277003c09d43a9801e412a1d3c00f20490e960078a0a873b003c9934389801e3fa21c3c00f12890df6007872686ef003c5294373801e29221b7c00f14890d9e007896a86cb003c554434f801e274219ec00f14fd0cde0078a8c8667003c54b432d801e29b2191c00f15410c760078a648637003c4ef4317801e28fa187c00f15590c0e0078a5485eb003c4f942e9801e2ac2167c00f07110ad60078a02850f003c4ce4277801e28e212fc00f137d095e00789aa824f0194ad6812706fe10fc220824d861e00ba084c1eb1f0902b656880ac81ef0d4c0f186c3070203741cb40df829e149c53a406f850609dc5f54009801e03dc4bf800912e610d44c4806f049a262c924937d12de445c9f8898480df003c07b897f053a262431082f3103e406c42d885310be082c3cc8f6f0f920aec850839f01420422004c00f001225dc31e829d1312188417986d90852532c06f89870ac62b2c40f898510b6031c7dc824b2101002600780f712fe0a744c4862105e6095c050943d057601bc359879912de261442d8009222e096640f856312e5095e12b949712e5095e00780f712fe262417985632362406c429885f04163dbc3e490a1073e04264b7946d1a3103de007829d13121884179855f103e214c42f8f6f0f9242841cf896f1a320c1c1c08b8081bf003c4c48621131631dc5ac80f081ab003c4c440d1857a072c1079599239632dc5d68cd68183157c795800a817b0ee44ee40a98d8604d402584f2814b003c084406d841e566a020ca75135e26344d989a115b626e2007d5612a7e0294020800f00da1c144d1406d801e010403680a5007e202418180a910ce21943d387af1e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x50e4d1808129d2473460b80348103268c03285690ada050c16780a50e221c54040819f041e473469f813f134a44e44cb41438ada15a410281430c8202020a1c2050d86069406e89a3041204fc0a18d3f0e1a0762104c569006908160d287150e3200cc0ecc357035e4cf20d2c6c30ad2268c37181d90e322f2c4a987150ad2083c0d28d2483b315b42b481d90e2e1c34864808083b31b0c2b486e3179642242b6856913461c44040820f1a36069609f8034833f00cc38881d90101051e80c82c680cb113c032894f041e56ec4ca844f1eb649244c94065833a051c35a819d1346002416387c70f8a1ebc81d91b521b2019432086af2b8a29d20cccb8f1391065690884ee8307158c1d240d18abe3fb481d955720c102d605a80d082eb127c0ff4025804a09020a9ce01103d050e27b813f172d04362b993410dc6003452c84b50d560b7467540d9857e31ca069cf4b007d0306060803506f903060698333138e00d454c80c114c20ae43898a850c662a5493884b514862df453a40d386662a4c0608a61006a2a6435994c5148500d6521803501a605fc0608a61066645ac430885f21562a4c4e3881f28ba158c94e818514e900d6069817f0182298401a89eb28921eec7dc8a4318322a548be89c6806b290c32780d302fe1b8c0608a61066645ac01988610366217c8558a930c4a319c3a8803512f6064c1c88a910abe3b9201ac333018229840bf916b10c2217c8558a931ede1f0c19d82c728fe2a4401f8347027208fc01a40d381a625ec06c8b8f1521036619980c114c2034c4bd8019150a271c31092670d02517452140d38182298419980d306762a42069c0d32b762a12069c20f06663d6c0868a750f8a08741d189eb05e6271a060c33301a62a442af80d913d603040ba897a8183034c548833302860dec060414381b227ac19980d31522157c00c89c70d162a1206cc0d315220ccc06c897b23820e2c0608a430c9e033206cc143292a00fc08687c5058e290a069c19d01a603644f58147871a049a06cc0d3153625ec10789c720d204343e240d381a6214c79580d8828703640868864824300848cb410da0763fb419990ab09262a4c54891172bf629d206cca99103a290a069c33306f6034c01f40c1807e030442980d39e96271a060c0c11531033604890bf29060ee4066835b138d033694e83b900322a6c5428a91138e27ac01f84050abe18841ec830110b642949488a751fba132ca9784550ffd024685f833280bf0d4c74140438d7e2f1a008c037217e0ccc19b804306461b742628011065a0084a41803f032256b41a780d706ca1afc5e3882b061e299c19e4011866e00dc85f8043064610bc19986dd0da20c1402f870d00220f541e685cb0bba4de4125866b0cd217642ed8365058216541a79099054218743dd87b9102a1ebc23a8bc5067d004601b90bf06660cdc021832300be1c3400880912a8a02de40888610199029e47c8dc881230ccc26286dd0dc6157419e953706ca029c88c8091222612f46e783e109d9024688c8629066604b41f98091005a0d3c05480d7007d029e9bc86690bb602dc765401186660cdc217830f0c6a299c19e80a700223b3c05b847d0fce3d1c066d099069d02de2c285891d9a48646e44011867a0e1c1fe83cb23b612f47638e7d1d960d341c48349069612b49b48c950ec60044090813519fd029e314884a80bf0cdc391922f0d260f347e38ed080870cdc2b8949b245e0cf41e684a91da24a1c76c403781aa017c0409289006e010c27b803f12fe157c266813522b2340c4a48caf1a95010e1898353008625a204acfed2076124a021c313059e4fca01bc05f006e1c340408043251200fc38680431a3213dc35a896912ee25fc4a98009060218848928bb3014e499c42c8caf04961a1c06c408180be15f404080d512de00dc02f857d0e1a25a404a86b50d6600fc4c283570c4a445c00d89730536158c9f791b0812b25a4a2e895280ff17641f1405f806e1c8c00786930d4225ec4bb922f0dc625a44c383dd1da20fec88c83f91e36009c015802d00fa01fc8ed805f04d2389a03dc229099e13bc927810d081e13a2022c30b0612067c1d58350806f1c7434f86d5006d00f68659208806f1c1c01b803d23ea45348ac8d191d0d00f66f38ee4806f48ac1b087ab1d0e354468c81351a0e3f9c02291f680531314a1c40239d82403c2e14009801225a2010c023134600a418186210d3e1a84349802107ae56ec4b48a470abe55fc4ee84ef065243c2010c02106061a7c51e878b148e2a6c8a1924f12d228dc01f856306b100a601b80230daa00f4014836706c2456caa4820f071236fa014c6d5007a00dc176922b00f60d848ad80290e3202060ce812680f700dc01e80230daa01ec3d582ed24561b4c371836122b600a438c80811ff63bac9de8b1d172a18a40a185630abe28d2040c9672a92157c0c1407b8daa1eac176922b0da615f4827826b05fa034c908915b002643b4953403d806e008c29880210da62a6c00c803d148e157c51e825114a100f61bb8373062e131453387e918ba2e6c13b40378daa0d84387870d00460084aa4807b22b600f41c4803680f71c3c385870d0daa1a8400c8191236e0dfc30182b10812082201ec3612a921eac8ad803d016e268c68a817f00f6447401b407b8abe3e34407885d103d) (ReplayFast.packedGroup 6 0x4fa0d4c19d1e0104462b486d5040e570c0884199a67a133c3618135249e13cc89e8338832b0a6c1b141838d860e0418384cd231a04d45c2819482eb00847b641558aa606a209dc6d52455047e36480c081e336f467740e7a45e4d0436a94b681af00841c794d6810702f41c4911d1caa1a2c0cc405380420e3c844404f898a035a008c0e723820e2c205838b01ce013c32281cb06fa0044181404f81ce517c8e08191280e0e2cad686a10c8a0aac12286e706ba072c1298fcf0196242402786670cc219949db8f9f00a60fa40418d7706a60e2417d81bd1b0e33ec0aa811e81cf517c1ec8191280e0e2cad686ad0d42191415582450dce039c1298fcf01962424027813b0cce198417c93b71f3e014c1f483ed1aee0b040de817522ad039e045821d28be47041ec8191280e0e2cad680e705fe0aac11882130d66060c50a89ff01e226620c1c6b3030642ac4d1885904661e9c88e8318842729341098a1e846308c45268237042720741a48212846f28347f98a16846308c43d1881c8463268c11889fb1fe627e2118d0ab10b21e9c45c82098a8239520c1c349178642ac1788859208a1ebc5db408ba8be47041ec8191280e0e2cad680e7220a087404588530de648fc35a818282770aac12286e704a63f3c06585750cce4ee2045d02d28be47041ec8191280e0e2cad680e7220a087417f808b0276447453b8a9d0ac600fc56089c8827741e42cf86ef077a1b4451b408b843a517c8e083d90322501c1c595ad01ce0aac1ae8209282a022c4d18a050276293a045c2ff15461eb488281cb0116267c4dc83c5219e4294657834081172a8c3d6902d05fe072c11b8a27127a24ec53e86b50ac2400437a9075214a216c42c86870996132465787990f4e0d0c18c824b04624114aa682f1010e022c15d4237807e0d2409dc2ff02762b02104d45f23820f640c89407071656b407391050d420bfc32294790aee4a7417386ef10b21e9c10489a313fa22e4526421d83220e2cad68245081d039e3508699071619141558c7f178e1894a0791c50f62039c1d682ee8427219c43687af0f922ed41cf824b05e24112104c38f019901a6034859a834719c420d939c827b03041818a470f1628f2084ce7f0646157419e40fd984e315462883551851036606c8d2a81f7068c093403981fa03ec2108039243204241be8659217d042607e80fb0842486401c810903720d4c27b81cb06260c7c5ee8d0709e2084a084d4a700b903f692980fb82f603eca0f821881f703ec6eb867906c2085c29c813c81f700e40bd837d283e1904104821881270bcc1dd403986c2024c01c817b283e0d4c8ed81092bee086436181cb026a087497a86d506fa3eb2049cdd902f61b5ca0f835323b6086456e84472876542a01cc039012637648d140f781fa03ea01cc82902f600e437f837d00ba06ec07b8093056e190c084821904b606e40d7829705260a3c14483f10ce635dc2ff9337046e4b1c90e8511072908de05283a90a0d024e41482ed2456042412d40398c8608dc049824106fa00e42cc8676846f05ec98b8f51046d09061208093905209441a9839d01263c0a128d0c70032456a120c64306fa120caaa921503d640ccaf2423781fa12d4084823706fa04ec78a423782f60064928421d9f6a1ed210dcc23277a3082038c0711abe0d4a104d0bf06c103ee07d80ef1d59081617482051546157c1be803307020d4ca0a8ea0840b0ba41be80330702274c01f8f4b10b6217439b82e9033a4924093933d1502109c21d8563151e0dc46088be30ba5076630994f6834b06ec01941698bb2031c92e93a2828f0aa415683ce81d30254883403592a6083c0058035028e05a402e837d034a0b3c26b8135249e3754074915a834b450c0ce89b51bd23d3c7ad89bc82d3133c0054147828e1a4c005803500ba0df41678397026a3754074913c828f051c4a9800b006a06740b48381134608dc01f41698d42473a0a3c00b006a274a075c61f0ac643fa005c06512a6083c4e4855f0676025440c886520de002c4d688ad115e157c04a88190b22103409f87c907420e8c1a3827f02d203acaa48fb7133e200c8b8853710a62dc4262902d028741843f940bb90be21b47a2406592a6019419d89a900ca025440c80ba827f204442f84928177050c09f80bb0c9a254c10780650abe164425380210dc6069481b86ab0c52007c36082af105644144e686f30d66216c42f907d0f92051c6aa8891246619ac43d94b5260906964d18065041e157c0d241438176254c10780650abe1644253906f0a62268c0a181a5a4aa217c3e483a1033f0d1caa483b8828700848cb92f11eae19343718ceb070618a400f8af9082102ee4a980650abe268c05d8143003e00fa0a1c0650abe00840a186a524aa130c429902d20ea41844d741998772268a0a1c9931ece265209fc13f0daa13343528143007d051e32090630ced050e4a980650abe45c442f87c9058e268a09fc95300ca0cec4d440bb828e45c2040c19d232901964e48199006b01944d180810176254c107813f006a16749428dc51ba237bca7d8697059e1c3c3619464827f0dd40408953041e02ec03282cf1b8902ee4a9808100ca050c1c9813f09aa1b547a894e504364c740cb886f1e1600bc1f3852f082e432c05d83f4827f02044d191cd006a04fc6a181af2639)) (q (ReplayFast.packedGroup 6 0x375c0c581af036a086c2b8800905da0a64636806f1ac62fd4645406f999e315c0378e4d01e101be25584af14e5018e32086e3099e0b9402286050d8617f4021824726fa0c24189948900c62afc3328b8f026a04e4927819b27f60a540048b67227a0d84176922b0e2a315c14c93cb04d250440ac83151e5e31b465d8c1f19bd018e0cd8641294242246658045026a493c26786a52112190438d857107261b8c36185fd06160c2401783c300125284a548043048e5224189913d06c20bb49158c570532130405682690946324c60f806301e230d4726406380de37cc65440458dc6133c36185fd0086091c18583090c82180c04d802f0786018c02294a92739011602286e3099e1b0c2fe830b0612026c01783c300860c4cadd8b8f026a493c1ba93fb00120dac1b0921905da48ac38a8c5705321304134947302b20c546498cbb07b6307c1418cde80c71b8c26786c30bfa010c123804506160c2404d802f07861a9415984cf0dc61b0c2fe830b05ca1a94ac38155249e15a491585e2808b026c37184cf0d8617f4185830905ca1a9418986410b964f74a4485dd0592561c16c82db001205549448707026a01ec97b913d0cd2056490883151b5a31b462b87df28e609fc7268401014d010e022849d0649003e26786d30c821b8c06386250bb205a4a9b86bf24c617f41e4800f00c60efc17281470ea20b8404f400f8da6010a003c0bf000e003c07340bf817e001c004821501ce535c0ba869f22b20d4c0368e8480730df401c8e8702b647b40438c4f02f706ec02e400f8012003ca534175800a535c29e841d0825001e00380e786fa3b9a003c1cb017e32e407792cb043201f407381731dc63b7c6a68d05000e3b446cd85851db1058685c8b7882b3317c674414b81de0b3c03680bc824321bca5191468233026424393a681e7004412840d596f210fc21d843504e20df45c780d502f6456ca7482a70daa15a40cb813901e64bd410389ef0b7e3dc2079c17b02950356004843b0392070c8ec854f241e32c2061c6c302c1011e1c08046817f34541018008817b34cc6c081d3194102d638a8032811712fc16a4037817e268a004c00901aa03444a980d310b21e9c01f80371cee25a41808f73117208bc4c285d927450026004896f12a60354150803712d251743f286b310c2261442f953704b100de06a8953130e00dc01f800912de46e44c580bd12fe022c40f90ab0ac626141ba80b4817b03542af808b103d02d688b89728117214c7b7823c80130dec06a801f004225cc05a80090d4a158c8d8839d0232130c42980f312fd00de4c380c3024225bc05a80bd01aa254c7a58853205a216c1ce808b12ee4d0401b408b92de222c44387eb01aa022c4bf825d0ad2450c060884112e5022e310855f24ce022c3944121818602f406a89531e96214c31082a1006e15cc2b489771ff225fa05ec0d512a61ad405e800982420022061c0d512a63d2c4298f2b018500de060859701aa254c7a588531e5600dc061c6c7131500de06a89530d6a00dc05ec96f28ba25a201bc641001202f41c68036817b035435a895312d200241188121098a090a05ac1750011022e21782a3053e132c26480c281070564039406d84120e2406880511a322e3c88e855f0116094c3788853205a3dbc03680bd07a60f5c72a84c720c101b61c4820900a234645c7911d0abe03443788853205a51dc00c82e72a8a3952028c05100da096c2188389041256ec88e855f07720cec129891d134655fc05e406d84120144add911d07120344868842b05ce09ac97780bd077201b44d14051839608241c480d11caa020c12d861f21b2014488a85630952216c429885d0a623f743f5902d0e6e4e1c93d90af0b220edc1ea80af041607440e79001223a4a0427684b310aa06cc6a0408384120e2404194af222e49247af822704a605fc85588531ede512405e864f032a1aba041ce5504120e2488e855f085e09ac05a8121010509ae1c4855f01a2435412940b58712034472a911d0c520824320855f016a0cac8db817f21a6567a05ac389223a157c72a8209016a02f2104c26b282a08241c480d105ce19ec88e84cf1bd206a40bf87b704a509aea0a838901a209ac72a826d0642096a136c26b04120df41c4826d223a4914052426d8a7e157c2c08f1484d70df41368567223a09ac144c9bb014909aea0a826b071109b6a0a820906fa0e248748c1b223a126c135d1ab04b50826a0a826b223a0e24068837d0abe19ec1738f150aea0822135c38901a25574aaf94db1caa0b9c7ef88652076436412dc3b9146d094e1dc8a3081171bfc1c480190116020a068c6b5007d01461c4856301a2014488e40d18712187c2f8863d0ac612a4068803f0d6a53e479c818705ce443c1078d1880a312a431e85f10712187c01f86b50dea445442e85310e6e164410580bd0712187ca7c818702ea01441c686631b9d094612882f500322a6c8879483132200fc06089ed13d2188481c4023ab3a01cc10b802284a30df417a805d070202f41a98ea10abe158c4f6955d13c909362c38ea084970c3412640d181a240a2119c6e304650436977810c828310840a04245839632ba028c05102410906010901481b7134406d42378dc62c7a119c629161903a62af80e884631b647a5874710a508763108b592971084ea94813f90c2) (q (ReplayFast.packedGroup 6 0x520c06883531d0653441e24041800251fc3e2809514ed0086010949d099a002401a86a5041e18841b683b92949008e011833d006a002402386ff015a03a410780bb00821f244f189db1eca02044ea4047815a0aac37f837d004602b419e80470106214c795881d146d020e06891250069011e0418502808302ec39c879b0c4218ec8ce82f3053a4f9494b9081058a219415d936d20761d3485587830471008e056801104a218ec0c8833d0172219481d802329be155c53a90ab0d924cf4213821d0dfe273403f8040804702e4432903b015a004437f837d016a011c01140b5867a034405a40b9815a00448ce8250816b0cf489283c50de102b64da8a59067a469c05d88652b61029e1a9806d1d49027e009839d1c7d02767158d571cb23f34661409b801237b46d48d95039a1a6c1328d6c80eb2784abf855f14c500f633193b8805300f4014809d26821b54004809b06060cec0868393099a1a9201ec03d00ea291a04ec03d00ea0c0c04e8a4701822dc451b409d813600f403a8303003e28c404f8008813700241078303007a01d404d403d80520024863809d06a601b40538033007a36fc8e681af1af23a842c28ea5091a3a5a053c20f0011027618180292b76002404e8a4706762dc4518801f146d02761818033005256ec863800914820cec1c08a2e807b0d4c0368e9b007a36fa03dc43119da18a44c14029814e0024107809d0d86000403d835d0dc60dcc0c0831700ee152413b831b0c8218a4014857d0daa13340b2890322b201840728539122a045a014c001013a002410780a706e601ec0c0831700ee09dc31486410d860d7437189a305420a04a1c80290f7a130c1b7878122b21b540b281d7018614ec48180e5015e0b8a053c001001201ec04fc33b148d0276004820f000201ec04e837300da0a4415a409d8012000403d833b00da10f44ff407b80020024181820f00f6026e005806d294a034a03dc30314620084352800b099a188409e4079859e39ca03bc55d08be1baa03ac00106f901be06886f080d319048208019224e411c34f86a10d2648ac176921f01ae07242098b67059e0cd417e9359094654e42d6939c80c70e0409440599a6e32940e98d84804f1b4c081400f82324e9c04b8abe80032e3c00080270e3244ac38786d30daa00843508693099e190402c806302a256ec2aa8f331d72447c30086130216068c11a9359026a06cc11682df001d018e02c80010d2604c475c405980120004013871922561c3c36986d50d421a4c267915b0f560bb41b0805902ee56ec2aa8f3309e654d4871921526b24f6c19a806c80b3133c9a99317242a154a013c02700021b543508693099e190409a924f16ce13cc09d87fb066a06642518139047e088c3578f92804f009c1a9806d1cdd009e0138001171e002436a86930dc60a54add864100b21c340318069036648841768e47277601ea034c009267a01141e04063899e456c27581af00ed01662678a2903663f82013c0010042009c1a9806d00870b3c73a4027800218940108b8f0daa1a4c37182952b761c34167800f0172011411b400f80120d4c036809b00b202f2000c6e3099e009c35f85fd000206741388369024d000601386e3099e1afc2fe806f00c62e3c00495bb00861894320800f096601a40008bd306a601b4099915b29c655a405e406f899e0b941848135267a319c09c40698dc62e3c0078715099e009c35f85fd0c4a1904000933d008a018ca7d800906a601b463480bd037244f2007c063171e56ec01380430dc6133c35f85fd0c821c8c82394e51e660834a7d800f07260b9411282291f8e0d4c03692070cd619a40ec80ed019e01bc61c82ed1ce639c422680de80c72e3cadd80270c824a242b4818927f6003c0884043a95e445a013c0270086018c2b485710ada01a403c819d0a9e01d4314887d059e026e00481bf06a601b468f407b80da51ca03ac027008601a40318079033a15c4004856d0ad201ec0e48af123b201d48d78cad0e2a029203dc027008601a40318079033a0b3a03cc571001215b42b486411ebe4cf40e08601088210fc8ec8071233213b48b482ed24564c947d08fd312c501c6a1381c080d3018c2b885690086009c320915b09da01c438e894300ee06bc03440779ebe4cf4300843f24b2303c8cc40718086018c2b485710c82456c276856d099e1c540388f5f267a180421f8959034501c60d780b500c7010c01384cf225656ec5c7931d1e664fec0318943091606bc038958322ad01c68fa90cb17420352031d31d032e4fec5c7912b0086133c031907122ae069c0a64063804e2e3c14595bb00860b3c00481c923b232c2021c0270c82018c0d9804329420d4c034c06d0341010e267804300c606cc5c7940300d2154c0d880092b7601dc656878900e101de267804300c606cc5c7940300d202d42a94069971e0024add86410a9e1c8c65890e3110a2ca416f807900ee3fac1d785e280c72e3cadd8043004e4cf498e856900d21c54031406f86d20b3a034c009024e0b3c0b74063a80600243718981008b180403481608087009c0b981ab171e06e498e82710ad2500c00482191286052a013c135004e133c36184f2804f133c172933d099e0b9437186c30bfa010c123937d06120c4c320804500c649ac32b809d0caa56bc013871b211252a46658135249e) (ReplayFast.packedGroup 6 0x56b44158323060600fc060834f06ca1b74027402780060cb200fc023001e000c00f832c8043003c001838f0659003e0118021001e034401e8043006a009a021c641221e03cc120838f00a60644a1e83852b5a028401d812d086e036c1a8824b0256046c0f281c0807b003c00c8001007a27242af806f10a640b402195451379010e1c78641019a268a01ec0030002269c01ac00f0abe0d4c0368078801f000c00f89a9003e000c000800f14c5009e000800314c5003e310801f0032000c2af881f10be1f240078027000651dc198400f8abe188400f81350d86006400186e3068e00d436a94770d3a022c3da89e101ca003c5f7948b203500d600f8003004f03043c58a5c8043008c0018001001200a41078021004e007c032862114c6157c04a8d9f103e56643e2881910a6456ca3f8b410b1e40b48ac834b069a0bdc20684c311ee23ec0a140278012083c02883a10f8a40ec0414021801200a410780030c820084013825307421f1481d80d3008d009e32080290042133436a80090c52000c00086e30d8604d434e803d120613cc032806101ca01d464881168007000c0138043001200a4107833b006a008c032945d065e1acc17882f30c52000454e89ed2a6e01a41158ffe806b000c02180290ac646c44298f6f213200d2021c0030002010c0258023021246c44298f6f0fca01dc5b880c128ee3c5a03bc043000600040258109004646c44298f6f21322722025c0030086009c000862900962724a2e86b3153a01a41e880ab20c9012e001813f00860064001909921421f944de89910bd61e2ca3b80c08087000c02186211345010e02183d70095013606280608097000409e40438002291c36a86e3004e1a7417f94770006084c4ee402780da0d4c013400380060064021403d8d861b8c2669341218e15cc0b288f507260c2c18483eb005e02cc064803c80870024014800306ba00043718323044203049a0857300f6024a001c3030006010c00080b703ed000e02180010006002406082210645000e00183530712009e1ae8017859e06840524003888a0c14021835d0c8204d40568027057a000c0488337009a54dc1b28595002e18741a74027815a010c36183050dbe190419b82f5085e03140308069069e0d9492f82a10c3a1eeca23830f1f0e13440258263004d01a67a683d1047e02a2021c001064601dc004947705ea01dc004807f00d20d7415287e50aee010c3de8737099a1b5437186c3026a1a748ac87b501ca01842988bef094e063c79e81c080d320e4a3b85770dbe0c6c03482a5085e02e43dd80b5030a268cac88a4c816b0d74021c38906a6010a03fc077001251dc2bb8023015a157403f831b00d20a9431e80b5017302e45c582b481731b5437194c10d3902d625484cd0f761ef43f5873724f654ac2c6407f804601dc00480ad0aba15dc03f8389094901fe03b800928ee008c36a86df0dc61a7418480b500fe442c1ea82f5054a0cdc1b2863d0bf23c8493d40b580ee0024a3b82f500ee00242bb81350d864af429886d50dc61a74a3b8fd5060a008c056855d09ee0cdc18784a90d9e09542c68cf1103609143d78344815b0004191407780ee00040e580b50052083c1ae80ad0646060495580b907123dec14340b98daa190400086e30d86022c48191f507c902b60008023064602b419b407783960d7400080b5041e1b5432086e300ee008c1918181014a1b0c045890323ea35ea03bc0010646072c0148181062201dc12f40b5839600a41ae80010c52024e0498022815b060403b408b899a1b54371869d22b203940458060813b18a4320832b236d024e191832d06220d3a034c3d7062d019e272804988d2024a01dc4bd180900b688c812d097a11a200dc135000b01b41a98dbf049a3a6a001c023000a000a007c18d031e003a001c019071e190400086e32aca13b488c801b03d6078c10a81dd058200ec0018067051a0124036802c809340bc19a402d829e0302001d119076e18a400181c70156012422e8465056619d455e802d24b60d7c0368e74800718a416786c300064b8c060827d013a01a2026c33706060134196409d8abe441454f89c9027a298c4f682f30585000e16780c104fa01a42af902f1fca0cd41178003153901a619b8303065a0bd4026c827061d00ee36985dc8037006427691190c821b8c00d846108b207040fa81ed03e2461c00d8f9d0cde349c060827d00760bd406c804d09f2161c6ee404d99a20afc718403b8002157c4e482f313d9006e480839d1bc9003e314823b2486013400d400580461904176922b001e001416082fd2a35003e011803b0e1e1c5491582ed06c200640e586290c821b8c03486c3026a3ea40c283df06d6315c17e91690762172c9568675001e08040c781b500c2308426f80ad08da321c0a2809d029203f2056cd3919f23a3c1aa8e8c80d31c3c38a8019071e01a41d3816b204e03b4a48406980da0d841c780690362409a034c069059e0722034c1b51ce900ee91582ed06c20e3c3718141243214f40bb803b074e07d4823806921220124209403b871e02b40c781f5007606d403440ad83820bf405592430465024e22580228103024c1e24047806a095a020c25113c1008e19e804100462a02020c001146e010452c8109060a26d492a8e0124bd010651b819f00020104004838f01e6)))) (q (q (ReplayFast.packedGroup 6 0x343c0af81250ec61f4c848918717de03e421095351dde0ec422293671df9006e000801a801b0004002837d001a37bc000800506fa316c000817a803700141be8dee801b0034000820b000a0df484891870842316c5f788a70156306c6b88c97264a238c59f8515077e0d4c00cc2091d490036000800506fa003400c81b118b50066006801703220004002801703960df405283131586343a006c001026e082c002837d00ba00340008005002e080410181cb06fa42440e0931f25820e9c0468313167500360de8c5a800b000400d800d002e072c1be80050032007c2bd80210a7214ec65f8d0d0b12342401286c30f6a2fbc0e081f51a0d00960008017039632fc1be806d06a633ea010c001003e15ec27b8019000a006c00b81cb06fa32bc685401f80020014006801706fa15ac0c984cf2aba2e4c220843f007201c44ac91412a3a2de200cc001000a003400b837d19de00640c9856b0332133caae8b93087e00e44ac9355004900660008019003500160068017000a04d4000837d003e0084b0e8025841236fa010c00106fa055c0524005800a007e0de801e800b00041be8017000a0094010802e804b01540fe802680430004012800d038a0df42868135014a00041be81350dce058c1a9820906d23a1a002c001004a006c006801703960df4014835d00e60d4c10480051d42361c621802f020e008427b824e805f5954033402980020df41ff40258002005c1be819107fd006e000800d002e0df4012801b03de00a46928ce5036230ac6b680850069006e0008025001a005c1be801b1a4a339401e81bd1ada16242c38d671ad22fbc07c965520561414a9a8b3f0256540c01781352472029201ec001004a0df400d8ce51a2e00346928c2b010e35b401ac0e10b0e35a481584e51ac23564228853480370004006801706fa07e40fd80350036009e77085871dc9006e000801b06fa0034677800106fa005c00681f903f600d45b681c5004e15ec07d83fe804f148428c81010009006e000837d002e00340fc81fb006a009c67781bd0035009e000837d002e00340fc81fb006a006c0de8d0a803700041be801b03850096000801706fa009c014802500020df400b81f9001a32240fd803500a90096000837d002e009c014800d1a4a0094000837d002e009c08e800d038200a60f781f318e9009e000801706fa009c0fa81ef1aa1009e00080af023a003400b837d004e00a401a91dd1bc900e6220843500e2543201ac00103fe42f40b8857b26a64c5c90a8b928053047400681c0804f000408e800d002e0df40fd8d25038200960008d17020a047482f8d6d0b12161c6b38d6917de03e4a9a84211ab2111490d8d61169a142c27a4019802e15ec27b8244801b000400b81e503d6072c1be80190af613dc0068d51195e341a006c001003215ec00b81e903ca077c0f581cb001900863a58777180e043a006c001036e13dc1be800d1b2635447728c4f0112041c0108ee11862572a010c001036e0df462784f70072142c272855d180e3b4c27f8ec88033000400b81eb01f60df4052801729b6077c0cc401780020df400b80190042113c1cb8025004e00a4015c1af006500a6000858300124dfc697852106ad009e00086e525da01149bf40258002005c010844f072e00241be90c88043000400b80190b061b94004837d0042009401380451302143c0024027802e4cf4012c001002e0df40ce80a4804300040138001002e00642c184d506fa1e4c245801f037206ec9bf8049087e2de490a90cb083e2d7200fc00100b90066000801706fa3b9c8ae931d002f005c000858106fa3b9c000837d0b02007c00480190c52008430480250492009e0d7805c804b114cb228676804300041cd401f80020df42c08c1b2396538c04b864501ce026400c86290c090066000837d0b02306c011848b1e12007c00c91cb05a60584139401980020df400c800100120df413081ad02da092200fc0010916008c2c0837d0c4a007c13080f504ea01f49e5401f80020df478480230033316c2268f14802f00041be858120fe0022007c001072d0036000837d1979000e0d48001802e0c0c0068003071e51ac000800f088a0ee41a981091d05005e0068003071e51ac0078563002e0ee402f4017801a000c000800f0c3e0064887813c80070004001800f002e061c006832d14c600644d4868b14b90036007800300020024014820f001a0d1c028834b069a55241968a6311ee23ec30f8b711b3e03ac25884af2365003600784450006000400681350042005c00f402196860e040318278803f00240078027210646c200bc5630aba0c72006c00d06a600241078496801b0d4c006800f088a0004ab980171c7202047394017801a55cc1a98017013e0d4c0dd800d2ae6005c01091f5001e11140008081003d0086007844501ba451c22995f70d7e00ac8b08266803f06ec62081af1b0a021c07181b919ee002402c8d372ae20094a3480a2802f00340078445000238ec0408e82801b0024107800f000600341c682ab292a01441a98e6f1b6e06e40d78121236e0a1499d902e801f008c0078021001200a4107801f00a20d4c00b803f069e00d417a838d013a44c4089403586020a7417987a90c6e0d94a9b830e802f008400f83530012014400b40218c82008485f8023001e000400f80270322) (ReplayFast.packedGroup 5 0xc00586430cf219dc2e68bf90c4a004c62c85a71a263832006d1e9011e509c4e58b72800f190c003400b8c86158c01180078c521abc3df8cc1292e563416682a92b9204e410f4001800e0004001800501d2298c5238b7d1572008c82a8a9c800f000c017855f0002006c01083050052054c92f4001800600cc1c0800700120014005820f0c86188400080e901761f241d182f10f7e008c2b191b108fe216c42984a720fa3cac33b8679103a18942e68030800f00041ae80110082000c31d800501d2001c4298f2b1eee291a003d5fb2b1a008a001c0030646001c0028289004615740368166800f000c0068019023e1bb44328fed000a00540038017026a07dc31487bf096a10c4ac6801d057a032c0fa82cb16da2c6c57e805b169d00660028015000e000c2ba801780e600341918b4b1dce37bc00c880f004e0af4a618cdb00461bac02d806a802b001c0398009041e003c6ea40078006003400a800700120014aa38023002e04bc0bc8b4306460cb4084852a802f49447e08678800f001400181cb002a082c18995470046005c09a80070056341c6c98105024600cc3ae81bb0eea03fc627400783d6001a00bc55d1e2a07ac77240158006001400b8035005a3b9c00a80371b4e147c66392d2806f082c01580091a5e4cec4b6402d800a00dc10c8fc101ee03bc96980150a3a145c0164037825e05e45a1800e806b005c00491f5000a082c0ea83b308a604bc5a1800f00563b9c2468d2e802f000c00286430396085c10a801726a600d40f481e503d62f744b684b50cbe0c9c3368bd1158a412201ac003000e001200bc575000f001c1918ced2252008a001c017000a557c6d580090006083c007802b8056375200bd4db1ea2005a018c03713fd001e0f081e903b6079c003400180020812017c001154500b600084d6805300044e940278002179a012c00106f900860008a56803f00041cc401b800229ba00ac0010afd003600082e8800b000400680a1000a005c1be801b003e00ec0168f15002a4244784921918290056000837d1dfa028401d8445244e00848c382c104de3b9c77e8f110806072c0f181dd03ce35c400a8d9719b605741688be4804300041be80a1006200bc99993250a7a07046f7909b20be05f40c8818d01c21d8c7528ee70e9e286413d8e3d26da19b466c401f8002005c002922706fa042478a401b8002001400b837d09ee072c05381351a1e32bc6b884cd244e306c78a818322b213c400c804d021100660009246801b0004002837d18b600040bd8001000a0df48c38001001a13dc1be800518b6006c7238018803700043618313003613dc002837d026a)) (q (ReplayFast.packedGroup 2 0x12e4642809b022a1202009c0010aae00347a880070006002c04d81a5009100360008dab0002001c001800b001a0be400980150c4a1984123821123aa3b9200ac43b0c861b9456a82d72b8e04e2006c00d002700040ce84a70023000c00080070046187c00580a501624212006c001000e3d440cd800d076e) (q (ReplayFast.packedGroup 1 0x36ac5c9819d003e3b92003c001000e0034004819d0326066c00884a70092509c34d800f00ad0026000843b0dca3d4400380030016155ca3080090026) (ReplayFast.packedGroup 0 0x128005000e000c000800b0876)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31724 : (runProg 6 (evenMask 217) (s31724,get4 s31724 0) p31724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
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
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h47 h48 h60 h64 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31724 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3727,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,(R (R (R Z5324 u60 60) u91 91) u124 124),Z753,Z753⟩,⟨(R u4 Z1825 4),(R Z6670 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),(R Z7525 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4092,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R (R Z5706 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),(R Z6937 u31 31),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2917 57),(R Z7700 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z387,Z4420,Z387,Z387⟩,⟨(R u57 Z1239 57),Z6110,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2212 u47 47),(R Z7139 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7834 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z615,Z5034,Z615,Z615⟩,⟨(R u78 Z1532 78),(R Z6390 u47 47),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2451 u112 112),(R Z7343 u30 30),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3775,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),(R (R Z5394 u60 60) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z6719,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z228,(R Z4160 u86 86),Z228,Z228⟩,⟨(R u53 Z1032 53),(R (R Z5835 u60 60) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2027,(R Z6982 u30 30),Z2027,Z2027⟩,⟨(R u121 Z2938 121),(R (R Z7729 u64 64) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4604,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1317,Z6178,Z1317,Z1317⟩,⟨Z2234,(R Z7198 u110 110),Z2234,Z2234⟩,Z3261⟩,⟨⟨Z639,(R (R Z5090 u86 86) u91 91),Z639,Z639⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z6470,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7408 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z911 u86 86),(R Z5473 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1917 117),(R Z6835 u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7641,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z316,Z4248,Z316,Z316⟩,⟨(R Z1150 u31 31),Z5982,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2078 u112 112),(R Z7012 u110 110),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2981 121),(R (R Z7766 u30 30) u47 47),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z514,Z4704,Z514,Z514⟩,⟨(R Z1364 u31 31),Z6262,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2316 u47 47),(R (R Z7253 u30 30) u110 110),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3353⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5157 u86 86),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1738 u42 42),(R Z6530 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,(R (R Z7444 u30 30) u31 31),Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3880,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z947,(R (R Z5556 u60 60) u124 124),Z947,Z947⟩,⟨Z1963,Z6895,Z1963,Z1963⟩,⟨(R u120 Z2898 120),(R Z7679 u47 47),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4348 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1174,Z6050,Z1174,Z1174⟩,⟨(R u106 Z2166 106),Z7042,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7790 u31 31) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4949 u60 60) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6326,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2356,(R Z7277 u64 64),Z2356,Z2356⟩,Z3415⟩,⟨⟨Z736,(R (R Z5232 u60 60) u124 124),Z736,Z736⟩,⟨Z1788,Z6606,Z1788,Z1788⟩,⟨(R u120 Z2705 120),(R Z7475 u110 110),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z757,Z5339,Z757,Z757⟩,⟨(R u4 Z1833 4),(R Z6685 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),(R (R Z7561 u47 47) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4110 u60 60) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),Z5730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2008,(R Z6945 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2922 57),Z7706,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4502 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z6126,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,(R Z7162 u64 64),Z2219,Z2219⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7841 u47 47) u64 64),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R Z622 u14 14),(R (R Z5054 u60 60) u124 124),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6406,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u48 Z2469 48),(R (R Z7361 u30 30) u64 64),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5409 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1874 53),(R Z6761 u47 47),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7604 u31 31) u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R Z254 u14 14),(R (R (R Z4180 u60 60) u86 86) u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u117 Z1062 117),(R (R Z5860 u60 60) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u48 Z2032 48),Z6990,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u121 Z2942 121),(R Z7742 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4638 u60 60) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1326,(R Z6194 u30 30),Z1326,Z1326⟩,⟨Z2238,Z7216,Z2238,Z2238⟩,Z3317⟩,⟨⟨Z651,(R (R (R Z5112 u60 60) u86 86) u124 124),Z651,Z651⟩,⟨Z1680,Z6486,Z1680,Z1680⟩,⟨Z2582,(R Z7422 u64 64),Z2582,Z2582⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3841,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z916 u86 86),(R Z5486 u91 91),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1935,(R (R Z6844 u30 30) u110 110),Z1935,Z1935⟩,⟨(R u117 Z2844 117),(R (R Z7649 u30 30) u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z323,Z4272,Z323,Z323⟩,⟨Z1156,Z5998,Z1156,Z1156⟩,⟨(R u57 Z2100 57),(R Z7021 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3011 57),(R (R Z7775 u31 31) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,(R (R Z4726 u60 60) u124 124),Z532,Z532⟩,⟨(R u32 Z1395 32),(R Z6282 u47 47),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2321 u47 47),(R Z7260 u31 31),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3372⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R (R Z5169 u60 60) u86 86) u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u106 Z1746 106),(R (R Z6554 u30 30) u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2662,(R Z7454 u31 31),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3884,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z967 u91 91),(R (R Z5574 u60 60) u124 124),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1972 u110 110),Z6906,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2902 120),(R Z7685 u47 47),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4359 u60 60) u91 91) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,(R Z6066 u31 31),Z1178,Z1178⟩,⟨(R u106 Z2182 106),(R Z7073 u31 31),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3158,(R (R Z7796 u31 31) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4963 u60 60) u91 91) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,Z6342,Z1474,Z1474⟩,⟨Z2439,(R Z7286 u64 64),Z2439,Z2439⟩,Z3422⟩,⟨⟨Z740,(R (R Z5265 u60 60) u124 124),Z740,Z740⟩,⟨Z1797,Z6622,Z1797,Z1797⟩,⟨(R u53 Z2724 53),(R Z7482 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3741,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5361,(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u4 Z1838 4),(R (R Z6697 u64 64) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7567,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4120,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),(R (R Z5793 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,Z6960,Z2016,Z2016⟩,⟨(R u57 Z2929 57),(R Z7717 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u91 91),Z6146,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2223,Z7177,Z2223,Z2223⟩,⟨Z3245,(R (R Z7847 u47 47) u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5070 u60 60) u86 86) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1599,Z6426,Z1599,Z1599⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R Z7367 u31 31) u47 47),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3797,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z869,(R (R (R Z5428 u60 60) u91 91) u124 124),Z869,Z869⟩,⟨(R u117 Z1900 117),Z6800,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2806,(R Z7624 u47 47),Z2806,Z2806⟩⟩,⟨⟨Z290,Z4192,Z290,Z290⟩,⟨(R u117 Z1069 117),(R (R Z5872 u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2045 48),(R (R Z6998 u30 30) u47 47),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,(R (R Z7751 u30 30) u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4676,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1336,Z6214,Z1336,Z1336⟩,⟨Z2242,(R Z7237 u64 64),Z2242,Z2242⟩,Z3331⟩,⟨⟨(R u78 Z683 78),(R Z5130 u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R Z6492 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R Z7431 u47 47),Z2607,Z2607⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3868,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z928,(R (R (R Z5500 u60 60) u91 91) u124 124),Z928,Z928⟩,⟨Z1942,(R Z6860 u47 47),Z1942,Z1942⟩,⟨(R u117 Z2848 117),(R Z7655 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z330,(R (R Z4303 u60 60) u124 124),Z330,Z330⟩,⟨Z1161,(R Z6014 u110 110),Z1161,Z1161⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7028 u47 47),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3015 57),(R (R Z7779 u31 31) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4912 u86 86),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6294,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2339,(R (R Z7264 u31 31) u64 64),Z2339,Z2339⟩,Z3380⟩,⟨⟨Z710,(R (R (R Z5190 u60 60) u86 86) u124 124),Z710,Z710⟩,⟨(R u106 Z1755 106),(R Z6570 u31 31),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2689 u56 56),(R (R Z7458 u31 31) u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z3962 u60 60) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z973 4),Z5655,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1976 u110 110),(R Z6913 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2906 120),(R Z7691 u30 30),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u68 Z366 68),Z4380,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,Z6078,Z1182,Z1182⟩,⟨(R u106 Z2186 106),(R Z7104 u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7820 u47 47),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4994,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1481,Z6354,Z1481,Z1481⟩,⟨Z2443,(R (R Z7291 u47 47) u64 64),Z2443,Z2443⟩,Z3428⟩,⟨⟨Z745,(R (R Z5300 u60 60) u124 124),Z745,Z745⟩,⟨Z1808,(R Z6638 u110 110),Z1808,Z1808⟩,⟨(R u53 Z2729 53),Z7490,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5368,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u68 Z1854 68),(R (R Z6706 u47 47) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7585 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4136 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1018,(R (R Z5815 u60 60) u124 124),Z1018,Z1018⟩,⟨Z2023,(R Z6970 u64 64),Z2023,Z2023⟩,⟨(R u121 Z2934 121),(R Z7724 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4544 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1310 u30 30),(R Z6166 u64 64),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2228,Z7191,Z2228,Z2228⟩,Z3256⟩,⟨⟨(R u78 Z633 78),(R Z5080 u86 86),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1603 u96 96),Z6442,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7399,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3805,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z888,(R Z5452 u91 91),Z888,Z888⟩,⟨(R u117 Z1909 117),(R Z6829 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),(R Z7633 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z303,Z4232,Z303,Z303⟩,⟨(R Z1098 u30 30),Z5966,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2062 120),(R (R Z7006 u31 31) u47 47),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2977 121),(R (R Z7760 u30 30) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z499,Z4688,Z499,Z499⟩,⟨Z1340,(R Z6230 u64 64),Z1340,Z1340⟩,⟨(R u106 Z2270 106),(R Z7245 u47 47),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3339⟩,⟨⟨(R u78 Z690 78),(R Z5137 u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1713,Z6510,Z1713,Z1713⟩,⟨Z2623,(R Z7440 u110 110),Z2623,Z2623⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3876,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z940,(R (R Z5529 u60 60) u124 124),Z940,Z940⟩,⟨Z1951,(R (R Z6880 u64 64) u110 110),Z1951,Z1951⟩,⟨(R u120 Z2893 120),(R Z7664 u47 47),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4324 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1166,Z6030,Z1166,Z1166⟩,⟨(R u121 Z2125 121),(R Z7034 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7784 u31 31) u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4937 u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6310 u30 30),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2346 u110 110),(R Z7271 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3386⟩,⟨⟨Z732,(R (R Z5205 u60 60) u124 124),Z732,Z732⟩,⟨Z1771,(R (R Z6590 u31 31) u47 47),Z1771,Z1771⟩,⟨(R u120 Z2693 120),(R Z7464 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4060,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z982 4),Z5686,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1990,(R Z6923 u31 31),Z1990,Z1990⟩,⟨(R u120 Z2910 120),(R (R Z7696 u30 30) u64 64),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4410 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1215 120),Z6094,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2198,(R Z7125 u47 47),Z2198,Z2198⟩,⟨(R Z3205 u110 110),(R (R Z7827 u47 47) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u68 Z589 68),Z5021,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,Z6374,Z1496,Z1496⟩,⟨Z2447,(R Z7304 u47 47),Z2447,Z2447⟩,Z3445⟩,⟨⟨Z749,(R Z5315 u91 91),Z749,Z749⟩,⟨Z1816,Z6654,Z1816,Z1816⟩,⟨(R u53 Z2736 53),(R Z7511 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z754,(R Z5325 u91 91),Z754,Z754⟩,⟨(R u4 Z1827 4),(R Z6674 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),(R (R Z7528 u30 30) u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z175,Z4100,Z175,Z175⟩,⟨(R u4 Z990 4),Z5707,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),Z6940,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2918 57),(R (R Z7701 u31 31) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4472,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z6114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u47 47),(R (R Z7141 u31 31) u110 110),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7836 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z619,Z5042,Z619,Z619⟩,⟨Z1533,Z6394,Z1533,Z1533⟩,⟨(R Z2452 u112 112),(R Z7344 u31 31),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5396,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z6725,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R Z7599 u31 31),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4172 u86 86),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u53 Z1033 53),(R (R Z5836 u60 60) u124 124),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2028,(R Z6983 u31 31),Z2028,Z2028⟩,⟨(R u121 Z2939 121),(R Z7730 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4612 u60 60) u124 124),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1319,Z6182,Z1319,Z1319⟩,⟨Z2235,(R Z7199 u47 47),Z2235,Z2235⟩,Z3263⟩,⟨⟨Z641,(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),Z641,Z641⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6474,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2560,Z7412,Z2560,Z2560⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3833,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z913 u86 86),(R (R (R Z5478 u60 60) u91 91) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1919,(R Z6838 u64 64),Z1919,Z1919⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7642 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z317,(R Z4256 u91 91),Z317,Z317⟩,⟨(R Z1151 u31 31),Z5986,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2083,(R Z7013 u47 47),Z2083,Z2083⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z515,(R (R Z4722 u60 60) u124 124),Z515,Z515⟩,⟨Z1365,Z6266,Z1365,Z1365⟩,⟨(R Z2318 u47 47),(R (R Z7254 u30 30) u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3355⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5159 u86 86),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u106 Z1740 106),(R Z6538 u30 30),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2659,(R Z7447 u30 30),Z2659,Z2659⟩,Z3614⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3881,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z956,(R (R Z5563 u60 60) u124 124),Z956,Z956⟩,⟨Z1966,(R Z6897 u110 110),Z1966,Z1966⟩,⟨(R u120 Z2899 120),(R Z7681 u64 64),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4350 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1175,Z6054,Z1175,Z1175⟩,⟨(R u106 Z2176 106),(R Z7044 u31 31),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7791 u31 31) u47 47) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4952 u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6330,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u48 Z2362 48),(R Z7279 u110 110),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3417⟩,⟨⟨Z737,Z5250,Z737,Z737⟩,⟨Z1789,Z6610,Z1789,Z1789⟩,⟨(R Z2716 u124 124),(R Z7476 u47 47),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z5355,Z758,Z758⟩,⟨(R u4 Z1834 4),(R Z6686 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z7562 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4111 u60 60) u124 124),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u68 Z1006 68),(R (R Z5740 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2010,(R Z6955 u110 110),Z2010,Z2010⟩,⟨(R u57 Z2926 57),(R Z7708 u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4504 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R Z6130 u30 30),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,(R Z7166 u64 64),Z2220,Z2220⟩,⟨Z3242,(R Z7842 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z5055 u60 60) u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1593,(R Z6414 u31 31),Z1593,Z1593⟩,⟨(R u48 Z2472 48),(R Z7364 u31 31),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R (R Z5415 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1879 53),(R Z6763 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2784 117),(R Z7609 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4184 u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1064 117),(R (R Z5861 u60 60) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u48 Z2035 48),(R Z6991 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2943 121),(R (R Z7744 u30 30) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z4640 u60 60) u124 124),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1328,Z6202,Z1328,Z1328⟩,⟨Z2239,(R Z7224 u47 47),Z2239,Z2239⟩,Z3319⟩,⟨⟨(R u78 Z679 78),(R Z5113 u86 86),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R Z6489 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z7423,Z2585,Z2585⟩,Z3570⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3854,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z917,(R Z5494 u91 91),Z917,Z917⟩,⟨Z1937,(R (R Z6845 u30 30) u47 47),Z1937,Z1937⟩,⟨(R u117 Z2845 117),(R (R Z7651 u30 30) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z327,Z4280,Z327,Z327⟩,⟨Z1157,Z6002,Z1157,Z1157⟩,⟨(R u57 Z2102 57),(R Z7023 u110 110),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3012 57),(R Z7776 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4728 u60 60) u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1399 32),Z6286,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2332,(R (R Z7261 u31 31) u110 110),Z2332,Z2332⟩,Z3373⟩,⟨⟨Z705,(R Z5170 u86 86),Z705,Z705⟩,⟨(R u106 Z1749 106),(R (R Z6558 u30 30) u47 47),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2665,(R Z7455 u31 31),Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3885,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z968 u91 91),(R (R Z5578 u60 60) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1973,(R Z6908 u31 31),Z1973,Z1973⟩,⟨(R u120 Z2903 120),(R (R Z7686 u47 47) u64 64),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,Z6070,Z1179,Z1179⟩,⟨(R (R u106 Z2183 106) u110 110),Z7075,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3175,(R Z7807 u64 64),Z3175,Z3175⟩⟩,⟨⟨(R u68 Z574 68),(R Z4964 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1475,(R Z6346 u64 64),Z1475,Z1475⟩,⟨Z2440,(R (R Z7287 u47 47) u110 110),Z2440,Z2440⟩,Z3424⟩,⟨⟨Z741,(R (R Z5282 u60 60) u124 124),Z741,Z741⟩,⟨Z1802,(R Z6626 u64 64),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R (R Z7483 u47 47) u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u48 (R u32 Z778 32) 48),Z5362,(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u68 Z1848 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7576,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4124 u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R (R Z5804 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2018,Z6964,Z2018,Z2018⟩,⟨(R u121 Z2930 121),(R Z7719 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4532,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R Z6154 u110 110),Z1288,Z1288⟩,⟨Z2224,(R Z7179 u31 31),Z2224,Z2224⟩,⟨Z3246,(R (R Z7849 u47 47) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z629 78),(R Z5076 u86 86),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6430,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R Z7369 u31 31) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3799,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z882,(R Z5430 u91 91),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z6802 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R (R Z7627 u47 47) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z296,(R Z4196 u91 91),Z296,Z296⟩,⟨(R Z1070 u86 86),Z5954,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2053 u56 56),(R (R Z7000 u30 30) u64 64),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2951 57),(R (R Z7753 u30 30) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4682 u60 60) u124 124),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1337,(R Z6218 u110 110),Z1337,Z1337⟩,⟨(R u48 Z2247 48),(R Z7238 u30 30),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3333⟩,⟨⟨(R u78 Z684 78),(R Z5133 u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1703 65),(R Z6494 u30 30),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,(R Z7433 u64 64),Z2608,Z2608⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3873,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z932,(R Z5501 u91 91),Z932,Z932⟩,⟨Z1944,(R Z6862 u64 64),Z1944,Z1944⟩,⟨(R u120 Z2890 120),(R (R Z7656 u31 31) u110 110),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z332,(R (R Z4304 u60 60) u124 124),Z332,Z332⟩,⟨Z1163,(R Z6018 u47 47),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7030 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3036 121),(R (R Z7781 u31 31) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4918 u60 60) u86 86) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6298,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R Z2342 u110 110),Z7266,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3382⟩,⟨⟨Z716,(R (R (R Z5191 u60 60) u86 86) u124 124),Z716,Z716⟩,⟨Z1761,(R Z6574 u31 31),Z1761,Z1761⟩,⟨(R Z2690 u60 60),(R Z7459 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3966,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R (R Z5660 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1977,(R Z6914 u47 47),Z1977,Z1977⟩,⟨(R u120 Z2907 120),(R (R Z7693 u30 30) u110 110),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u68 Z367 68),Z4392,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1184 32),Z6082,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z7117 u64 64),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7822 u64 64),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4999 u60 60) u124 124),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1484,Z6358,Z1484,Z1484⟩,⟨Z2444,Z7296,Z2444,Z2444⟩,Z3430⟩,⟨⟨Z746,(R (R Z5310 u60 60) u124 124),Z746,Z746⟩,⟨Z1813,(R Z6642 u47 47),Z1813,Z1813⟩,⟨(R u53 Z2731 53),Z7499,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,(R (R Z5370 u60 60) u124 124),Z811,Z811⟩,⟨(R u68 Z1857 68),(R (R Z6708 u47 47) u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7586,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4144 u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1023,Z5823,Z1023,Z1023⟩,⟨Z2024,(R Z6973 u31 31),Z2024,Z2024⟩,⟨(R u121 Z2935 121),(R Z7726 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4548,Z436,Z436⟩,⟨(R Z1311 u30 30),(R Z6168 u64 64),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2230,(R Z7193 u31 31),Z2230,Z2230⟩,Z3258⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5085 u60 60) u86 86) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6450,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7400,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3806,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z892,(R Z5455 u91 91),Z892,Z892⟩,⟨(R u117 Z1911 117),(R Z6830 u31 31),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2821 53),(R Z7634 u31 31),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z304,Z4236,Z304,Z304⟩,⟨(R Z1100 u30 30),Z5970,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2066 120),(R Z7007 u31 31),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7762 u30 30) u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z500,Z4689,Z500,Z500⟩,⟨Z1344,(R Z6232 u64 64),Z1344,Z1344⟩,⟨(R u106 Z2272 106),Z7246,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3341⟩,⟨⟨(R u78 Z692 78),(R Z5140 u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1734 u42 42),(R Z6518 u110 110),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2634,(R Z7441 u47 47),Z2634,Z2634⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z941,Z5531,Z941,Z941⟩,⟨Z1954,(R (R Z6882 u47 47) u64 64),Z1954,Z1954⟩,⟨(R u120 Z2895 120),(R Z7666 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4328 u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1167,Z6034,Z1167,Z1167⟩,⟨(R u121 Z2126 121),(R (R Z7035 u47 47) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7786 u31 31) u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4938,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6314 u31 31),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2347,Z7272,Z2347,Z2347⟩,Z3388⟩,⟨⟨Z733,(R Z5210 u91 91),Z733,Z733⟩,⟨Z1777,(R Z6594 u31 31),Z1777,Z1777⟩,⟨(R u120 Z2698 120),(R Z7470 u110 110),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4068,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z5695 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1996,(R Z6931 u64 64),Z1996,Z1996⟩,⟨(R u120 Z2911 120),(R Z7697 u31 31),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4411 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 Z1218 120),(R Z6098 u64 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2204,(R Z7127 u64 64),Z2204,Z2204⟩,⟨(R Z3207 u110 110),(R (R Z7829 u64 64) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5026 u60 60) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z6378,Z1497,Z1497⟩,⟨(R Z2448 u112 112),(R Z7306 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3446⟩,⟨⟨Z750,(R Z5316 u91 91),Z750,Z750⟩,⟨Z1817,(R Z6658 u110 110),Z1817,Z1817⟩,⟨(R u117 Z2737 117),(R Z7513 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3732,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z755,(R Z5326 u91 91),Z755,Z755⟩,⟨(R u4 Z1828 4),(R Z6678 u47 47),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R (R Z7530 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4104,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R (R Z5722 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2005,(R Z6942 u110 110),Z2005,Z2005⟩,⟨(R u57 Z2920 57),(R (R Z7702 u31 31) u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4480,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z6118,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2216,(R (R Z7142 u31 31) u47 47),Z2216,Z2216⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7837 u47 47) u110 110),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5044 u60 60) u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u78 Z1536 78),(R Z6398 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u48 Z2465 48),(R Z7349 u110 110),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R (R Z5405 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),(R Z6730 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7601 u31 31) u110 110),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4178 u60 60) u86 86) u124 124),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1038 53),Z5837,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2029,(R Z6988 u110 110),Z2029,Z2029⟩,⟨(R u121 Z2940 121),(R (R Z7731 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z4616,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1320,Z6186,Z1320,Z1320⟩,⟨Z2236,(R Z7201 u64 64),Z2236,Z2236⟩,(R u120 Z3292 120)⟩,⟨⟨Z644,(R Z5106 u86 86),Z644,Z644⟩,⟨Z1659,(R Z6478 u110 110),Z1659,Z1659⟩,⟨Z2576,(R Z7414 u31 31),Z2576,Z2576⟩,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3835,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z914,(R Z5479 u91 91),Z914,Z914⟩,⟨Z1924,(R Z6840 u30 30),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7643 u30 30) u31 31),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z321,Z4260,Z321,Z321⟩,⟨(R Z1153 u31 31),(R Z5990 u30 30),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u57 Z2095 57),(R Z7015 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2999,(R (R Z7768 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨Z517,(R (R Z4723 u60 60) u124 124),Z517,Z517⟩,⟨(R Z1367 u31 31),Z6270,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2319 u47 47),(R (R Z7256 u30 30) u64 64),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3357⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5160 u86 86),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1743 106),(R Z6542 u30 30),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2660,(R (R Z7450 u30 30) u47 47),Z2660,Z2660⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3882,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z964 u91 91),Z5564,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1969,(R Z6900 u64 64),Z1969,Z1969⟩,⟨(R u120 Z2900 120),(R (R Z7682 u47 47) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4352 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,Z6058,Z1176,Z1176⟩,⟨(R u106 Z2177 106),(R Z7052 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4957 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1472 u30 30),(R Z6334 u110 110),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2373 u14 14) u42 42),(R Z7280 u47 47),(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,Z3418⟩,⟨⟨Z738,(R (R Z5255 u60 60) u124 124),Z738,Z738⟩,⟨Z1790,(R Z6614 u110 110),Z1790,Z1790⟩,⟨(R u53 Z2721 53),(R Z7478 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u48 Z765 48),Z5357,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u4 Z1836 4),(R (R Z6690 u47 47) u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2747 117),(R (R Z7563 u64 64) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4112 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R (R Z5750 u60 60) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2012,(R Z6956 u47 47),Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z7709 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z6138,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,(R (R Z7169 u64 64) u110 110),Z2221,Z2221⟩,⟨Z3243,(R (R Z7843 u47 47) u110 110),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z626 78),(R Z5061 u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1594,Z6418,Z1594,Z1594⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z7365 u31 31),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5416 u60 60) u124 124),Z859,Z859⟩,⟨(R u53 Z1883 53),Z6781,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2785 117),(R Z7617 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4185 u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u117 Z1065 117),(R (R Z5866 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u48 Z2039 48),(R (R Z6992 u30 30) u31 31),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u121 Z2944 121),(R (R Z7745 u30 30) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4644,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1331,Z6206,Z1331,Z1331⟩,⟨Z2240,(R Z7226 u64 64),Z2240,Z2240⟩,Z3321⟩,⟨⟨(R u78 Z680 78),(R Z5114 u86 86),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),(R Z6490 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2598,(R Z7425 u31 31),Z2598,Z2598⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z922,(R (R (R Z5496 u60 60) u91 91) u124 124),Z922,Z922⟩,⟨Z1939,(R (R Z6847 u30 30) u64 64),Z1939,Z1939⟩,⟨(R u117 Z2846 117),(R Z7653 u31 31),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z328,Z4284,Z328,Z328⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7024 u47 47),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3013 57),(R Z7777 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z541,Z4732,Z541,Z541⟩,⟨(R u32 Z1400 32),(R Z6290 u64 64),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2334,(R (R Z7262 u31 31) u47 47),Z2334,Z2334⟩,Z3375⟩,⟨⟨Z706,(R (R (R Z5180 u60 60) u86 86) u124 124),Z706,Z706⟩,⟨Z1750,(R Z6562 u30 30),Z1750,Z1750⟩,⟨Z2666,(R Z7456 u31 31),Z2666,Z2666⟩,Z3625⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3886,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z969 u91 91),(R (R Z5584 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1974 u110 110),Z6910,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2904 120),(R Z7687 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4364 u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,Z6074,Z1180,Z1180⟩,⟨(R (R u106 Z2184 106) u110 110),Z7076,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3179 u64 64),(R (R Z7814 u64 64) u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4965 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,(R Z6348 u64 64),Z1476,Z1476⟩,⟨Z2441,(R (R Z7289 u64 64) u110 110),Z2441,Z2441⟩,Z3425⟩,⟨⟨Z743,(R (R Z5289 u60 60) u124 124),Z743,Z743⟩,⟨Z1803,Z6630,Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z785 78),Z5365,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u68 Z1851 68),(R Z6702 u47 47),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R Z7577 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4128 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),(R (R Z5808 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2021,Z6965,Z2021,Z2021⟩,⟨(R u121 Z2932 121),(R Z7720 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4536,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R Z6158 u47 47),Z1302,Z1302⟩,⟨Z2225,(R Z7185 u47 47),Z2225,Z2225⟩,⟨Z3247,(R (R (R Z7850 u47 47) u64 64) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z631 78),(R Z5077 u86 86),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6434 u110 110),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7394 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3801,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z885,(R Z5446 u91 91),Z885,Z885⟩,⟨(R u117 Z1905 117),Z6823,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z7630 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z301,Z4208,Z301,Z301⟩,⟨Z1082,Z5958,Z1082,Z1082⟩,⟨(R u120 Z2059 120),(R Z7003 u31 31),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2953 57),(R (R Z7755 u30 30) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z4683 u60 60) u124 124),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1338,(R Z6222 u47 47),Z1338,Z1338⟩,⟨(R u48 Z2249 48),(R Z7239 u31 31),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R Z6498 u31 31),Z1706,Z1706⟩,⟨Z2611,(R Z7434 u30 30),Z2611,Z2611⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3874,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z935,(R (R (R Z5506 u60 60) u91 91) u124 124),Z935,Z935⟩,⟨Z1945,(R Z6866 u47 47),Z1945,Z1945⟩,⟨(R u120 Z2891 120),(R (R Z7657 u31 31) u47 47),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z333,Z4308,Z333,Z333⟩,⟨Z1164,Z6022,Z1164,Z1164⟩,⟨(R u121 Z2121 121),(R (R Z7031 u47 47) u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R Z7782 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,(R Z4922 u91 91),Z546,Z546⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z6302,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R Z2344 u110 110),(R Z7268 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3384⟩,⟨⟨(R (R Z728 u31 31) u47 47),Z5196,(R (R Z728 u31 31) u47 47),(R (R Z728 u31 31) u47 47)⟩,⟨Z1765,(R Z6578 u31 31),Z1765,Z1765⟩,⟨(R (R Z2691 u56 56) u60 60),(R (R Z7460 u31 31) u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4052 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R Z5677 u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1983,(R Z6916 u64 64),Z1983,Z1983⟩,⟨(R u120 Z2908 120),(R (R Z7694 u30 30) u47 47),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u68 Z371 68),Z4400,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1193 32),(R Z6086 u110 110),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z7119 u31 31),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3183 u30 30),(R Z7824 u47 47),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u68 Z586 68),Z5000,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1487,(R Z6362 u30 30),Z1487,Z1487⟩,⟨Z2445,(R Z7298 u31 31),Z2445,Z2445⟩,Z3441⟩,⟨⟨Z747,(R (R Z5311 u60 60) u124 124),Z747,Z747⟩,⟨Z1814,Z6646,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z7501,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z5387 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1859 68),(R Z6710 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z7587 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4148 u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),(R (R Z5825 u60 60) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2025,Z6976,Z2025,Z2025⟩,⟨(R u121 Z2936 121),(R (R Z7727 u47 47) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4552,Z440,Z440⟩,⟨(R Z1313 u30 30),Z6170,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2232,Z7195,Z2232,Z2232⟩,Z3259⟩,⟨⟨(R u78 Z635 78),(R Z5086 u86 86),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1623 32),(R Z6454 u30 30),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7402 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3808,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z894,(R (R (R Z5461 u60 60) u91 91) u124 124),Z894,Z894⟩,⟨(R u117 Z1913 117),Z6831,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2822 53),(R Z7639 u110 110),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z306,(R (R Z4242 u60 60) u124 124),Z306,Z306⟩,⟨Z1129,Z5974,Z1129,Z1129⟩,⟨(R u120 Z2068 120),(R (R Z7008 u31 31) u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2979 121),(R (R (R Z7763 u30 30) u47 47) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z505,Z4691,Z505,Z505⟩,⟨Z1349,Z6234,Z1349,Z1349⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z7247 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3351⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5145 u60 60) u86 86) u124 124),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1735,(R Z6522 u47 47),Z1735,Z1735⟩,⟨Z2639,Z7442,Z2639,Z2639⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z943,(R (R Z5539 u60 60) u124 124),Z943,Z943⟩,⟨Z1957,Z6886,Z1957,Z1957⟩,⟨(R u120 Z2896 120),(R Z7672 u64 64),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4336 u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1169,Z6042,Z1169,Z1169⟩,⟨(R u121 Z2128 121),(R Z7036 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7787 u31 31) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4940,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z6318,Z1447,Z1447⟩,⟨(R u48 Z2350 48),(R Z7274 u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3412⟩,⟨⟨Z734,(R (R (R Z5219 u60 60) u91 91) u124 124),Z734,Z734⟩,⟨Z1782,(R (R Z6600 u31 31) u64 64),Z1782,Z1782⟩,⟨(R u120 Z2699 120),(R Z7471 u47 47),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4076,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z986 4),Z5697,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),Z6934,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2914 57),(R Z7698 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4412 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z6100 u64 64),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2209,(R (R Z7136 u30 30) u64 64),Z2209,Z2209⟩,⟨(R Z3209 u110 110),(R (R Z7831 u47 47) u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u68 Z592 68),Z5030,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z6382,Z1498,Z1498⟩,⟨(R Z2449 u112 112),(R Z7334 u31 31),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3460⟩,⟨⟨Z751,(R Z5318 u91 91),Z751,Z751⟩,⟨Z1818,(R Z6662 u47 47),Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z7515,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z756,(R (R Z5337 u60 60) u124 124),Z756,Z756⟩,⟨(R u4 Z1831 4),Z6682,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2743 117),(R (R Z7538 u31 31) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4109 u60 60) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),Z5726,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2007,(R Z6943 u47 47),Z2007,Z2007⟩,⟨(R u57 Z2921 57),(R (R Z7704 u31 31) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4484,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z6122,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,(R (R Z7144 u31 31) u64 64),Z2217,Z2217⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7839 u64 64) u110 110),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5048 u60 60) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1545 78),Z6402,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u48 Z2467 48),(R Z7352 u64 64),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5407,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6745 u47 47),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7602 u31 31) u47 47),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R Z253 u14 14),(R (R (R Z4179 u60 60) u86 86) u124 124),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u53 Z1041 53),(R (R Z5854 u60 60) u124 124),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2030,(R Z6989 u47 47),Z2030,Z2030⟩,⟨(R u121 Z2941 121),(R (R (R Z7740 u30 30) u31 31) u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4632,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1325,Z6190,Z1325,Z1325⟩,⟨Z2237,(R Z7212 u47 47),Z2237,Z2237⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨Z645,(R Z5107 u86 86),Z645,Z645⟩,⟨(R u1 Z1663 1),(R Z6482 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z7416,Z2581,Z2581⟩,Z3566⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3837,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z915 u86 86),(R (R (R Z5485 u60 60) u91 91) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1933,(R Z6842 u30 30),Z1933,Z1933⟩,⟨(R u117 Z2843 117),(R Z7646 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z322,Z4268,Z322,Z322⟩,⟨(R Z1154 u31 31),(R Z5994 u31 31),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u57 Z2097 57),Z7016,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3010 57),(R Z7769 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z526,(R (R Z4724 u60 60) u124 124),Z526,Z526⟩,⟨Z1394,(R Z6278 u110 110),Z1394,Z1394⟩,⟨Z2320,(R Z7259 u31 31),Z2320,Z2320⟩,Z3359⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z5162 u60 60) u86 86) u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1744,(R Z6546 u30 30),Z1744,Z1744⟩,⟨Z2661,(R (R Z7452 u30 30) u64 64),Z2661,Z2661⟩,Z3616⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3883,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z966,Z5572,Z966,Z966⟩,⟨(R Z1971 u110 110),Z6902,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2901 120),(R (R Z7684 u64 64) u110 110),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R Z6062 u30 30),Z1177,Z1177⟩,⟨(R u106 Z2178 106),Z7071,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7795 u31 31) u47 47) u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4958 u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1473 u31 31),(R Z6338 u47 47),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2438,(R Z7282 u64 64),Z2438,Z2438⟩,Z3420⟩,⟨⟨Z739,Z5256,Z739,Z739⟩,⟨Z1796,(R Z6618 u47 47),Z1796,Z1796⟩,⟨(R u53 Z2722 53),(R Z7480 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u32 Z768 32) 48),(R (R Z5360 u60 60) u124 124),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u4 Z1837 4),(R Z6694 u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2748 117),(R (R Z7565 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4116,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),(R (R Z5751 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2014,(R Z6958 u64 64),Z2014,Z2014⟩,⟨(R u57 Z2928 57),(R Z7715 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4512,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z6142,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R (R Z7171 u47 47) u64 64),Z2222,Z2222⟩,⟨Z3244,(R (R Z7845 u64 64) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u78 Z627 78),(R Z5064 u86 86),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1595,Z6422,Z1595,Z1595⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R Z7366 u31 31) u110 110),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R Z5422 u91 91),Z864,Z864⟩,⟨(R u53 Z1885 53),Z6787,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2787 117),(R Z7620 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z281,(R Z4187 u86 86),Z281,Z281⟩,⟨(R u117 Z1067 117),(R (R Z5867 u60 60) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 Z2041 48),(R Z6995 u30 30),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z2945 121),(R (R Z7747 u30 30) u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4648,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1335,Z6210,Z1335,Z1335⟩,⟨Z2241,(R Z7229 u31 31),Z2241,Z2241⟩,Z3323⟩,⟨⟨(R u78 Z681 78),(R Z5127 u86 86),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1698 65),(R Z6491 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z7428,Z2602,Z2602⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3866,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z926,(R Z5498 u91 91),Z926,Z926⟩,⟨Z1941,(R (R Z6855 u31 31) u64 64),Z1941,Z1941⟩,⟨(R u117 Z2847 117),(R Z7654 u31 31),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z329,(R (R Z4302 u60 60) u124 124),Z329,Z329⟩,⟨Z1160,Z6010,Z1160,Z1160⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7026 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3014 57),(R (R Z7778 u31 31) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4905 u86 86),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1418 u60 60),(R Z6292 u64 64),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2336,(R Z7263 u31 31),Z2336,Z2336⟩,Z3376⟩,⟨⟨Z707,(R (R (R Z5184 u60 60) u86 86) u124 124),Z707,Z707⟩,⟨(R u106 Z1752 106),(R (R Z6568 u30 30) u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2670,(R (R Z7457 u31 31) u110 110),Z2670,Z2670⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3954,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z970,(R (R Z5585 u60 60) u124 124),Z970,Z970⟩,⟨(R Z1975 u110 110),Z6911,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2905 120),(R (R Z7688 u30 30) u31 31),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z365 68),Z4376,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,Z6077,Z1181,Z1181⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z7081 u64 64),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7816 u47 47) u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4976 u60 60) u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1478,Z6350,Z1478,Z1478⟩,⟨Z2442,(R Z7290 u47 47),Z2442,Z2442⟩,Z3427⟩,⟨⟨Z744,Z5290,Z744,Z744⟩,⟨Z1805,Z6634,Z1805,Z1805⟩,⟨(R u53 Z2728 53),(R (R Z7487 u47 47) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z786 78),Z5367,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u68 Z1853 68),(R (R Z6705 u47 47) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z7579 u31 31),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4132 u86 86) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),(R (R Z5814 u60 60) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,(R Z6967 u110 110),Z2022,Z2022⟩,⟨(R u121 Z2933 121),(R Z7722 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4542 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1309 u30 30),Z6162,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2226,(R Z7187 u64 64),Z2226,Z2226⟩,Z3254⟩,⟨⟨(R u78 Z632 78),(R Z5079 u86 86),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6438 u47 47),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7396 u47 47) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3803,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z887,(R (R (R Z5451 u60 60) u91 91) u124 124),Z887,Z887⟩,⟨(R u117 Z1907 117),(R Z6828 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z7631 u47 47) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z302,Z4224,Z302,Z302⟩,⟨Z1088,Z5962,Z1088,Z1088⟩,⟨Z2060,(R (R Z7005 u31 31) u110 110),Z2060,Z2060⟩,⟨(R u57 Z2955 57),(R (R Z7758 u30 30) u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,(R (R Z4684 u60 60) u124 124),Z493,Z493⟩,⟨Z1339,Z6226,Z1339,Z1339⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z7244 u110 110),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3337⟩,⟨⟨(R u78 Z689 78),(R Z5136 u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z6506,Z1712,Z1712⟩,⟨Z2613,(R Z7435 u31 31),Z2613,Z2613⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3875,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z938,(R (R (R Z5507 u60 60) u91 91) u124 124),Z938,Z938⟩,⟨Z1948,(R Z6873 u64 64),Z1948,Z1948⟩,⟨(R u120 Z2892 120),(R (R Z7659 u31 31) u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z334,(R Z4316 u91 91),Z334,Z334⟩,⟨Z1165,(R Z6026 u64 64),Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R (R Z7033 u64 64) u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3039 121),(R (R Z7783 u31 31) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4934 u60 60) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6306,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2345 u110 110),(R Z7269 u47 47),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3385⟩,⟨⟨(R (R Z729 u31 31) u47 47),Z5199,(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨Z1770,(R Z6582 u31 31),Z1770,Z1770⟩,⟨(R (R Z2692 u56 56) u60 60),Z7462,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4056,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R (R Z5684 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1984,Z6921,Z1984,Z1984⟩,⟨(R u120 Z2909 120),(R Z7695 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4409 u60 60) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1196 32),(R Z6090 u47 47),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2189,(R Z7124 u110 110),Z2189,Z2189⟩,⟨Z3199,(R Z7826 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5009 u60 60) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1495,(R Z6366 u31 31),Z1495,Z1495⟩,⟨Z2446,(R Z7303 u110 110),Z2446,Z2446⟩,Z3443⟩,⟨⟨Z748,(R Z5313 u91 91),Z748,Z748⟩,⟨Z1815,(R Z6650 u64 64),Z1815,Z1815⟩,⟨(R u53 Z2735 53),(R Z7508 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z5391,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1860 68),Z6716,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R (R Z7588 u30 30) u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z225,(R Z4156 u86 86),Z225,Z225⟩,⟨(R u53 Z1030 53),(R (R Z5829 u60 60) u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2026,(R Z6981 u64 64),Z2026,Z2026⟩,⟨(R u121 Z2937 121),(R Z7728 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4600,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1315,Z6174,Z1315,Z1315⟩,⟨Z2233,Z7196,Z2233,Z2233⟩,Z3260⟩,⟨⟨Z637,(R Z5087 u86 86),Z637,Z637⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6458 u31 31),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7404,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3823,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z899,(R Z5462 u91 91),Z899,Z899⟩,⟨(R u117 Z1914 117),Z6833,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7640 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z307,(R (R Z4244 u60 60) u124 124),Z307,Z307⟩,⟨Z1135,Z5978,Z1135,Z1135⟩,⟨(R u120 Z2072 120),Z7010,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R (R Z7765 u30 30) u64 64) u110 110),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z512,(R (R Z4700 u60 60) u124 124),Z512,Z512⟩,⟨(R Z1363 u31 31),(R Z6254 u30 30),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2295,(R (R Z7248 u30 30) u31 31),Z2295,Z2295⟩,Z3352⟩,⟨⟨(R u78 Z699 78),(R Z5146 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1736 u42 42),Z6526,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,(R Z7443 u64 64),Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z944,Z5540,Z944,Z944⟩,⟨Z1962,(R Z6892 u31 31),Z1962,Z1962⟩,⟨(R u120 Z2897 120),(R Z7677 u64 64),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4340 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1172,Z6046,Z1172,Z1172⟩,⟨(R u106 Z2164 106),Z7038,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7788 u31 31) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4943,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6322,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u48 Z2351 48),(R Z7275 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3413⟩,⟨⟨Z735,(R Z5220 u91 91),Z735,Z735⟩,⟨Z1787,Z6602,Z1787,Z1787⟩,⟨(R u120 Z2704 120),(R Z7473 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4080,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z5705 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1999 u47 47),Z6935,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u57 Z2916 57),(R Z7699 u31 31),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4416,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,Z6102,Z1235,Z1235⟩,⟨(R Z2210 u47 47),(R Z7138 u31 31),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,(R Z7832 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R Z5033 u60 60) u124 124),Z599,Z599⟩,⟨Z1499,(R Z6386 u110 110),Z1499,Z1499⟩,⟨(R Z2450 u112 112),(R Z7342 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3462⟩,⟨⟨Z752,(R Z5319 u91 91),Z752,Z752⟩,⟨(R u4 Z1822 4),Z6666,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),(R Z7518 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31724 ok31724)
