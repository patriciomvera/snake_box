import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32554 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 95666437472300) (lf 548869) (lf 548869)) (node (lf 11745452171) (lf 1135019264605519916) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 8265069198701746569292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 6936768483318561112078) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155085) (lf 13691297868) (lf 1155085) (lf 1155085)) (node (lf 33538930286613) (lf 837765196256067630) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 828744801116946454) (lf 8523817079) (lf 8523817079))) (node (node (lf 84022336846697872777953286) (lf 1144001175226777630) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 116560312827956) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905638552) (lf 1135032458745413732) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293449) (lf 127555966140476) (lf 3293449) (lf 3293449))) (node (node (lf 104464276177038) (lf 10604118046) (lf 104464276177038) (lf 104464276177038)) (node (lf 14161633475) (lf 1135024762163740726) (lf 14161633475) (lf 14161633475)) (node (lf 9076870068535266394310) (lf 1044959920871243838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359063) (lf 936845485825196080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 95666437537838) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169870) (lf 1008923970718318636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1695823) (lf 8486511192379956658252) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 972855591146553358) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96217938911371) (lf 1144030862511161428) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 954858786031042606) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 9372081013107238862932) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466033208) (lf 114359544709146) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5973155865) (lf 8264952079822667284510) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 1026919678603984948) (lf 8389107765) (lf 8389107765)) (node (lf 53332690001951) (lf 1044959917650018318) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 17181491270) (lf 3227943) (lf 3227943))) (node (node (lf 99517145063587) (lf 1144001175227334686) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 1135033558256894006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 7969669056758351577100) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539303) (lf 7674728341350577111096) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1171591) (lf 954862085975212084) (lf 1171591) (lf 1171591)) (node (lf 8781442908838841073806) (lf 126451354222636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074416656582) (lf 8412679181188222074958) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2007267) (lf 8560081965106489327636) (lf 2007267) (lf 2007267))) (node (node (lf 9731956877) (lf 17046757502) (lf 9731956877) (lf 9731956877)) (node (lf 1515577) (lf 8486511175887282241582) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1135024762164019286) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153060609606910140) (lf 127554355527716) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 837756402512576650) (lf 7527109338470707314718) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228243487) (lf 1008908577555300406) (lf 4228243487) (lf 4228243487)) (node (lf 15101264080) (lf 15235219512) (lf 15101264080) (lf 15101264080)) (node (lf 3473717) (lf 1153022670682914852) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583082487942) (lf 98959670804524) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 927843785336537146) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958125) (lf 7010555458514021908492) (lf 1958125) (lf 1958125)) (node (lf 3408249) (lf 891817186132803646) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384601) (lf 8926396470) (lf 1384601) (lf 1384601)) (node (lf 97318457376912) (lf 927837185984872494) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553901350691461164236816) (lf 1144027563506401358) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131109) (lf 101165136543766) (lf 8121131109) (lf 8121131109))) (node (node (lf 14161207443) (lf 139647037456496) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 927840484519755828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108004270018969750) (lf 983152) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1148555360443678910) (lf 11811930160) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 34636696870927) (lf 8265069173412979130398) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228358201) (lf 1026933971449659446) (lf 4228358201) (lf 4228358201)) (node (lf 128108474179749) (lf 140752723410980) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 7674674293757002055728) (lf 3440961) (lf 3440961))) (node (node (lf 15637749927) (lf 139646432886828) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 12483231802) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 82472901722126) (lf 7584194661) (lf 7584194661)) (node (lf 3441023) (lf 972886377472131142) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 112159112134700) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1035941170838618156) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8412670172889455689804) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 1153018271159943182) (lf 7449927727) (lf 7449927727))) (node (node (lf 112159649513604) (lf 13825515598) (lf 112159649513604) (lf 112159649513604)) (node (lf 93091568025198314593337364) (lf 112161863598126) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 963886882651390098) (lf 1026937271326900308) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8523800679) (lf 7674701301061115166742) (lf 8523800679) (lf 8523800679))) (node (node (lf 118208171548823) (lf 7600842271570151194654) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 8265105214304626065460) (lf 4094124085) (lf 4094124085)) (node (lf 6510256205) (lf 1144040757645934694) (lf 6510256205) (lf 6510256205)) (node (lf 3326223) (lf 118760007204926) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 8486511167091189219358) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 15435874358) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 1022435875957178438) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277145) (lf 1044931877553291312) (lf 3277145) (lf 3277145)))) (node (node (node (lf 106501) (lf 963865983540641797) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 15033172012) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523106831) (lf 1026932872743518284) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 84672327663636) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6420178585566483398790) (lf 117656804786262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857884217955877012) (lf 8265105211006091182126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 14362214486) (lf 134704470204565) (lf 134704470204565)) (node (lf 1007675) (lf 17181130778) (lf 1007675) (lf 1007675))) (node (node (lf 12416393365) (lf 837756396002263070) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 1035926878395613236) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825364418639) (lf 1022435872601735188) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 17181573200) (lf 3391789) (lf 3391789))) (node (node (lf 1026913085091496068) (lf 95661135872044) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 138546787582006) (lf 56630687948871) (lf 56630687948871)) (node (lf 1049465172316979368) (lf 103363488743436) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375473) (lf 891813887597920312) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869320014184452) (lf 98964972961844) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 138546787516460) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 123159127523406) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023651) (lf 7231952420594004721684) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 123154228772960) (lf 14026940557) (lf 14026940557)) (node (lf 8120639543) (lf 1026916380605972526) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038389123694614) (lf 15033368672) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14093884496544902529086) (lf 104464745218086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4093861901) (lf 837756399626174494) (lf 4093861901) (lf 4093861901)) (node (lf 69823216705591) (lf 1144016568389681206) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589619408) (lf 16845881406) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424567) (lf 6936768496512700645414) (lf 3424567) (lf 3424567))) (node (node (lf 3288670247) (lf 98963563118636) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 116560715481146) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 1153018271025725452) (lf 1941675) (lf 1941675)) (node (lf 3539321) (lf 7674737355146901635140) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1006739467) (lf 139646903238710) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 1008901980485500974) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 8486466160781729382484) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566549) (lf 114359276273686) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 783713199668428830) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 1135006070465806388) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526963769431) (lf 17046683768) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304291885280) (lf 104465953177656) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52228882882575) (lf 954849989938020382) (lf 52228882882575) (lf 52228882882575)) (node (lf 1441185969646010416) (lf 1135020364117164086) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 8707908163813707907236) (lf 1022431476434206768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3195205) (lf 1153022671488221232) (lf 3195205) (lf 3195205))) (node (node (lf 12416589993) (lf 963872580610506796) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 1008908578629353530) (lf 15638143177) (lf 15638143177)) (node (lf 8389501029) (lf 101164599672846) (lf 8389501029) (lf 8389501029)) (node (lf 783713205641134110) (lf 1153049061915164752) (lf 783713205641134110) (lf 783713205641134110))))) (node (node (node (node (lf 1335429) (lf 1089580) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 1144027563506122796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 123158993305676) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 828740403070435342) (lf 17114718439) (lf 17114718439))) (node (node (lf 81604190059559036492267526) (lf 113258624057422) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996995749) (lf 113261375242286) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1035944470581657684) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986798647) (lf 140747555454998) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 783713204097630238) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 125356405981236) (lf 4094074925) (lf 4094074925)) (node (lf 794701) (lf 139646433427568) (lf 794701) (lf 794701)) (node (lf 3227927) (lf 108864805060676) (lf 3227927) (lf 3227927))) (node (node (lf 12013854883) (lf 8486529181489698734110) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 17046683702) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 1044959922079203408) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391845) (lf 7231970454783723536440) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155205) (lf 1026916381478387758) (lf 1155205) (lf 1155205)) (node (lf 131403519221903) (lf 983084) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 1035940071998275660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 958515) (lf 103364025614356) (lf 958515) (lf 958515))) (node (node (lf 7600842271574514024582) (lf 15301910628) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 31339772698647) (lf 9298122879135705120814) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 8486511197877514797142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 7010591495007622332442) (lf 2072701) (lf 2072701))) (node (node (lf 3959676955) (lf 963857187447685150) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 1144013269855240244) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 1022435872735952918) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359023) (lf 2097246) (lf 3359023) (lf 3359023))) (node (node (lf 1368103) (lf 963865983540641836) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 7822338323837052616762) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 114358605185036) (lf 893027) (lf 893027)) (node (lf 3482023) (lf 8560262128882793775160) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646727) (lf 113258757996598) (lf 1646727) (lf 1646727)) (node (lf 3288702993) (lf 1144052852273938476) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434573) (lf 13825409102) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 8560262109091584475156) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 125353252028516) (lf 1543675923) (lf 1543675923)) (node (lf 12416614568) (lf 1035923579860729902) (lf 12416614568) (lf 12416614568)) (node (lf 119311441649815) (lf 15301738596) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358953199) (lf 17181229094) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 172045) (lf 112160789856286) (lf 172045) (lf 172045)) (node (lf 69823216672799) (lf 1026932871938015286) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 15235481688) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 1153018272770555942) (lf 3391803) (lf 3391803))) (node (node (lf 3825541157) (lf 102258474139692) (lf 3825541157) (lf 3825541157)) (node (lf 5973352521) (lf 963872582355566650) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 1153025967607234572) (lf 1958059) (lf 1958059)) (node (lf 3391869) (lf 8560226106682844512324) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11476770955) (lf 963872583764852794) (lf 11476770955) (lf 11476770955)) (node (lf 12550840499) (lf 1135002771930923054) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322191048) (lf 123159530176596) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7852433461) (lf 17181098006) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 918821190502809630) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911211163) (lf 9297996781644673400884) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311441764553) (lf 1035951067114553440) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162371) (lf 12348801080) (lf 3162371) (lf 3162371))) (node (node (lf 87421577519247) (lf 117658348077086) (lf 87421577519247) (lf 87421577519247)) (node (lf 175925887434800) (lf 1035944469373550646) (lf 175925887434800) (lf 175925887434800)) (node (lf 57731273252903) (lf 1022424879901212728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162439) (lf 846773493277622320) (lf 3162439) (lf 3162439))) (node (node (lf 1400875) (lf 102262634922028) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9298185936127558189114) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 108861181181966) (lf 7315497005) (lf 7315497005)) (lf 954849991347306526)))) (node (node (node (node (lf 1597575) (lf 138547391594540) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 116556286296108) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 13691191372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 7674728318260832927758) (lf 17114718383) (lf 17114718383))) (node (node (lf 113809185431691) (lf 1008922873689800788) (lf 113809185431691) (lf 113809185431691)) (node (lf 103916265447573) (lf 9298086850338686091310) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972254741) (lf 1135023662652325972) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 103364428267546) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 810734797969588254) (lf 3825410071) (lf 3825410071)) (node (lf 8389107757) (lf 138550545711156) (lf 8389107757) (lf 8389107757)) (node (lf 1024085) (lf 1022418279878557708) (lf 1024085) (lf 1024085)) (node (lf 3195173) (lf 17181474884) (lf 3195173) (lf 3195173))) (node (node (lf 29140078338083) (lf 1035914783230836766) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840344261) (lf 125352379449398) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642341) (lf 78074720927756) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359079) (lf 1153024871048380472) (lf 3359079) (lf 3359079)))) (node (node (node (lf 122887) (lf 95666438078510) (lf 122887) (lf 122887)) (node (lf 105015105872015) (lf 1135030259721961516) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967751) (lf 1144026463994839116) (lf 131405666967751) (lf 131405666967751)) (node (lf 679987) (lf 9932881940) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 983047) (lf 5435957263) (lf 5435957263)) (node (lf 93696104730989123407855638) (lf 11677859886) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232775721043) (lf 9371972927815693402198) (lf 52232775721043) (lf 52232775721043)) (node (lf 141304224653501) (lf 96768029491236) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86871821664394) (lf 1035914782559354910) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341883) (lf 918836583665713206) (lf 8523341883) (lf 8523341883)) (node (lf 53332690018385) (lf 1044959918455324698) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522863) (lf 7010555471708161441828) (lf 3522863) (lf 3522863))) (node (node (lf 127005338427555) (lf 95665028186156) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 918836586618650682) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 17181016076) (lf 909355) (lf 909355)) (node (lf 3424627) (lf 891816086621175868) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1646725) (lf 117656804573238) (lf 1646725) (lf 1646725)) (node (lf 97318457376912) (lf 810743597954924590) (lf 97318457376912) (lf 97318457376912)) (node (lf 62128917192781) (lf 1035941172046774350) (lf 62128917192781) (lf 62128917192781)) (node (lf 1728691) (lf 84672461881366) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 126452763590758) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 1135002771931463726) (lf 101716906541208) (lf 101716906541208)) (node (lf 1108004270019068102) (lf 15435956326) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153061709118619886) (lf 107763951239216) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1302559) (lf 9298077834343338311710) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 1144026463994478646) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 2097379) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 891803991993270310) (lf 3522875) (lf 3522875))) (node (node (lf 7046897705) (lf 442412) (lf 7046897705) (lf 7046897705)) (node (lf 14027399367) (lf 123157785346106) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 1153035863212032012) (lf 2056363) (lf 2056363)) (node (lf 3539325) (lf 1153049061109858372) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13624270987) (lf 102263507845178) (lf 13624270987) (lf 13624270987)) (node (lf 12550824083) (lf 102266258800686) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229187940496) (lf 14228062292) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443547861) (lf 1153018271696814102) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087049461892) (lf 1008893184392396830) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224218816401005428890) (lf 9371864822732938641460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622493385) (lf 9298194966416557129828) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178761) (lf 107764756545596) (lf 3178761) (lf 3178761))) (node (node (lf 855771350710796430) (lf 9371909846634584522782) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 13624713411) (lf 14362001462) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1044959920468590648) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457359) (lf 7674728336952530599984) (lf 3457359) (lf 3457359))) (node (node (lf 3959808043) (lf 13690830892) (lf 3959808043) (lf 3959808043)) (node (lf 927853687049044106) (lf 1144016568390123578) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 138554371768524) (lf 127552879132686) (lf 138554371768524) (lf 138554371768524)) (lf 1035914784774340638))))) (node (node (node (node (node (lf 155659) (lf 98964972404780) (lf 155659) (lf 155659)) (node (lf 12550758563) (lf 963883575726948396) (lf 12550758563) (lf 12550758563)) (node (lf 5436448781) (lf 8412643151291691417676) (lf 5436448781) (lf 5436448781)) (node (lf 7584210991) (lf 7010555459613533536270) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167751181) (lf 1026932874152804428) (lf 5167751181) (lf 5167751181)) (node (lf 31339638464533) (lf 9297996778346138517550) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 1008922872280514644) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7305757412386998288406) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517438318590189256710) (lf 6641611579735509680158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499771) (lf 954862085102796852) (lf 499771) (lf 499771)) (node (lf 977398781112287384) (lf 1144039658134372452) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3326217) (lf 17181409340) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 10604183582) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8338874188302428700867) (lf 1144031961552699446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1044959921273897028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424599) (lf 972874282844225584) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 837765197128482862) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 117655261069356) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 1008918474234003532) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992432) (lf 140747018584078) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113810124955787) (lf 14362386518) (lf 113810124955787) (lf 113810124955787)) (node (lf 9002857885867424759972) (lf 954858786567913518) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771141) (lf 123159664394326) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872496542763149099064) (lf 118757591285786) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10268893333) (lf 810734801861902366) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 1026919679140855860) (lf 8389107757) (lf 8389107757)) (node (lf 69825498701903) (lf 15234924564) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260711) (lf 118761215164496) (lf 3260711) (lf 3260711))) (node (node (lf 125906229436579) (lf 1134993975838441502) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 1144040757645852726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659625) (lf 84671790792716) (lf 128108608659625) (lf 128108608659625)) (node (lf 3391851) (lf 7969876246530466807864) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651726) (lf 126451891093548) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 936862535504150670) (lf 8486466157483194499150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2007251) (lf 1153018271562596372) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 1026943869269082208) (lf 11879456911) (lf 11879456911)) (node (lf 3825655861) (lf 1008901981559586862) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 125359358771296) (lf 52232641470487) (lf 52232641470487)) (node (lf 1139548161054703804) (lf 17181212708) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1812111373) (lf 102265185058846) (lf 1812111373) (lf 1812111373)) (node (lf 8523341871) (lf 1026922976333217846) (lf 8523341871) (lf 8523341871)) (node (lf 17181712600) (lf 12617277500) (lf 17181712600) (lf 17181712600)) (node (lf 3522869) (lf 140748494979108) (lf 3522869) (lf 3522869))) (node (node (lf 1035923583015338118) (lf 837768490630152236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 927843785873408058) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 7231916387398939181068) (lf 1941731) (lf 1941731)) (node (lf 3424633) (lf 936853182406590526) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646745) (lf 9060614198) (lf 1646745) (lf 1646745)) (node (lf 11879645328) (lf 954858784151748654) (lf 11879645328) (lf 11879645328)) (node (lf 114912858317001) (lf 1135020364117508174) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121131093) (lf 103364159832086) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 138547391594616) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559987) (lf 12080037940) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108003719927611542) (lf 16912449648) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304359002337) (lf 127555160834096) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 52228882915343) (lf 9371873817837565493278) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228358193) (lf 1035941170838618166) (lf 4228358193) (lf 4228358193)) (node (lf 130307497435301) (lf 1022413883576811558) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473729) (lf 7969822198936891752496) (lf 3473729) (lf 3473729))) (node (node (lf 11879653541) (lf 918836583665713196) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 675618015739559950) (lf 8389533805) (lf 8389533805)) (node (lf 3473791) (lf 140750776680518) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 113258757996588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350157) (lf 113257214492716) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 8486457149184428113996) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 6936804512115580141582) (lf 8523735119) (lf 8523735119))) (node (node (lf 112159850864772) (lf 13825531982) (lf 112159850864772) (lf 112159850864772)) (node (lf 93091568025196665124454420) (lf 8265060175009817395246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 9298185950421209350228) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 7674737329858134196246) (lf 8523800663) (lf 8523800663))) (node (node (lf 118208171532435) (lf 7822203200455068467230) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 963869283820683316) (lf 4094124077) (lf 4094124077)) (node (lf 8389402709) (lf 1135033558257041510) (lf 8389402709) (lf 8389402709)) (node (lf 3277077) (lf 12751454270) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 1008893185466564638) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 917558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 124807858077766) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 140749300285488) (lf 3277151) (lf 3277151)))) (node (node (node (lf 172037) (lf 963865983540641799) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 15301640236) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784527) (lf 1026932873280389196) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312604388730732592) (lf 90169885884436) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 1144031962157006934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9002857885867424645268) (lf 8486466139891008454702) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098997070630109380) (lf 14362280022) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072827) (lf 6789194537325686030362) (lf 2072827) (lf 2072827))) (node (node (lf 14563877013) (lf 918821190502891550) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198964) (lf 9298194940028278063156) (lf 138551150198964) (lf 138551150198964)) (node (lf 52232641437727) (lf 1044959918052671508) (lf 52232641437727) (lf 52232641437727)) (node (lf 3440941) (lf 14496284760) (lf 3440941) (lf 3440941))) (node (node (lf 8412526037914533249156) (lf 837765192095219756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 139646433427510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108541313192) (lf 104463000387596) (lf 128108541313192) (lf 128108541313192)) (node (lf 3408241) (lf 936849883871707192) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187975) (lf 1135006071070359604) (lf 1187975) (lf 1187975)) (node (lf 3288719405) (lf 139646433361964) (lf 3288719405) (lf 3288719405)) (node (lf 1071970524325265550) (lf 125358150811726) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023635) (lf 7969822183543728963604) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 125351842578437) (lf 14027202705) (lf 14027202705)) (node (lf 8120639541) (lf 9298185929530488422446) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 138553498501216) (lf 119311441748167) (lf 119311441748167)) (node (lf 14093884496544902398014) (lf 114360350015526) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 221197) (lf 9297996769550045495326) (lf 221197) (lf 221197)) (node (lf 69823216705583) (lf 927853678659469366) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 15235317828) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 7010555472807673069606) (lf 3473719) (lf 3473719))) (node (node (lf 3825541159) (lf 98964099989548) (lf 3825541159) (lf 3825541159)) (node (lf 5436416069) (lf 954865383100809274) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 7010591487311040937996) (lf 1958115) (lf 1958115)) (node (lf 3187075) (lf 891820484667686980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1812062219) (lf 139647037456438) (lf 1812062219) (lf 1812062219)) (node (lf 3557187619) (lf 1035923578652377134) (lf 3557187619) (lf 3557187619)) (node (lf 123709085573265) (lf 963886876006727764) (lf 123709085573265) (lf 123709085573265)) (node (lf 8389566517) (lf 118757322850326) (lf 8389566517) (lf 8389566517))) (node (node (lf 5704687637) (lf 810734797835304990) (lf 5704687637) (lf 5704687637)) (node (lf 103916399648923) (lf 1144013269854765108) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769429) (lf 139654889193596) (lf 66526963769429) (lf 66526963769429)) (node (lf 141304291885280) (lf 107764488110136) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52231030431767) (lf 954849990474891294) (lf 52231030431767) (lf 52231030431767)) (node (lf 175926021685304) (lf 1144027563506122806) (lf 175926021685304) (lf 175926021685304)) (node (lf 9003056068993060733092) (lf 1044959919931719728) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227973) (lf 7010609521500759752752) (lf 3227973) (lf 3227973))) (node (node (lf 15637815465) (lf 12482723884) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9298167921729048674362) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 103363622961166) (lf 7315693613) (lf 7315693613)) (node (lf 86870478733342) (lf 140751984640088) (lf 86870478733342) (lf 86870478733342))))) (node (node (node (node (lf 1138823) (lf 125353251864620) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 14227767340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 125358016593996) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911055) (lf 8560136005003482988558) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370651179753903570950) (lf 113258758275150) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915996995733) (lf 8265069182209072152622) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704933445) (lf 9298194957620464107604) (lf 5704933445) (lf 5704933445)) (node (lf 7986667575) (lf 90170288537626) (lf 7986667575) (lf 7986667575))) (node (node (lf 963857191877664902) (lf 783713204634501150) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499765) (lf 126455917625396) (lf 499765) (lf 499765)) (node (lf 1024097) (lf 1144052852273938544) (lf 1024097) (lf 1024097)) (node (lf 3277079) (lf 114362363281476) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 1026907583976079390) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 123152819290166) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 124809066037336) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424613) (lf 7969840217733447778360) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1220741) (lf 1035923580733145134) (lf 1220741) (lf 1220741)) (node (lf 105015105904807) (lf 16912449580) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 1035940072535146572) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974947) (lf 104463537258516) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1089648) (lf 1187857) (lf 1187857)) (node (lf 34638307680279) (lf 123156980039726) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098995421161226388) (lf 1008923971792142422) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14020088513050675347516) (lf 846761398649716762) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102815008776339) (lf 10603642910) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 1135006070466347060) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 124804636852246) (lf 1843297) (lf 1843297)) (node (lf 3408175) (lf 17181769832) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 11677319212) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 112162668904506) (lf 118211393151171) (lf 118211393151171)) (node (lf 1007725) (lf 118756651761676) (lf 1007725) (lf 1007725)) (node (lf 3539313) (lf 140749837156408) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1187973) (lf 116557158711350) (lf 1187973) (lf 1187973)) (node (lf 7583703085) (lf 810743594062610478) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434569) (lf 138552290541646) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056371) (lf 1153040261795479572) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 1135032459349426276) (lf 1812127763) (lf 1812127763)) (node (lf 12416614552) (lf 9298194936729743179822) (lf 12416614552) (lf 12416614552)) (node (lf 135804250415255) (lf 15301804132) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304358953151) (lf 101166881374256) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 499733) (lf 8265060166213724373022) (lf 499733) (lf 499733)) (node (lf 105015911243935) (lf 1035940071326974006) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 1859678) (lf 1859779) (lf 1859779)) (node (lf 3440955) (lf 7674674288259443916838) (lf 3440955) (lf 3440955))) (node (node (lf 7046766629) (lf 112155286749228) (lf 7046766629) (lf 7046766629)) (node (lf 7047094345) (lf 963872582892437562) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 7674728317161321299980) (lf 1859787) (lf 1859787)) (node (lf 3416479) (lf 1153035866970128452) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13624254603) (lf 12483338298) (lf 13624254603) (lf 13624254603)) (node (lf 12148170915) (lf 1144009971319881774) (lf 12148170915) (lf 12148170915)) (node (lf 941365585509941392) (lf 125358553464916) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549861) (lf 7674593214670058078230) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136316053) (lf 954849988058644510) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029098) (lf 9371783757939645825076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441764505) (lf 1144037459111051360) (lf 119311441764505) (lf 119311441764505)) (node (lf 3416479) (lf 127555697705016) (lf 3416479) (lf 3416479))) (node (node (lf 105014032031895) (lf 8486466131094915432478) (lf 105014032031895) (lf 105014032031895)) (node (lf 1597507) (lf 116556286296118) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798918) (lf 1022425979412856888) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 8560136023695180660784) (lf 3211591) (lf 3211591))) (node (node (lf 3154485291) (lf 1135009369000722476) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9371972912422530613306) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 114358739402766) (lf 16980484325) (lf 16980484325)) (lf 963857190736281630)))) (node (node (node (node (lf 1204363) (lf 139646903238700) (lf 1204363) (lf 1204363)) (node (lf 34637904994319) (lf 1135023662652096556) (lf 34637904994319) (lf 34637904994319)) (node (lf 1062963875027697804) (lf 138552156323916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040714415) (lf 882783598598979598) (lf 16040714415) (lf 16040714415))) (node (node (lf 96217938927759) (lf 1026937272199315540) (lf 96217938927759) (lf 96217938927759)) (node (lf 101716973625493) (lf 7896161322331974303790) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 1144030862041284692) (lf 5704818709) (lf 5704818709)) (node (lf 66527500640313) (lf 104463939911706) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 6862999530218191224862) (lf 5972893719) (lf 5972893719)) (node (lf 1024061) (lf 139650057355316) (lf 1024061) (lf 1024061)) (node (lf 1024077) (lf 1022431474018287628) (lf 1024077) (lf 1024077)) (node (lf 3227941) (lf 114362497499206) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 1035914783767707678) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1144039658134208566) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 81373255860236) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408231) (lf 7674701319752812838968) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 1135002772535476270) (lf 188423) (lf 188423)) (node (lf 131404458745999) (lf 1144037459110920236) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 116562057658446) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 127553281785876) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3288473613) (lf 16912523388) (lf 3288473613) (lf 3288473613)) (node (lf 93696104703966975552176150) (lf 11677925422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587159) (lf 1035945570093285462) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153060609606975724) (lf 101166076067876) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 102265185853586) (lf 86869472100382) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228309039) (lf 927843783054671926) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 15235055652) (lf 6510288977) (lf 6510288977)) (node (lf 3375413) (lf 8560081973902582349860) (lf 3375413) (lf 3375413))) (node (node (lf 783718705347707014) (lf 95665565057068) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811051) (lf 6789140486433576091660) (lf 811051) (lf 811051)) (node (lf 3539315) (lf 8560226102284798001212) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1253521) (lf 1089590) (lf 1253521) (lf 1253521)) (node (lf 11879694504) (lf 9297969756748374245422) (lf 11879694504) (lf 11879694504)) (node (lf 62128917192721) (lf 9298194954321929224270) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 7969687076654419230742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 126452897808486) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1144009971320422446) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 15436021862) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445881521099734106302) (lf 108863462883376) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 17044242358287) (lf 9371864810638310735902) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015844126878) (lf 954876376337989686) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 2097403) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3350935) (lf 6936804530807277813808) (lf 3350935) (lf 3350935))) (node (node (lf 11342766245) (lf 126450682740780) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 125356808634426) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1153040261258608652) (lf 1663147) (lf 1663147)) (node (lf 3359103) (lf 936857580453101638) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11476885643) (lf 1135009369605242938) (lf 11476885643) (lf 11476885643)) (node (lf 837768498751226002) (lf 8264979110216524578862) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 138552693194836) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 7305739397988488773654) (lf 16443547829) (lf 16443547829))) (node (node (lf 954862087250813060) (lf 86868935147550) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9224227823600260169882) (lf 113261777895476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622493337) (lf 9371981942711529554020) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211529) (lf 114361826410556) (lf 3211529) (lf 3211529))) (node (node (lf 87421510402190) (lf 123155906297886) (lf 87421510402190) (lf 87421510402190)) (node (lf 14161584323) (lf 1008923970718318646) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 140749837197368) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244369) (lf 1153029268558086192) (lf 3244369) (lf 3244369))) (node (node (lf 3959775267) (lf 1008918473160097836) (lf 3959775267) (lf 3959775267)) (node (lf 1679437) (lf 1135009369001230394) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 17181032462) (lf 1957999) (lf 1957999)) (lf 86870479208478))))) (node (node (node (node (node (lf 286731) (lf 8925921324) (lf 286731) (lf 286731)) (node (lf 12550758539) (lf 13825065004) (lf 12550758539) (lf 12550758539)) (node (lf 5167947789) (lf 927853681478058060) (lf 5167947789) (lf 5167947789)) (node (lf 8523735143) (lf 7674638246268285353998) (lf 8523735143) (lf 8523735143))) (node (node (lf 79174300680324) (lf 112159112495180) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661720085) (lf 9371783754641110941742) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 8486529211176512684116) (lf 14430134467) (lf 14430134467)) (node (lf 8121147479) (lf 7969840199041750106134) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546404981246148614) (lf 783713200205316126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8389107771) (lf 9371900851529957670964) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627905540248) (lf 9372081021903331885156) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 108864402407486) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 138549069316126) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 15033172022) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 140752723673156) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473751) (lf 8560262124484747264048) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1597603) (lf 927837189810274350) (lf 1597603) (lf 1597603)) (node (lf 105015240155307) (lf 1135024762163740716) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523139599) (lf 9371954907919625748556) (lf 44535523139599) (lf 44535523139599)) (node (lf 111225344864161882050265136) (lf 82473304375316) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 113811198697611) (lf 1026938371710943318) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857885867424759956) (lf 9298113871936450363438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311307415701) (lf 125358687682646) (lf 119311307415701) (lf 119311307415701)) (node (lf 1024123) (lf 10335535130) (lf 1024123) (lf 1024123))) (node (node (lf 12416393367) (lf 810734802398773278) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 9371972909123995729972) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689936415) (lf 828743701940862996) (lf 53332689936415) (lf 53332689936415)) (node (lf 3309863) (lf 13959413840) (lf 3309863) (lf 3309863))) (node (node (lf 125906229469349) (lf 1144001175227400222) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 138546787516470) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 96766418878476) (lf 128108541542600) (lf 128108541542600)) (node (lf 3457387) (lf 7674737348549831868472) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 1026919680013271092) (lf 1368199) (lf 1368199)) (node (lf 8781505959783715618958) (lf 1135033558256893996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 963883577471844430) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007219) (lf 6936804515414115024916) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 1026943869403299936) (lf 14026940559) (lf 14026940559)) (node (lf 66524279136309) (lf 8486529190285791756334) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 126458870415456) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 96768163708966) (lf 2089087) (lf 2089087))) (node (node (lf 4093861909) (lf 8264979101420431556638) (lf 4093861909) (lf 4093861909)) (node (lf 8523341855) (lf 102262098051126) (lf 8523341855) (lf 8523341855)) (node (lf 17181712592) (lf 15235252284) (lf 17181712592) (lf 17181712592)) (node (lf 3359031) (lf 1153049058962374692) (lf 3359031) (lf 3359031))) (node (node (lf 1384489) (lf 12080021548) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9298086856935755857978) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 7674638245168773726220) (lf 2056429) (lf 2056429)) (node (lf 3449251) (lf 8560262132181328658494) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646761) (lf 8926462006) (lf 1646761) (lf 1646761)) (node (lf 1466419) (lf 963865983540707374) (lf 1466419) (lf 1466419)) (node (lf 123709085573325) (lf 1144027563506466894) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131061) (lf 104463671476246) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161240211) (lf 139646903238776) (lf 14161240211) (lf 14161240211)) (node (lf 105016045559979) (lf 1008905279020384308) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777753) (lf 17046683760) (lf 1777753) (lf 1777753)) (node (lf 141304291885280) (lf 17181311024) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 52231030431771) (lf 116558836432926) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228325425) (lf 113257214492726) (lf 4228325425) (lf 4228325425)) (node (lf 9003074085041039229124) (lf 1022418281623388198) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522881) (lf 828759094768107568) (lf 3522881) (lf 3522881))) (node (node (lf 12416524453) (lf 927843783054671916) (lf 12416524453) (lf 12416524453)) (node (lf 14564335817) (lf 139650460008506) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 84671925010446) (lf 7584194637) (lf 7584194637)) (node (lf 3539327) (lf 972891875030270032) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138821) (lf 116557158711340) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 113257751363628) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 954875279242330188) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 7305739393590442262542) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171471) (lf 1026933973664432206) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 918829989012013102) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385299) (lf 9371972926716181774420) (lf 5973385299) (lf 5973385299)) (node (lf 8523800631) (lf 891795195900248086) (lf 8523800631) (lf 8523800631))) (node (node (lf 711652314142883974) (lf 95668115193886) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 68723570860077) (lf 9371909858729212428340) (lf 68723570860077) (lf 68723570860077)) (node (lf 794709) (lf 1144040757646000230) (lf 794709) (lf 794709)) (node (lf 3293461) (lf 127556100358206) (lf 3293461) (lf 3293461))) (node (node (lf 12013838499) (lf 9298167906335885885470) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 983094) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022435876628267088) (lf 62129454243941) (lf 62129454243941)) (node (lf 3318163) (lf 1153049059767681072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 303109) (lf 963865986829303854) (lf 303109) (lf 303109)) (node (lf 105015240155279) (lf 15435874348) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232104501263) (lf 9298185946023162839116) (lf 52232104501263) (lf 52232104501263)) (node (lf 974965) (lf 96766955749396) (lf 974965) (lf 974965))) (node (node (lf 7600842263877932630150) (lf 15033475168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34638441930791) (lf 963865985285799982) (lf 34638441930791) (lf 34638441930791)) (node (lf 972894631594852500) (lf 138552827412566) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089211) (lf 6936768489915630878746) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 927828389891850270) (lf 14564139161) (lf 14564139161)) (node (lf 16912982202) (lf 98964100481076) (lf 16912982202) (lf 16912982202)) (node (lf 69825364418591) (lf 15234940950) (lf 69825364418591) (lf 69825364418591)) (node (lf 3457325) (lf 17181638744) (lf 3457325) (lf 3457325))) (node (node (lf 1026919682161262724) (lf 918829986595848236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1144052852273938486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108407095464) (lf 107761535320076) (lf 128108407095464) (lf 128108407095464)) (node (lf 3441009) (lf 1153035866164822072) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1253511) (lf 1144013270325116980) (lf 1253511) (lf 1253511)) (node (lf 62125695688749) (lf 138546787581996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 126457662455886) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 1153022669609173012) (lf 2023603) (lf 2023603))) (node (node (lf 936845489248256140) (lf 125353251962980) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8120639513) (lf 9371972905825460846638) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748119) (lf 139653010145376) (lf 119311441748119) (lf 119311441748119)) (node (lf 14093884496544365527102) (lf 118758396592166) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 499739) (lf 9371783745845017919518) (lf 499739) (lf 499739)) (node (lf 34638307647519) (lf 13690830902) (lf 34638307647519) (lf 34638307647519)) (node (lf 843875) (lf 15235334214) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 7674638259462424887334) (lf 3522871) (lf 3522871))) (node (node (lf 7046766631) (lf 1135006070465789996) (lf 7046766631) (lf 7046766631)) (node (lf 5973286981) (lf 9298113878533520130106) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 7231952416195958210572) (lf 2056431) (lf 2056431)) (node (lf 3219847) (lf 8560181070686570725444) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597722763) (lf 927843786880041018) (lf 9597722763) (lf 9597722763)) (node (lf 3557187603) (lf 95665028251694) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 963886876543598676) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 10067099670) (lf 7852564565) (lf 7852564565))) (node (node (lf 83418980840614172431630340) (lf 86865042833438) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916399583387) (lf 8264979113515059462196) (lf 103916399583387) (lf 103916399583387)) (node (lf 103971162662587912732344344) (lf 8486529217773582450784) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249059040) (lf 114361557975096) (lf 17249059040) (lf 17249059040))) (node (node (lf 52231030431759) (lf 9298113863140357341214) (lf 52231030431759) (lf 52231030431759)) (node (lf 175926021685296) (lf 14227767350) (lf 175926021685296) (lf 175926021685296)) (node (lf 9003074083391570215076) (lf 140749300326448) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260741) (lf 7305757426680649449520) (lf 3260741) (lf 3260741))) (node (node (lf 15637881001) (lf 1008908577555300396) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 1026922977138868282) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 104463134605326) (lf 8389501005) (lf 8389501005)) (node (lf 837756401035460638) (lf 140753058463838) (lf 837756401035460638) (lf 837756401035460638))))) (node (node (node (node (lf 1204359) (lf 8926396460) (lf 1204359) (lf 1204359)) (node (lf 90673421238059478307602444) (lf 1008922871206674476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697860) (lf 126457528238156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911023) (lf 855762000834707470) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723237347941498886) (lf 1144027564110495822) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 99517816152213) (lf 8486430111093989425198) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973385285) (lf 9371981933915436531796) (lf 5973385285) (lf 5973385285)) (node (lf 17114783975) (lf 96767358402586) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 9297942726354516951070) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107765) (lf 12080513076) (lf 8389107765) (lf 8389107765)) (node (lf 8389304397) (lf 1144052852273938552) (lf 8389304397) (lf 8389304397)) (node (lf 3490077) (lf 13154107460) (lf 3490077) (lf 3490077))) (node (node (lf 8338730055520019054755) (lf 1026907584512950302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 1135030259721961526) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 127558583386206) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457381) (lf 846777891324133432) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1351813) (lf 95666438012974) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 17046683692) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300615) (lf 9298194953222417596492) (lf 114912858300615) (lf 114912858300615)) (node (lf 974899) (lf 108861583835156) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 1106032) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 125356003328046) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070629994644) (lf 1026938370301657174) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 141304224719085) (lf 8560136011600552755226) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 102815008776331) (lf 1008893184392478750) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 1144013269855305780) (lf 4228341807) (lf 4228341807)) (node (lf 6510338137) (lf 15234973722) (lf 6510338137) (lf 6510338137)) (node (lf 3440943) (lf 6789194542823244169252) (lf 3440943) (lf 3440943))) (node (node (lf 88858040197222780681601030) (lf 1008901980485435436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023044291) (lf 8265060181606887161914) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 9396011020) (lf 892971) (lf 892971)) (node (lf 3359091) (lf 1153049060304551992) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1253509) (lf 117653515976709) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 7600869301964008489006) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 139651802185806) (lf 62128917192783) (lf 62128917192783)) (node (lf 1859795) (lf 140747421237268) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 1144039658604183652) (lf 10134659219) (lf 10134659219)) (node (lf 101716906541208) (lf 1135002771931398190) (lf 101716906541208) (lf 101716906541208)) (node (lf 118211661586583) (lf 138553766936676) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304358887615) (lf 103365904662576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 499725) (lf 8486421095098641645598) (lf 499725) (lf 499725)) (node (lf 140200551866543) (lf 112157702848566) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 2056286) (lf 1859747) (lf 1859747)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723))) (node (node (lf 3825606697) (lf 113254932594732) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 9298122885732774887482) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 8560172032700990390284) (lf 1859755) (lf 1859755)) (node (lf 3441021) (lf 8560262135479863541828) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10403045515) (lf 1026922978548154426) (lf 10403045515) (lf 10403045515)) (node (lf 12148170899) (lf 7600896323561772761134) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229322190992) (lf 126458065109076) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980549845) (lf 6789194535126662774806) (lf 16980549845) (lf 16980549845))) (node (node (lf 810731505810817156) (lf 963857187447603230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029082) (lf 112162266251316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509769) (lf 1035953266137808996) (lf 123709622509769) (lf 123709622509769)) (node (lf 3547567) (lf 17181376568) (lf 3547567) (lf 3547567))) (node (node (lf 105014032031887) (lf 963857189192777758) (lf 105014032031887) (lf 105014032031887)) (node (lf 4765294659) (lf 1135023662652096566) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 972878681226281016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 1153024870511509552) (lf 3260743) (lf 3260743))) (node (node (lf 3959791659) (lf 1144016568389681196) (lf 3959791659) (lf 3959791659)) (node (lf 13893198019) (lf 9298194943326812946490) (lf 13893198019) (lf 13893198019)) (node (lf 15906676941) (lf 118756785979406) (lf 15906676941) (lf 15906676941)) (lf 10604290078)))) (node (node (node (node (lf 1335435) (lf 139647037456428) (lf 1335435) (lf 1335435)) (node (lf 34637770711055) (lf 1144030862041055276) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062962225558880396) (lf 139651667968076) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 1153030365788028942) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113810124972175) (lf 116557158940756) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1135023662652391508) (lf 119311307530437) (lf 119311307530437)) (node (lf 13872496543863466164312) (lf 107762474844186) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410069) (lf 7527082316872943042590) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 9298167918430513791028) (lf 4094074925) (lf 4094074925)) (node (lf 53332690001999) (lf 1044959917515800588) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309861) (lf 13288325190) (lf 3309861) (lf 3309861))) (node (node (lf 88253503491431971867082756) (lf 9298194927933650157598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 126451354222646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454227497) (lf 7231790286609372577804) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424615) (lf 7969849224932702535736) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 1144009971790233646) (lf 319495) (lf 319495)) (node (lf 7010555477762724118670) (lf 125351842578476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 954876378217087054) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023669) (lf 17181081620) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 16912539772) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 138550143057966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775721031) (lf 1135024762163953750) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445872513900345131196) (lf 103365099356196) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102265185853578) (lf 1134993975837900830) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228309023) (lf 963872580610506806) (lf 4228309023) (lf 4228309023)) (node (lf 141302345441489) (lf 15235072038) (lf 141302345441489) (lf 141302345441489)) (node (lf 3391797) (lf 6936804524210208047140) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 1135002771930857516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 113262180548666) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7231862344203410636812) (lf 614443) (lf 614443)) (node (lf 3252619) (lf 972880879913992252) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1384593) (lf 125353251864630) (lf 1384593) (lf 1384593)) (node (lf 97318457376912) (lf 9371756733043346669614) (lf 97318457376912) (lf 97318457376912)) (node (lf 101553310987325458780586000) (lf 9371981930616901648462) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 91269531746326) (lf 2007157) (lf 2007157))) (node (node (lf 10403111059) (lf 138547391594608) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 9372080992216517935150) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1108004270019068054) (lf 138553901154406) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153061709118619838) (lf 114361021104176) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 34636696870935) (lf 7822347315643144585246) (lf 34636696870935) (lf 34636696870935)) (node (lf 139650796044446) (lf 963883575726948406) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598678076773038304280612) (lf 1022418281489170468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375425) (lf 7010591507102250238000) (lf 3375425) (lf 3375425))) (node (node (lf 11879653543) (lf 8053506092) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 126456320278586) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1153049057351761932) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3383707) (lf 8560226107782356140102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624369291) (lf 1144016568860000314) (lf 13624369291) (lf 13624369291)) (node (lf 1482805) (lf 8412553062806469427246) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 139652204838996) (lf 5839167571) (lf 5839167571)) (node (lf 16443416757) (lf 7674674279463350894614) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 86869472018462) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 927840487338524724) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 1135032458745348196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3227913) (lf 118759872987196) (lf 3227913) (lf 3227913))) (node (node (lf 104464276209814) (lf 125354929586206) (lf 104464276209814) (lf 104464276209814)) (node (lf 13624729795) (lf 117655261069366) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 140752723574840) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260753) (lf 891809489551409200) (lf 3260753) (lf 3260753))) (node (node (lf 11745452195) (lf 112157702848556) (lf 11745452195) (lf 11745452195)) (node (lf 44535388921869) (lf 1144016568390189114) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211047) (lf 7305658328797149446158) (lf 7584211047) (lf 7584211047)) (lf 86870479274014))))) (node (node (node (node (node (lf 548875) (lf 102263507337260) (lf 548875) (lf 548875)) (node (lf 837765199679471754) (lf 1008919572671741996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 116561923440716) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 792711606051405838) (lf 7449927759) (lf 7449927759))) (node (node (lf 918813498284261508) (lf 963883579015348302) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 7600977388355065577518) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1026937270790029396) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 846759199626461206) (lf 8121147447) (lf 8121147447))) (node (node (lf 118207768879251) (lf 7527055295275178770462) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064504365) (lf 117659824472116) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008925627771322520) (lf 1135033558256975974) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260687) (lf 114361960628286) (lf 3260687) (lf 3260687))) (node (node (lf 2617548835) (lf 139648580960286) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 15301640246) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076843046387410583718) (lf 1022431477910601798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178841) (lf 1153040263674527792) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 954858787440328750) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318524510351) (lf 1144031961552699436) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784583) (lf 8486529206778466173004) (lf 52232238784583) (lf 52232238784583)) (node (lf 13577312605488510795824) (lf 7969669061156398088212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198828687) (lf 1035945571099918422) (lf 113811198828687) (lf 113811198828687)) (node (lf 9002839869819446395028) (lf 117659421818926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771093) (lf 126458199326806) (lf 134704738771093) (lf 134704738771093)) (node (lf 1040507) (lf 127553684439066) (lf 1040507) (lf 1040507))) (node (node (lf 14563877015) (lf 9371756724247253647390) (lf 14563877015) (lf 14563877015)) (node (lf 12685099188) (lf 1035926877858742324) (lf 12685099188) (lf 12685099188)) (node (lf 69825498701855) (lf 828743703551475732) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 127557308317776) (lf 3375405) (lf 3375405))) (node (node (lf 810740302977712260) (lf 810743593928343596) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 56630151028807) (lf 139646433361974) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108541542568) (lf 101164465455116) (lf 128108541542568) (lf 128108541542568)) (node (lf 3285391) (lf 7969885253729721565240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1630343) (lf 98964972896308) (lf 1630343) (lf 1630343)) (node (lf 8781505959233624260750) (lf 1144040757645852716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071971074416656526) (lf 963883578008715342) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2056439) (lf 7010591491709087449108) (lf 2056439) (lf 2056439))) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 3825655833) (lf 1026916380069101614) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 15033303136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544902529118) (lf 101166210285606) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 221205) (lf 8412553054010376405022) (lf 221205) (lf 221205)) (node (lf 34638576148527) (lf 1135009369000722486) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752589619408) (lf 15235268670) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408183) (lf 6789194543922755797030) (lf 3408183) (lf 3408183))) (node (node (lf 2751782949) (lf 1008905279020367916) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 7896161328929044070458) (lf 5436416071) (lf 5436416071)) (node (lf 1941707) (lf 8560081960708442816524) (lf 1941707) (lf 1941707)) (node (lf 3473785) (lf 140750239809598) (lf 3473785) (lf 3473785)))) (node (node (node (lf 7379454317793767374980) (lf 138547391594550) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 11677384750) (lf 3691421747) (lf 3691421747)) (node (lf 114912858316945) (lf 117661971955796) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 108861718052886) (lf 8389566565) (lf 8389566565))) (node (node (lf 7748434236364146507923) (lf 1144052852743716988) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559963) (lf 98963563135028) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882133) (lf 16912449656) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249059068) (lf 103366441533496) (lf 17249059068) (lf 17249059068))) (node (node (lf 34636696838159) (lf 8486457123895660675102) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094107697) (lf 113257751363638) (lf 4094107697) (lf 4094107697)) (node (lf 9003074085041039229092) (lf 1022418282294476848) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 8560118009296671146032) (lf 3547567) (lf 3547567))) (node (node (lf 15637749925) (lf 954865381221548076) (lf 15637749925) (lf 15637749925)) (node (lf 15638077641) (lf 8412724206189379584058) (lf 15638077641) (lf 15638077641)) (node (lf 7584194605) (lf 96766553096206) (lf 7584194605) (lf 7584194605)) (node (lf 86870478651422) (lf 140751447769168) (lf 86870478651422) (lf 86870478651422))))) (node (node (node (node (lf 1204357) (lf 117656804573228) (lf 1204357) (lf 1204357)) (node (lf 90671650296583557193433100) (lf 1135020364117164076) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 117661435084876) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 7674674275065304383502) (lf 7449731119) (lf 7449731119))) (node (node (lf 43433863667727) (lf 1035941173053407310) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740181) (lf 7896134300734210031662) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 1035944470044786772) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986798679) (lf 936831192174034966) (lf 7986798679) (lf 7986798679))) (node (node (lf 7895918115861830975622) (lf 8264925058224903012382) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389107771) (lf 123157382692916) (lf 8389107771) (lf 8389107771)) (node (lf 8389402701) (lf 138546787582064) (lf 8389402701) (lf 8389402701)) (node (lf 3162391) (lf 17181425726) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 9371954882630858309662) (lf 11476983971) (lf 11476983971)) (node (lf 97926681115943860034904068) (lf 16912449590) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 124808529166416) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 7010609525898806263864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 11678031918) (lf 565253) (lf 565253)) (node (lf 131404458762415) (lf 917548) (lf 131404458762415) (lf 131404458762415)) (node (lf 100949364644900102929465414) (lf 9371972922318135263308) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 958563) (lf 101165002326036) (lf 958563) (lf 958563))) (node (node (lf 7600842271574581174406) (lf 15033491552) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 34638441930775) (lf 963865985822670894) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098997070630109332) (lf 139652339056726) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056379) (lf 1153018271965249562) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 954849988058726430) (lf 1269787) (lf 1269787)) (node (lf 16912982196) (lf 1135006070466281524) (lf 16912982196) (lf 16912982196)) (node (lf 69825364353055) (lf 1022425977131155478) (lf 69825364353055) (lf 69825364353055)) (node (lf 3522861) (lf 15570108510) (lf 3522861) (lf 3522861))) (node (node (lf 1026919682362613892) (lf 927837185984806956) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 7600977394952135344186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909421) (lf 108861046964236) (lf 909421) (lf 909421)) (node (lf 3457393) (lf 972878680890736696) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384583) (lf 102263507337270) (lf 1384583) (lf 1384583)) (node (lf 7583703087) (lf 139646433427500) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 13825343566) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056419) (lf 8560136008302017871892) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 125351842578439) (lf 1204243) (lf 1204243)) (node (lf 101716906541208) (lf 1035923579323858990) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 126459138850916) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 127554489745446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093812749) (lf 7600977379558972555294) (lf 4093812749) (lf 4093812749)) (node (lf 69823216672815) (lf 1008918473160097846) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 15235416144) (lf 1876195) (lf 1876195)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035))) (node (node (lf 3288670245) (lf 1144013269854748716) (lf 3288670245) (lf 3288670245)) (node (lf 7047028805) (lf 117660227125306) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 7674674273965792755724) (lf 1958091) (lf 1958091)) (node (lf 3375485) (lf 936856480941473860) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10403029131) (lf 954865384510095418) (lf 10403029131) (lf 10403029131)) (node (lf 3959873587) (lf 95665565122606) (lf 3959873587) (lf 3959873587)) (node (lf 123709085556881) (lf 9298122900026426048596) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 127553416003606) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 837756396002181150) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 837768494254080052) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709622509781) (lf 9298185957018279116896) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042656) (lf 118759604551736) (lf 17249042656) (lf 17249042656))) (node (node (lf 10551960982613777367054) (lf 9371900839435329765406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 175926021652528) (lf 1008922871206674486) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892455) (lf 1022420481854636088) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 7674692308155511570480) (lf 3342661) (lf 3342661))) (node (node (lf 8560118009301034123428) (lf 102262098051116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893214411) (lf 1026922977675739194) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 107761669537806) (lf 8389500973) (lf 8389500973)) (lf 927828393717252126)))) (node (node (node (node (lf 1335431) (lf 8926461996) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 116555749425196) (lf 1433647) (lf 1433647)) (node (lf 936861435992506508) (lf 13691125836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718415) (lf 7305793436785970806798) (lf 17114718415) (lf 17114718415))) (node (node (lf 96216999387275) (lf 14228168788) (lf 96216999387275) (lf 96216999387275)) (node (lf 103916265447589) (lf 927837188803641390) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385237) (lf 116556286525524) (lf 5973385237) (lf 5973385237)) (node (lf 17114783959) (lf 101165404979226) (lf 17114783959) (lf 17114783959))) (node (node (lf 1677910037) (lf 9371729702649489375262) (lf 1677910037) (lf 1677910037)) (node (lf 499757) (lf 12080578612) (lf 499757) (lf 499757)) (node (lf 696397) (lf 15234859020) (lf 696397) (lf 696397)) (node (lf 3359007) (lf 127556503011396) (lf 3359007) (lf 3359007))) (node (node (lf 1351717) (lf 9371972897029367824414) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 125351842578486) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755017) (lf 140753059471464) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539301) (lf 8560136028093227171896) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1613957) (lf 95666572230702) (lf 1613957) (lf 1613957)) (node (lf 105015105904783) (lf 123152819290156) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858300559) (lf 112158240014412) (lf 114912858300559) (lf 114912858300559)) (node (lf 811059) (lf 114359142055956) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1089656) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730989123407855654) (lf 126455514972206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 9298185951520720978006) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 1153040262198132762) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 837756402512576650) (lf 1026907583170396190) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341791) (lf 9372080995515052818484) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 16845586458) (lf 6510338129) (lf 6510338129)) (node (lf 3457327) (lf 6936768495413189017636) (lf 3457327) (lf 3457327))) (node (node (lf 127005338443943) (lf 1035923578652311596) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 918836586081779770) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 127552744914956) (lf 909411) (lf 909411)) (node (lf 3391859) (lf 7969885255928744820796) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1384581) (lf 117656670355510) (lf 1384581) (lf 1384581)) (node (lf 7583703057) (lf 98967723868206) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 9298167932724164952142) (lf 62127843434513) (lf 62127843434513)) (node (lf 1859763) (lf 1153049057888632852) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1144039658738401380) (lf 10403094675) (lf 10403094675)) (node (lf 12416516248) (lf 1144009971320356910) (lf 12416516248) (lf 12416516248)) (node (lf 135804116066455) (lf 139653278580836) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310388927) (lf 104465416306736) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1279055281267048460) (lf 918821193455861790) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 140200551866527) (lf 112158239719478) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 15571116136) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7674701309857208188966) (lf 3506491) (lf 3506491))) (node (node (lf 7046832169) (lf 116553870131244) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 1153029266142167052) (lf 2056395) (lf 2056395)) (node (lf 3473789) (lf 140750642462788) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11476787339) (lf 102263507779642) (lf 11476787339) (lf 11476787339)) (node (lf 12550824099) (lf 7822257252446690033710) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322158224) (lf 14227996756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16980549813) (lf 6936768487716607623190) (lf 16980549813) (lf 16980549813))) (node (node (lf 954846693886673028) (lf 10603560990) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 918833287546896436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709622509721) (lf 1035953266674679908) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 104466221613116) (lf 3383707) (lf 3383707))) (node (node (lf 105014031999119) (lf 963857189729648670) (lf 105014031999119) (lf 105014031999119)) (node (lf 13356277955) (lf 1144030862041055286) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 972878682836893752) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342663) (lf 1153025970023153712) (lf 3342663) (lf 3342663))) (node (node (lf 3020251147) (lf 927853678659469356) (lf 3020251147) (lf 3020251147)) (node (lf 13893197963) (lf 1135009369001164858) (lf 13893197963) (lf 13893197963)) (node (lf 16980484301) (lf 9530228750) (lf 16980484301) (lf 16980484301)) (lf 10604306462)))) (node (node (node (node (lf 1597579) (lf 810743599364210734) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 14362001452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027648652) (lf 8412724216084984234060) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129454063665) (lf 1153035863346249742) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198713999) (lf 116557159006292) (lf 113811198713999) (lf 113811198713999)) (node (lf 103915996881045) (lf 8265096203806836424750) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 1144030862041350228) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164280) (lf 108861986488346) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893717) (lf 98966650126366) (lf 5972893717) (lf 5972893717)) (node (lf 68723570810925) (lf 8486529193584326639668) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701911) (lf 15234875406) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 127556637229126) (lf 3162407) (lf 3162407))) (node (node (lf 88255274414891845003001860) (lf 1134993975838375966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 126451891093558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 82472767504396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457383) (lf 1153025970560024632) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 98964972421172) (lf 581639) (lf 581639)) (node (lf 8781505959783715651750) (lf 1144039658134208556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 117661569302606) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056437) (lf 6936714443421567451156) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 17046741118) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 139649654702126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 1144031961552912470) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153060609606975676) (lf 107763145932836) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 102264984453258) (lf 1144001175226859550) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341879) (lf 12482723894) (lf 8523341879) (lf 8523341879)) (node (lf 140752589619408) (lf 15235153968) (lf 140752589619408) (lf 140752589619408)) (node (lf 3424565) (lf 8560118002699601379364) (lf 3424565) (lf 3424565))) (node (node (lf 1035920284480454790) (lf 1144009971319816236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 8265069188806141919290) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 109412288176133264657432618) (lf 6936768482219049484300) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3375481) (lf 1044938474623057980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646737) (lf 126452763508790) (lf 1646737) (lf 1646737)) (node (lf 11879694480) (lf 918829986595913774) (lf 11879694480) (lf 11879694480)) (node (lf 101553901283135817486237712) (lf 1135020364117442638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 96767089967126) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 139646903238768) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 837768490630168628) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 139653412798566) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118554302) (lf 118759067680816) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 52228882915351) (lf 113260301500446) (lf 52228882915351) (lf 52228882915351)) (node (lf 139650795946142) (lf 13825065014) (lf 139650795946142) (lf 139650795946142)) (node (lf 107598678076771388835266596) (lf 1044959919126413348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408193) (lf 7305739412282139934768) (lf 3408193) (lf 3408193))) (node (node (lf 12416524455) (lf 138546787041324) (lf 12416524455) (lf 12416524455)) (node (lf 14027399365) (lf 12483166266) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 81373390077966) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 1153035867104346182) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7453250302387237781643) (lf 954875280114745420) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286629) (lf 837765195719196718) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430150867) (lf 8412724220483030745172) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 7969822184643240591382) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 1134993975837818910) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124085) (lf 7896161325630509187124) (lf 4094124085) (lf 4094124085)) (node (lf 8265118743802991411352) (lf 1144039658134306916) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260681) (lf 12617236540) (lf 3260681) (lf 3260681))) (node (node (lf 104464276209806) (lf 126454441230366) (lf 104464276209806) (lf 104464276209806)) (node (lf 14161600707) (lf 117655797940278) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 140749837393976) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342673) (lf 1153030368069730352) (lf 3342673) (lf 3342673))) (node (node (lf 12550791339) (lf 112158239719468) (lf 12550791339) (lf 12550791339)) (node (lf 5436448837) (lf 113263388508236) (lf 5436448837) (lf 5436448837)) (node (lf 8523751535) (lf 6789194530728616263694) (lf 8523751535) (lf 8523751535)) (lf 1134993976442454046))))))
set_option maxRecDepth 524288 in
private def p32554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc81e400b8de2002a8a2c0a900ee450e03c85dca28316441648fb4a27f44fc1278253137944fe56a824b149144f66cf8e250286396289dc5d5040a080c32d9139890a121c0134f498baa174c03f907e9cef3d247ad82b11ced44d60628437226944de21a837d077544d603c80aaa26701040228240a26317ac0cd8210a25f1a9c675512b808e136a87bc01f07ee43da7e1d12b18353f061f784469c6736ac0a88e329c2b38547e184291f813c167828ded08523c1a896c013002a04e2895c51718f51f6e2a686090d2206cc2ba474f8d4a1f6a37bc6f70e9d44a633385e90d671a9435947418e821cb63d8872ca197050c69a4731a1961cc2893ce951c5a050c6d251259fee0daa891c1f921b544860d99112a00707e480150519c7a36e40a18ea88fb71acc82887da8ef31ec43bc511f9b52050c74c511d8fb21d941b450998d4a426435951158336445288dc27b0cb5446614387958f2a1ec43a0511783ea0c0486d51158cde152c2f5824b03e60c442ae82110f261f14395511384ce0b0c15b51118442443e39b8754a21b11d43ae510b8f621e52884c6050ae51bf63de86fd0091441e3c987c50fa9441626881808f0f1e1c387c7cb0e1d1ede3e987b70c75440e2608886a20331c428a8c10a1ff31242948ca2a1fb32bc28e8c54a1f7147c2918c3e8a13332c60d850918f543e6093810ca1ef0ef422550f585721f843a4c7c50e911ee63e287b90c751cf63e9873ca1e732b42948c52a1e31e7c3aa48c59186231403346ff80921bfc3c450ef8082091a38dc7bd0e35235e46a88d700cd43b60628066a1d73fdc1b4413d825a019a09dc13d003604ea25ac1190242131a256c4ad0c8612d2874c37f06ee12aa873c06308ed439613c8277211d424e356861921251b6e35686950c221b6a871c6a90692429215fc693057d415e35590568f071f143c14f439fae15647a147598ece1d62870c74b0f3f1ec43cf505b8d520d2482d50df849608823edc7db0e9e1b2635386c90c6a0b7286ec4750f9d436e354833320b54366065847921af0194131505f8a9a417a86ac0c301550afe07f82bea1a70ea42b950d18b1a188a867c5a7219b07a416c50cb8fba1d72864c319218f092c1b650c587de1052861c3e300cd430637f8048a17f079c2d550af89de42ba85ec6af06aa1b7a37bc6f70e4d1e962ff86c68b7f1e942df50bb8d2e1b620b7c0ff011e05ba3e8c6a50d161b2a379c6f30fa142e62288626a16f07fc2ee50b58d5e07fc1aa86190dc2193417d50b3814e111a858c39b082942be23f84dca15b191432c84aea1571abc0ff83550c320bcc32686e08d9b1a9c36650a986da429e3e887d30ebd429634686caa147037409c50a181ba0452280c675095d13f627e80630a01427e2408483004d097e35783570dc1096e12f805d04b51386046844689b7138432584daa13b1834353868d069e1b2284dc3f707ea009a84cc739212f1a9c34486050d9115de2a68576a12b154430983b70d321622849c3550db542460f081db0acd06f62a8855503791e8e2df821f0f461f4c399508f87e60fc4013508d804604e2845c65b070301f41c080e5004d42261148260a10f094c31150858cea13bc25750838b1a15d2840c79d0fc141fe2a98555004d41f634585290d8d41ee2fb86c0a0f3113422350778fa21f4c3d550759fea1ea2839c5e720c2188c39887dd0f5141c62ff906f8d4e1b22836c5f50bb941ae2a786730be6159a834c0a703fe0d4c121506783fe090a39cd0510fb51bd637a8738a0cb0d9c15b47358e6a1e763e2879ca0c707e410f506183e6093410f42d385a616fa82fc3a90aed41760638260a0b709bc16e50558b96170482a46c78d4e1b1a82cc44d0c41415e33a86baa0ab19cc2b3505383f2093c10f50518fba1f3a39bc7b10e6d413e0dd8615037d1bfe3d386fea09b0ddc1dd42ab806a076c0c481aa85430a8432282aaa097036c06c865aa09309c417950478c9a196426c5045a08a3b4c0ec8ee2a08b07540eb8ef2a08700cc09480668aff15442bf85dca08306240d4503f808e0df41f783b8a07b153c2a9839ea0770f3c78b83cb1e4d3c4678883c7078a3c4a788cf1b07963c4281ccd4d078e353a1e7c3d3079e3c4a81bc3d707b2105281ac12d07d240ba819c61320630fbc2ee502f808a077c033502d81ae03d2815c35b0c320d72814c0d7025203d2813c04707ba019a812cf330c3e3ca2811c5510d5a1a5432d413785ce04da810c3e70b55021601880848e331f3438c501d808a407280fc1db008a06240df501d837e0044033477180920eac37c87cb0ee1406e2368066a0331aac2f986730d79405e1f38066a02b1f3c37b874f0f6a0b742dd863a8b6316c42da863b05ba1ee43e28752a027186c22544758fba1d3a238c47100be11d2808c3b3004d3fc61258ff08abf152c33785eb0abd403e13882a88acb153c2b24e3f81d638fa806c7e520170db43b2c6f50ec940261c98026a00f153c1cd856c863f19ac2f7831f0d6540163ef87518fa61d42801c26905b91b0e35586c28abf066c2af500187c616aa169c7d30f450b46169806105a13ffe32f85ed0d653ff627486851ff7199416586a09ff3092c306834306d21b247fbc75d1feb1f743ed4ff38cea1b0a7f8c31706d93fbe18b80831b51169e02d806104c516962d280650b4d) (ReplayFast.packedGroup 6 0x19d433983a1082948f62b283990f9948ee00f8084a4730c641828315138548de23e87b6a46b0c4c1b5523384e246be17c91af05e909ae09580fa833309ac0cc828aa46309e417c522f8c261772916c06f027148ae03a8138a4530304045522782b637b235ec677064a09c435e92258b920be2911c7290ebd488633882c3243f099c90ec0eb0511484619e921085bf09a417f82dea4370c0c18b89eea43303fc5e8521780b6098290ac1ff05f5484e3068ac28d971a04365521181fe1a4c906520f81ba043a906c2c32417099c15c4bc19782113c5db52098ba20bea903c67d0cb548163098699076e1602901c3e90b5948060cd866f0ab90d461a88798a3ff099c3dc51fd8cee1af28fdc19b050d47e630c83550dc147de138913b209147d616486a0a3e70bac32d51f19e1e0b9c75451d38dba1b7c32691d2a34f0fbc30991a6a3df19ec2b251ed80da009a263c0ff09ce131a191c5ef064608428f5c123021947a60d9821ea1c31a440d987db21c20ada8f3c27105e947962c58582a3c71e3435051e180ca018428351df84de0b7a8eec1270225476e1908b2f06122fda190c321061e2bba8ecc7430c75475e0ef81c0a3ab162c2b351d38ba20bca8e8c4af095a473e33c839ea39b092c1b451cb88fe12ba8e4c3910955471e02d8478a38b04c416f51c384e20a928e0c2e7027546fe34b86e0a37b016c28351bb864a1b0a8dcc30103ea0b828dbc61b0bb946d63c68752a3670b9c1ae51b184e2196a8d7c1ff06bd46b603b80b0a357080c102909ea35301c4042519f8d02467a8d3c3b7088146961bd839ca3471a5430886d8a34317bc18c86b2a33f0d14365519da216156a8cdc01d04f54666272869ca32f1ce435951958c2a16020c6c18d034d464e2fc85dca3230ddc1dc50dd8d66437416f518f8c221a541ed83e90b01463630886950b1216048c5c1e10b59462623f84aa812f080404b8242a30f0e7c2554e5583c206ea24cc4991ca946161c5875b0091460e3dd869d23031e043df43998bea0e642b2517f83fe091a8bec2c1054545862f99160a2f701d405451798de61f028bbc0dd024a04328bac6610b1e1a7a8b9c1ed0b5545c6121824503fa06fa8b7c1ff05e545b603a80b0a2d7153c1cd84b122d3412c07a516788ca15128b2c39b0955458e33c8564a2c319cc2b2515f873611fc277867909554576232915b87de42c62fa90b0a2b301d486a515780ea02aa8aac46507de11028a9c1e1047d454630c90baa29f186436f514d8bea19e41cd8564a29717cc82b5149818a02ba8a2c5f70d79442630b90baa1ef17dc35d50d38bee106a852c6730be61aea839c0dd0219418626d84d9090e0432801c1eb0b553fe630b86d88fbb030c05744438b9e110a3e9cfb30d363faa3e6c37707791f2e273869c82df0cf40b747c5808245123e1c01321ed16ce12690728b6316cc2d847bd8d4e3fe23ddc68f21a51ed635490028f63153488447af824a0b3a3d3c60320c11e6635390a4826f01bc09b4791818e098a170c6a905c1156e2a5855a8ae715342b9419f805a067a0cec02d03390e36017838c871700bc1c5410580760412081c03b0205040601d810081db00ac07640918072024204ac0390129024e01c8092836b00f40da438f805e0e3a1d6c03f07590ebe01f83ae875700fc1d546cb8d4e1b2a2bac54d0ae91ca63e987288f1f1f4c3c847038fba1c0a3c0c7dd0f311df63ee87808e8b1f743a247178fba1c5a3b6c7a70ed91c8e3d387228e0f1e9c38347758f4e1df23b5c7a70ee91d9e3de876a8e431ef439047118f7a1c423a6c7670e991d0e3b387428e5f1d9c39747158f1e1c522dfc7b10b7d1e4e3d887ae8f1b1f143e1473f8f8a1cfa3b7c7c50f251d6e3ad876e8eff1d6c3bf47778eb61dda392c78d0e491c763c6871c8ed31f343b4400b8f96002a38fc7cb0e3d18ee3dd863a8e071ed431d40498e060122380c70100911bee37d80488df31be402450838bfa153484142dd8d520b7216fc6a905bd3ffe3528ffe8d9f1a9c367455d8a96157289bc047226d43e602190f8a1ab010486a50bd8c3242f285dc6ad2175413e022904ea28f031c0424ff38d563fca848c54f21214136023904ca0d3186c83450a18086428283dc6ab20f541f6305907ca0931abc824504183b64102814c033205140b6019902ca26b01bc04241bb808a06ea0dfc045037d070e02281c2877b011c1de43c1808e0f021ddc04707750ee602383b8877f011c1df46dd8d5a1b7236fc6ad0dbd1b6635686d88dc31ab437041c1808a07020d4c03503510bee35782fa8d7f1aac35f4089806202220cac55503290e0e2a9838281f300cc07c40f7806603da07ac03301e902b602080ac8163010405845898aa21622087c043021d04460218110822b010c08a41138086044a057c041015d02a602080a88157010405540878062021a045c03101150436021810c81f700cc07d45678a9e159a2b5c54f0ad5161e2a885868b0b15442c245838aa2160a2c0c5510b01069e01a81a6835f00d40d741ab806a06aa0d6c03503590e7e01b839e873b00dc1ce43a3806e0e8a1d0c03707410bce35782f285eb1abc17a42f78d5e0bda17cc6af05f10c7e352831e8ad3153c2b4456d8a9e15b2360c6ab0d811af635586bc8d771aac35d512f808244d281ec6a5225d06f602281bc8de3)) (q (ReplayFast.packedGroup 6 0x4ce62b681e70ac92a1e22c8455150d4cde095902ca59b19849665335867e1e6416491e3a3c61f82999c68d20dd4cc619292a2a65f154434c9206a3fb0c948fe520788fe481a996d1970d8d4bde0cd92f68f7715343dd532b8c2e097a994c793210d4c9e8d09077210d4c962b9869d074a139426c5323876e481498a84e30b1243e40f0802103754c8676e8f0706ca3bb298fc0ff1cd9460e300854d0b22460a98ec12502254c6e3c087cea6331f5c3c98620a62f139426e5315876e1a6426c53138de61aca988c5990d3940ce2a8903289333f5c24c8feaa61f1d643f2906ea00f19e480352d18bd60b2c0cd92d0a61b0cfc837530ba5961a72984c69d230215ca983c73d0f814c1683785b905b9124639f878d0f720a2424886a0a607421c980c69f25ff1e343d652fd84a6084297dc6990b01421e2f39086a5f3490c83752f7a4d2099c8ec52f583ce06ba979c2670e054bc62ff833924e14bbe1648333222e4bb68868368a5d7094c1b452e983ea0b72973c58b22994b963719056a0eb17fc340859920ea41ba971c465218945f63f187e122161e342ae869f032e45f2970c64d05454b7e96187e2a5bb0e6c2fa856d053e12ca96dc29f09594b661a2900d20dd4b5e2f1831b0d66197c55d52d584e2403c151812901ed1e3e3c787aaa4cf499c3f052d38b324b462ae92cb0d3d4b3e23f8504a59b16642ad52cb8f1e1f028ced19d0f8d4b267fa906ea58b1cbc3d952c38f26188a957c39b096547de35791f6a0eb41d431052a988e211e4062844a820f008400d81070f6148be1de83b9207e48ba818c1111f5b038406f865a9da301b406080849c1306e4387c615047d1be638786f8883f17042e78418882f107c2e38416969309dc10182f88e3f0e841ce85f520611c3e387871f020206d40ac82170151299601480bd0df125de2e485db083525ce010801d027d112633d856c8887110c22443c38c221b8212ac343066a0cec5a440699e624abc8d1853300d209541e18f29204a14e479688f5a55216aa1e1d2af00d2095412985330786186485e8aaf0db218f44b98f2d11ea148450f49738a0a016c09684791dea43dc1b38771865a3c0a1e1d2af00d2093c12a91a30a66095c2828061025a049c0e085ab1dea39c47688f33056229bc2c88a6a84af14d4796425580d2095479490250a720fa4796425587860194031806904ae09541f283d907be25cc16b8ef51e5a3c8478c8977024200fc1ba802f0ee125de79684bd1e4125ce1f3806500c601a412792af23461474292897305ae29924b9caaf12e101a695791a300d2147422a85251c12018c03292c3155e24c44bb82d712e60b242c88fad07ce3ed2704c06908424abc8d18533077e4b1423b80cb018a3dfc2168e08a58b01a422a8f28a587017c03282611dc9116e065847880d34abc22d80689977032423b445b8a663b94063845b1e5214e47968cbb04c24b0603292a980c2141265dd1a30c322abc96086df1bf608a47688cbb0b4e141265dc06307d20f6c0898f331e4239c42b88169098a25ca22dc0c71ab2468c35692c31bf6096c30c8aaf0dbe08a41128ed1254211e403183e707b20f940898f331e423cb47388571097a05a44b940b3a54211e2034d2af234614cc03480b308b63b946dc8f29016a37ec96082612552019403081eb03ba07a421d85051e663b4477a8f2119763cb2034d2af1dca4b0c6dc8dfb258e3bd49628068a42f018490b406980d2024c38287110e42096c2d382170c322abc08986df1ce208a408c8ed103960ac4004c101001206d2963c1e90b4e0b5a962c15902c605a475490a11ce14b0e12d92c18c3208b436f4cbb897a1a6c2b88cba9f83185c7e052bf8c7a192c2575141849e094c4d94aaf8c320d6436f48fd8b82173c20d48f591ea13a447e4a6594ca2aac8a08aaea57b2a9c28e8a90a55f4abc129824f257745444d952b988ea4ade3ae836aa56b0fa42d552b3825a0b5a958c06500ba11da957d151221214cc95692a91dc94ab679885371e514aae06e90f8a553032c23b806504c14a9e2f1866b062a1aca952c3710c461e4c3b152a38cee1b0a950c4090822177294fc41108e54a760e8802d00760464860529b83da480a251c49d0946196a94cc43b01594a5e02e85aaa52b057c499529381c601bc948c2eb027d4a3e071865aa51b0a5407a528b83b606ea2b0c5610b594a2621d83bea50f129407b528589a20442941c05d0b514a0606b80f68e0f1c1c3c5527f80de021a93ec07b027149ee1db85aaa4f311dc93bc05b0a0949d603680c101551b267fa84750d9149ce3af875d0ea23fd436452718d5218cc2df87550fc61b22319c6330c6e49be837926da00a0b72808d1390f6213640859010a4d707940d4526984ce0b0c14350c3806e430a4e6c3011399499e3c6869e960719b433786611605499623e8c7aa4c719f484f84b0a4c316bc837525f8e061efa883d1070ab5497605b8edca4b702e46f3525982520aa292bc22d06bd4956031806505ad492e02e924aa4a7017402d82d8a4a311f463e524f8d06197c34f87c70f821e7c37985730b5e1aca582cb05166a19c464f4b058cc6199458247b1a2721372344c689212e42043d8524d81ce009a925c05b05ad49260fc8220a48f018c16b47cd87ae1f32922c689212e45d4921c78d0fc149060c3819ca47f) (ReplayFast.packedGroup 6 0x16e48cb543587ba0ee2868c24f21a150ce00e802102714036306824f201a1b32980d3010c4550c62f5866f0b324f9c9659200a84f490c9a753eb8e5e1f628cbd19720dd4ba62c687daa38b09a418491c4860f09a418392e8986f166461b53e7858a1a1c34f40b3819202ca8b5c67922d50f362f1942687170f341c5419d83a206729d6c3c527594e2e027938a800300fc00053358d024cd2968c66f25a148fe2fb923ea4f70f7493d44c78d26131a89dc6af227505be295816ea0b71a3482d52dd8bc64faa364c5e327cd024e18086c880d701ac0494fe18d023f82083c055020d47ae06a91eaa56b19ec96e523d83da4ad247ac3e911e918ce2fa923c8b6f16dc31945b38c0616caa15c61128554cce2ff9332a74702e49d1457b83c215ea1a8c52706a14a7e064929ea2eb1a0c8ba541b818e506aa0bc127282d4f8619293e0a4c703c4931528782564a1a2b0c1e70ac1490634b91f8838f071c92052cd8bc24b323ddc6070f7550be0f181a8a4bb02e492e525b817e496aa06c0c128194e4606193908f130f5c3c45075818241d21e1c695078550b62fb8ff2a3230f5c8c8513787b244da826c3d72099410601a9040a61f186c0538246a0b70d24987905aa8571a5499d542385fe093ca115429862a093c88e92a6a7e309d49f85427a32e4ccaa12c2c90d3d508e19a92ed0f6950861648ee6a83f16bc2da926ea83b0fa4283413d83d204f2a0dc1e304c550660f181a6a82f134c0885415825203ec14e93b4a79f0e749e783a0a827032404554118cf215aaa07c3e50a0512a62fb86c289431284254865aa81b01b493a861b0151502e0108110a81300ec08d86fca3df069c8f781a8812b019402f8262800f001c04a54078b8e111aa02c76d01ed500e0639134a80317442ed844aa7ff46342d253fd8326081a9fdc12b0a0d4fe606280aca02f07ac80b53f780fa01ec2ee53f580fa0fe29e4c0c927914fce84881bea7e309cc013528b819611ca276c18925150e2e276838aa3631abc8d853ef862a0b2c894917922e94bbe18092eea7db09cc13a909aa7d7094c8d093e9a0ee189a9f3c24f0c454f962a985510caa192426c93e387b20eea93bc987195e14ac62a424580be49da11ec2450ba208f2110c60304414d562f99354a7c3412433b93df8b921b0a9eec5530a9e0e829edcc71230714646654fe58d1e139c8c14fe18cbe4cb2710ce211fca10a47f053d9810a105a9ebcff520f93cde0cd8f36a7ab110c3e68707207e184c22353d3873a1c1c1bc8440a7570ee49d583bca51f039494753d18b4a401e2fa9006a79f17d42b353cd805e0f2c86053cb87b6019a9d1c06b27454f262078086a6b704b49ad526380360054007802124c515ee2bd85aa8edb006c04244ed8eda13b29e3c3e307411c1e1bb83d70739024e05c842b0a6e024c3838530a78b1a5c9cc53c38b8e112a9e0c3db07714efe06e8110a77b035408853bb8c2e1b7a9dcc00f002a019a9dbc00d0026019a9dad04b01ed4ece1e3842708b94ec602d805f0a0a11fc28353af86f20e7a9d6c03f06ea46129d5c6130b054ea6072813ea74f0a6481453a580e201cc2ee534183b64d029d1c42901254e860ba917aa50f035c943539f8cea1afa9cec47f09c54e6e21b843d0bb91dce1f2853d08f10eae1e2837507561da61c587690ee54e6630b86e0a70f110c1f7844111fa186c9c347b585fe0cd43da539786b206ea880c65f0d651b2619c81f50d91439e346833f058643ac83745098a124404285850f180d3f0e7e185190a36301a118c2270462177238ec0c9081201cc043421580b6439a107c20f0b6a08522b0c3e30ac106760c387250e3a067412581b4a72b007c056539383da07942b3476b80b6017c28140018ed6430400083aaa72301dc11380aca02f032c80b538f86a604e29c6c07520fd4e2e020804b048e0982642c61f1a9d30de2c88c84981715449c58c0b071230dc619c58d18654e2e2cc858f18620e246474b238a9e154458f8b230b222c829c4c0c1270f01b40544b2d8246035407b4b29965a2ca29c2cd411a8a0d9c69f52478aa2153c0f692470b514e0e32086c2a4b30b4492c82d6a703490c84b537f85364d7a9bec12926f707a416b507580da02b2648cd23028e34d2606c063181932262f09074981b019416c4c0b8a9e154464b8c09991216346484787981a302c2c78c088207040c3c384eca6f3035c07c4b2d8b1a2cb29a4c12326912b961648ae4a6bf153c2aa935ea6ef006c04353758ab2352a694c49b1a514dce324865509b94dc604e8446a6df153c2a885a4a6db353c29b8d528357153c2aa81e703551bc62a7855307424cfc378536b962e0b0c5c6535980664d629b4c50d16e549e61f29278a6cf04a407d536587be032420784789ae335742ac8d70a6c7345c0a581511a6a4cdc6915361837e08fa9afc1e503554d763f090969b17350469d82831a4534ce6c58d93098234ca9adc1ed059d4d6606b806f20fd4d5e0658476a6ab19cc36153538666445c9a8d10d06d94d3e2ff868120dd1bfe37f84eca69b17042e48242a697064413d5285824e4a129a4c0d501e94d1e24181108f130ddc1d0476d8eda1e2226bc11109ab135426b865aa68b077c0df534381aa048c08853418312069a99fc67521ed161e0ee81eb0b0d4cf613b820305e54cee2c48e550b01))) (q (q (ReplayFast.packedGroup 6 0x1f243b28a3504a60dc23d8c27905d6195c245817f02fa3b44093811109ea51fc20b88fd29510ace19282d10dc6122c58286b90d6e122419886af21aa2dac0ff8cbf29562c3417d912d056651fc5c194970272008c00780dd09b61ec43c4869925c64bd402f83ba9707119486a82b327ca44b465c8b6a8567428492884e7234a3ebc73f816b056624fa586cfe516d607fc357848b0cae2c340238789146a51fc5c192e321ca177430a8c60997f1224371832505a2122c58286b90d6e32fa7d3cfaf1cfe13147d34b0da1aa099482391a516194bd6a3f8417082a01cc0424cbf96d607fc19886af0a824154a3f8465197e0beca4c93e5197332e46304cfb8b2233ea65cc6150d32177432d8a3525ea32e41c052f58c2a06e40ca92f50b052e0e46a8b8310992dae5b58b91067626fc566943114b9526686a8b0d09ce3bba65fd05521aa122c132827705d609e48d2817f1da22c348238789083a28d48478cb991aa213446f8b83a86221a2586ccbf19722c3451394311705525e03e806f083551fe28b8c1ca4a325e419e8b82a34b122c928868509ce1a846bb8d7524bd1226a3f848926a9435616582c915d54156021804103011c1e38385650af70f74a51448989121b8c192905503fe0cc42458b050be619cc2a786af234a51b426b857b18c233a2845c0cb04c5318666f90d50bfa181c630457b8a9e18542ee94972932098c029804b0136091c2bd81b9211552662d181e30acd525e2a786150bba44cc11f93410af606e42b6865b006e0e028d2c48b160a17cc339854f04ee51c4a4b94a90bf6185466f8ce921ab33942c88b91284a1f1c3c99087146941563718b9106762afa5b5cad706762e9a48bcadb06762eaa2bec24f137d12269aa86e3122e07fc19285f30ce6153c19886af091652aca3894970912193417d857d16d6186c30a9055047a3b4403a915702720314011949896d7177411f824700fa0de438f90d48afb4fcc2bdd3410afa159a244c6730be60c9419886e3122e07fca55949728e2122c582854f0912196413c94a90c3618542bd904d20aa2dac830d04721f2138a5b5c9170c3649dc5b550558ce617cca4b9003283241525b5c9170c2a186c8308fe50662122c11e8b6b1da214f428188fd00b6529400f80aaa0c32eac19e89a4891317cc33981ff295651c401b94970a9e1abc17d865b225a4a3c1c0837b234a122409c85dd00de01d430d86150af623f411e904d0a7a169c8304fe5974e0cf44d04b6b922e185430d94a1067a2e0c5d18fe516d552ae13b943305f552a601b81ff0d5e17741bc839d21ca529e02290ee922f245c1a0833d14e5245e48b833b127d52961ce94a3a67216ac2b2457ba68215ec82a5497a8e201941f19496a94324044bc825309ce3e0aa4cc8fd0739525e0d38566a8ff51fca4ac6e721565242a43c33d1309520e34185fd0b2215d48c0869ea8ff521c373833128fe5254331949729060f0ca4c85fd0b22421c3d6878d284a24f41a08a70a93f162c843549d8bce084aa4dc417083600dc847549795aa0d044cf549595b20d044d152ffa10e4bfca12547fa90e1b9ca4a86630916525ca41861906620f0c85a91f90c7a19fca3f949329332e8419e899ca92f2e9419e899ea92717f42c894732925520e47f833d13bd51fe17581ff28fa50cca3f823f048e521406180d7290551fe0df806503c251fc2b58023279d52565d4833d1345524ea12869f05962ba2a47d0912913159c800856ca90f1b9c1978331078609c4a4982fb28da174489f94872912097ca47867f0d2e4c0ca46833b15b251d45585493866204cc176844929232e3c19d8abca91f17f419893c5265619fca46833b137a2b642f3866305921644980548d8bfa2ea44ef8b810cc616442f384e70c46522e97f869ca9132b5419d8ba4a90f2b4c19d8ba0a6072da4631868726051126138867b0786122c30c947d290a122c2245485847e091c2d380c301ee520e13181e9054d112633d947f037e00942249001279e018c07b948185ae0a9a224c4490bea3f0aa3fc06103be03dc153547d834a407c11f947b848e51e60618262a8ef2e945d48ba1170251d63318fe4a607283c5b48c5f18c6316c16486630bfa16449815473a5fe421a804c1a32011135ea36813303fe1abc83480a7261e169c0ee82630196060426b8442a8e315b499c81a68aef1e7c2bb47d1868a14b43e850b38c3642caa37c33f266551b60ff835305f551aea199460a8d301bc04454678cc2512c8da91dea8cb16642f0910b0e5a1e4c9668213080218aaa30c27128c1518e33b933d04e20bd4a30d46101ae403c93582a4a8c309c496a81a900c2079407b82a4a8bf07e413781b328bb0adc10f945b8e6e1d2a970c63d25c151662c58622a8af07fc8245455849e4b7aa29c09d0885514606a810ea89f199ca2792ff2895513e2cc86c8a89b1a347fa847520de16e486d544b8b325092930c6810cbe1d7c3ae86f31fea498435946c98c061b22a12c6872849512601a80570066015416b82a0a4b34964151501b88de406aa23d2df0d020d9ca224b49a8662d22a22c5992887499c9a75441981a07b42d652df8bfe17849a7859925bd50e617f85e128721bdc183543f8bfe0c4412990e6a87b0c4412581f3226150ee16183331f1d50e60cd81f525f950de18286b30f9e11d419c868d21b6) (ReplayFast.packedGroup 6 0x1d4c30c83590f1a1b84350869709ce32f21cec66309160e74a39861906b20f0c370867f0d2e48dc5228253299548de91b89df04a6523291bc5910bfa1534354866304de4bfca128a25246e1f02a39d13f284251f4a3994cb0c221a54a6289df060252bca66c76306d952be30187370f261e9ca579086a98b09bc16494c4a99729149778ba0a8fb29c497789bca8e716442fe866328e651f418090872017402c3d954738d0616442fe94830d3e51cc4ef439d93e62d1c1ce835907862fd45f8c5fd0b224bfa1cecb4705922a0c301948317ea184434a92ff0b1616642c1858117e213b433d839ca98f087c39a8574a98b0c0c97654c18e6e1e4c10f8623295f06c48f252ed83f2093c97682dca8430ccc19a8a70a6a7184434a858299fb185ca4844918cc612424d1c6e30566268c1248cfd17f629341809353175133f62d382490dc64dec67e942106060cdc09894c106da277ca57875ea8430cb44f98b47062e508267eccfd1295392609894c0892f125c72454b5a5da436aa48c3ef2921268e37182b3296a252c4d18cfd99fa24f2a5ad4b50dc60acc19694c50606531c6878a4d175253261299352a98f04c4a608ba506065304756825313bd5316371832d13e62fdc18b82531da9530e12992ee99fb33f497788fea9830c0c19b82c9297f4ae48ef54bd87861692a5dc1b10b0552e622383eb0b7d0ff61fe8626a96f1e34a1254b5856604eaa56c01f295952ce1f0854088db11b41d054b188ca0fbc20d54af8ea246e2a56c023028152ae4a5830111fd47fe34391fea9530d041b64faf9da205fa7d1c0830be2084a2bec33b06d9104e7708e9502be397a159c2b3082615f26f5cdeb1cc605a477f437986f20fe224bc49709363e8a725c67101d60c4c7d74915933e093c48a4e499c92125472554a59de239840b48de8a9433a5c778815f1cc152667128e3902d2377a758cdb51b3205a46cf4e47828a3a5a6e5cdcb1c8e050c75850b98c0242e2a4ac2c9290706cca4154878b22188aa3eca4d0592277a209c6e3082651f4855913ea8fb104c371948706aa51f2a48c465088d521e20990ab04b63b5aa42c31711fd51f612d8a3328d70c5c76a50098cf64022a31c31105963d6aa20cb190596339a94ac25b243d341e32686e099fb267c12988fe89af343c67e858f1a0d11262cc8d0a8827104c17682e70dc60cbc13892950c3251041248243047e01d41e191f90c7a407c2249433027206fc06b81df054d1126099844909ad510694a861908260bb417386e3065e09c424583c323f218f476b85a725024dec153947d197d4a5620982e70dc6096c89f8ed688271b8c1978271242a44fc12d92948817102c20985dca52b122c371832f243e0a645968ce728823a547698e5f1dc20b2494a544186ae05f290ac35524294f7e22687930c4d4b4e2f092d29cff17842cc92cd0f1e188a2bec57d0dcd393e1f790b29c8b031c0454c618b82173c20a466da8d60be22bec2b30cda3914630857d04b6393c33b9303091651aa727c4890b4e43345828ee69c8b19b41598c610afa096c0ff8e7f05f134462fb92e298c334442be8e450cee3182722c48b26f2393c5828ed504a62cc4168848901d63912727ca3f1496273c527859901d60b2c5828e4f288239127f2c3e30b5934462be8d1104e219dc71fd3df05f134466888b05862e0c4c4e7457d85fa0c9471f824909120da43b0873f09162c142be4e3f85fa34462458b051fca518c5988cff1a2203ac0cd82cb1c7e0a32a31d4631fcb122c58289cf149e0b2c7f254778c06188aa31c25305a250c62448ed28cdb19b49aa86e6a01317d42b290090acd423600f908ca6070d4ca2b52f59d2a05246d2466d8cda0c94373525180921dfc22e466d856619b21cec5670ad60f5c1bb85f50739487e71681471d29469634284e70d41420e2c581970acd19b617e866c9fcb273c4f0826701d63ebe1448e3f86d6341639e875e8cdb33942448a3509162c1412983690ec21cfc2becb1b243e2e421f8c3f10afa292a244d0d5166a0b0c5d542b385661224371949489130cc4159933d0912122c3368d0514a23cdc0ff945705ee2cdc0d6819b06224de471f4f3795ba0cec5d6466d866219b48b78e7f8c8a3186254947e96d70c4479b491780ca140a336c48b0662518c5b5891685671224159866d18c132de06491348cdb0cbc198949109ae521c5c744d783fe186465f827105f6122c09983c323f218f433f86490d2e135c981947719ba52140d88ce30c0e32dc336858d21061e743cf87ad0f8e421ca258a4c997f410411f82471973078ca3c4cb79a0251d465b4c6185661b9a5c1c44d082d1e063c087a895af08fc11e861b22ad1ec6093810e89eb07ac13143f184a6092c56b437b9dde0d9476f42b3864a1b8c2458b050d721adc244833119d22dac15981ff0a7a1ec417d837b07e213d4a3f94970272008c1d08cb887e333a42458b0509ca2e0a1bdcce916d607fc198848b160a1ec417d9055026a0fc427a947f19722dac0ff833105f604d409986af091600dc1d0907f06f6135c32d869918c10fc609a848b03fe51fc1f88cb9882e105476891470b9e090a1f8c3e10742140c1f8805b226a106a3d8c48b09ca2dac198864d0cb209e43d890f91706138c023878928fe105c20a803121c92e0e7f290d505fa494434286a1161b)) (q (ReplayFast.packedGroup 6 0x1e167d681148aef15dc3c2555582125072aa9c23d03c245c2aa8d01f047d4c2e2cc930b2599553e19290490b9247f2aa6c1b30ae9552e2c88572aa931a043d255478cee0c948fb5545a7ee04fa3e5c66308fa1f2aaa1c5510b4a365a937c34b0c1a07e493755418bce17944fd448f8b32152c34086a70cc61f8c3f0910b0f1a123c3dc553f814e186c85985db048554f60538180a60b3fd423a930499db1664676553b8dde1b6aa9cc06f028154de320854f20820a8aa9ac6970cb51c9e0498726aa67182ca8c552b85961a04a955531806e00cc24b55238522196aa67c6ef0db947a60f9824b23d152fe01a8033055122be85388aea62f1d243c682b923ea03f498b54518246514299dc3b70d32184c99d5473868654c251cc317147117ee28b85fa9a0f341c17d47a38a9a18240d987a294730c6c51c51838cee1afa725c0a7047917ee2fd8c109afb14b46514b1daa4628dc1258ac295db0c6c1818bea8bf717ec1899473161d22b61818aec8bf7460c2fb86ab28e62b9416888ad1c9652fc3538681170a0cfca998b0f2a6a35f46bd8f9f299e0b943f0879920de17ec2ee83ef2a4e0d4c58e5535915a1bb2a99d47315ca0b4445686ed1f3151ce7259183286f17dc9985005a00a51ca725cbd9297e392c8c1463b8d4e18eaa0fd41f286d52fe4568ccc8f6f11f43db4e4d86060ccc09894be8f6f393435487510f6d54c6306906e963b183458e552f8bfe178c8cb552d8b324b3424a869ca46b0b2c91a552b86221ef2725c5b7161e22b437687598bee392a2ddc64504ca1b0c17e82dc8b6f0ce434086a7059609a417f85b709221d4c2dd463b8b6e18ec3dc87590b771f8498245b78b7616daa94c3170f79549e4bd8ccd0a5e3122a92c18102fa01d40564b1d8c162a4a4e3c9c7163a0c4451c49c7862a0c644e355198bde0c648cb551387c2141a969c4dd09b612141dd50e5a0ea05ea85bc6ad0c3242da726c7c1234922b68728cc70d8a22b42458b0f059603ac514825305a239349698f68a1cb146436288ad2a32332c5ec85f723f9392e33b86ba9a4f0bb42ee47b78c6e1eda692c69704bd0b8619b82e0915f0c648e648ad8a1a544c15986ef246e17dc3568663091622b44578cc7161e392c5ec8a290c6a330c2a795250c3207fc2ee90e5242a4de46638a2904a62c3c18980eb05960b445c28d251a4e533c3b08370aa4b331c58782cb1452094c12d82d11da5548e129824f1369544e2869512aa4304c474c551f85920ccc8fa87c92a3b1d941b5551b86b24e62a7cc32529f1544e15995132a3354546635517866e2732a8acb85298628a2595d3f71655544e15986ef091619b45ec5511829e368aa87c7450eb954361648b40a46f0acc286950c9c97198c6638b0f06060b2ca118269246e2acc3a187c9234a328ca82897b066e392aa86c517182119b619293550cee0c949f082710d860d5c2e4866caa17541450f52f3a5e647d2a84c301138918d616586348f2f50741f48796a5e71efc34392f2a4bf1aa4137868724be47d2a83c6110b011f2e342925f0f9551de1279476aa0b1a5ca78543b8bfa1644341943aaa0719cca80c5f30ad953f612794fca9ff0b2ca1154fd8c06189aa7dc037006a15b231ac3110c6953e61aa9456a9ef1a5c26c54f5867a0daa572c2cb15c953ce2c59204a9e318641ac86e0a3eb1a1c8fa4ef99b523bec2008ef8a9df1a6c78051cd8676473226ac0472272135407354ed83e6092c7d15015a74a0222236c41b08da10722d8c3050d4a0ccc13786930b62405435954eb88ca1502a74c13128e518de2dd863705b90bde17d82f704e20cbaa73c5f5083153961e986fca9c7186c2234e4f88ca393aa70c1ff06a60bdaa6fc3ed0b7d537630c86e0891f1a7424792cca9b7094c1b654d9808a011c2c44723836a1c8c38954878bfa521aa6bc33d25d5535616591a4a9a723ec1258910a9a3296412589c8a99f1a1c1338490a99719ec8d854c5867a1d9a975c31b06d515d62fe85910d0615d23b3d1a1214e4baa159c51905650e363bd87670719524e2c886830d3d52362c886c8a5d70c64975439d8c02188a159c39d056633a29bbc05b26ed522e82580f8a237008c012911a85670e741598ce48ab717ac2ad547da22e46d4a125237859648daa39c33323bd0e4e012839328e11f2e33187caa877522c84352d38b4e03ea8d2c663234948de134921ca2330e249664dcf80de04fa397c5990e5d373600d80f69a1f0d9c78047cb8d0a1f2a5fad2c50c4d2cce6e783ff1b992cae947813e95e3018c3cbc0610b591cbe2f3855d0f2e1dbc39787ad042229162dc86228c6b179c0cd859925a6157431a91188f1f4b343c7862085670e741598b90939b0c048dc825326a10ace1ce82b31347530c51a42b3873a0acc5f2439d85661b8c4d1839d065227345fd8d0f16660bfc16894411752508ca1d835915b12736522866306520b44a208af1139a18641ac83c30dc219fc34b923716562e8417f943a939b096c89f947d1eb6508c4e64af1865227cc5788b470622094c3438f5b2926096c5fa87a786b20f0a1cec39d1a1e29341298bfb03ea179c1808ba90666445c3aa84750e5a1d741088369032e0b043d38ad90c320d64370832d25c11e9e39b87a70366342c3088695295d0e761ce8a4597ee2e94524866305921a1c9779117227e) (q (ReplayFast.packedGroup 6 0xa74af395d0853b1f543c6892f2bc20a74ae8867d0cba190c63885270a46147c4b28c3b18ce55545b693d718e9286e8c58588925f57ac33b867d18f63f8433e892f143617fc63b492f8cfa0d1419f892e9fc319f47f095e914360d0c54e4a1baba217a4af086810cba286a7f0c67d1c9e2db419f8c3b2ba217a4af086810cba182c50dc31b232d0a768cf95eb2bea286cae8829d2bc219f4afb85e906363f82afbc5ff0c1657a47278c3cabeb0a7450d867d0a2631c250dc51905391f4e79284998a7a3cc214ed5e10cba57d419f86cb0fc21e34a128a1b266a1394362867b0cee19f4321863d2bee13643c486e70fa60a7424c55f7abc2574432e95f5067e286c99a84e70d020b24a228677197957d633b8b8eabe72f8caf8c349171d57be33e8b6cabdb0b2445753d78b1e50928cfd5d12bc2467c9eb95ed0cee338a9ebd3d72a9157b628c919ea6530d1419f8932a33f467c50dd5e10cf619dc33e8a1b1932322caa485ff26521f8aaf5c6770cfa3f0aaf4c5ff0c1a2a828cfc67d12ca57448cf87df0de6579e18d9128a33f467caf052438d02552492193108f330cfc3cc55e58bb610fc12355e38492090aaf0d5e10cfa146463c45778c8618f427144c98aee13224cdc58d1335578633b8ce6abbf16343dd55dd849e0c1419a90a92251507e346941eabb70acc37748af915e4682ae8c67d0cf6574463955d987ba079c2d65555a40a4c54aaa863aa647184c99154d78592535aaebc52712f95756164926106d5574628c95d0aba746e4180824b26a1574633b867b19a954b61ab86dc8d13164434453d78fc61f84885878d2a59321e2f08599190d499e9eb87be992f1a049339548990f188c73f87ad092a1e349884c37990e325c2c78c8e981330dc6044c8b993232742cc8c8aab9f1e34a128b74ab9b1b141594d018b221634680552d8d0254b2ae5c6170881572622095c787b60ef2ae2c345224a1b2aae1c07502814b662ff8253062e4b62ae0c2cb0cca1a7a85cc253217156fe28f87a58d161e92adec343201956ee34086c6ab7319e42b355b7849e07cca4e530d8d1a4c32390c487027d1c4637190f688671de421940098e221c84004526987c200dc02080c3027946768ba858f2339420e332873f0f1a49a484193e6ab6b0cf449355b38112022ca348e450036016c07a921eab63369c0a88e2e8e071c0c58d521d856643da6bfc2b30bf51c0e33182d10592099c90e82670cc60b24343873b0e861f248fa95910bf60acc6bf8d7b091a1c0a90ec31324394bde18892f6ab5f4fdc09c55ad811251a410282f8ab57006c02d80f4a36f07fc8db4dcd9b9a451a96dd00707364b6aad4c58b27cd568e18295a2857312ec15c55a789d247d2ad2c65f23ea1f04ad1c7510de6436c2da86b2aa87153caa155378cae54daa76c31729d90e4e2fa8392a8ab0d0ca2a406b82c601aa083c04d020d532e2a794caab431a5c36e52018bd64802813d02700ce010422146f9807a1be28bec66122f9567e02e8478ab3b01742d6559b8bd6163c90092cb22e956662c78cfeab2b54940618180aa9b38e40a88db4a1e3448c878954caaef170485d55078d2a541aab6c3e10a0555ae226841aaa3f145c57a5509831e070aa3ec5910b1e2c8295bc5f329f546f602f91bca4cb029c80950478d5a1a5c32d84e3208e049c871cfad02191ede3db90e2a4bf07e416e50b98bca42e23e5c51919d51ede137868705920ccc1a482b313460c0c3db87cb0cc649948a8925f0ea2445cab582dca4bf468c16486870e8e1f0415c91f501fa139492f8546a4cb0ccc1378ca925da4ada92fc69709b60f6496949a38692268c67247cba1c61f2c28c83490566198c2458ceb2212468c6568cdd24ca139c2a6925e8f971f2c871c5fb060613ac331951e8f6f198c3db47cb86920acc19982c90cc61a1c13786a9214a438c17e87cb29864bb451a91090f6e4ade5538aaf1c9a25c23e5cce519a244248d1854b195233642c787caa1c71afc33b82d11f320bfca84463b8d3255b21a4d5992aee4adc9aa82c90692565484b90e3269e1a1c1378cd919a228bc3309117060251f43a9863b0b161d2490282b9098632a2accc3490d0e5654837860b269e313aabbd5772b2a0d249a78ce2ab2f31c42748c66aaef0c14abb55958fca1d941a482c906060daaac9c377073d564633184eb23e9563e22c85e50c4d28062f28a00a33319e48a6839b0b16466425541038236040aac2c67d095612bc1cb9584ab1b12bc25984f9073d537e2f694deab17173c20e53e78cca4f9aac4c13113014b369669311070a139425553118cc24c42601c45508b2300aac3c3e1096556160798066ab070e1425955818bf6320aabfc2c9057155f626e957b8d324132abcc4ef0a8555de343865f283d55d62c887baaae711fc2779314aae30b241b552b785fa0d24164944d256d55be27585faaadb0edc271556b83f226caa0fc26f0692507aab4c6990c2a160aab3c6f71f45503e2a1940f0a89559634c84dcaac707cc1268fa2a4170b1490545b38b2206cc2d952fb8c2a4beaa96c6632a5955862c889888f1f16643c743cd8bfe0f32a5dc6110d2a52eaaafc1090a0d55762e088fd083a0f7c23b555b8baa17443578d250d2e4a3c93e52d584e20aa406b92d4aab3141c26f448f891e4d3a82dc1f520b5555e02e809b22e1) (ReplayFast.packedGroup 6 0x1bc692a8c5d1a561bb43784cfb99f63532695d2470dd234266cb8cff9b22153c2a88ce12b32342267dcd3d0ae2355a64fd37f03ca317432a864125660b5c03184af27b932562a8855526893236b0a946c96ef2ddc4d18c9e98bb15542a7926b19fe364467f8cfb248e360c69591bb26ce154464a85fd0a9e32342f082c118ba4a929b3c317143946ee2e1864123761b0c3738cfaa377195432084b305320b42695d2472376122c9b3849b1a554d9e14c9366a3771b9c2e193829b0b14cc3764cff8a9e33fc2a88d091b0a163c6704d85974e170c32082d119c2550c4d191bb17f135869ba8d5699f7491c2a78d971b0a35842ac8cfb19fd5856099813520fd2cc667f96151661588e0f5874eac43153c2a881ed07c616a2b0fcd171a7e082469d55ebabd61a7a9f7c68327dd096602b805304b134666b38d5d041234626b9cd650ae235cab0ec40f073d58662a8855309a20ef2b0bc4a52c354dd69ba8d3a9423170c7f985d30caa153c2a98641053212bcac684e50a7a106c7688a10a507153c2a8805f250557ee2fe93269b2b15442a995fa9b231544b0c4c5d84a62872508c5cb0ba6111c2a896171b223654690842b18ba284463286612875586e1f093dcac3333ecb0bc5990b1a343267dc54f0aa233ec681542f8a9e1554a174c859aae321469f56158336292aaa1c6e72a854e3606e938cac2746f4a5fc3e508ed421623f9084a3ef0a74a5f91f6ac233aa40a58db8ac17582c71e50ed87ca43b2b07c5130a1a31ea761cec31b720824772560d8bf63322b05c1511b7158262f791008e531ca43995607865e0bd2a03c5c1280d22662fd8898ac0b092c1298834a7a70f8c9e953c3aade1a827f3c5c127853f7e23284429c3f387c2168fde9c473f9c7f184291c45580e30b83ef0895580699f8506ab77182cadd55ff809a014428255e98c221a54a6c544387b60f9422052c3a16657a4932518b8cbe178c2ff868123164b0c1b0836326014b0e8c5865f0bc617fc340934f28861f8c1b392c2a317178c32f918b2201402e127900b29f94036189900cabfb0f6c94284d100460ee2afbcca90a3e331a86fc1f321bd516e346833f222543261a190c899371c0c64d53cb8086011c27148919126224401350618c9a4182832c465082d418e15989689d2312f42608e908eef011c9e546fd8c1e09bc19986930366181c3cd87a10ea21bd43a6912320ca418a1d6c9830a4e33a2111c2bf28b6088a183c339060d001e02486fd0eee1c1400383acaba31824ae855ef8c1a18b2a71c3ef29c52fd62f28603049a2fd47d155e987b20ef2303c68f0c0d4d2e2a88699076e184c31d865b0b123eb49a5526d87ee028c225474f8aa2153c2d4462d8e9e18b4318926c8c5b41bc316874ea38b0cdc8e255e18bc61acaaecc5890b060df4a1a55d1868e448c0d9910f043d573e13b820305f54b269d29146a193183486490a70eba18b4964548184b63b523d1c1f304961e8aa14c3950965417e376933e8c0f181c82f51d58d724754311428b8ce203ac145523181f24de4918537186ae1bb295dc6ed0d81424e19d9428a08301bc01346cf8c1a0d0c3674bd582fa01d40c04ab1853a00d401982a691d3119c9b847cb853a015c01a803300aa52023bec1a30cf741042c495d90b0519de12988e8898f0acc8d1429d97aa131c33d87cb053a19dc31e90932bd2314a263c67b0a325744af0867b1562139c23e8685257619dc67193110f7e1df44c2852b098e2e3a95dc67b0a3218f433b95e1053a1f2c33d92bb0bf657bc55895d10cba0acca9691a32b9e1edc5c755efabb63fe2ae7c4e717ba4c245e252bb8a1a19ea558d0930f962ac433d829d2bc219dc32e95db234633746719495171d424e28c867a95634aec558867b0f96578431e95cf155a2df484987b717a1573e3e5915115714aee33d829d05662f56af0867b0a1a17ea558d2bb2bc219ec3e5829d0cee18f4aed8ab122a22af2558cab11702424c3db8bd4a5771974af095d10b321f2c33d8677053a576cae78601264e18f495d8aa716f2424c3db8bceab9f18f47fc8a9122a230faad2c3052b4932862c787ba99170cdcab8467d8dde01a233dcca10cfa2f24af0867b2ba217a433e8305220231dcaf095d10faa1e3432e944b2bdd19ee33b867d16ea19f433b95cf154a5784ae8867b0cba1a1c64c8c8b0592178412786032601573e33b867d0c7a1f2c65094f12bc22dd45e68e4912d9513e18192b921b54c2634283a90c0e4c22853d1a1214e4322650cca10cfa31da650d5e12ba219dc33e865d0bc21664650944f28ee573c3d6544f99425784ae8867d289e2db2650c7cb0cfa18f48fc8a9c8f971f2c33e829d0cee3284afb95e12ba2197418d91290faa1e34a128b76abf70f741dd55f98316081a992c68326491f2e14e86770f9557deaf095d10b320a7467255f58c8618f427b810909b931562928c54abd745e488055e985663fe2aaac613076e18ec0b8844aaa671d94a7a54278d02509a82cd0592165509ea139310a613163c984429d853a54ca9c0c33f27025092a99c6772bc21a04ae8865d171e0cfc164944519c54f5e553852915210a7628c829ca33f17a434085ff0b32462c8948c8706c6511a8c5c5ff0d021f5c3ea87cf0f261e347fa86230d3e0d949a74fe1867e54ca497c0dd2a890a7633b867d18f6))))) (q (q (q (ReplayFast.packedGroup 6 0x35446a78d570a7606f46a0869b0a8233220dec84d0082154c2aa80371a9e253405e8d1700da009c06a8d2d2c2e354429d81bd0186192432a855103d2410c1eb8d4d19f6137c2608541196125360828d3b037a34f40c380c3109a585c6a8894d1aae353c1e981d3005a010401b85550aa62e6c68b806d004e033c06a8d2d02361be4158937d1a8121366ab8d4f07a6348c7688d17017a28f4426811d023e35049348d50909b041469d81bd1a7a061c6ab81d3005a00dc86581bd1a7a030c02085550aa601d49c680271a5a033c37c82b5109a351a51eced11aae04142a78551190a587c51e8625148104162e985c317562fcc0828ed108352ff66a08d570d362ff25f9cbf31a82355c5d596171aa21a6ca178bfd990a33825f9d35f26fe0a5c6a281531a452eae1ea83df27ba1c4c68b86550c8212bc5d1c94d1737052c69a4b2983da410a1ead61707aa348a579c43b20991e3e2a88b2916451c262f0878e874710842919526820b19542a785530c820e8c082839e8003352c0008d35166a1c4c6a78b9b07f62bcc6a687091aa52bce04685cb0ba615445794b9b8a9e154c1cf805f01152cd669a814b1a2d2bce223904c90d731242898c528eeb2ffc28d8c528e13058c05c93a30e121dfc29b93b28e27153c2a983df2c39117e87d90fe824734cc09184bd097e34ba091cd89098a34c2000c123011a352c2e585d31aa6348c1ea84471a9e02e42158551209a353469183d51a9e354c0a885371a2e500c624845f1a5a1314a598551209a40e46a68d230caa19049ee848b095e13bc000445f8086037443543d58a9e154c1ef839f081e0f52082c3e1095d03462d28c8480031544621854f1882034408b8553073e0fec62380010b1e1c2c3898d5701da0414b1082c51a8100066a7854f0aa21dd4000845f038a16a46424aeb8caa153c2a98641095e4f1a4dacd2307ab054468b41239aa6352c2e585d302464d64037804727921104579888a8247352cb0b854f0b8615442a98aeb089a0f7c1cf8123296241349f28d511a9a10b425e8c41188631142f085fd0f1e311a091d6170aa2048c8268b35085a3532091c3df27ba122c2a78553073e585c01c808d006e19242e585d30caa17542a8844b08ce011c3e684b709ba048c9a48067038a354468b8535005202d40aa8d45274e0a7c6a081210dfe0f546ab901718ba34fcb0f82411a7a08644da4b35989214d46a84aeb8ba6352cb0b808d0b96170c2a88447083641345798aeb189214d429b8d8c95e710ac2168d8695d7154c6a5854f0746170c2a88bff189a312c28d8c5325ca28140508c51189e094c3028e7e959b0f6cb0c4a85808247b2539c12b07ca1412525c0d520fd291e13e934893eb14442898c1a937f144c656494d8082291a435c5550aa600c482041bd83ba08ac0de484d845a4e82378c22d04b518962c7858d19c1028605086e718c913d631190772bc1095619e83331299028612a862506621bc432b854f0aa221ac539884d15620c945ee8bf313ea0cf419d894d150a26fc27a942f014113d62ea855114962cd427a930f1af235cc8268d709497172c2ea8acd048526fe4358a73109a0c9412a82c917f9213642682550c4a0cec4df484d90d6095431286f10cae292c4268af314ba56d2525c5550a9e06b44358aeb0baa195c312833105f60954378833d1736292c40e8901103658525cdc54f11aa29744cb4aeb84aa1bc42a78bf3149627d2539c2550c4a0cc437885d50cae153c2aa82f317e627d419d8a8514e606b45258af294e7172c2ea86570c8254dc151942f047d21ae312833304ab323427a8ba3191a50bc4f086250662172c2ea8b3504aa29cc123886b0a9e2e6c37886570c82357c0cd8aeb054e3b445238d1d029634e25d1c5511746153c5d58b9a991b15445d1854f173618943788c8d175635e41b28d6a991b189419885cb0baa317411f8a7304ab21a443586250662175432b825506820becb0a893e9757163c5d5462597221894632c54f0aa216946844b358aa21554582c1dd037d297652e80450b9617541a990ef14b9189631286e6959b3b4468c4a5d8cae3232426cab11099293e696815b1a3d02862ea85cb2266195432b85510aaa154c80f829f048208fc1ae80a102ee05d49264a47806615542a9807501ae009a51fc2e72b852876173832a937f26fc2a78acd0de215540d68a4b14b918965238b05147e0c9450e85cb0ba6153c2a885a519fe0b246c08adb1a062ff45278d0d19c217ac88b86910bfa094c3aa8d6b0f3e1e4c11685730c4a34841d28429089a11146324a478de24dbc67f8d78947f2cd464a854f147e154452386f10aaa06b46ae8b310b1a16946bc4c95966a153c3788555035a357459882531ace13d43788d911af113d694184f4966b0b0c59a4c5d8aa215540f081be960b1bc45828d6f0c821bc432b8c5d09112cd61648b34960b32545824c9f809e06a264ac6570c821bc462ec2a3285e4e12525c2c30336357250eca1d042e096a50eca1d1a7e15440d9824b148d28762a88555042e070c6b185510aaa085c0e186f11aca0b241258a4e94234d640259134868f1a44304834728bd1bc69238d090dce1bc464f8c5d192a491c2e585d50a9e0b4469582b3258e33fc6af8d6b07e209047688d1d041228fc5258a11143934ae2a785c30aa6190482b90f70745) (ReplayFast.packedGroup 6 0x105a42dc51b11011f4e33c829d0a3622cc0198037095a2534272885b10c21f4c424831f102d1f4e33c92430fa6220a430c031006e2204832888890b722cc3ea878d116e1a0498888b08c5b07e4af7430d861a18b2427c65f0cd62122408c819109a204a404c33f04a643aca3745f1806a00dc2fa856c8ad33fd439d43078bfe421a16ac24920d105060a088bb116e0b5432f91a10fb21d9418c830710c20b2419f836a860f015c02a82d7028222ec45b82d50cbe46843e78ff50d621b1402985ff04a651bc373826301263da442787cb148d0b5645d88b70cbe050401a803705aa20548cf918b1026162c2b485f50a2a202216ac80d102222141838b230cf2216c469819b053a21f40418055006200d402b82d5114236ea183c8c30282221414e865d10fa20442f892390d661f3c23a8873060e210a461c885053a191442d832f03fe003c006916f271e0be2442c8b71176197c4088885234122ee42d88ba910b22140a088b70d0200cc01b87d50f1a1a7434f84e5058212c432c8ab11145221642d88b7110a0502452c033006e11fc27784b0910b00dc01a858b28222212446c8450b32211a442c8cd1166462c45d485b9022213445b81411162233442d487d90fa050444288810fa71b1402a8053006600c401a803700ae016480384ad082e25342268465114a22343e9488590fa05040198031006a00dc02b80590aae22042568417129a14f423285ad11123d0c7f6487d910a21f44404885910a230c2ab88cd17350a1e1628267050d2e6e461855710fa0504362805300ae01642d684790dda100601880371bba3f642008fe890b7216c1a488730f96210c90092cb27cd1f2e13887ca96470a7433a884a95d70b2c77a488590fa33244428aeb0a1e238a461cb231736230a591cb23173719e44294b2390fa220c28788d315d719d442948bf867e0b241b4487d82821b1443e86e9117e2a1645b8035200e23364598599116122fe45b803500ae016480385ad1e8a00cc72b887d02821a0454288dd119a17a445f8847053a214a542c87d15d6214c14e88a115092bae8c58140950b015402b82d51f6922fe32f8285050657aa429c055006600dc02c885290fb01540198031006e016433a933f095a12cc20b847f0a7a1412275c2cb260105062758141117d214e25692cf09651fd6429841c828305043fa887d29e1292e1969448947b11fc259489f82c6056c73648979bee057c6f048579d760a1477341418c320154019803700b212b443e86d9112e015c02a82d7147a0564007887d0c321b640198037095a227c018800d09de1b8c29e84170282215c19583031496291c7734a4b806200dc77c8884948f0b24165883e947b00cc01b829d1562235e32c84b2913f21f48fc48978a0a11fc25986750ddd21f6019803710e318f432584b290af003c02a8159021e00cc018887110ae213a43ace9b244e3992437c521263d215e07f913c90a70fbc23b47f186025322275c8d709d621f23f6c0a728024c3a275c8d709d6003c006813e89d7235c2758897116e015402c91510a062abc3f687b70fe11fb602a800f022200cc018884f10e21fb427380ff1c4e36840a18e5a8fe300cc018885709ce3adc72981431bb513ae45b88d70fe213ac43b87b710c113ae46b87f11afe235c3f8805700b2142c27585ad0aae214a275c8d70fe2142c02a80590a66141c2758033006e214c2cc8e5109363f52429c8530f6e217643a884d10f5214e42e884d10cd1fc644f8055001e015c437835910a60b5c08682c929421fc2437c86f10a6227c02a80330062015c164833305ae372a46bc8690c320d540ff805500a6015c02c83c3203a08fc029805704c5228e42d8843058a22da450c86710960b144714869914221a447288a30e0521f643488a111ca1edc43e48a391ca21a43e589a304e221f2351d1790d45223646b852911192226451852911110e261c4855e929b00cc01b84ef0959213633992b68f1f011402085db0b9e091a3a7c7f70a5e222a391c3d72b251c6e099827928d91c4e06283d908764e541dd470d853a0b42385c26b053a4ed237cc6ab0d5e0caa34dc49f094e196a29fc4e5089a14fa1eac3d51f9e10a47e543d5885a10ac7e443d1ac1e4f6a0e3c2f3027d071601885550aa62a120dec5d30b8610720d5c5510aa64f8a0cec3e72c4504063918100830f010c5254105809e1d3a081c661233903be640858f18fd03b62a88b230f1e18942cc8b2681a7146465640cf81a6040a000c0011a9619542a785530c82347c08283e3278e03bcb119621019e0f5425740cf9a96000468f80ef020a0f8c3a78d411a7e07546a780bf1a46047401585530a9e4f1c24583e3073e010401b85d30b8615540f081e71a7a34ec6c5803d030e354420d806d004e033c076870b0e1a43040ce903905625864696418789ca2baa077c54f0aa604141f1839f278e010401b85d30b861554b0b8d51037a353c20d83d1018201b401380cf01aa03bc0788d2d218606ac08d81c503da07840f58d3b1a8234f469f802d0562061c05f86f8820b2eac08241bd8e262e8c68b41059aae041469d81d3005a010401b85510aaa353c1e9884d2c2e35440de8d3f190a2ff405f869b0e36502469680d520fe01b4b0f93451a7a291c0e3469b817e1decb0b8d510a7611841fd84032452345a0dec84d2c2e)) (q (ReplayFast.packedGroup 6 0x9d2432c6af236d0e8e36283a284ab0cfc12a48618b9e576242fc3ef11d1131e36284c690bb186caf248278cc2209a01ac3f70069216e18c960890a70a748e1484f853a46c2151c29d05450a9614e82a4909b0c2ca6d484b853a45f2424c66525e5211e14e9460908b0ccca3348438b9e5572397c6610e5d21062fe90d08e3f4f7438f483f8d324c8a41ed56f2b2d20ee35294de90730a7496a48358cc24c2a31ac6650c6920ce2f392fc906319948ff482f8cc2511a413c6812889208e330944a90430cfca26481f805e4eb240dc045271520666058000902f52ac182831911dd20567878f3102da37ea409c30f29d11d3e020804708861d3a408c04d008e010c028863d0c8619d4aac480d864a4d52403c4c11c411d3e3a788c0900b3a342148e8e8e9f1d3c4458803808e01047928df708523c72400c53b1e491ffe23291550886503447e47d3865a0cbc17582a7853a0a9a3e5c3a3130d1a6e095869b0e151ebe67386f78a363062364c4a50256544a09bc0dd02e604da2acc6af04e24cba297c05f252d10be053861b06a645fa20cc65f0cd231e2184c5290a5e25c2167c3cb07a63f3215bc12b093e1c2a154c52924850a163c687490d0e0b149f382b70b1652ea13ac3ed0c0210ba12cc0750f85050623983df09590296241813880b3099c16287b480af007c011813e80ab3c3c1b28ef480a7031494c4037853a09d415440358402029403f403388b211445df400f9bd23b1c10c8ed2801b00cc006800f149500ce3e5800c806307cc1858fa30dee448a008c5db08310036006828511be003c4738141107a00c495387d70f261b242c58035006e004446a941110d100461428141107a003c47392a70fae1e4c364859911c900360a0800d002220e2006c00d049e00ca008c0310cca00cc006800f0282004402b824f059620ec95387d50f1a524c41981bb104256a49a94033801a0504b028814801b00c4007814100aa014c02b826100b220ec46e800d059e219c161833b1eba0d5ca11887a801b016400781410ffe003402980a900ae09840188033006a38b46f38ee11d7205a41418e5f0f5e3b4a106c2831d7101664598031254e1f643b2831511460dc2018c00f0282212c40f8847107e0cec42788a30ece200a007c00f109a1ac40a0805500a6015c02c94490b5a098416c8031102e20444008803102a0b2c12785991ecd00c6426800f289200d40a0805300ae0984b02803111a22dac4244031801e015c02c884d0b5a0504029826128925814018805505b2518c4464031806200d479d8dc7041a3dca007c3090ab20a7400788530fa6050412c80330a1a209c40683350496574c097921e8fa72264464400f8ab2050412c8325001e00344118807049604fc3e947ab8b821aea2d4c1f92ba1156602b805505b21eac184884d0282004402c85590d6e16b4429850703764d4c45188052a62302444e455980aa050412c805705b221343588031006a00dc02c88130b52228c7da8ed31d76369c77582090ab22042409c057028200440dd87ab109a016430886950b5a160a402c033006e12b40a088a32a62209c44d8841222a20323e9c0330062449a3dac66f23f51eae1428141107a00cc018881b04b2092c306ce2d083f05446d244018366181a1eac3d51c32386c2138e1686130c2442688b08613050441788b70282014c02b82610612093c125881486131004426828500ae01642d6841f11be0c242c791a311b10c2601980310611107e2cc8f8c88032134142814100a600cc018805700b21b8c41e88d511ca237c13085ad049e1664184cdc702a23902142c4010f561a043e987e50eca0d0c142841f0612512440a82fd218d107e14287ab0c1a100440a952b0f6a211a142c7ab0c1a2134200828528aa107c42e88132a561ed4422441f88021eaca2a83430d021f4c3f287650c1a2134a7f88452892107c40947d3a8e610023d5c4010f56427443247ab8c1a213446884010fc61cb43d58879102e50f442487b5864a51223d5cce108021f943b287df0ea20d0c3da88492892205c20fc2fd29b50c26340840110ee211c184841e8c1b0a1446e8401049e1832316c1431d5d183614288e310321a0414288dd08021834a2a952b28e6234c42587e3053a1e4c01a803729f615ac2ef94588be3100c7bc4499853a403a20fc26924dd1006200841f02820a1441d88350bfe20042f88325093117c60a08401100220d42ff841f053a00cc01a900f0933208482d8822883f0a740a08033006a0bf4807882110460d2441c4401828220d40a0881f02820a1441d880102822134418866f0c6a20e2142c285080217c44598499083e2014127862c8be3197433486670be2226a20fc8b3093209340f984010bc617fc01880370c5a0d0c8d0831925ba546484c87d7089a19fc42f841f298118b620088b30bc617fc0188037213a1f8c3c98b830c4d126645982850bfe05044138821100219a4346833f2a31100628c82850a3621fa1a5c34b0c590a1624c88b30d621b1402a805300ae016414283fb08f21b9442986790b5a100428787ab19910a164408499116617fc35886c5006200d401b805700b2401c20b844d0dca214c2d6865d053a210c54282848f57166446242858bc600cc01a86211cae3d143d582850de6578224cc033006200dc28d87d3114a12b4430885b0932) (ReplayFast.packedGroup 6 0x3f2e3918377245d3b060e881d91d81215e01d8fca850701140ee80668503215c14082831d793f3e43e8f0e9f9b17240fe91ee9f9700e46f04c03980630166028cc8822f047408b8e609f9304b47dac1df05ad16862d0859d0b2a33da69ec0411a7902f66d280bd1db902e605c8fb4929f116422a894e817302f405c8d989f6b36c405a8df29ef306841534f6f8dce1b4c0be4f55913612cc0738d7c82b73aa46fd815b1ce13d3e73481691e493d261ac81809c0b06a41534ceda4ba496c7024c058b2233b2601cc050b32300a6e3c8811b8d3a3e0bd8e8f02fd3d1e0f181e9054d3d166f38e5f02d23b82315c3e90a0918a631585af0c5113d62f1865f09e91fd63fa84789e8744a433391069df3093c4dd4eeb8b82528a68cc253049e26ba545c29d1736408c2d549ad849e26b21cac561054e2a2c2d2839520012a2e30a83e294373c0c1b38ef48efb192caf4877d11350e56027839511810f8e32683e329b223041bb839514350806100914304812a1e5438d1915153ae605b8df29d6f16acaf480669d63006c0884eaf9102172c3704e8f8d5a04443698fac9d1b04b49df4e7f899e481a72dc5990b1a290a72bc23306b50dfe8c883b906fe12ca729d4f1015939461298a2a9c8315542e1865723de0a9a713c3631dcd1c261298a2b0b1a1c245214d6f818a35ba70ec9a9059226ea70dc0c908f1386609381109c2f05cc8504dd79bae356a68fcd1f163537761ed84d1024e14126edc4270755375e35585330d5a1ba26e5c6ad1b8f1aac3744dc5967e0d3c53c4dbd9b6a3a940a48efe839b0a7414a865a8397072c0e681d703923d520e6c1cb1e8e07347b341cb839607640ea8f4e9b770764a724da1ac1a31c22bdc6730be615ec8b04d97ac1a320a602cce108b211546024d9197260d3c5614d8b872a009a351c65f062a0b2c35191009b1305140a48d9a9b0f447c718489f82622f3a10cc87502c205746f040038432000a44bcd87113e225a6c3cde51cb205a47524d839b06100c1ff8dd69b073f4c2028dd89b03388c21584271c3918b63168dc89aff0b244044d7d8722009a047c1b30a560ea40474d798b4a0f7482694a29ae750ac103801f077135c61ca856a9adf0f7c23c4d6b851e40a26b3cdeb11bb055475848d982aa36e23a5c1471c7916f646c8864861b07d41864433853a548a15fc47f09e212c2111c0d72459023e047860f057e088c3a585bd086522ce02088dc832711fc45981930cb5062e0c581a69acb191432c84aa823f047c0908e2e879701d403d8242871b0f2c1c6845c9ac7008400d82069abf06540134d5d84ce1e5213dc01d04f5354e78984051b6135466f98ecb04323b726a6c5c30d75351e3628a0b9a8e28a2227c44f1415352e8b8955700ca11e26a3ca350a3e287a503c459140d350612685a891a3514c4684d3d8186019a697d28f1a5d34ee5ea813e9a3b25ec0988bd89a13342468e8ccc84f7006c13d4d39a12a063c99d4d33808a0784033428ba3b20a2a1d1c533074534c6947865b1a5f466c09f4d2d8c0618042fe8a949a5711ac23480669a43171c2e08041008e112a68fcb0f0a3e2c1a68ecd7d12f5346656184511525281e2288a068f2b1ed43ca855e978319341794baf80662f045f4403380662ed422a8bae9a1b029c9a64d099a12149c2908cae9a13261c28f89709a0717242e094a699ff00bc01680291b790e8e1d1852712bd32c69db93b9027d117e22f90fd1999325611b912f0bb9323614e8271064a38fa63fc31321cd319633a84aa98bb09cc0d440b1816202bc00e805d0375311616486b322f2524a620d00528dd302e82694f697ff075c37f4bfd8cb612ac1c2800085bf3fec8da82de97eb09e409982f497e7035c09c4bbf8cc64f0a2aec6610ede1e342ae869f032e0b0415142c5858a1a1c3504bab8d7e1b0432292248f5307cc5fa43fd863a3af2049c5ff03ea094c19c830101261c9c93887a907f92e8e03191c69737079c0f682a6951b561c257470589de33220c3cc1107f6146c0c34101867e44943cc409189ce0aa2004c25304962a32002c50d2c19000e0e480090e0a0244001800502012e0e1ab91d296d70c0c8914b2383c60a8a393c1f50bfe094c393949c95631b8c97285c10db12a160fc83050c06093c2f194c10eaa1f5c92f86312bc1297633a84b094970f9c23c4a4781ea00840d3494d8bea1abc2ee82050726009a474c029005a239e129820e91cb0f7c23948e3866a4bb23ddc7bb210241f246fc58d0ae5061e4fa8cca801b00340c348dd801a43b246cc00d14b9235600696148eef00343bb48d3801a5612468c00d204d2336006954689ab003426a48c9801a4022462c00d2035230e00693ec918300349f8413d801a04f245dc00d202d22de00691aa9167003480848b1801a44e2452c00d2275228e0068f48870300341c048a1801a426a44ec00d211d226e006909e9133003483f488d801a40ba445c00d2069009e006802680cf003403345f1911610142f8488b9b8a0ffc6e148899112146c1258abc9113146c51948859ede3db42148e0091071954ac1800091031ab4a9a487f848a1dca3c2c6550c961944321878490fb37ec0b38e7090f70d0c80648798d8a48da385c12b0e1521de13891f690e7196483048698cc24c22433c6872afd21062f08840856f194415b427588a2))) (q (q (ReplayFast.packedGroup 6 0x5fc0be80ad024e3ac2156c1bb055a24ac48287a911d9446e17693f50bb944562e185d3082940d61b28ed498bb31741524f01a06a3c0287fd21f0c3e16826bec89d1afa354280bc883201d317662e82a0993f0b9c19648b7865a22dc2ea82f6916f0cb419782712b9e0bdc42784a3202e172445b9163193d42fe356928f217e2caa073c6570caa039a713c8c1054925869a1817c92af4c844ab8ee292a7389c27e494f929e254c22889609b5336a46d283671b4d000e15880029d9704ac940400783963b2c87f8006a1f7019487d40bf80a20134281403f8c321b5430b9524807709cc153402f807e00ec7334029805e00a405f510787d216ac87dc0610a05423e1598c08922f04b448b92b29c4f1b8c7e14d899c4e105a6c3cd871b12544471450458b4a423a58fd0fb0d3503462a985d301a114c62d29045017616949908b1f0a6243fe30f8e5ea1fb1ab42a88695204643ee1499008a1df1f3443846a3849e1a8a7a9cf531fb1227e58f8991180a43bc7858e9b0a42227a877c33d066e3a245a1418793ea061a72ece5d1d96183430f90ed82a236c2875cd45029a34d2606c12d181a1412868c30306362f8a783ceed1e0e0d8477d4f539ea638ea80bc2a721a136766ce8e69243e187c80b458d9272163449b50d1ac0e0caa865d28f05ce5512863c6790a9e1294825856ca18703d49a4801b015a05ea860c4490a263012825c12b20964a3434d50bf86ae04e284fc06f2137035c09f508f9b6e112418d90819b52052c74c4db79b6e0554780507f8d8a05ec6fc507793221682832d3d9010d40e62d290390b41418643886e0a08338ec72e8153206940ee2d28e3b2073112418d90359daa187c77d4e3b9e02054c71d502f804a4e5c8465027a04e054c0aa8d9aa04f36a40a88e30a03b0d5c0c0501b88921ebc28d8c278b32164461345a18b4239721bed18f06f9405e71d8db702863a9a806d00d1c6d3f7630f82ad1fba24ea808c3db077d39a605d8e691db9403e2518416a01b3a840a18db09bf3225c4c88ea71e4e37e40358f2ea01304ac8b450058dc6091405788f520d6400644b8991163d3fb60938505268e2a327eec59112713f461e186192aa13e6e1618b669e2f26446ab4b1f9b6e052c753481f894610522d0c1471d4d0df635693532a0e0df42bf420d8b4239749908fd3023a083430f8f171e3e0ffc40f420d9db63b8c7708de7041a10b458f4f579e763b2c7a9c61f243d2c7e58f8afc9e374efc0c04ef99b6e054471d441f9cba4c84765861f083d3b2e72e81511b6d2176053885c9be73b841b28f0a90bb186c2218447008e0fd4450885d03720ef2494c25512520ce449f4379a7ea0de46f94ead84a63be2755c6792851380630c82429bff007403b9360934f094c4e582c913811c26129824f134d187630e87089b17362c8b14dfd9ee23ab40358e009be712042594915893a24541cf4b1fa8fa166458f4ddb9eca3aac0358dfe9aa3009c44d83828793049c28280652816069a003cdfd1cba3c9c6a88eed1e3637cc7928ced1d9600ac08e83c90ae2001a140cf171b6e3cbc78f84051bb509fe1408e2b1c5e09fc7184f4f824e4efa106ce2d041a3b4a792cf251be610b478d4d018c3e3b52500c5e30bce280267cc5e326323c52224cd01089233e278ac66b2bc137f601f803d007237f2789c1e328f6096a788c3e9217d3a2e8b083e91fd13676015802f005236722cdc53d10fd0b3e2cd82cf1fba0f147e84117822e389408c8e2e9cd33a2c7888f1b1e2636c47768e6906ea10140ea81192309254e4a789529d1700fc01d8e8a9de74ac48454e7d8b4e39f26e9c5991485370e1c28001275e464a068c3bd2b9502fe6e98dc2817b154406840bb817a02fc05d8db09d8f0f9425993b10fe9397e76b8ee102d6397a744c58d0b322e7a73ec24521ae1412739c2ef0cb5389e1f287f49ac3110c1ed8fa492073584b0f8a2a865301d422342df86520b7c48183651c4d240e194890285bf0ca477482df288248e47b54cf7878619e4a08856d11ea17048df49b79e1a187c783499b8be23d144aa499595ca332216fc253049e269c4db89bb13561a0c16f43c79bf20f1c7374991933626542c88990878f059c78642cf878e0b3a2cdc59b0b3e164c67b42af8c82220a156c2ad1f363a241588f56855b0abc73e82ad1ce50abe15782b51ea53b0615782b51d8d266e2cc899a91af191446b4ebf9e9e37ca2d0c5a51d82168477940e781ce226248ac55322351e2e060806d1ca649d2298d03b1fa614c472f861f1cdd14c601d8119122a1e2c298802f07fe4942687c0c100da49d40568f6f29e114c62988f14922b04649e6929d1d7d244e02e852f0b5a1a5430885890cf20dfa484c24f1212114448349039daa3b4c91c94408d47245448186a31225255e30f8d0f1fa519de127867692ab255c4aa8591123925661ff8fd8923b23c44ab8959123a179c3514fe98b5616940f395009fb33b7477683671df53e9630b844708860fd41de4e9d885a3e926f7cf151bde3c4c0358e9c9fab178c2cc8f4290eb0f0c30c9170843321d410c8de502ce396272ecfd51c6d08c6118825a9bab0ab472e4ced9baa33b279dce37028e3a8275cc6ad0da60b8c32d4dd5817e3ae26e9cdd50c3e374a0e8c1d103b23cea7eace2d0c3e38ea7e9ced30c3e3bca1bec37d0771) (ReplayFast.packedGroup 6 0xe3e0ec8dbb00921dec3ad845d1e0a0f5419e8e89071d0a064c88f271e5e39bc78f84c5050108763718cff09160a842d5852f0b4a078499c85c905ee08fc8ab821d2282397a1f1c5f112a1087673489090be23b1476b8de7043a241a150ccff0ad60a841c0ce691fa6397c1b289b685432644219429584661b8c19684f90162127c106829d21fa40442cd86ad163e47e4a65825b27fe3212119c0b1093e083414e90fd053e00fca28859b0d5a091496088f50dde39f4192813b200a18646428b1f0da60fe443a40b181620a5410682298c221a548c7829d06fe541c2c482a12496222a058c2950c221a548c7820d053a0f0c1bf80b10b1208a412d40b1852a083401f83c30c221a548c7859b053a0dfca83918d0b12168c11984fb0dc63adc19680cd06aa02c2119c2950d2a18448c7820d053a0dfc2c49507007e166c1e191dd2bd21ab437786b9064a15441ad81b9047208cc2ee83e30702106a1f1c551053a12cc32d83e327ee106e44b894f20190a56813829509f6106c9bd859b083648f472e441b841a0a54371832d04e2166c1538f11083621c48fc825b083e327c45b441b841a0a54371832d04e20a9c788829d055e166c356849d09463ae4368901f083e096c0ff8f12852b39f447a859b1cb900fe01f829506fb12946ce8416852b00fc14a918f07920df429e841686fb00fc14a918f07920914a5f8416852b00fc106829509f614f427c86e3204e404420b839b27fe25dc196827106ae0bdc82a8133026a4efc6be901d06fa0a5c7e4819486fb0a9c65c841e852b00fc10688f5229a0914a5f92c1053a1ab437785f7082e210c4bb841b07c20e441f985052566013409388c1202e0a9c3698cbf2a4900fe106829d0d5a00fc24f85610dc60a542a886950c2243f481194f12096097c14790d104b621a214ac2950ac21b8c106803f093e04ac9de84f901e2129414e9011247a16ac78885a52006013c0f094a30b8e17241c1837d25c253c4a6590d110d33af46d48ed51dce08241278e1c86fb0a4c196819506ae2f540134295841a00fc2b0812b277a1b8c27c859b06fa0a5414c92c7185a36dc224831b1e010df627c849f053a1ab42a8869526a6408c42794f1133606442fc8d7306f90a56434820d007e158409593bd0dc613e4252859b202230b414a92e1054653c4139825b038630d67ec8db70892187c18d85f11eda3dc473b842716950a5601f85610dc621a410684f90256127c9de8c2d0b360a743568295186a1b4c50093850cb530d60c08cb91b6e112418d8d011e0d30b607884a5053a1ab4a51899b0b921b4c7b790491a7521a62b086e3041a00fc24f812b277a12942cd829d0916139417e829f21fa0cb42b5901106ae370c124901b1e4e1dd43d7860108a213d46078c3510d230b26e1ccff1abf406c2194cf78f5e146c2c88c148ac300fc2b086a2940350bc825499b894a153c82594108d4704ac12292c10eee18aca83820d094a166c14e86ef1cfa3a2c9598fd9180636da2b0c20d053a00fc095862b0526127c2cd86ad1cfa15843698c850cb5158673e820d053a00fc095862b094a0a7c2b58cff0532091496087772a0e166c24593bd0866300c99044339e1a39a47e983651dc50a8615082a50ac2235a01fd0270d461b8c27c820d053a1ab4196827106ae0f0c82a8433052e48f42b1803f0da221c49258dc305da3ac201fc6a30dc60cb41ab843304be174417b8e8d249600fa2b1c3570ace35c42e482f71f9204cc09a8d5e88671a8c371832d06ae0f0c1068271053a13e42cd86ad054e3c4421985630c961b44438958d1b86008c176941702f9158e196835729e2096c20f44338d461b8c19683570786083413882a71e22415414e84f9055e13ec35681a5034610cc32586d110e23aac2b1911b1d1e42d469e88b7a282487a219c32d04e20a9c45b8433026a226a351c99b041a4b0437793550d45266e96092b32582083414e899b07d223d41bf86950c220f0c2c494f1272e13b401d499b8dde0abc10683250d7239f42cd829d0d5a266c36a86d316563d5a4cdc59b1cfa107a351d2b318b90836356820d025603d406c93630d361b4c168820d094a367420b8dff0dc6280427c8cf7093e129c09580f501b2408c00d9349205a13947ee858b0b56400c29785a5267202ac2e0955304321a8c4cd4fdd9bfe1b8c106812b01ea03642528d9d19ee127c2539023065e105c09580f5003600849a4902d09ca36dc822856b148e4d04a0c805d015608647ee899a9bff08349a4849f094e04ac07a80d9204618ac2528cf70036091405592c1148e504481690009b3b14f45394cf7841a129c0959349205a1ab467b86e302fa0cbc7b783592012096c168938499ef08349a4812b205a09140be83592185303609d8d8690c34d0443043f99bfe02aa1e4d19107364632106c20d079219d4371942d0bee091473e8c0d055e0c9c6c494bf093a0f848c8839b1d724ffc20f420d841a1b8c1e4c32f204d083681382af2582166c24586ad0dde39f460683270cea1ae410691dd07921b5436982e505c60b9c75c85dd094612049e083f91b3a0074a389202879339f42cd8379878623d420f420d848a166c73e80bb0dde1ae433a8327181a0abc24586ad06ae0f0c47a90111d620bb4175813506f242dc2ee80ad2a4a1b441e484a319ee0832758c357216a)) (q (ReplayFast.packedGroup 6 0xcbc196829d06ae341c81185db2b91039e03586e302fa0d5c10e406b800e185c35686ef0cea01ac09593bd0a0a05f4a2186d30b8e174c58f86c280d71bbc33a80070c2e1ab4035887f285a0fbc2fb88831fda3b1c2ee817b02fa127417282370da600a2035c6ef0cea3fb403540bf87de434a035c6ef0cea220c96080070c2e1ab40bd817d01461b4c1ab80ab07d223d42d693550be60c9c03580b189661df42b640ab9cfa3d5a035c17b014e010424e84a3118600a60bd80410146039c32d93fd0bb9001e01480b1017e43ec3b580070256019c8c783e907c201ac940940528a21b8c36280fb01ee0a7400d80ab112e083484780b9053e15aa035c007025600a4058876b0dc64a0407b8b2d1ede006c0354007800e0a847688119000f477400342a180521dac08c803fa26a021400d803e8233001c09393bf016200a43b586e31d620cb48134007823200a4058876b21f6098c37191350542001c03a9157015a05d448b9027055b0cb43e981ff1fa10a8601480b10ed644d43719107040308a41e1400782320a8484693c12a0e40441508119005202c43b5913521f6098c29e89170d8a0804371822910ea0704003420184021832150c119005202c43b591350dc608e60c08229993e409a106c2b312ba23cc4b6896b0c02197c9934119823200a4058876b0dc6083468780af216a08761968d86841b046444b802901621dac87d82630d8a487c100c2b304a623ca08cc02901621dac3718eb102f60cb46878d868007046400140b1805213f2008c5c9002101feb0d911480d7394c0bd402f87e601fa014c0291da202c409593bd005e01bc06b8139203a04fa017c0b10256127c9de84a700523b4401786ad0d8a08040bd820d0aa2463c34a90230a0a412c804828f0dc609c410e9007231a4f0400f8085228e01749018897102e08a40358fba84533f6430f8dfc843b02c409584a7093e083481193bd00523b440bd86ad0aa21a548048271231e1414371828f0402129401786c51c8a225c6f7881712b23b5412988f0841b02c409593bd00523b440bd802f0d8a0834140914d1bf101ae7df8eb500d6384a106c201016204ac9de80291da200bc04580891c8a091400d817b112e1b8c07a8233102e14bc7804201816204ac24f93bd094a129c0148ed1005e1ab436290fd040244541408b1f229a1b4c0c18df8840302c424f84a721fa04ac9de84a500523b440458089048a14bc00d807102f6225c37180f5065a0a7c17b94111e2e3ae2058c029005e02c427c8201041a087489a805d04721a541e18229052a480c8c69353205e4f0211cc20d0502453410e80b100520804a0186e3005e40ea10ec20d040202c427c8029005e087434a822904720a54901918d00ba48ec9e04295a00e21848584239843a0804014802f2a0e4f0400f8085228e492c7a9421d843a083410080b10dc600a4768802f0d8a0a048a68239228e006c3d88df885033c449e84239a29a40e210ec20101620abc37184fb00523b44017803f02fe3a3c011802100360d6433c93c1228e50ac81c420d840202c437184fb00523b4401784e528d20224722801f00364f0401f87b1043a541c114858b26b6225c106891c843b022c02e8e4528d23b442978897043a08cc40b8f00846709c4ad6421d92aa0b64106c95f08a23f62100c0b1055e1b8c014802f0d5a0cb419782710402083464f82ed043a102c830421d8d5a17042e786d1103d083610080b109f21b8c197829d06fe0cb413882af09f600a4768802f1d1e42d48ee825b041a1a543088589231a13b4803420d841a2e6c2d5420da29a225c83b4201816213e4371832f053a0dfc1968029005e51a404580891c8a42d402e801d037650ac489921f0b4233dc89f40b1805200bc1228085003e4f04122808b010a0fcc00d91351da200fc96090b12406541c960920323ba41fa01fce1902f500a6014802f8a7a49e2014c02912ee0df401786d30c9a192c106829d151a2a2c34a86d1007e4b1c72e403f854e407c789841e805f00a401f820d204e0a74356802f0a7a1b8c80b8271065900be157829d0d5a09149608843297e1b8420b8977202e0f841c8827304e21bbc73e83c9037e0d6c2fb913304022302014c02f007e02c410680f1094a127c2cd829d0d5a1a8c371802905360a3c811923d0ad617e4119869b0da21b4c10e95af05e908ce9638c84805302c4017803f041a127c01485510d2a213c10ec13b017342040a681551b4500a6058802f0d461b8c27c84a5007e0834014825b2006186405c86d325c2407c0f18fcd1e2502e612d861909f2400ca2880f1053a1ab4500899b0dc20a8c2fc80b9045a195cad7889680534044058802f0d461b8c01f9451041a129424f859b091600a478885a519fe4b84a65813b1cd242046de8775029a109c74f4029a02202c401786a30dc613e401f9451094a166c106821d0da64b8480f8c3500521b8c14e848b294606940d185c91fa241241c08817055a24241f1421da02202c401786a30dc600fca2884a5093e166c106829d09161ab44cd9385109e412c150835b017230d411c8d66817326446db402f8162127c106829d21fa4044252829f19fe0a6401f94510b36122c119853309f21b8c19682950da21b4c10e825b200642d42b5915901720b3c14094a5078e11240178ebf0a360e3c16382cd16ad) (q (ReplayFast.packedGroup 6 0xb62298d1a30a624eea2d0cd811c3e388a2b3caaf06ae159c80e459b9da205ea1bcc3791c7915c612280c90a89159e9dd90748ac7172c25182ac8ac311cc2a245579ce23cc40b48dfa8a631bc46b0450b87ca4a2a27fc201229e1f7227cc815132112762a284f92515117672d8a2a888b32543e240d987ca036221fc32f023110ce8e08118883f0cb408c43c987921b7220dcaaf2346327ca9286df00be3baa1fcc0c508e50f8e2a2818687ab151412243c98dbe193490443958bc64fa4af0438fa21e49221c6c2ef0d5a34ba1c0c40307fe36b21bfcf3318063ca21becdb908063ca21bcc1531e050d3609a8277004d00ce5438033049e3b5a019c033066a2a1a047c34d011d0dde252956c8653453407042f787d2441c2d581e727a10ba60a981471d31063e0c781ba859f0b3c7c642e594e6129420b42df949e34d216cc74b1d510b3e7a885711efd0ab62e0958a8473013c6be423786060c4c18b89c284535584664421d92a2146c4c2420d825618aa100c22d0fb9046650d8ee481cf36c40aa8efa81c7236478140e193223cca06dc4a7163d03665d1850481a3001cb0540bb87ca11e2055c24f0441029617b832c80f34094772406b855e403a01fc2910319001e035812b00f2083403c806b02564a04003807900d604ac11b876b007e03ec07b9405053a006c06d80d92046358405490b501cd01e60358d9d00d6001c24f84a7014a01e427c80bb0da602ac3568657163e0a8405c40bb80d6029403c86e309f2001c25384a5025600fc30b83c30dc2034405d82d90b4a45cc788832d29464b842e380f50882008cae340bb800e01ac052807905421b8c07380070c2e01ac05280790dc2193427c83c301a21b8c25282a10a6600fc253945108421b1485a8d0705ea581c12d80bb0b920a7c2b28530814b001c24f84a7025600fc30b80d7205a04ec8969433211a04e413888a100ea408cae3844480f31ab4003861700d604ac28294430ba6129c37785c71fe62c7c369803f048a4b043bb84430c5601e48c784a522c20a8444f4077909e4022035c03f00d604ec03b853d09fa01dc29e806b000e185c35682af014a21fc1f7942d0bee349a052c23900ef01ac01f813b00ee1dac01f806b21f6098c11b8917014a45ec1aa82ad215502960038077046e3f047e14077807e01ac00382a100ee1b8c114806b000e00fc03b80e100ea04e407180a50c2e04eca19908d0dc613e415083c30dc2571c31e9155088256342e385db27e60bcc1978a8b0ace3c4c14b841e81c3001c035803f00ee1b8c15082011ac101de3778e7d048a19d403b86950da60b7a055c6ad0cb6408c06840778c2e1ab4157928f286644b409c88a1065101ae03b80ab0a7a01aa058c50b130902ae03b80070c2e1ab4055807712a501e685a8617059e02a4369801f003a01e40dd944327561102055c2a101c101de01f80070c2e1ab410e86e30cea091496080ab07ca21fc28283ef285a17dc0268127055e17748d4841d07360e4490180b1064e01dcb0195c70786395c9a94077855e1f1403b81fd11823d52058c2e9040a080c7aa40ab843a1b8c73e92c1007e001c17280ab07d223d431585ad025a17cc15086750c2e4d5408c832706b600d41ca80b08157001c150821d0dc602aa172c007043a1b8c73e803f048a0f0c16fcd6111ea185c37086490c960f0c33a86ad10e22a343e68441270e171c2ed93af0f8a3f4483542cf8dc2192435690b5059e341a10ec007043a08e412d90b5065a0a846c3421d800e1bbc29e82a10232087216cd0b50c2e1ab41e18d071ac214bc167c5c90f89046685a88b68177185c356924b1f924d4c6b087c50152171c00f95c880d708dc377403f800e00fc03582370c2e1ab4377853d023101ae05d8d9d00d50b3676a81551b49053e76a8da5029e38b2035c0bb0a7a0f94003803f00d6185c35682af059a21fc28292c107de50b42fb804d025a10742ee93f707220e6c1768327027e23040108e04859b02ec11cc53d0ddd02ee003806b1e9e08e409580d7205a06845ea80bb27c204fa0d0c61702ea0d5c22383f7027d02ee003806b1e9e122c01f8617047204ac25284a7082e1bbc29984f90342011c81680d707861b840c08bd510ba571c326809d027e00941b98777038602ec0f293a71652158c80d8db68177096c20b8421059a16942ab9321228202ec2f8838d1db10b360f7829f034a406c4ab41a1882e40b406b861728a649b42218441027e01040ba80a70b8e176c450904900ce0f0c12d81a1274e4ce467f85a51abd08e6035800704720fbc1664239800e185c0358f4f0d5a0abc16685c707ea08e47f98675059e10fcae381810d2a432a167c00700d60b3411c86e325824acc73e803f088605d41bc42cd8c2e11042238175078643bc3704239800e01ac37784fb09f200fc7a784e5059a10fc11c42cd87ea176c2e3812f0c2e514c221804102ea029c03383c30dc218f4326864b2b1a4e4c16681a5054d0b3612d832f05e60b7a035c06b000e00fe76882a1019200fa150ced10c2e111c7e083f7011108361f2853d09fd01ae0358237041a14f427e42378dc613f2106c6ad000e185c03581199f86038620b897707de0f8438f8377088101ae03584fb0dc603849de817d06ae039e19680b881c3001c035853d0dc613ec07381110046038406f8d870c2e) (ReplayFast.packedGroup 6 0xccb0547978f2e01e21fcd1bd226a00cc765960a819b01547724033806605d40b88075019a13c437686ad0d2e4e64a7883c30dc21e2c9ce81a1015a172c1dd852f00ae0bac34d8e5c83430314a5f40cd806601d40ba86ed0d2e4e64a7891bd015900fe288850d180d00ce019812b205a3b2c14e829308fe00fc095902d1d96327c278829f053a4a1c2b185510a9e28447f48902807f18fc75786ec806700fc0d082af0ac64414221861d03420abc2b1863f08fe12cc01992931b8e128a019c1a108fe0abc2b1863f103e00fc06686ed29e21b84421803305ed06860d083db8d2e1bb20d0c3f90c3a00fc6e583db10ba4a3c0d086ec90bb174c2e5844687b70fe46e5817305ce1bb437786d50d72015c86585510caa138c1ed83ba87f30fe431fc4d303010fe61fc861d8d6e1bba1fcc03f0302010c08480dd099a1f74a0e813f00de397201fc03f055e158c1fc93c50dd9158e37686ef0d5a1a5c36a86b70d72432a1fcc47107ca32ec01f818109a6187431f86450ac61b841fc461da56200fc23f84710b8a480c1f28cbb089a12cc1c286ed0786183430e8ef8903f1abc8f948179b3e0544712403f87ca00fcb0947dd8d5e1f7201fc507237a1bb4377806117461adc35c96030766132c93d803f196e1fd201fd3dd279e00fc44047dd85d6235432d47b19b3205446ef477d9566143454e477b83964d040e8477787de318422040b3878e46a464880b28ed74e94042475b909e0cb2329c6530cae2c7a3a5cdc902a2390a36bcc530d47146461d4239a00e34cc9018195047118ae7e38fb306ca3e2a2e2c679255d01f606b84a5037a04fc58f807d0b8a10722fcc08500ba06a22d1cef106ce3bfa2b8cdf31de10ca661383288ad73b4429844039666100c2028fa087030e046a945679d2a3a9c30f8ea08ac33f4c77645319d4a052c6da44ffa68605ea24fc24f04a626c224eceff029a3a92174c49d05d20534714449d85d238c221fcea5028e38e2219d115163e17142eb8414883f035c99b8271027d106ea01902687f31adc37243d5855e500c94794972522405a1e3c3c71b46054471443c78296051c6cd42f7a1da38da172c51116990b3e87f8f3a81a317842f38a2a815f31740d74007800e034409580af281e13f212ccea91ce2057c7984183818a45ea057c00701a202bc9dd82cf03064e7c8e0933f0256185c7fc863d0d76171ca2185050a8a504cb084183859e02bc06884a5000e185c9dd93432346060c2d685310de20f94539846504b2504c800941103c6422a0c1c2cf015e034400386172346060c1f482f70a5e09642d1961083070b3c05780d1094a001c7fc86490c2e4eec9a1812b23461ab40c183e514e6119423585a304b20b948b194111a4234ac0d281e5087d0b962fc84452001096612c8bf2859f001c557825b000e02bc9dd835701a212947fc863d23460b3c1f4923d1fd2107a167c007015e4eec1ab80d10c2e4d0c8d1818307ca29cc23282cf2452127c9cf8327053e0b92194cc3318550b968528f331d861172167c7c3213605ea0c1c0af01a2001c7fc863d0c2e04ac2a285052886171c1f786bb07c502be00380d1015e13f4095940e815f03441678007268602bc0c182e50446468c2d6914d24ea0ca2172c007015e127473e41838ace427c0c142cf81a2129400391a3015e16b409593bd05ca127415686d90dbe0b3c27f914d0a8a4dec800902d238244b497081e311890b9673e80ae859f2abc12d4183955e4392057c0d1025602bc27e8007281d02be0c180af01a2088c16780af01a2001c8d182f7030649d4a2882e486533ccc0ad899085cb056c19442cf800e02bc2b8808a830702bc0688007155e41d49a1817b203a427a057c0d10306129400391a3059e0bdc156841705ca11bc36f914d28a202bc09d91c1217a106a057d14d267e468c80080af217a127a167c0d103065144253800723460f1c16790a5273e1aec2e086df238201e41fc9000878f0fa447a852f0ac10b3e00382cf0b82034436f818328a2129c252812b23460f8c1f283f908e6492c1e3843320010f1e1f1847300ba15ac523829f02310b3e0688183094e129400391a30e3e458c03c83f923465144800813b217a0b3c8e0841a859f13e41e3821c8307001c0c185c10dbe2abc8d183d5059e0bdc2fb914d193e106e6db82cd1d5a166472842cf800e2abc8d181830b821b7c1ab83d501a2035c09f801d038640440978331094e129431583e508e614bc925841b214a3ccc22e8253139a0b3c5ee441b8232468c9a1841b20363cca315c0072346151447a807887ab001c0c185c10dbe0d5c1ea85f7093f0cb407143d581a2001c9a1817b07f215140c391a3214a0a6e2d280788307034414d85cb000e129c24f86ad03060f541ab86d70c56196c6b5811887ab0344252800726862abc0c095250d460f520c1c29b0b96034424f84a70d5a060c36b874b0cb60a3c804418381a2129400391a3094e1c7c9a18aaf03061a8c03c429b800e2abc06884a523461b64326875b05a2492c95991d701e20a6c032804f25821dac20e85db032a22723b5c0070ac11d6e00386df0e970d5c315800702311c7e1f494a30b4918ae06880070c551a8e06283f9015a0fcc20e43f987ca0fe2315c4a70d760cb22f8c40f11c916b61f490028b473b443e1808681a3001c0688571226a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc9b28cbb1c3610841fd803280a747acb05402981ba48b200fc029030e00a400f8053001a1aac85285d709e219d425280db0d76133c34c85c10b8e11047f4837e8053007c029800d005201f425284a7082e10cc2678ed10b421ddc435407d87a200a699f875904d5007e01481870052014c00690a50f2e13c423f867509660e7c00f80892c1500a604c847f0b8a0034029802900f2480c03e85a48053026423f85c5001a00a402980bd02760b9c03c9203253652f402e91570c5620541d140bd801a0b6204cc00d00a60f44852933f0f2d014e014800d00a6061c05e83e50256141c25282b7005200340969433211a04ec99b91c1225a088c06b8027256a156415680750796026440a84f90cee3e32096c0bd07ca04ac28384a7094a00a40068053025a119cb0884110342159490281c5a1823cca0d0c71f1a664252096c3e5001a32ecb0840bd801a0b64059ccb72c1502662d29203256201f60f0909480a70f9435580530256141c99f80db0cea11c405d84cf0d7603147f3405387ca014c85283e5237a11e42fb82d9211a0e8465b8d8880a74cfc70d960a801b01f432485cb0dda1b8403e812d055e13c437680290a9e4704059800d017a00be324865527960abc27984f1005e03c444c80530ee6386c04c88a280a700041c281bd038a0b7c5669602805f1924193934901ea0d549ce82df0036014a006c6490caa15442a785d50aa60eec271800d017a068465d802f08e104b603e86ed0a9e04b49e282ce825b01f437680290166470400083850aa2153c2d285cb0ba60a0422294430a0e0184095812d1c8111162a782cfac2602f2140c5cb0ba609ac19383550502510c28381272282104a140c5510a9e1694b0982ce816715442a785a51e2d01f601486ed0d2e135423f80b30c3a01f2059c6ed00520a0426a85e90d5a1a5c06d84f301660b3c1e394bd1da219e422245e98d5a1a5c06d84f30ac618741e390e30a133b4444b4281805202cc28486ed09aa11fc34b86ad0c3a1bbc58f807d0d720f1c79d82810542253a140c6ad05021714308920300ba1daa26ac6ed0a120fa4014941d00c201342d586110d5a1a5c38591bd0c3a1bbc35c876b078e50cc9fb84d48a131bb434b86ad0a1211fc01480b30c3a2c7c03e82ce8a1302cc37686ad0d2e1c2c8de8e5d226a0b3a059c0b308fe00a42844445a1c60862059c0b30052584c1f28507024e46f4376861d0dde1ab434b93c50c2e1ae48658445112d02ce01485e90165132e265869a87471f2ca9383a312c517a623f85098dda1874356869711022c7c03e88d726ca0f1a059d61307ca141c5d1812b237a00a405886ab0bee1adc37686170d2e4f1486580b289ab22c403e44cb8c8a194a1a6c133069910260ee908887c717a47a140938bca024a0eac313244107460ea81d087c319e46b842b78c960ada1d5c603298108e633991d48043008426a40d586761e8a060cebb0412369a058c97b0162259203ec81f027501b6a9383a318a900ce79083ab1e3100a606a80c100fa00cc03680291da208e2014c0d50182129c25280290866061c355841f163d08e6269817a80db13c40648e1b081232ec11c806d010908e6253817b09a613449a4865307f2112c2e59206823b3b4c08e8e2c81ab01f406091bd01a90306014803305b100a6377807d00661aac35c86b7047200a437686970a121adc35c86ab1da20abc376869708fe12cc25193cb02fe1b541ab93a5064e40541c888c0805301f4019802901aa2cb4060817a805308e435b86b90d5601f401986ed0d2e53c41f092290f160fbcae5932b0c2e1344265802887c300cc11c817b02125074167423980fa00cc1f28cbb1c3608e41f2955f00fa00cc2cd40d58256501203ec3e1030e01f406a83e30e96129425384f10d56107c58f86991fd201e23a5c74b0ddd1d6e2e586d1163d1d2e35c86ab094e0f6c284d0c7017a2c7a1f1c3e10a1203541f1807d0baf04aca0e807887c701f4095941d01aa0f6c64283e2883f19046a643e38d561c2a1f0c0d500fa04ac20b83e1094a141a06ac07d00660f8c05d8471009603140bd84d301aa13444518b2d094e2c7c1fcc5cd0bae112a1f1c07d07f212941f186ef09160fec25b841f034210ec21080a722823dec1d58f7e883f0fe4019807d07c612940de847f02f6134c3ad934887f301f41f293fa87c70f9435593fb094e129499f81bd07b62c7a11cc23908761bb434b939902ee4e7211cc17b09a2580c376407d878e00ce03e8ed100fa00cc03a8041108604ac06b9287205a3b2c253841f027e0a7c23f84f105da0c942ac87dd099e21a406281a1087a10dc95480a7200e08e48a090c11f1901f61fc803300fa0f8c99f946887c701f4037929307f213cc3a583e301ae40b409f8cb70d5e110c42e8e7e87c71d2c03e83f909e200cc4308e1b07c5218601983f908fe17141f795550b4a32dc03c474b87f213c403e8cbb00662184268829b8b4221aa03ec3f9006601f43558675267e429435d85c10b86171c3a5844b05351d2e23f84cf0e462c7c259429b806601f41fc86750d76170c852933f0d5611c43a58b1f0d320a6a3a5c3f909e200cc03e90a5267e19d423f84b3073e1aec2e0874b00ae0b9c833914090ff197caf04869882e061a03ec3f91086129c23f88610086134c3ee807d030d218664f81809087) (ReplayFast.packedGroup 6 0x7442ff8a39069e0d4ca2b818703ba1b1c3f0878d25b60f346778b95104633220eec35303fe117c83483ef261e42cc0ee908a869f1e8c665431f863e32cc5848a21287e2dea18fc9c70b5a0d3c663818709f2332c2ff85e3063e1b1c39c87a4863f17fc22f8d1f1a8e0c7c1f790690fae42cc12493de869f271c6638ccb0f961b3468f8ab3069e2e122b4d4ed0e5247a20ead46f0ad20752439c7b30eca21321f6c24b006103561f680d490d7328c66295751891195e324865690d344a435985ef1455218612788438b2213d241ac17f2686207e76883c683a307440038cc690031bbc9dd46e596820cec53d45e98e3603d20e8c5e909fa074412286ed267e022cb0845e983a2091427e86ed267e49fc06c85e883a31b9479882450dca4b040e882631dc900463e6801080ef1abc03b47f586560ba23bbc24f18fd0f363ef86f30eed0d3e1a7866b07991f2e2ff92128d9b1b343ef86f3198e1e9678a8b0e8d9b1e946c886cc8f472acc8648a288f2f50fc5c24777a252330a2f4cc112c164a1c6c141439c5e369c0a18e9683a3282c12985e8839f3c6c0bf4097a09e025a096c1d1025a3cfc0e78f668ee73a640af8e6282bb0574785474b897e12f4733463f8c7e3a6c0b58e5883af14d4770412d83ae04b2094c1290b4e0dea38fc2cb058624ea32bc6410cae19545fe46f180ca018437843619dfa3c241b08eee8e0b214ca568e268de322349d54653895a0f7c8e8437b86f63c2231fc15f02ca39921b1c3631dee40d4773462da6860ba2315c89b2392009a30ed03727a917a6afb8cf2863f0c7c66545d78fc21e343f1910b0b32212c32c92cc8bab166442545d393f6281c51b45ad8812332205bc0c90b5a504a001c0b71dbe37d47778e6b00063b322d6d1a925410576752815d1cd9168e32584aa8aa7154c7854587819249fa2b2c05f2b39158e2748834816f3b7c05b8df48aa714d4784453b8b92090227cc68b0d1a2dea279cc0f0126287a26ac5a31dc1116e22d84d4888b111477f436389e60d8c1b08ed289e73ba41b38ed689c73cb429d8f2889ab2004795425784ae3cc222dc5350a6e3c8a222c5351df910ce77e853b1df5059e6fb81671cd908a6289822880e73b44044941300e6111a208d54d226a10fa080c2c9020110265ec89a317090f565c889a317c90dfe6708bf913462e9a16fc2731ef10b3e1a1912528e50aae2888c16845f000420283ff1a3508a667395f319d5089e16482cb15c1078e2938980833b01040238442827b0d1478540e19302149462740db97be2ae48918b8a81870604173817a814b0cfc59f4099866a497a019c2c3020100be84e8ab8801b003401985510a9e00041c2802f0b5a44547228d5707020ca2017c03300020e142a785c30aa200341f280cb033a4d5c04c9109278a096c11687f52a0a500c0178f16813300341f2845b006602642d386ed2c0102663758d5880d704ec1e34033814a1a5c006825b29ba00cc0068e4500d61aac04c80a50d2e036c33a80c30ac60f1a061d5770d7500ce03586ab0132029434b80db0cea003401985f7045e0f5496483c6814b0034035809900660bf4376933f255a3914382960b094a360c5a789fb1afe309204cc22d001901ae00683d109e613c40358d3d03c60104061813d00660dfc006806b01c2096c11380a480d7038403586ef001a02640198443076e16b47998443076e2054956822881c301ac3779109001a026492b806b07a21bbc00680990066102422184d1076e16b407082019c8a58420d0c3b3004d02660358033001a0b3c155809880d7003403581a104024e448ac80a4834301ac37781a105be1026173902b21760d7216fd5a1102a0e8c79841a1830e01ac00683d10dde13cc2789611018e1e4412d8283065e07acab4829d03420382035c00d07a213cc278803300d601040618d3d027a078c16f837fa8061f4c252886885bf003403593910de20292035c03307a21bbc00682df280601ac1bf829d2c16356c95684a5163e360c26785a118010dfe279902d2c1501aea01847f00d60a7464f863f103e0cb2035c4f30df20cac8168a1d05d618fc03542df82fe0b3e006832d06a6096a117c61904b508b62d391bd21ae141a115c5a918b5089621584271be10716940817c806700341f2935708b60fbc01985f7038a4f142d386ed07ca58020e2c6ab04b602c6112822f0bb900ce167800d07ca4d5c11693c50dd600cc22d80cb016210ec11585ad0b4e071428340b187ca4d5c9e286eb08b60fbc16f80b10b5a453427c8f3281630f949ab93c50dd63f3c058422b8d3242542c3822b04c10b7e1db861308950b3e00683e526ae08b401981810557029c12d422d801a08b437586d304b647e4196422d801a0f949ab80cb0812425422d83d10b5a07168a681c481c345342ab80e0806700341f2845b26ae1334269812709a200cc35581d90cb63eb411688728503096c1189012845b0fbc268822c83b319d42834033801a049c1f2935703b24f1437582810a0e00cc9559610850300341f2935709a2116c1f7822da4ca096a0ecc4d1001a0f9422d935707de096c116901283a7058c6f641cb8c5a390a05dc0c5017506862698d5b21c504b60e981d903960aac79a40bd87de572a04cd105088501f66aa8d3702ca352200fc24f0b51003600f800d1ab100ce6ee84f10916)) (q (ReplayFast.packedGroup 6 0xc6c37b8b3f03f60ae628d8bb683f70b2432f95e10faa1f643c6876529262f741e1833106d21d9c12789aa81570c3c15c84a31c9e119467e81fb1956197c65480ab0f6e1f2c54d41fb894633f404684651c9e0ae418781fb0cbe06d45c580ab811a1b1400395e10fae1cdc0558a632bb6151a055c1f9066a02aa0fdc30f19c207ec28c8333154607e4301824f2222448a251cfc305730e4415c870129e219fc1ac83c3061e1bdc0da851b0cbe2d4c5aa85752bc10e4630b86ad08ca33f442f9155033a028c9ec838507221f340008695078605d42a084a3094a23043fa42b985721c0628d8c0e85731bdc28d81b50572297a0dac33303690ae619a81b51699072615c8be5057200f40e881c90a322dda0e4c1c91c9e0c3628d8c1c8393072455f42b9807a074415c8bdf061a393c1a5c51b182d0c36654868b061e0c34318926f15710c36187941f17150ae601e81d1061a0ae41a58519178d0d2e34587011b8a41c43ef86f306960c6caf0434b8cd229dc86489e685730c341a582b90e03393c7e146ff8a3614645d8430d861a2f3c37287df0de60c6c2d846e58d160294838430d861e0d2c345833906190d2e187834b0f9e20845bc434b8bc60c3c1a592d70a36393c60746cd8a322f222d8d1290a362f6c8ae8bb28aeb1f5c3cf84238bfa16442ba857303620e943f642b9861e178c1a592d70f9e3fd42ff868b067241ba0e4cce52bba146c66b915d183906d632f81c88243440458b403d8dca00f45f18ce3036a0d641e1812119822e04a618a2482430ae4673830319ba55d43cd87a10ea21d345c7826f0666048215ccc6316d2530c50741b5957a0c0c67387cb171d04868ef8867025e03f40be403d8dca06d45e78ca90bc60c3c0908359078632ac32f91010fae1f543cf878d0846180465385910aea509401e85b082430c3c3668d2d057232ac37f88291056048455546ff8bc644043eb8793049e521c65346cd8c221a540ee8aa68b632154090442398861e8c5ae42b99a5a311c5478861188506d637281b517be0c6c211835907862f7415c83a917c22cfc2c882c9249d108e2f1831b17c229e459f91010676093c164911c8573178c5e18b3b0cbe31120dac1d10dca0ae455791a3074e313c5c581b519b10ae62118ce10d0a197c5c595a3059256942d8826f06661d1c15c44bb8dfa2e2a211c30f000e108c32f95e10fae1f543cf874909760d641e186cd2aea1e5c5c446cd861e197caf087d50f1a199e62687a316bd12ee187865f2bc21f5c3c985e30976199c187865f2bc21f643b287d70f3e55d455b8335049e0db2333ca91189a1644a3b44bb861e197caf087cf08ea1f543a486850d4a184434a83c3066218dc25d826f0d9a1ee225dc1dd14cd108e362842306b253c41e1863d0c962e346288cdb0cce576c6698c7922ca1eba211c42318a2115e66d8abb0dfa2e32211c6110d2a077455d43a7800e150a0e4c26f039107ee28c8b72839312ecad241b58dfa2ae2090c54d0d4a178c32f85910d06578427a87d70faa1e7c3c9878d0aea15cc31094930d3a07241d384570846048438085bf0dfe1c940fc81fb0f6e06d2333c6672bbe568c3cd48c39f723edc25f8e828dcb1b946578bcf19560d245bc46e58dca22de1ea8ce88dcb1b945f195f119cd1b963728bdf0bc6228c3ef86f3063644045f048a3a0fa2ef2372c339061e1a2c1868ce1189e197c3059519145d0c362f185ff232e0c3432f8a308b7b162c2cc84f9a29a335a275c60b0a524cb225dc5b12b4612ec3a3886683bb0cd454241d183ba16f4372835703a213ac99583c30c9613e483490b50b4e4efca9e44f9999217ec58e825b116e0c948248bf5267a172410284f91906320454f8a1516de1e9619d85b289f32c74a1688a309f21e94aa086230f5a1e746628b850fb62aca45bccc90bf60b445728f651eba230c45b8a9f06762dba461cb7b06762aa245bcf63097e12f473a8f5f26861f3452e488b8cca2fc2275c88b199207742de86e506ae4f846518cc7198a1a142c884ea91472b0c6788c23172628dc19d88998c1215a2445c1dd0dca0d5c1e1486b96de4cfc5a746e583ba16f44358cc90c2e222c356889917d22f745a086e506b2546c053864913da2fc43308be72a7a05fc2f9892e8dcb16445a0950d0dca29ec44fd0e10c62520a44cccc72a2a3322435c88b1992331c662886b0bfa16443ce87ad210e28a2446c7ad28ed222e0ee888d06b2222c664488d87860772445c88b17b2331c5c287cb156513ae6638c4914522c3c30085e704a61994275488b86062f62441c3030f9709bc16488e2850b099c1424797866616c413786cdab4a12ec43345bd998e332c3cb8cc903ba16f41ab88010d991e96664858b0b2230144638d8a8d9b178c32f8a390d991e8e2c894248f2f07742de83572a750c7e2fa831e8e530b0c84945bd999607742de835915da331c4008cc92a76178c32f86cd8d661f5c3cf886a8b7b2bb45ec8cc71992197c2f186b30f9e11d42de46c78eaa18441d542bb83620aea2decab322462e1227cc6030bfa2b020eec1dd1999120624091c8863f0e6c33c947083bb16b40ee831f064a0a7427c86ed228913e62d6831f03ba0c9498183cd963a096c1198a29062e36fc0418c10863f0c7c663434f87de16f218fcb0f0f2e28a20eec3d11946331c34585ad063e) (ReplayFast.packedGroup 6 0x42e4411858b0dca1b3a1f1c2fd19b60acc63c86f725b612ac66983850c4a0f8a27ac031061a02ac19790aa81570744018830d06ae0f0c0558aa71956329c32f8b79292a32a2191c65f19521644afd40ab86ae0f0c05583c90266096c1918ab919c228bc5c584018cbe57b2191c00722823e1c7c584bf097a39e47bf811100c60efa055c77506ae0f0c36280ab157233646708a2f0566092c42d860f0a9a07cc63b87d710761cb43cf8c17064632840cb900719a102ae1ab831b0eea0f0c3628601228202ac20084f50b1616642c88ccf229a0acc63a440186ae0f0c55d8cdb14622e342008735086102ae8a08601063602ac32f95e109ea1f5c2c8872d182a28b4ab18ab681572aec60c8a31063602aa3bac35707862a446288c4d0cbe2d7ca4a8c4e8dcb453466746cf983255d460a4431867618248f4442586764482186c6e700620c346298cad086209c4212871b06a651b409a8a330d9e33ac45e8ce320fa1f8c3c983070b16232466a859919cd1b3e5198ceb183602240418b8f067e3742212cceb195a1a2c8798c53157a1b3c3f18ceb157a0d0c305903d157a338c12787930e6e28cc12d81f321be179c6b685bf084a53f22dec25b1eed10c667590f3195a314c2de835303fe2c641898b8f19d60cfc2188ce28b7b2c646758c530c1612ee55e8b8f19d61ddc671430d89760c342de851918f916f651a86a30faa1e345c88ce90cbe50942de8ce48d47216c67444bb80621b9c3ba84bb0d4614646338a130a52432454e83531f8e0cfc5b644bb8f421b943ef86f30976287c42d8caa89771e8418d86e50fbe1bcc3f187930c1612ec224d1290bc64404518844919a51b9630586e48f4328145af87a10fbe1bcc42d8c508f430cfc9998c4e8eeb1dd43d0851b13f2216c3d747a18c161f3c7fa86e5a0fa1b923cbd07d2b7632aa3a6c2cb26d51b969868b788db30cfc5bc461f8cd61f843ef878d0de64684434851b0a32287c51889f914261a2c97395c0886341f43f087490fc61de4345860b21ce444c12481b10e1e08f466e808d0f760ea430f843089f3162c27c434b86964a9c28d8af489d7185412144bb99c228bc6718ce5189e1a1432f85ef09d50fb69a4902d00b6549201ec05b039d00c60e8803d01aa00c41cb86e3155e185c36c863d0e22468c5ee86df06620fb45db89ef14fe22645a243ed8bfa27ac53c8bb30ad22cfa1cbc031072e2f5c4f48bd117a60c5c25d439780622f940188be117be27ac18b82530dca1f943b288bf167d00c60e880d5007a0e5c3718aaf2346185c36c863d0e221b7c19880310e9a1c9455c8b8b07da28ba3a6cc1713f22d3454485b3182900c660c8ce1171a2aec5188ead00611876193907a872f074401e80d5072e33841eac9a317150e5e1cb848b07aa17dc1f784651a2252c4768861d1fbd1c9e185905a872f0e5c63c89a316d9072663e868b03911c968a0870184b63b9237ed60b266e58421cbc3d50d5617dc8ae8d1129620e141cb80011da23f7ca4885d11f950f5637e89a307aa0ce49a787e50eca21344ec46fd983233a4080c0931461035601e81d101aa04045ef80070dc6150a080c0d517ca035437e8101179e2ef45e4852919c2198c27393351689040606a8be501aa00f437e8bcf177a14a45e48be109ce0aa45ed935505fa040459f46fd81aa2f7c01e80d5177a2f945e78be111461f8c37e8bb3285a1bfe17e89eb1afe2cfa37ec793217227aa25dcd7f16790dfe4f18b3906fe202222bd0830fc10dfe1648b3881ab00f40e8837f0dc62abc06a84570dfa1b8c8d18ab9195212ec66c46fd88ae1bfc61e44578dc6468c55787010dfa1c943db845719551c965c68b8928ea2de237eca9d18ce2db437e8c748e0330ec37fcc510f6e2d7a06ac6e323462abc35492e5267e177c2a1800701aa313a316c1f503f226e206acab9145e305c66c80d51715135ea3f8c7c84d327fc1a489d2839331e45808303067209a4982875d0391024658b809116210a2e5188cd30a96066c145437f89ae0dfc67085b186922e2a26bc4d7116d15d658d8a350c6a335a279d1812925135e01e84d70bfe287c2798303067207d412985e70e4e17dc43992f10c4e02041f5956a89af135c83e87e50eca0ce44268a3109ff0d244ec44d78bfe281418581f5067249cc426446b8d021a345bf44698a2e305a224d49f22990e46439908683930ce4165836a815711443d4403d807a02ac5f1403d815600f40e881c90d8a0e445578449056631ea224caaf06b20f0c72780a7089211ac234853d09ad1126a78864b0c7a0d641e180a7088635843e684aa872307440e480ab07220c0c27f85750b622e3a1c8c1c9015600f40e883912842338c0038449060618b4235846909ae48a41968ef702ea420226bc6170f86021c26b8057275204fc06b86528c5b072405586ff03a111261c895e90dfe18b421d92292a0e112489f832d059918b619687010c5a05ea380c587227e096c16646ff99c6001c2a045b18f6e2b64670801f1a1515d664e8aa516ea324c8788c9889ff131c64e8aa516ea1f2c64c44d789fe0f1a251c05702f5112690b88ba839302ac0e442b991fa105c3e6915483f7112426b41c999ce57c467540ab83a200f40e480ab03f60e4436641fb81561bfc05581fb06b253c41e1867f17ba0c6c5f082b908464c6c2d841fb8156))) (q (q (ReplayFast.packedGroup 6 0xd2e5808c67187631e463985290f2e1f8439f805916d905e64e28a31140a284c50f86710d02139c165852923c61e5a08ecce1162a32a434080c189ce499c7fd403d806202ac224803d01820474094c2d1084a0d4c8b78645095251a4813856106c50476055803d03a2112401882b301820d2c1a9916f0c8a196425486c328d231f42e38d03204e0d34816933721d20e0c02d88e50a810306a70825b0696127416886e509724f5c1278ed2807b03040188449082a07fc1a9803d02f21c0c768940328d232dc89a84eb07f633b402d92530a5e40b47699321023a04a2381c0310892030420a803d02f21c0c9d3856109723b4a381c60d219e18ae25c95b082f30d4c38d862b1da205e49a481110b4e487a315c3c70ac2122201ec0310892030420a83530c561c0c768803d22691c0e01884490182105431583530e064e9c12487330dca15c2399c25313b20cfc77482c3134d1c0e21783650e651b966278529195118ae12483530e3607fcae782d10c563b44121823d02f2413c03081108c570f4c1b28e9b029636aa20ac0ab0d7200c412d86a50c560b9c3728ed128d232dc89a841524a63b4c9908de71dae3b6c1a18429152e0b2c52a46e580620b9c12d83ed0c1918ae352825b0062122490f8ed12692030a2f4c0892b56022a18fc01d00360c7c07c4415a32210541f9903f00be02122b0c25b0b4e17a2244ce95029636921e9c6e51d2d0ee674b81471c5d04a63bd8de71c5a3b8c01c802b07a649442158570818300c405584490d6e1c0c1a582ed05ce04d4099848905a21ae439a80c11da2500c65b913509d608f42979341291e15845988eba8183122416895b126924de4816933700c6018402685a7025218ac0128e09077216ac8a681af0ae23b4c3a580c1144d1cd60e8803108921c0ca348735205a4cdc031805b08e6150239ccaf90c6a30ba39ac4890e670b44ad8470386960d4c37acfaf0b791b960a58da68db3376c7b04449889200c405583252606096c138829d095256b4367c2cd0d4b12ec127824b145d1a4e00489fc8ccf092c5114449889200c230fcce917221c0c63e45bd82fa4d241e3456993662ae452b8abb0c6a2ad225dd141157111ae9bc9026889312ec1a58425889211ac21244f586260c5c4e589c9105e28aa212c4b9084a54a4261c313138911264d98a67157250fc52b442f878e0b9c7194425a8e61f943b2834309721ef41b49141145d0d2e12d82d107e250c205ec2b318f902ae01880ab03960d5c1e184bb017a0d2c55e43c18b220b2419d889e8697338c6738b8f19ba1e9451940bd806202ac0e881cb06ae4eec25d83c30d8a0acc05e42bb859210ba05ec0bd14ce2aec55c8ab7069626ca05ec31b017a0aec32f83c10fae57841f043c18e6e1e4ca468b8b086228ba15dc60906362e346708a3118f20cec21885690e661bd460c86f30f66112205eccdb145a10045c44011839602ac01882d10022510405e832f097644fc12d8a5b06263d6a05ec35728820b4410b832f227e096c7ae8f5b06760c4c574401183a2072c0558031265619341ab867f07860c6c19784bb05e6004405e82ba8697197c5f842bb84b60b4425c8ab922823d6a05ec31b09720d2c3ea87490f1a02f415d865f29262e2c2128b1485772e3467082bb162d02f666c8b8921262c4a008c465017a0a8400841cb806202ac09083c10dce12ec89f81cb0b7a13d479b41cb897644fc0e584c314e22b544de8ad90c0f0c5c6bf44c388d651cc3f2876519ce2e3c5198317117d072e89f825b0dce2eb46898add14a234541648317239a3da47ba876305320b9c39681cb010256da1e0c4c3006202ac25d83c108d651cc86487df0de60c6c303887f1461130e05580310976130c55f43c189ea0f0225dc353014e12ec83443c195722a9c96b87390781181e8648a2e87831a2c83883c0898733a45c88401146912ee2d381ce8243048401886070dce0b44a208ce316322e3c2ff84c30975181e0908b3706260b4468a8b3705961b9c1978f9885770b0c127833b03660da4a87911282430aec0e88031024202aa261c33f06a63e7a25cc74d15c60b2458b4121863612e40908b1488d71a2c23541218bc6181c3ef86f3024112e618d866b097211ac36c952f195112e618d84b90cce187c1e044b98d1619ac18d85e30bfe4a9ca9787d706621e4c27a81ff0e3641a430d82491036189c22690b311420cbc99e42bb8dce02ac15d8030885f0cec1b442bb99ca2c6c95387d505a212246bd8fb3195e12243a4866b0d4a2e44349826709721ee421784c3057512e63c687490d26099c3dc84b909863fec906833b15b5199e2178e4f03620d2c5c587d50e92516a303d46f15c513d61a1833f14cd0f8e0d9833b04ce0b0ca2e43e18cbe1acc2f78a2e87831a2c017c02f28e629b2186ca1f160e50fc5bc40ab80620c341ab83c3015632b41e08ce68647404419143c199ba314c6718a330bfa1644aba8781210d0c8e87483c081570c340e8803106ae02aca788aaf03fe1c6c85590b50c7a1934325813509ea0f0c1f08cab194e0c8c50f43e185fa18641e186c507c6313c45a8cd919c22e2c51782b307520b2442d8c77249e1f5c2c5858f0f3e334430381b1047e3c4c0ca83e1004d0f8e17e86c5000e0f8c32f95e10fae1f543cf87930f1a0acc33386012aea28b45c48c75264e) (ReplayFast.packedGroup 6 0x27604e8e948513070c0e0801d00ba02b2083d0af020d071e19f868d21ea4c32090cdd51cc103ae01f86ec813b0514716403f813a071c3718121038e002c01f86970d5a11fc33a80eb2692137499b900902f63b449b140eb80161ab434b932b08fe19d42808a8d09660c9c1f1409d80161a5c01f932b278a54140e386e3013a041c1b0817302ea25cc99d832712e6070c34b810705a2409c037845123c203ac82e800f0ef902760e386e300161a5c01f932b278a1ab423f8675279602740b98d3109ba0abc9ac9362813b19d4005847f0d2e1ab41449349273a13740bd90090d920274051843b20ca4d8a144c47f05a2140417483b9001a0b2c67041c780161a5c01f932b0c2e4f1419586ef038e041c174817529223f0a0e3c00b007e1a5c995832b278a02449a4817305d1047e53f8aa10f6e29b2076c5910b322b1201fc11f007e03b43718121858a2c3a076c03f023e1b14144403f823e002c34b86ad08fe00fc33a812126924e7426e900901da36546ab4121807e19d4371800b08fe047ca8286970d5a04841988357095e2a3425983e305fa003452c8ae719c22bbc89182c92571048601f867500161a5c23f86e105aa172c1b9403f801611fc34b809126921bbc27794f7007e150425683c3076a194c0b9840f078d047e0058697023e1b8c1c58107071a04841ab8173064e409c0378451237a44d2090c38d00161a5c1c58107023e1b8ca8286e1024217042e885cb0216071c35b8373099a0b4425c95b128063b4c2b8837b0a6a2c720e3c6c3204e191403781c6871b002c34b838b020e0d82075c31301d504861e195050d2e549402f91bd25a503ae09080eb1c610e2e08f800b0d2e1ab423f867507164d2426e9337201205ec3c593628717047c33a800b08fe1a5c157888106c20e341b9c69727961ab437085c11a621f74361436185a20d3625c83b885ab002c34b82d4823f0cbc005869707da114c0b986e10ba205c49a480430dde1b1421282f3069a0dcc1b0811f0a7a0b441898f072bb604847ca8e0b08561b5a08fc361204e14cc25b85410b0e103c08f436189de42b208fc3fb05a20c4caed83610242047c1c58f90884b0fb422993490016042c212445387da4d2422983570fe9114e005869702fe1e2c1e343ed8dde002c34b86c501220fb41ab832b06260acc16881211dcd114634b872109b9041e07d80f904d6041a1f6c2d10016541434b817d07da0604aca878b0893183471983652b611096195813f00de409a20ac70929a10f8e33a942d26aa24521c3c00d02510a26aed8b0082530aac6634091a15e1bba01fc47f181612b2008c2d10391002e0088289001600fc0948030807f00fc005401181220042144c00b051200fe01f82d109720d2c0038b14861b3ef42608e868333089c57e4091833200fe005803f061a0b441c3933f012200c487b863d2a590e1e005830d05a200440348aeb19c10c36144830d05a212e4778834b0a6e4cdc7768cb72b610d2e77885351ddd0c36189800b01961bd41ab832685ab05fc3c585bc8513002c0e886e3002102460488ef4839312e477a409185860b2c9b4403f8016024401f81d100621b8c094c3572a5a1b7c31e87aa82430b0c1658b72807f0c34005809105a20c4c288803f055630645a684b9000e19947fe84e904ce1f046ba8d7710921cf423d828901d21402065c2d109723b9a048c9f5002100f6127857c801700f400580cb024100f600581210332002c090803d0a3e26fa01ec00b02420c4c0198513171d002e048803d001641ec9cf84d701220e5c01e800b02522eaa0bcc6910c120f8a048c09102f20244299905f069502460e48b0703922c5429981c91a3e0244adf87e30f2617fc52b95bd049e0bf4ac78af5285a0b12048c1c901220d4c571833f05a90d3e2fb834e85ab14cc68f8f0a839314cc189838705aa57dc0e442d5870e0c4c04885330bfe105422f82d50bfe109216acb79154e0b548734425849e439c5bc4415870e0c4c0198b78870f0c4c28f803317160c4c28f803305ca56fc3f187930a3e21ec2ff83130066024453385f713b2094c2f3834f0c4e11545af41c980662df2048c1c9195e02440e4cd8503920e0c01f41c9a67e14340e48bc887070c9c9cf434b8a1a31f2186c511181d0b162868b00851b31d43db8b8885172fec5268ce115b22ea46a08d0a84db199416240ab83a200c405583570dc64eea0fbc5b117bd06662898b1882f3144460e41418bd20b6208ec4bd098a3a12065c51319d5002e01880ab007a1124852800b267e415c2e085c9023a05e40658ce119a22c54165952b033615a41a98cbf05a23d02065c19904a656cc0fb808308a237246ec85610196142c0a041f798322bd431a8c128333312c6288afb0c6a313a0bcc9c51462281450f8a2b145e0b2c33785990a52325a08ecce9018315d46724091861a32a2005c0ab007a0bf4224861f214a05e41a58383018243dc32e811d00160244583400b823a094c305800b195632943408c868017094c2f3860b0d4e1a2c294907d0fc61f84885872d0f261cfc3c1878d11d20c1c313845329aa03ac0cc847d19a622e4145819b0abe44c42ce826d051a083c1c381f7001612d453240c182f20e0c1a580c10a2e303a060c68b2a3e030428b8c1887070d2c6258c5115f630fc0cd8b03059603ac8d293070519)) (q (ReplayFast.packedGroup 6 0xade00082b68c3f000434d45f980021c2a2f4c0012591177600090468b970004a454021800200822e1c00127ed16f600090b68943000425045b1800250522cec001109d166e00093a48afb00049cd457780024a3a2bac0012769158600092068aa300047d6454f800248ba29cc0012541148e00087c48a3f00042ee45158002196a285c1d3171507de0fb8ce086eb0a74138837489e7000435686d31ce513267a3947881a718e4069449ba8d204f224ac69f17fe1a82067c867019e47d2194c7d90eca0ca220fc31b2909106e4a18983134624ca202cc3f0a5a257a0fbc1f719c90ffe5e28a9911062da21f1d25522e50e1e279822e8653535c5c842af849e0aea117c683045d0a565af9315171108be2fe954a83f70acc4b641edabb62dca0e9c2c919c106f680f8f131fa106aeaed896a812f022c722805d012d05960cb808311cd057631f815c812f48a4044808b047a007404b4161835605840b2816d1bc905860d58ea502c237da0d5cf0b03a63a6a09ed229112e044c9bb8114807f119401f412383da1bc2082c5270279028630180a081df456c14a40d38d1e1322057c41b05d1028619a9052800300040508104800300041c280af037a03bc9ac90eb00020e149b78d5701de02bc28f937501a644540508a73001a153c66840ef80024dbc6ab82af1a46126c29140af814207ec05782af00020e14327854f01de504c68b8405166a0f8c0aa8d45053e4dd460940ef83f6034c0508123045e4db407741238b8619040c386c301160e1c12240af8a9e154405740ef9992153c2a88c1f0b1e3082069c0a10c9e153c2a8865703f603bc286864f0cae148c0fd40af81de14442868122814300041c2864f0a9e170c2a880af083e1b8c2d280a101a614f432b8d570a72148c24a850b1b260ca40d592e3037a11bc9f286e5280a094c2d38d3e8653193c32b85170a45034e057841f0dc602840008385222a034c0fd81ab0a7208bc1ff92291b1e0ca442e852309de1b9472282531ad10ca60008385222a145c0d541fb8aa2153c2d28d5681a715442a785a51aae193c32b8001070a445429181ab092a034a057c0af03f614f46ac41fba6de00041c291151aae353c1ff81ab8aa2153c1948c168247153c2a8878681a70ffc6c640af8c9e195c2a785510b4a158405781ab08ca07ec6ab40af8aea192432a84d90aa2153c2d2864f0cae2cb409180d318de02bc6ab41fb8a9e15440fd852310321454609456180020e1488a85608aeb15442a785a50c9e195c28585231aad158632786571f8504160828047008a010c32486550aa24f2caff812319f6229a2afc0652b3d15562c7884a8a73153c2a88a2b0c4a374c52045238a9e1544604854f0aa230da285c50b0001147e2a78555053e06b2285c4951a5114062fc82a689d7147c291888689bf0144025847889af012436144c581ba54e2077ccc90bf603ba25ac015009a03da082c051020912ce8f582a6894f4504094449d92e6526a23ed1eb20a1118633b94d288bf12849da403babf200ec103445385d203e62f4942d01f11146111837888934bd476a443987a6109638f8919059224920a4c1491dcd103e20786870d1a2692207c93b0d0224fa08cc25b02310fb613180cc87c74d8c32b937913690f3ea1981be878b4de4b0542b19dd20ac476443bba67e0eea0a2cf03028a38f20a8ce3502a236ba04ec09d1da90eee33a90a5230d0ed606b9538875f0034003438d80c6291a0d7cea3029636ca0c5c18b20da06ba1c5c51313090dd645282fa86c71a0497c86a080ef129c03b400b85a2002a1b0c5f729610b566708c9b174d06660cc8ee6839308a416c400b801607220a2c1451d5108ee4ee89f1137616a452142298bd24cfc07c422788fe2ff4255957b09b503e607d80f900b61db2112c375078a1da41d741a1845216b20a4c1491b4d06667238e2e8293052474b412d88fe137a08bcedf0a723b82085c3131159041e7568ce081d706740d08442807f105c6308ed1292100ae31e864309b9002e075810b001602e417493490b35002e015853d0016042c01f81172692041c9b9817d02f6136c3238699018a0f6421d86e715e644dc38984730d72107411d876a822f0d84085c03f0dda00ac01f800b0a7a042c08b934926f240b426d847f2bea1b9c255935509521c8a08bc02b021632dc813410b805614f4005803f0df2042c9a49379205a035c083937309b611fc03195f50d3243a437384ab15e60eec35c80c308725512085c10b05a218aa085ccb7005502be28c8c0918ed01fe6cb850d18ed01262fb9468805703ac005854109de09ac27b802b0092433431540498016150401584ef04d601241e38373204d0126005854109de00ac168826b089100ae005854109de09ac01f802b28060ba472291470dce096c37c807f0bee3b441f980b102fd00ae1b1802b05a2002c2a084ef04d610fc1dc859b021605dc9428443044a06641138f9a80570d8c16a838b05a2002c0b9817510ae33b42a084ef04d6045c9aa853328d244d405783fb09521594015812d0aee38ec3c483cf00921dfc7ec904108c10e2e1b1837385ce0c9a1b1cfaf06e60b441b1437385aa1adc00590550a820dcc768818086e7042ca0b84cd0fba373a16ac03f0dcd00ae015802d1c5508961128f24815f02bc0d6805d003a0212162c5391dbd) (q (ReplayFast.packedGroup 6 0xa54a7587228843261c4c1897f26521a2214ac03506b6137433f829519d24b645184295806a0d6c26e806b210a47ac26d83a50cea11fc32686ab044e108433f877b265241c43f187e50f3e1d94117836b05920a5226ec035210a0ece8f590ae86b71a5c558403588fe19d435586bd0d2e042c01a82a1078e3b441ad91cb0cea1aac378435b8d2e11fc26e889709e20ebc48f942d0626254470d84591df50a868f5864f09b900d62d78035078e0a4c05c40358b5e11fc34b93cb0b3a19d42ee803524ea0a841ad84dd112e0ebc4a1895f0606115477d435b854257f422d42a187b232ea01ac6970d564e6430b83b306b6230401a80b705411af63768011081a1af41ae93291e1d1dee2068b1b0be619d45c8833d0ebb0c4c91a90830ec1103609e88b6879b2d644d18bba8793166c01a415b867a0ccc4a4414582b2056c0a24273a696425490282731ca9050e0a18cc9161e0b2c1688e968287042c6648409027b0c949194119912e47ac206410b821634742d98bd9198e545c514410b8216368419294f9285a0f32085c10b023242ac4ca82d10279046608c86b902161aac2d9899505a204f430c90b523f2170c34b81392142035ca528ed12b6104f612d8b1d1da5046608585b31b424cfc85e899505a2046409e95a10792096c58e90a11cbd04f62d982e705c616bc09e814323d65282378c6f109a64772085c10b1a3a04ec2d983271d660ba48f587728b6723e44c585b3128a24d4a618cc88b6716cc4c78cc913160c5c6bf89348b67262c3bd898d0b66243c1aa94f919920f0c49a8921111626222d9c3171316179c129877f066224d42d989890c221a543ae878399921d8c15d45b3931616cc664477f93160f0c4c48cc9078224d23bdc98b04a61ac43bb825b0dde3b923bbc6ef2179168e31e85a28eeb3b44071476b852614523b4c27d001510ae8528788884f109c7088fab08523ea2213c42b1c1a109c707442b88563a723a6c74d1f4d0e8e4028de280db01b41d1475d83e609341d547418c26425428f9091031d15ce34886250ae51c860d881b3212a342a38fc1b3049607cca2e445d84a6117237ec6090366531a378c55121f11b3e88483a682b747ac0ad469b87b2541a283c3e50a7a141a108c5ef021e4fac10845cd808644aa2d7c47f0cea18e22b4c44b1ade11021c7c335071e0262252c357001612940e8452d862250f43a087b489af20344238c8c894b1a5c466449b864a002a11cc72d0f2608e2223c5fd108510463718aae872f094c4fc43818596269a142c33d05090c5632f86812a5d0b0e16183150cd6439c1b485af26261d7a183c341214d0aa618281f921b611d43ae83352ae105062c88cf8821f17bc35940898e421c7c4d04079867e23b2035c67500d61afc03c83250d764cfc37e80498092050203cc4ef0a6600c4035933f229613ec09d82a928263b4472280890116006c2b2810f00f2056c4c042a989de14cc018813b00d6584211cc83302cb065c11c406b8dc619d4277853300d6002c1cb8569064a135c981825b0d9d01ae371853d09de0aa40b284e5183a33944c38caf19d21a141838b1b146a126c7f78381064a1294035430786260b2c5868ffa82cb1b8c27d84ef02ca1044296871f19561a0496c8a1e82cb13bc0b2872113061bc447b416593060aa4183898109ca490caa487e30e5a0592183c4a52a9a51a421f416592a225f447b9503062e0592154c6e309f613bc2728447061210444af898712e2260c4c095bb05521f8c4be8793229a162c18388f68ad3002c64683968823056433a85691da2173409d94030446012426b82e708224cc492985708b9b056434d843e8ad30564298954d0ad204ec846912d2866483c0788325004e3bfc03a88dc8ad314c4816954c888f13bc23280bf1da2111a01fc03f22cd156e05581ca807f00fc27794ea807f1da42b4876b15aa45745658ad9007e19842cc83850ab61734538476b8ed629e42fb8465017e4cc4768800b088d15a63b485690dc626f22b4c76b22ba1b9ca168a79064a15a23b4c6b10dce19c43b4831913651db618c91a104a642a2338c5330155173688587c71045111e8ae846507de1ffc2239407206e17342e8867118c103b60768625159e1664568476b93662ae455d94c314cd03b656480ed158d1da68ae8ab508ca33f455d9389082e0e147ea8ab8881b38e46ef81631c51101e20684070a3d1d3626084bf1f511cd68b68814848301d4120473383be2b5a38fc71f19c91c8638f89750a5a260238fc52d19511c6e337817a86130c2493b4713853a4962052c33901491c0e5fd8a830e062d1a385ca63036a2a8a270c1f10ba2176c27082208e131a1c905470387822f72349c325170509a613489e2801300244d686928df32fbc1648b428deb0c0ca9046f1862e35fc49946e5a032211c35e430d80ea4fe208ec8c3023a0c3234fcc5f049e2a62202c47f29ed0c2618484048d37514444b418b8cbe4262000c0010315117e000845e80ef000403b468f800245a20e6c001039902de00080b68997000426540b1800202c2140c00105011a0e000876a8ce300047e5466f800240c232dc001217d195e00090ca84630004118465580022caa329c0012095193e00090088c93000464a4647800255120c9c00103251906000894c88170004205463f8002219231cc0011101) (ReplayFast.packedGroup 6 0x3448058a6682ef0f0c19886950c2e2e2c4ec8a67295e1d8c7f84145893e394434285628143185c04685f70d5a0fbc28f8d39011a185c42f86ad014204162fb86828143028404691090dc606749e283310c2e349434b85f70d5a0fbc28f81f1285a11fc2d78675083a0e6c0a2800d168a33845ce8b970b76198431281050c1229b20a2c193215a0a4c13d40a1811a442437186171a4a0fbc0508fc1089611341d28a6700fe093c5c68145051a2f720a2c591045e1e0431440a1a2124f140bb8175014210ec26d850702560f1a050c0bf011902661258a16811b07e4046814501322fdc5d28ce1149244fc9774099828a023404c8a7f168a338432f82c9115e27ba04cc08d01322e2c1548ce081332ae4046c08d07660262046c1f90c2e0b8c050808d044102660fc81ed0916185c17180a1011a056416e81f903da185c17180a1011a026418285e3007e02ac277847f2ae653dc2a08723089a462432e95e10fae1f3c3c9847501da18842dc85fd083507e6557835903f107b630b82e3014202340ac86c504de2abc1ac86ef03da576c2998333019e31e2137c61705c602841f5808d849e023204cc2e301420264127826f04920e3c1f5c3eb066205643628409084301a488480aa88131bbcaed853314c6033c55143eb8d8a4f149dd95db0e162a6a1c7c617155e0d64a8d80a71a1a0f0c37782430c7a33f4383940084df0264124867904de0d640538d0d10ea4244725426f8916026412780a105c6056413788010dde0cc403482dd94d2033c664426f89160264129824f01420b8c0ac853304420b744dd80cf84de0c142f1865f036a568c86e87470f8250942cf80ce85bb02641278253135108861998a668133026419893bb03f31bbc9e2867083db1b149dd95db273219fc05085e305c61aa430b81ed04420a5453140998c2e0b8c050808d0d8a0264aed8069155e1b3c559409985c6028418280990fb21d941b487cf08ea1f5c3c98617011a178c0fc94870592088433c82dd14d6468c377853308110b76a8d9505014e3d243258007268612ba110ca630f4e2dc20fcc617011a0c142f181f90c46189c2c5822116e6445c50c4221a29a08845378b572a0a11640554221a22e28c20fcc5b90bfa436c53787a7173d02662f183050d6618c4880809903ea28c204cd35105b9023618285e30d52180c0fc833504421acc3178631071e026404687550f2616fca7e83eb20f108860fc86030d521f5c3e787370f2611d411094fd0c6e023422694b88837436c53540a187660284055440d96d6443401e428b853a230428a419d8082011c0ce960309bd028630b90bb2a0a0b8c0a2913f04b64f1419886c506060cb437795db014215bc2fe828b0b223dcc1f18f5b05920e444ef40a1881a02845699573154910365d0957316e9028689187cb0e421d5439b80a0881355cc2ad43d7820e1c02171c2e3076714cc33e439f8d22093c3ed86fd0f3a16d4446435ba5d21e04420435187562f72171c2d3028a0b8c5f08a7917ba0f0459f42e3828a0b8c8d186ef0ab655cc36642e3828a2fac1698703098e2f34ab980aa85a75414055429588461e743d680a7052a521c0f895e2854317d4a5142958a9a17f42c884230f361e7416987ad07d641620ccc0d70c8d051630b83572776349433886ee82870cec7b5402b89b600ac23f957d231104f64d0890104a6249c4d282cb027a1bb477290cf1de904f64d08901027a265c33982530bce249c1658665028648744b7915f22ba45344bc89630b161a14300930082872684480895b0106249c332813d132e17cc33982530bce0c4c0a1819720d6162c0a282130b724bfc49f41458e56420c49f414381060b2c1298313041e1cb43b18370827b249c31a89a4820b1d543a9879f0f1a4c9201ac145006a050c0cc829519d2260c6648b8d020a0d4409e87e509722c5c3b2831329e90a560a28035028606642f98675052a33345c28409265204f43ae8b0e852b05140a185f30cea041409e82a109720b443268699235e0bf414a8987123e24cc4bf932921064d72082c35d116e041420d42a1828a050c23f94cb09720b4401a81430332089e3768ef4828b00d40a1819908fe1a5c2d78ce113022e2c164833d1c922f7ca6582d1028a0b8c77441998cea42141ad83b319ca26041a2935505fa33842f9869903ee2e2c66c880d212e115c58a4143844e050c035908523d6136a0a1c22708fe19d42ee839f0d3206640a1832509720b441508295130625f448f88f72b3625fa150ccc9198628a4587959b19890a56a5084d30695050e14a841b054234740a1429583320bf414a439f844e11fc33a86ab0a2a13649ce80df21f1089e11383d7033350b40a285b30a2225420a2c035028a1bd40cc42a1827a0e7c206419988fe19d435586ed17be1a5c2ce82a109720b440cc414593021dd40a243d787ae19d43558a3d2312133c2654295806a12e41688295116e0d749948ee887af089c391933f006a0bf414a86ec873f0d74082429588fe1a5c2d7826519c226046688b8b0cc21a1c164833d29ea4c5c3b04227806a19d4035835b231233441c28723285a0bf46708b8b03ee0b246468a2f1aba2c5201ac675006a01ac842918923d6136c87483d7044e50b49aa839e844f00d41ad84dd0d3201ac84291eb09b60e9433a918908421934355822705fa))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc66880bf0bd6040a05fc0bf007633840128bdf19b24bbc1e183590d4902fe053849b011902ae05380a3011a02fc24d80aa817f185c8aa86e308563442055c03b19c2009416480a705fa1a1c05f93c52a0a0cc408f80ab06d21d843af878d0ea22efc8918bca817f0234051803b004a050ca8d8695017d050e27e8ce12b02096c0558144814f07e4051c03b014605dc05383572435029e051817704b6050c01d8025062e26e419d8ed6814705d4046951b08221a5405390d9014505de0468143007600940bb8ce10592002c1b887630e5a06441929480832329fc4f794ed176d05de0128333028600ec670862d059252d20bac1430076009430b86ad22124f14a8286971a4a0cc467082c910f205dc3168175296905de01d86171a4a2f7a0bac2c925de0bfc4dc8a1713920d1c520829d0ac211fc139414382862abc3524143811a092437180a70d4902ae670811f049627bc3db8a16814f0d6405388750abe54fa01ec667155900ee046803b2212541412d93c50c2e1a5c01e86ad00e6050c005829d0155050e005829d011a00eca82803d0c2e01cc692869722121ab40a1865512e617cc35c933b0b4a11746db4143807a185c0398143011a00ec88486e30d2e1ab400580b9075e116c1e38ba3052615842ba4143811a00ec88486e32a0a096c30b8697278a00f43568b1d199217ec638867500e602ae16684890d72195a01dc0ab011a00ec8d186e3000e116c0e840ab811a00ec8d186e3007a02ac06286ad011a00f401d91a30dc602ac0a185650be6185c34a8ba30ce619bc0bd85c30cb60f0a0a2c1d71dbd050e046803d0076468c37180ab00ba0f0c1ac86950c2e1ab42c1950709da063c0dd84350afe064435c8713001502ae23c8a4b0d3500ee01e808d0c2e00ec1ac80a70822028c86c8d4a8147029c1ac953f012a3e9201dc007011a02ac37181d10076116c2e3808d0dc60744003803d0c2e1ab45d18437039e0d5c36980a30d6e195c38d40a38d8607bc222403b811a00f405586e303a2001c30b86ad028a050c9cc863d0b4600ec2e486b90be605dc22d8ba3088a073c11b80c508f2019492a8c5d2686071201dc51f0d86074422d8ba3039e0314051847924aa00ec998800a8077358c19380f70075050e1ab86170d5a050c01e80ab0da601cc005829d04b6195435284888287023401e80ab0dc60744003845b17461b4c35686b50d7219bc0e880070c2e00f422d807302860f647f38175017102ae0038257015505de9958357178105163e68568828711e495480c5077a407425140bf87de0d64053834f2586015c0bf403d811a02fc31e86970bee0fbc35686bb0da600f42d38231039d00f604686170bee1ab41f7851f007a009405f86970d2a18f43888143000e05dc0a286bb0da620f416481930ef907c6406800a83270fbc053901303fa08f4aa98633268a064a0a2c63d0bee0fbc2d18481070a0e6c3e692c301da169414081451f1214d47c241778c7a1c4434b81d08287009405f821704b6093c19d8ee50da63b5a05fc025007a185c04685f70d5a0fbc28f81f104be3fe49cc951b0dc60cc40a18177062e02fa0bbd4c314f60c5ca6182c904a60da43b187610e5a1e3441988232b22065c53e900714ed050e9cc8331011a546c30b825f007a1ab442f80250592096c2fb83ef0a3e07c48d48177017e050c0f7c29d046d05dea2789aa828717dc1f7851f049e02fc17e8655089102fe1e0824f0c060b240f887cb06d22f743b187370f26138410f844d03624794314403d804a185c05f825f2a3600f44f889bb01430c0c206403d8bce023405f951b020e4e64198861704be02842fb86ad07de147c0f88025062e050c3f88a81007a0eac3b141438fe22f7205fc0a1011a17dc1f780250c7a1a543888a431992094c03486d30ed22c5c18b87f117ba18fc192825b02862b42050c0a1011a0bf40f740a1811a185c42f85f70d5a0fbc28f91a90ade009405080bf137654140538207202502fe2b78217049e0cec0d9825b2a1208ec1ab8f4a81430284005829d0bce17f42b783ef011a009412980bf15765414053834f29c6404c22683d9074a1f3431382a10f5a2fbc3ce8572817f10c4398803c81431fc4012c0252a365414053863d0cfe1a545c580a1017e05dc5cf89dd04a60c042fe85e703ea08845ab94e32c06118c22683a50f9a189c15087ad17321e7446f42219f464b14ac741778c2e00941ac951b0d2a2e2c05f86a9014219fc0bb85e7052a08842888b5284430094a8d86952a0a185c04686ad014e538c1f785f72c0602dc103c7cd083905de30b80252a0a0d64a8d86951716023405f86a90cfe029c4ed82950bca03444e996030f9a15ea05fc025011a002ca7c8b3e81430b4c012cb8b084202343718b8505ca023400580bf053a05dc2fb861710be0fbc356802524aa45cc361829d0bee1a0c1928297053210749e78057078d0096046800b014202fc14e81770c2e17dc35683ef0a3e217c8d481f9064a25dc20e8d6308c61f3493695f9040e00ec01280f707420184a4441f9811a07be2fb92a3001507b623282b8817f02fc00541938b4a3d8c22e8fb0817f02342fb92e5033a50b417e86170d5a0fbc28f81772a12028442f83252352096c05f841d089a1f341cd926d0b4a57e45c5800703260cc49cc864b257e234c14c81ee8327) (ReplayFast.packedGroup 6 0x7c62d402d9a3234b418d802d152a00e64218a96805b346418d8d2d189a210c5b3801f86b606cc1cf8f4b0b2a164c14484ed0386475c0e08e031e7200740c28f5d00ba00e4016819f058e021438c8dc1016a1bea00bc019002a023400b8bdd167629d41e08bc2802f005404680170032010400f833506662982020ca990d3e08ac5b4401f802a023400b80191a5a007c53080410a262a4a020c6c50a660acc025401f849e0104421801f16cd006600a808d07860cc41ab835921a2184434a8051003201340278513081a2a62027cc5703ba2a4a026c6110d2a1b1429982b3009a013a028cd190c221a544f28b3b14ea52bc3b182bb178501360268018809f0ffc631404d83ba012e0678a96803329840ee8b68802f0c6c1818bc4802b00541e1833106ae0d6430886950076346400b804b00325332025c9d5135e02844f24019a95e29843f88a74802f0c0c18b89e4802b1b8c005801700320054012804b2a0a001c0e28b5d16ce2cec27489d5060617f412981f5044250ec5a586630cc22d6c5b092db2859012e3718019002a009400b85fd16ce298459d89d50b220cd41c840459dc20b1476e4015802e011401d80150fe229d43d28bc2808b005c1ac9505000e071401d80450fe20ccc5018a0d09d21644023c2c91f8a0f8c7ce40458bfa27945e185e704a60c5c2c882c92549010e0128b62808331644418b6280331b8c00b8bdd0076282462c825325de2d8a00bc01300160a741ab94f9064a09c425282f52092029caad8007189a006400b80148033096c54b92bd151e346400c4017802e2d7a00cc4e91f05005e3d28c50802b27544d783c11419004e028804d0206021c061813f0086004c371850508b60712009c0432bd204fc0208047010e110c08180150026005c00c80450fde2244447800b155e1a4c428882510da202c126830b0b51011602180c3010e040c02281c5023e1fec0038546808b010c06180450a3a03ac0038126808b010caf480c3010e040c0258045009e1fcc4548aaf08aa09744168177101e09347a640438206030c0218041008e021c22188ab0156074c0618041008e021c2218803110d02ae08180c30fe6002c0208047010e110c44388a9027e012c027853301aa0c94981826102ea221418b880e808704fc0208047010e110c0618103008602ac3f78895001605ec29980d502860c9408e8317101505ee0818041008e021c22180c303a605ec0618041008e021c22181d682f7030caff411f801604fc0208047010e110c06180170a660354192939f0dc902ae0bd800b027e010402380870886030c02180ab023e14cc06a8143064a047418b881c823f05ec05588e10186040c0e2811f031102ae45a907d0fc61de402080470086021c29483a300160a7409f84430186012c02781890a6603540a183251c4212a498184c104c209d41cb80aa8313030c081804d00a20714282812682f7021c3a74143827e030c026805100d6140a09fc0c30206073c09f81cb0fed04fe08187f70186073c0208047010e110c021901d01a9049e04380470082010c22a81270745047e2998041008e021c22180c30206074c455851d112903ae0208047010e110c44980430746040c3fd80c3008a57a40a188db10c63d6415a81b31c2a0d6441b40c382061fdc02080eb008605ec08f84b5009a012c027805105ae32c400580410086030c42940eb820600540098041008603ac09f817b0fed03ae026804b009e01440758eb72bd201040218189203a040c02287fb0ffa1fe43f487eb0b2206cc76740eb8dda021c02380150026005c02081bb01d6173400685a11125073e28988bc837706ec04380470082110c043804700820a6a0ddc8110d7d0676376954e810f06ec82a804d0096013c02881ef010e11dc0ce8cb105ce073c375804b226a038a0e7c04b009e021c028847703de06ec0268cb11a42067400586ed23f906ee89681ee810f07bc896853303de0134025804f00a2002c14e8cb1039e0b9c04384730952072c08f81bb096a0de2043c0130096011c0208fdf010e3484005829d0a66013400a86c3204e072c08f80f683df0104021817b02061fec0258013009e02143f3826304a612220a1c8a90286224a081c1590082010c08141e18c3e0a920ebc04700863c747368f2b1006440a0e9c4eb0389073e026804b002a004c0208043009e014409c901d196107160e885b2837714f42e641939fd63a447f14191849e0e520c4c3550f1e340c2de417790b220b40d988a682eb093c41641438752236a093c8071fb502ae023804101563df208fc4ef0b99040e8968896817f11f412c409fa57e472c25684d90cf21c8a013c0bf240a0fa484a81e10d32184ca6c81030c76049c03380270886514c04f883e804f040c31d8127240a507434c861329b20fa484a81e100ce119c459920325520fe433c83f507ee14542a8828b004e09dc9a54103a40a11fca0e847f090e190c90290950d32184ca6c81030882469c9e985c7114206242b68af0820719443219205212a184c5788ba307de17d4225851f046a1d0205fd20507d242540f086990c265364ab9915509ee480c69588d100ce110422193d30b8e027c41f84ed0c8615b2055ce0708523e02051c25b07e23b9201dc03b004a074c01d808d19c202ac05183ef0bee185c42f86ad0a3e46a420e839b070a)) (q (ReplayFast.packedGroup 6 0xb843ab85170e2a045c0ab806b01d203dc1e341138d8a03648c1832503ed03de05b854881b3429406c8a2b01ee460c1928a3105fa23dc4f58131108a276206cc0f723060c943ac825301b1042e4c1811317c20cdc0fa9567237103de8c18325012e14cc018829d0d76170485d88b7012e03dc852810b025e0ce40498a2b284e14fc644412f8216460c19286fe8217460c1928be1020203de8c182fd064a1d6485280f7021630641cb837f0672268c96f8b5082170f3461c40f78eb20e5c38080970eb20e5c8c183250822036609d82011dc902ee009810a812f025c8c183250eb202ec1ae80f701b2074207bc5ad04ae003415540bb853a1aec2e087592176036410340978eb2025c86c8e4506fa025c2d391830eb23914b08960b01ae03dc245812f056e0bf419280bb10d6308c6128c41176902ee14e809723061d6486c82b7064a1aac15d84e301763c3c378887d04aa24aa04bc7591dca129c14e86bb0b82460c1928759012e5844b0583cb213502ee3ac825701764ab206cc25701b24ab215dc759053a1aec2e085c70a66095c95680d901760f9488292a8857304a42888396856f0a7435d85c10dbd049e17f8126856b1a347f0403d893e00f200ac15900290ac607e874c853710bc81342878cca0a1a14ac5c3079100960128932851b0cfc1614077856e01da091c05d0245004e00981d0823f176408f42358d5e08d2145c027262903562fb80d4810f010c043402180360082089c98302622f8206fc39b216217d499c805080cf0434089848701be18e2032c06509e2019a144c4ef00550a0621e8649023e15f213dc12b06ed09e6ac48bde84eb27ac09888f684e7010ca73426f80163032135c3e708ce00b2131c05b01e60c7c04242618bea19e41cd9339229a4084862425f8d2e42ba04fc47f013d09760b890a081431a5ca67401780de428ca524013aa0a2acc009801717d22e4ca828a37163a4bbc67040138142097418b8a39002627b212ecb850142005c12e89ed0c220cec1278697295e1e0a00bc00b0d2e004c00b859c84bb2f741e08cc8814302845c240d38f1a1dbc14e92cd0cb21572047c08f01fe14ac1d480d2849b094c518423da43e12249a48508847747748f592be846b120c13c851484632d2426b422f8b32094c2f0872f032e0a8c16083690ec61e4c522946484570fbc31f4221864a09c42ae41e383c6331a10fd5d71985085e3918fe5232907be0058d0883af14440eb851b17d607bc103c1d1021507bea82810a83af075c0f781fd8dc62f8a0ebcaaf03ad07e62c7859117d9075e0eb8517022d075e1fd81d7096e074c0eb8b3f128603fc73841ef8d62146c5f141d7a2a22f3a0e9d45123ba04540898785095e12b40118063239d073e1298700838710bc3d8816d2a990706035826a837715ac21f80e90231054ea4c81531bd5067e2db8bde83130ebc0a241859dce0ebc1a5417b8ba21b54824417982620b8419b935082ef0d149a78ff72469050e4eb83491431049e16583372572471208bca1318f231dc02381431791011e02381271426096c352946a808f049c54e82fd008e31f408b8b0118f21a0416582ce822f011c63e8127153a0c9463d90c91425011e0bb804718e20bf40938a9d064a284c005824b12ca0d0463b825b075e179c08b900a82ef011c1e8413f8d4a1c02023cc79024e2a74023835712ca2db4164813f18f610641838a12827f049c54e83250dc62c0450982670a5a4294639404785fa049c54e8047027e31ea023c04718ce4f1461d8c770786183c127884318e904fe0938a9d064a1b8c5808a130db6092c0f98c7502f22db2093c12718fa05d4580817718f2284c09f86e3214a31dc31a8c72827f049c63e813f12ca18641aa8c710dc242d434b8b6d18ce4284437417782ee049c9208c7c82eb049c63e94f918f649040ba413f824e31f409f950502ef31ec0bacc67008e31e2093c12712ca002c9818c7714260bf45b68d7f18f1049e5b68c770d1a4b645094047808e31f45b682c9067e049c4b287d10fca1d949754127808e12dc358960f0395011e25b804712ca05d463b4047824e011a0bac65f16da0b2419e87671425049e358853318ce056463b808d1876049c63a86110d2a0f0c12f833116da033c5e441278bc6197caba83a90f361e741c386f30f5a57841b39486808f05d441e8177024e04fc0238bc882ef20f463d865f16da47d43e086f32342284a0bac69529e2049a023cc7918ee5414003835918ea16445b68333008d04fea7c800a824f31dc54e8c79027e2f241ab8b6d0786049a0a1d4c316d904fe5b68c7701422a72093c3c118e904862fe83051085009e1db8026823f17442e480c50a45040e14e85d68027004c25240eb80260dd206ac0130939030e0098704816b004c71340ab80263542053c0131af9021e009864080cf004c469405180262312027c0131181013600988768097004c458404380262272020c013113500e60099042805b004c033401f8a72116a00cc0191d820ac200cc1211cc9005e23f83d0802b006400a80170dde14cc046801f18a6002ca82803126060bf40468c510bc6164432f91012bf61f54a5b89d4803f023462640178032005400b825b00160d5c0468d2d04fa346400f802d15322a5418d8038805b023419d804316d20c6c4218b66803f34640168a9916d2) (ReplayFast.packedGroup 6 0x43c04d81250c32419ca0195b0824b0464001810f0136005c00595b128063b4c7748de90436243208cc09b0772000c00b86e30d5a0464b0386450c9a193c34785cb2732150402d85f11ac90466087800302fe058404d80170871044601495b0821f043c04d811102324e241e94119802e002a088c09b021e005c005807501524e2402d8110821f490485a825d000607fc30c83c3023242ac17e91f9216a01d4920809b002e1b8cae6810f0a82113414a80c5023a048c6348c6b18de31b457f85fd0281048e1588fa71d0212f473d411d8d5a4afc2d180d7080e23940468138821f42ac17e91f90cfe000c1e192410dc61394003933719c2045c4388123171619947fd87c10f7e1bcc3a2811d197a043c511411d823a4844005899882472cbc32f86a10f821bcc7ff912915ee0e6c590411d84da1f04379873d050e065c671866527de1acc2ef95b919a1046608c900322a616aa08cc3e907ce1502088d02d2b61026e00b82d08133026c72f95cd01322a8204dc6c520c501de3528e5f0d8a0acc371896703f6111c0d54017800601dc04d83c3023a005c088812502310446230825b02220b3414c860c8223492c89a40178136047400183c3002e01dc13882a3054e048c17680d72456088ca198111028e18645828246828f3b4c7008460823b000c1e18017013601dc138811d00ea0494099cbf3054d0496963924b22f607fc30c823f2866055c0df412384e212ca08ec017013601dc1388003023a45dc259411da94a030c08cc1ff0c324b1c121411184b6030c230860d274e3b4a061c25b0d4a397a00bc00300ee026c04f801705da01ee03d927d01ae030c9259135204d005e8248297053e0444ad88ed1002d044612d80ad88c23b4a04fc00303fe186465f81a3034a0f0c30c8fd1037e3c4a04dc0030786027c0ff8619037a027c85592410c3207fc371800300ee09c404d85411e9e001c7a48ed1015a1f4c2648fc9047d02b69d3827b082e100c60b409b813e47e4920861903fe1b8c04682710d5a14f408882a726863d2404d80ad0b46101c47240ad815a027a088c53d215647e414c92bf015b1b141598174813f01dc09a86e3000609c414e809f030202b469282070c72556c08485c10b9e05ec5968485009613342a08cb702221f4c7da81948223068c2368fc2815b000c04f818100ee04cc7a78541196e04449a181252b61027e371808d00ee0c342a08135015a3b44925809f1a4a13bc06ec8fd1f85027e2a08ed104b61b8cad8827b082e0024769407784e2000c17d85d100ee46fc41a817c80ef000c8f3827105f6485403b8161023e46b49e2854123ba057203bc5d104e2485412d86ad0d8a1184244921f1da202dc14c86d8807333845c58911133e100447d40038d5a0cc41ab80770dc61b54369811901ba0d541778147211a0b9c178825b083e052c001924b24aa44d414d82cd0c3e16c401c867704be048c08e897480071b8c20f825b0d5a078426a8e6305461504276844d013e000c0c882cd097e097c01e414b84b60b4421284611eb5046617782e705e20d5c1aa83310d5a051c06e8d67013e04640a940dda3d60374916829a828f4e240c1829b0233187c2a0409f8a72161a03bc35706aa1b5435680770a820a2c0dd82a50232027c44b91eb016e0f1a04fcea30a82113436983310dc61ab49c49149050210ec05c94eb0bbe3a7c17e809f201612f465441198376057c0a3814b02324e241e391eb1b3d027e7e1809f01210a961aa83310dc62aec55c8abd0cbe0c6c3b695e10fb21d94a6b89a8851701dc2a0835706aa1b4c36a83310dc6243422689811306093c301828b127a0b241e0899d06de1d8ca5788fe8517197c18d839483231b1415986e303f606ac4b4890b0cbe0c6c301819080ef0d5c1aa86d30d5a1b1414582b300ee17e44b4890b049e4a5203bc35706aa01dc277800704b6244490f824b11f50a2e1ab86d3051601dc27783c723ba1422145c6d30d5a17e41e38ed1112e1bc4145829d0699027e8f5809e83a71b14159811680132224004409f813e074a0e0c1c10a850a561ec9288851f0a743b5428b8e1a1bc2144d3712306002a13cc47f051509a65dc8b570e4e09a2135c459089d06a680c81a884c703dc13590b0840b186c14a420383521c4a0efc0d7006e079415240ab8bb6081410180aa83b7077c0ed82a284ab07a459142299716166449b420788fe18e2100d1eb2395072613a825304f100ae015830882e7170429d415780ba1cca098d4ef1df904be0bf81610b65044e627851d195103ee14784a081ef45341cd85f5216210741f38cba81eb45342c59007073617fc34095490cbe1f8c3f087930f1a188434e9199089a139424190b1082e12b40218263034603d206cd34101b103a60b9828881b31624a1a8582819b0334b0880cd012e0722058c0b104b503362fb86c1012e0b9c06c9403226a494c06640d9812e0f12030c3fb012e0364b0580612c21008e33a80970d561a3c01183df0b45018604b902d00b6018481483fb01d2002c8e083ec81d3025c9cf80e908d602e2074c09728d208a417440d9a8d20722011c09701ea03ec01184830775025e06c9183064a2f7c06c80970a660a7435d85c123060c940898a2f01d200c485d8ce481d3036404b829d0d7617048c182fd064a1d6435581f5182e260413c813b0106))) (q (q (ReplayFast.packedGroup 6 0x66c668407b8a96350c1888b2080ef00840188b8b09520b4400180770016045c03d84e5002e4cd43058089004e313a03dc2c926aa1a04353807b15ee30a4188808d25ed01ee164935500f61a6404486cb266a1f8c273910b16160e2465a407b8d8617242e0935500f648c424b408d891a3e4a03bc02100622e2c254800300d61b0c2e485c126aa1a9c03b807b1aca12ac8c482f308f60d4c04486cb0fc220c458a407b8e46085c0db858880ef0b24340864d0d32168c179872306a6022436587e10e921e34a12858b0b0a06c4a2d82bd161603fc491403180ee2f7c010c60700f60cc41a2808d00422e1c31a80308043023403d8343068a00840ff81f112090236052807a80634f840058918804300843e3807b06860d141988681014a20340058425120a246433295c12926162c49c906b26820242010c07b06860d1419885e704a617fc03b80030a661aac39687930c46521c2c58599170e17cc339935520d60bf40cb820f011a2f7453c89290c2a147c048934103720a7c148808300622ce434c92fb0086195401040918c2a3c4c387408da0d619cc2f986ab101a4d0400580831272241449586152ad216141cc83930a9d01ee129934f25be1f945c3876526aa0bf41b640778006268c19c81f500f617fc129934f25be1f8c5c3807726a901ee00183d4805f2964165800b12220d148928681005d01de2f382fd047101261928230807b00f431a8be08047169c192807700d6415c99f85490092008cb054077819a0c940e08e452c1501a637380030ddd013e4c3840f130617fc32f93292a3223da026cf3100d20eb201ec337287100e68688770804b3cc40b58e70802f0cfc1648362802b4aac2a14009807a3b92001c6e30006074c004801519c200942998016804b2e2c0ad82c9004a197c18295a30ebe0daa012ce4d133d005600486e303a6000c36282b3002a2e343f88a30802b14cc00a8039004a276400a825302422e24308869503ba53c453340258a6600e4182865f2bc21f5c3c985e3009a07d41298211032e013c012892d21720e7449590070451013e1828178809b14cc4ec8039860a197caf087d90eca322c0264015802a00e44ef8e4911fd00e6a6181f50602094c0bc893c802b0054299808d0072277c86887cb006254144de4039a98607d418085e704a6002c018829d0d2e54142028207231229c4132904d066a1b1c92f400983a6000c37186ad0a66013c00a803917c200244f98b4704a60b24868832d001600c414e86972a0a472c8c4825b01f63d6a004c5e30a66434488087d90eca00244e880312a0a0abc53c400984a6111c5ee86110d2a0f0ca788331001229e201cc00317c2074c3718003009e024400a865f00ee097c01c91eb053a19e4256823701360e147ea40778cbe01dc11b95e10faa1f643c6876501320b24a1288232926162c04d8bdd229a01ec19e82850ece270a04cc9d115be094c165837080ef178c32f90d1065a57843ea809901362cfc32f95e10faa1e3416494250b16453404f88ef128222bc03b409fabc254cc3ec409b8df2251c5c394c5145502663c688230b322cf434280d2809f33845fb8b4513de0b24343865f063222bc42d8a790faa075c39f87490f1a2edc8fa942509ca162c8a68bed03f201645ee8aef0d2a4d4c14e94f1036200e44a4815b24320af200bc03109de02343568533001600c414e869708fe101431c91cb2312413487483b1009e0a3c1e1861101d202e400b85408123000c0fe407b9296246c4a0872900ef075c53c404d8666033a025c533006100e6100825e802f4a7c2cd401589de001a004c5e3049e0c6442d81f3088e0d443eb4003802e000c3718009011a00e409a8015001609c4025901d1da20134a8286970122349418680dc809b005c0268541000e142a026c003002e002401c800b0dc604d4046801504e2012c80e830d03fe031430c853d23f204740e9404b878602340b8804b277e4d0c031805b077e0214aa687b1085a0542025c00b053a0b0435686970212158431c9281099a012c2a082df00a23f0a01cc6e3000600240be90b5011a05fc83a809b078d00260018017001212e4138921504b61a9401c82c91266299c1a08ed680732e344c1833d1dad002600b84b900060f0c08786e300724f14026807500ee01ec9c481ed001204e406b860c80f709c400b82c1013e04ca03bc07504e22fcc264404d8c2e0f0c67e807703fe013203bc25b00123d1410e403980060f0c01c916d22b2455c0ff8619047e01741e7403980060f0c01c81ff0c32013612380eb28662c1201cc10f009a000c14e83c3002e0b04371825b00ee0c8c06185710072001c4b8874b06f501de001825b021e0f0c04c807705fa01ec824404d80060f0c37192410d2e024412d804d01320bf403b410f802e0b0400186ad23d6043c839814121424aac02d915724821a5c2a0844d097209c42b08853226a070c0c8410f802e000c08782fb04e212e2087d0b500061ab42e886e10c7a1a5c11d86f10a82113408f81610321005608782c9002a2d92087c01519c103ae30c906681374d0c9a4869701d5005e0018017021e044404d93490301026e00b809b021e0464088812500060f0c9a4933726f240b4846825f00c60ef40918970824b4d24a5241118232043c04d812502b20444a524141a78a4282092c1190006) (ReplayFast.packedGroup 6 0x5c16582d1044d00ce3768f02805700ac36280170066332400583ad004500ce00b802b007a0184005868105961b1401981ef00da01ac1a28527248a368413c8cc480d70b2c47b959b25a253cc4bf4033859600ccae2893280c3334c165800b043e57144be402b802e00ac05d8ccc8093005c35281451dc20ebc070402b8016005c25c82d10056261c189803f830a2602015c4b905a20c4c01f804919ae33a40158b908093005c18984b905a206146708cd100562e2a01fc017146a0614517402385a212e477840178046005c04b802e8047008c00b8031a17a04fa017c327046e3c0a011c017012e0124018802f0046018408b803f0181018600b806b0a9100fe01e80171e060c9c24580cd007e0d14030934f08d101863f187e522161d9491a8b11162a446457a403d862e130a011c031005e260c58b8a3119a60c7400b8ce1007a094c78180231dc9016627f89ea807f005c01f40498092005c03585428093005c024809703820334a09960a8093005c04b80310706012402c8061183a306457a817712a1016600b861c8093045c16a8b15033e338201fc06112a100c60058017012d00be00b90a4804331044ec4017802e008400188b68043005c1598117002e000c0108ce480570b2c0178d0500b10086010806b00620c9400586b70006012418482010055008600b80310d720c94010800b000604f403d825305fa08ac1b0803f010252a491195b68093005c01883250016000c09e807b04a601240dd934906e640b42d38e5e80931aac00b80310d720c94035800b000604f403d825300925532010c01700620c9435c86b705fa0084001808900ee273c165800b027a01e43b0908313c101de00b8031064a000c03b808900422c6c12986b90d6e0bf416583710ec61d848418b590f261cb42f382fd01063e8c10785b902c9022600b800319ca005c01883250042000c04482530e7256cc041808d164a0b2c6d390cf1b49023631a8b1a8113005c03dc003146901e6a7a89e08063005c0018a350006005c159802126aa01dc018807927c20cc408b80d1062e335c12982710d561664117872f032e0a8c16083690ec2088433f86850ac2303a03cc0170566045c00b8003056601dc018935500421aac03586751fe6170403c864d1aca42b434790d505a21c8c07c85a715e23b4c6db858108b901e633a93551c7e56b48139029205a169c578807902aa36a203cc1311dcd01de00b800319c901267688541196e1c7411e80b102c100860018ce9002f005c024802100ee260c24d8be080ef005c670807725b21a345c640498672008417e801719c217fc024807703ea49cc1b64077802e28c2024c017049a3382010c021002e01244c1800b053a12a436185c100e6002c6708a311832094c18b809301062f846df930304b5012600b8ce10d56056403b8b17053a12a45188c1900f2094c18b8049021501e60ac8a311832094c18b92d9021619fc34582710ac232aa03bc15926aa005c670827d19a628c401e819b169206b41fe4031a85a045a010c01719c20084254942d022e0a7458b81d51719008600b8ce10062260c1a2802126aa000c5f08b4900ee13d40654077a6aa4cc464693e104e2080c1af805d04aa076c8ab81728063005c670802100162f84119930304b6041c16640218bfe0b6c0808268802f005c517802126aa005c0188339269e28ac2cc80d10fc21a0403c80d300ed01e619c934f1456034434080790baa09942478142806300849aa801714560344018807b011a02244e8408d85920cfc41340898b325154340822126061f84a3789a880f7002c018c02126aa005c515807b006201da03dc02126aa005c515859901a21a0414e84a900624d3c96f87e30fc2040c1cb910b044244644f340218042005c35c933113d6000c4d1801713b1008600586b90d6e0bf400b8a2f004200c403cca2b00ef4b7c1c0882680630d1403c4021804200c44e0817711d900c6164946f0fc21f94841876529ea23aa010c9c9171623ec28590830ec253d200bc003004200c400b82fd0d6e1ae4192800b1716142c03b8b1521061d84017898080ef023458a8cd1067e1a04353854b25ee566c02c847b0e761cfc3a18ff50e8a1d843e487990e1200bc136808901fa26642729564802f00c4010800326aa005c14e9331191a12a42e0807700f60244981825b04660b3412584ba812302244c093e106621b2c3f2876517160b24017407b8ab21a6433d883880ef00c400b93e106624d54010868101222e1c67a807b0592181484b86310fca1c7c3b28077158d0246018801727c20cc499885df04e20084340809105922e742aa9096812300c400b93e106620084922829d095230c41198fee80f700c400b93e106624d540108b8719ea0b249c090970fc61f9439b8765086203b403bd303132600be18b94f4802f4d5401880210d021a9c29982d100f601dc046802f0b4a024416583112a563e3c7cb80ed06a62e2c1338099119e232c4c98cf50c0a425c2cb90e7002e071c3f08251023603fc3c684910929026613383110596008434086a7248a4bdc3ca847b070a124c647806b18c902465738b21164e0b24922408d8cc219945904077867e2e2a017c02100ee0234188952b005d02363408ae714b20b24a94407780424d5403d82d10c2a2e2c03b863d0cf62c5416483111e7a)) (q (ReplayFast.packedGroup 6 0x1de01b8b91222e2f942ac8cdf19d2197c5f88ce480eb1a8c01b40738226331a023c0470e0101b60b48dec807b1dcc77f400f801e00f2035c00f0eed01a6007838a80c3003c0e5405f801e28e202cc00f23b5015e007821c809b003c36b4049801e061a023c00f227d011600786ea807f003c196403b801e261201cc00f172900de0078cea806b003c671402f801e23fa015c00f065500a600781a0804f003c197402385fa114446c402186f2088c071401f801e01a200cc679004d005e01c800f801e00646468017003e00160028116803f008c010800f00320c9400b828906be00640078325002e008c1448021003e342401080170dda3cc200fc019001e0c9400b802305122d24178802104e21aac2b0801f101a4aec01482030b822fcc12a81db0481008e010800f0032005c0ce4021801e006401085c92661008600c800f064a42ac12d8271004219b42d782332092385c1ab802300ea011c1664029801e00641928853093207940d440238032003c1928357169219b4138829d008204e427980d7006e077c0d44021801e50dc00c401f802e0f6a00cc00f002e023400b80bb003e006409d800f053a1aac04b80350d72008c01080290eb60242014c2f70a6e5532010c023003204ec00b80bb003e00d401d8ef3297e0084122860d2a0a1a92011c01f001e025c35c80190276005c05d803500760a74355845b1de64ac410a81450042008c32a82d70da656c41b28552804700ec00b845b1de6051430c86a4804304ec01d8017042a11c400780970d720a74355829301220ab4368845e803f006409d8017003e008405d803b0046096c2d380951de6541428280af01ce10cc06b80d5002e01aa011c019003e0b34007829d0952005c01082b90175008600c8017003e1bb4071401f80ae003c84f806f226a492c05a40198032096c00f80210c32008c063806c8047007c05c4021801e0a7400b86ed228a3914071401f803e003c00b80bb0119007e00c801f002e096c00786ab012e0f1c35c86ed0c3217a200fc0190046005c12d8619001e0a4c04a85a70d56025c35c85e9003e08b42d78504803f14c429a81ae8033006401f8019003e003c14e80170d560084224809d00521b2400386970bf2194ca1695030116504c2b28567029a3c02014c017028a02ea010c017005e02ea00fd21b00323b540078019243e0a7c2448ed10102005c03f8129200e2f7c5178cd103ea17ac109872d0ec60db419a80211571006600f80191da200ac01486a500920722015c017198d00a600f80191da21a94024802b130232a4290808280430cdc0248980803f0064129804d004223dc00f802b143e14840dd402184a63b4402286a5004200a451a402186060082026c25304ea006476886a50093008c014c35902fd008e00b808d001d0066014801920a2038c024813f004628d402c8a308093003c828829f1d8501164f5825317bd00a61e3801900f21a94011d50506b2258200fc0171452094c66340198392003c6d18019003e0824749829f078d007e00c81c91d52005c3768ea5017614d40d783af145d00660e48da31d32082c18189ea801f002c007801f0032008c11b83271d320724224402380464d2400b8019003e004437690b505a2022403b84128047007c00783c68033096c8678019003e003c00590b5046e0c9c77f826f02924d243b98424803f003c00f85a7219e40b4315401f803e006400b800b017650cc09d802303fe18648fc83552156419c11f86970d2a1ae40df92c10b7a44bc22d402380ee006400b800b017604ec0148023008a0b9c0178ed712460d0452c40458032005c05d800f029e4de499b902d285a2e8c022402f802e0622014c00b002e3b8400c80bb02762c5c4c1831300f63b5402482e72789007e00c800b027642f403083d68033005c3768010801f005c01786ed009a44d402f800b00de04e41118cb728d2423401780170d5602ec00780190b9e1b4491f85768033016c02f80170d56007c20581d9048a28f48de400f809a44d402e800b2866494c03981a70052088ca018ed105da07fc0c782f104fe12e400c800f14a50136168802f002e0134376406d8d560414045404d80da01cc85a808900ee0132044c00b084a02b2036c0731da2005c00586ab04b6169c04a941b1c8a451c06382830f2217dc00d83f30b3607a40f5810d040a02c42de861520d6086400c806d17161634797407380160c9c09d8452809b3b440058ee11bce3d140b180291d2900be00b800b005e33840268cc8805f01cc030802e80e7008c00b8ed100161aac798806d138a022430d80b729c601ca044c0170112073c0f14061804642f403040918d56066201ac9730016005ca348cb700de44d49498dcf213e116c02e80e5256646f495a8500805700d4015408d8dda025a044c0170dda028a004c25b001100fe00b803e810704ec752407b8a4232aa03cc0170dd901de20a8023020d01ae5d783010ba609ac4fb845513f9018612d84151dc9011e6b38460807f1bb4772403d81421ba2013d00707260362011c27d001600f400b80bb04fa0b4401e801700460c4c165803e804709f4011803d0a4a1484013802b027600d40938bce8057143408b40278a6a1444286804704fa009c9aa802a804f09f416882fd059609f400b8eef030a313c0158c171952009c130403d84fa) (q (ReplayFast.packedGroup 6 0xbac17391cb265e003c14f8cc50092401c2c885a51e6500be012802980360084006802903a2582c53992ac804b007c12b40218062008401280e3005e1bb2012c021003200c400f80532c16155c01280d7147d008601880191da2008400f8815026e155a010c031004200c476880190dda00241da84c502a500c60028031003e5842018c159002e3eba017c009027500b600c854300960092014c3af0dd9009e014801300210076aa6816b102d006e00f80e2802304ec0024003800600b2002c019000a1abc356835d00f9001600280770032006c44b8005003a006c00c8005002214f444b804b005e1bc4221870d009a12e4213401d89de4772008c0190036225c02580108037006440f91eb00390016013801b053a00c401a91eb000a12bc8e58784806b009c00d829d006200d43784027803200c401a91eb000a06ec174803708fe009c01f804b257d00de0048d08806b1abc6eb8d1d1a6d00c600c801d803e0962001c01d00063992016c1671e1500ae0ae817d0031006e005813b00350076001816d1bc1006e01582e90016006411b93490079005e00b801f0e49005e00c801f06a6005a00cc03b00f200644a180090002007c00d803b00d2015c0279167006d006e00d82531dca169c00e96111b9a0b6200ed4032502582a00cc2db00b5002600f8030800705ac0364001800632a46708001198e00d432f8b8b008201ac00e400180022f7c5c58003195233840da80348003000c654803519c2197c5c5801f063600043e7871700ea3394004804700ce54b455c8c4f02de2602001cce11716000c4c0833d006a0c6c32f82c9000254743ec4003971600b4672833f006a0c6c0018019022e28bc2f78043008a2c542ac8cd903163382022c02d19ca000c5c580350cd60a3415a824920d2313a021ca2f19ca00d48648ab8805b000c00c811708fe1a5c2ce800a80072f7c001830f0069000e00c811703ee000c663801d0f9e11d45ef8035061e07dc5c580db102654144c040018032045c01a91290d6633442f68000803b006408b80352252143c66880018002305a00cc5190069000600e802d00b2401c8a681e70736000443884ad09f63c4402880ee800345340009007003a0e6c78884ac8003000402c802d003a00642e780f680330e6c4388018800345741f7802d200e45340f382610c26000200ec01d229a401c0f380430b56184c8ae83ef005a000601a80010d5e1ab41908080808700748a683e722b5007602c802d200e45340f3839b0cf20fec2458393286a007403980430b5615bc03180451fc63f5c1129343041a064a031c6950c220062021d007229a079c016838c803b401c8a681e7005a01641c69007229a079c1cd85ab003a168c0958a46803b401c8a681e7034e00741cd801901de0ab4237808480830c6c01a402da00e068c8a681e7073617d403185c5095a1944241804107d2010c858841d019201c40168f1109f640cc10a4063a00e068c8a681e70cf203c4079804301be098a02cd007229a079c1cd85f50cf2016403182710346156413085ab1e2235e415f83e724c602ac053829f04e601bc17c406380b211fc803914d03ce0e6c33c806509624d2403186990b560f7426d4063873611fc33c806509624d24357914d22d608d428a812d00c609dc1508579010d0196357847f200e45340f386791e221a640c6851480b301948af805900fe0206015803280ff45348038679073601948c48f110d321ab403f4065810211fc803914d03ce16ac297806481030204803847f0d3207342e24081a2be1ab4014407f88fe0e6c33c85c50c9e4622017c4d123b9006e00d802e806f261c4af807f01021f3c7fa907d006d0206af3897c80ff261c03f85e3061203d44c1407f8a362542034c0690b65013e14e8271040e013a03ac33f00fd00960128f0e806f51bc498401b803623dc18d85130a32045c03a8037068a287c3e887df0de628c418a83e0806f020403c801b11ee276419e831b01061d7c37991291456457c37b9261006d020ea6b8a3080f30c6c00f8078810323dc00d8a3b068a0c6c664926129ae276201fc03f0b3a009a001c0032af101fe18d95d480f70b9c7814079804e3c0a00dc9d900f228c400d89eb055206d4a8589b280370d5c00d8513145101e647b8a310636197ca6b875f0de65784517406780123fe202dc01f002d012e14e86f0808f0d5400dc003229e000cad0801b0dba0024025401b808e000c36d95a100fe2e2c00d8980808f000cad083a680733c0c0a68ea8803732a455c8c4f00f23362004c009000642f40048003027d002634b8047038a0564004831b00360cc43698f031e6247c41738163017e3b446fd401b82b2006c0ae801f2776453c39a401b808e1a5c326863d00ce0454850805b00364854054812e8013011c01c8cc900121a5c0e881c501fe0b2419e807b263a39c43698e6480d745e4ad340478a26007c035804680ff000c9dd40098d2e00241aa801f229d01ee77a86d31dd1002600f800880f306cc304808e80ef007c2a1407580ea28d201bcce9006e2e4445b94d70a361d8460e878d00ed01d601b80750a26333203bc0370cbe15645c88cdf059250948ba84f880eb14cc03a8987006e0c642f78ce90652440203ac0370016333403080750faa1e343e7847500ee045c33480bd19d22e448fa84e50a85) (ReplayFast.packedGroup 3 0x801f0006151400540038016150c003800b0022001400480150006003499b40038032000c00e829a8007001400c8ed1000646cc0a9400d800e002c00886af000a00b4011807a800f002c2998543001a001c030400d8016150cabc800f001a0b6401c8d5b0995003e00585432af2134c0078159002e00aa007c00b0a86003676580b280170084005800f03a2004c006805f0065003e00f800f006232dc956400b804a003c010800b053a05640188da103a2004c8e586ed226a500c00b80f300ba3b9416b8054801f0084005829d0062006c014802f004e368466481d10d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32554 : (runProg 6 (evenMask 217) (s32554,get4 s32554 0) p32554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h45 h46 h64 h78 h80 h86 h91 h96 h109 h111 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32554 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u117 Z1065 117),(R Z5136 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨(R u53 Z2809 53),Z6972,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z228,(R (R Z4482 u45 45) u109 109),Z228,Z228⟩,⟨Z1300,(R Z5232 u124 124),Z1300,Z1300⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3000 57),(R Z7245 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z514,(R Z4920 u86 86),Z514,Z514⟩,⟨(R u32 Z1502 32),(R (R Z5374 u45 45) u109 109),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2291 u124 124),(R Z5860 u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3357,(R (R Z7451 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R (R (R Z5032 u45 45) u109 109) u120 120),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u65 Z1703 65),(R Z5479 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2660,Z6594,Z2660,Z2660⟩,⟨Z3716,(R Z7675 u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4194 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1153,(R Z5158 u86 86),Z1153,Z1153⟩,⟨Z1977,Z5688,Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z7028 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z321,Z4586,Z321,Z321⟩,⟨Z1335,(R Z5273 u120 120),Z1335,Z1335⟩,⟨Z2171,Z5788,Z2171,Z2171⟩,⟨(R Z3075 u64 64),(R (R Z7301 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4945,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u14 Z1519 14),(R Z5404 u120 120),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2408,Z6094,Z2408,Z2408⟩,⟨Z3501,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z892,(R Z5053 u120 120),Z892,Z892⟩,⟨Z1762,(R Z5501 u91 91),Z1762,Z1762⟩,⟨Z2684,Z6759,Z2684,Z2684⟩,⟨Z3792,Z7706,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4274,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1178,(R (R Z5183 u86 86) u120 120),Z1178,Z1178⟩,⟨(R Z2024 u111 111),Z5719,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2932 121),Z7116,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4648 u45 45) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1394,Z5293,Z1394,Z1394⟩,⟨Z2198,(R Z5814 u124 124),Z2198,Z2198⟩,⟨(R Z3208 u110 110),(R (R Z7409 u16 16) u80 80),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z651 u109 109),Z4967,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 Z1561 32),(R Z5424 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R Z6306 u16 16) u80 80),(R (R (R Z2502 u80 80) u110 110) u111 111),(R (R (R Z2502 u80 80) u110 110) u111 111)⟩,⟨Z3568,(R Z7521 u64 64),Z3568,Z3568⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5073 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1817,(R Z5538 u120 120),Z1817,Z1817⟩,⟨(R u117 Z2737 117),Z6820,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3859,(R Z7779 u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4354 u91 91) u120 120),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5211 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2056,(R Z5749 u120 120),Z2056,Z2056⟩,⟨(R u57 Z2948 57),(R (R Z7191 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4720 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1471,(R Z5316 u91 91),Z1471,Z1471⟩,⟨(R Z2240 u111 111),(R (R (R (R Z5832 u45 45) u109 109) u120 120) u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3263 u111 111),(R (R (R Z7431 u16 16) u80 80) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z719,Z5005,Z719,Z719⟩,⟨(R u32 Z1607 32),(R Z5458 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2602,(R Z6398 u64 64),Z2602,Z2602⟩,⟨Z3616,Z7637,Z3616,Z3616⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5101 u86 86) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5563 u45 45) u109 109) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R (R Z6902 u16 16) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3883,(R Z7824 u111 111),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4142 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5143 u86 86),Z1088,Z1088⟩,⟨Z1954,Z5666,Z1954,Z1954⟩,⟨(R u53 Z2819 53),(R Z6981 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4522 u45 45) u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1311,(R (R Z5250 u45 45) u109 109),Z1311,Z1311⟩,⟨(R Z2131 u109 109),(R Z5776 u124 124),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3010 57),Z7259,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z526,Z4926,Z526,Z526⟩,⟨(R u14 Z1506 14),Z5383,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2359 46),(R Z5865 u120 120),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3390,(R (R Z7456 u16 16) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R (R Z5483 u45 45) u91 91) u109 109),Z1729,Z1729⟩,⟨Z2665,Z6634,Z2665,Z2665⟩,⟨Z3729,(R Z7685 u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4217,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1160,Z1160⟩,⟨Z1984,(R Z5694 u120 120),Z1984,Z1984⟩,⟨(R Z2884 u64 64),(R (R Z7053 u16 16) u80 80),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z328,(R Z4608 u120 120),Z328,Z328⟩,⟨Z1339,Z5278,Z1339,Z1339⟩,⟨Z2182,(R (R (R Z5792 u45 45) u109 109) u120 120),Z2182,Z2182⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4952 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5409 u124 124),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2418,Z6150,Z2418,Z2418⟩,⟨Z3528,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R Z913 u86 86),(R (R Z5058 u86 86) u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1782,(R (R Z5506 u91 91) u124 124),Z1782,Z1782⟩,⟨(R Z2716 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3826,(R Z7715 u111 111),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4302 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,(R (R Z5188 u86 86) u120 120),Z1182,Z1182⟩,⟨(R Z2028 u111 111),(R (R Z5725 u45 45) u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2936 121),Z7120,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4662 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1401 32),(R Z5300 u124 124),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2215,(R (R (R Z5820 u45 45) u109 109) u124 124),Z2215,Z2215⟩,⟨(R Z3233 u64 64),(R (R Z7414 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4975 u120 120),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1566,(R Z5430 u91 91),Z1566,Z1566⟩,⟨(R (R Z2506 u80 80) u110 110),(R (R Z6316 u16 16) u80 80),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3575,Z7568,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5084 u86 86) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),(R (R Z5543 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),(R Z6828 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3864,Z7797,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4366 u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R Z5215 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,Z5756,Z2061,Z2061⟩,⟨(R u57 Z2952 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z440,(R Z4904 u86 86),Z440,Z440⟩,⟨Z1478,(R Z5325 u91 91),Z1478,Z1478⟩,⟨Z2248,(R (R (R Z5836 u45 45) u109 109) u124 124),Z2248,Z2248⟩,⟨(R (R Z3313 u96 96) u124 124),(R (R Z7435 u16 16) u80 80),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z723,(R Z5017 u120 120),Z723,Z723⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5462 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2609,Z6470,Z2609,Z2609⟩,⟨Z3633,(R Z7642 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5106 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),(R Z5568 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2758 53),(R (R Z6935 u16 16) u80 80),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z4056,(R Z7842 u64 64),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4158 u45 45) u86 86) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,(R Z5147 u86 86),Z1098,Z1098⟩,⟨Z1966,(R (R Z5680 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u117 Z2843 117),(R Z6989 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z302,(R Z4538 u120 120),Z302,Z302⟩,⟨Z1319,(R (R Z5260 u45 45) u109 109),Z1319,Z1319⟩,⟨Z2140,(R Z5780 u124 124),Z2140,Z2140⟩,⟨(R u57 Z3014 57),(R (R Z7291 u64 64) u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4933 u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1511 32),(R (R Z5391 u45 45) u109 109),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5870 u120 120) u124 124),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨Z3425,(R (R Z7461 u16 16) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R (R (R Z5487 u45 45) u91 91) u109 109),Z1743,Z1743⟩,⟨Z2671,Z6666,Z2671,Z2671⟩,⟨Z3776,Z7689,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4230,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1165,(R (R (R (R Z5169 u45 45) u86 86) u109 109) u124 124),Z1165,Z1165⟩,⟨Z2002,(R Z5698 u120 120),Z2002,Z2002⟩,⟨(R u57 Z2918 57),(R (R Z7072 u16 16) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z333,(R (R Z4626 u45 45) u109 109),Z333,Z333⟩,⟨Z1349,Z5283,Z1349,Z1349⟩,⟨Z2186,Z5797,Z2186,Z2186⟩,⟨Z3158,Z7344,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z602 14),(R Z4957 u91 91),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,(R Z5414 u120 120),Z1553,Z1553⟩,⟨(R Z2425 u45 45),Z6214,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3536,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u111 111),Z3536,Z3536⟩⟩,⟨⟨Z917,(R Z5064 u86 86),Z917,Z917⟩,⟨Z1799,Z5522,Z1799,Z1799⟩,⟨(R u53 Z2722 53),(R (R Z6787 u16 16) u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3830,Z7725,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4328 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1196 32),(R Z5192 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2033,(R (R (R Z5729 u45 45) u109 109) u124 124),Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z7165,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4682 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5304 u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2224,(R (R (R Z5824 u45 45) u109 109) u120 120),Z2224,Z2224⟩,⟨Z3242,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4994 u45 45) u109 109),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1572,(R Z5448 u91 91),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6330 u16 16) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7577 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5088 u86 86) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1836 4),(R Z5555 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z6855 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3874,Z7806,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4386,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1268 121),(R Z5220 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2077 u120 120),(R (R Z5761 u45 45) u109 109),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2956 57),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z476,(R Z4909 u86 86),Z476,Z476⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨Z2270,(R Z5843 u120 120),Z2270,Z2270⟩,⟨Z3317,(R (R (R Z7441 u16 16) u80 80) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z742,(R (R Z5021 u45 45) u109 109),Z742,Z742⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z5468 u91 91),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2623,Z6502,Z2623,Z2623⟩,⟨Z3642,(R Z7649 u111 111),Z3642,Z3642⟩⟩,⟨⟨Z1023,(R (R Z5112 u86 86) u124 124),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5575,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R (R Z6939 u16 16) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4182 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,(R (R Z5154 u86 86) u124 124),Z1135,Z1135⟩,⟨Z1973,(R (R (R Z5684 u45 45) u109 109) u124 124),Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z7010,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z311,Z4562,Z311,Z311⟩,⟨Z1326,Z5266,Z1326,Z1326⟩,⟨Z2151,(R Z5784 u120 120),Z2151,Z2151⟩,⟨(R u121 Z3039 121),(R (R Z7297 u16 16) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4937 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1515 32),(R (R Z5395 u45 45) u109 109),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5986,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨Z3489,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z869,(R Z5047 u120 120),Z869,Z869⟩,⟨Z1750,(R (R Z5496 u91 91) u124 124),Z1750,Z1750⟩,⟨Z2677,(R (R Z6716 u16 16) u80 80),Z2677,Z2677⟩,⟨Z3784,(R Z7696 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1172,(R Z5176 u86 86),Z1172,Z1172⟩,⟨Z2009,(R Z5706 u124 124),Z2009,Z2009⟩,⟨(R u57 Z2928 57),(R (R (R Z7079 u16 16) u80 80) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4639 u45 45) u109 109) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1364,(R (R (R Z5288 u45 45) u109 109) u120 120),Z1364,Z1364⟩,⟨Z2190,Z5806,Z2190,Z2190⟩,⟨Z3199,(R (R Z7399 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4961 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R Z5419 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2459,Z6286,Z2459,Z2459⟩,⟨Z3543,Z7503,Z3543,Z3543⟩⟩,⟨⟨Z956,(R (R Z5069 u86 86) u120 120),Z956,Z956⟩,⟨Z1813,(R Z5529 u124 124),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3837,(R Z7751 u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4336 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5204 u120 120),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2044,(R Z5744 u124 124),Z2044,Z2044⟩,⟨(R u121 Z2944 121),(R (R Z7173 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4694 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5310 u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2236 u111 111),(R (R (R Z5828 u45 45) u109 109) u120 120),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3258 u111 111),(R (R Z7426 u16 16) u80 80),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z705,Z5000,Z705,Z705⟩,⟨Z1599,(R Z5453 u91 91),Z1599,Z1599⟩,⟨Z2576,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2576,Z2576⟩,⟨Z3596,(R Z7615 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1851 68),(R (R Z5559 u45 45) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),(R Z6873 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3879,(R Z7817 u64 64),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4410 u124 124),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1280 121),(R (R Z5227 u45 45) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2082 u120 120),(R (R (R Z5765 u45 45) u109 109) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2980 121),(R Z7237 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4914 u86 86),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1498,Z5362,Z1498,Z1498⟩,⟨Z2279,Z5855,Z2279,Z2279⟩,⟨Z3351,(R (R Z7445 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z752 u80 80),Z5028,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u65 Z1692 65),(R (R (R Z5473 u45 45) u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6526,Z2645,Z2645⟩,⟨Z3684,Z7661,Z3684,Z3684⟩⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5130 u45 45) u86 86) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1919 u109 109),(R Z5583 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z6944 u16 16) u80 80),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4126 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1067 117),(R Z5139 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u46 Z1939 46),Z5657,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2810 53),Z6973,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z248 14),Z4490,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1302,Z5233,Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R Z5770 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3001 57),Z7250,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z515,Z4921,Z515,Z515⟩,⟨(R u32 (R u14 Z1503 14) 32),(R Z5379 u124 124),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R Z2292 u124 124),(R Z5861 u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3359,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z757 u111 111),(R (R (R Z5033 u45 45) u109 109) u124 124),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1706,(R Z5480 u91 91),Z1706,Z1706⟩,⟨Z2661,Z6622,Z2661,Z2661⟩,⟨Z3719,(R Z7679 u111 111),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4198,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R (R Z5161 u86 86) u120 120),Z1155,Z1155⟩,⟨Z1978,(R Z5689 u120 120),Z1978,Z1978⟩,⟨(R Z2881 u64 64),(R (R Z7035 u64 64) u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z322,(R (R Z4590 u45 45) u109 109),Z322,Z322⟩,⟨Z1336,(R Z5274 u124 124),Z1336,Z1336⟩,⟨Z2176,(R (R Z5789 u45 45) u109 109),Z2176,Z2176⟩,⟨(R Z3078 u64 64),(R (R Z7302 u16 16) u80 80),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4948 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1520 14),(R Z5405 u124 124),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2409,(R (R Z6110 u16 16) u80 80),Z2409,Z2409⟩,⟨Z3503,(R (R Z7474 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z899,(R Z5054 u124 124),Z899,Z899⟩,⟨Z1763,(R Z5502 u91 91),Z1763,Z1763⟩,⟨Z2696,(R (R Z6764 u16 16) u80 80),Z2696,Z2696⟩,⟨Z3803,Z7707,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4282 u45 45) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1179,(R (R Z5184 u86 86) u124 124),Z1179,Z1179⟩,⟨(R Z2025 u111 111),Z5720,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2933 121),(R Z7117 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4650,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1395 32),(R Z5294 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2202,(R (R Z5817 u45 45) u109 109),Z2202,Z2202⟩,⟨(R Z3209 u110 110),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4971 u45 45) u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1562 32),(R Z5425 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R Z6309 u16 16) u80 80),(R (R (R Z2503 u80 80) u110 110) u111 111),(R (R (R Z2503 u80 80) u110 110) u111 111)⟩,⟨Z3570,(R (R Z7565 u64 64) u111 111),Z3570,Z3570⟩⟩,⟨⟨(R Z969 u91 91),(R Z5074 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,(R Z5539 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6821,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3860,(R Z7784 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4356 u91 91) u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5212 u91 91),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2057,(R Z5750 u124 124),Z2057,Z2057⟩,⟨(R u57 Z2949 57),(R (R Z7192 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4722 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1474,(R (R (R Z5319 u45 45) u91 91) u109 109),Z1474,Z1474⟩,⟨(R Z2241 u111 111),(R (R (R Z5833 u45 45) u109 109) u120 120),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3293,(R (R Z7432 u16 16) u80 80),Z3293,Z3293⟩⟩,⟨⟨Z720,Z5011,Z720,Z720⟩,⟨(R u32 Z1608 32),(R Z5459 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2605,Z6402,Z2605,Z2605⟩,⟨Z3617,Z7638,Z3617,Z3617⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5103 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R (R Z5564 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z6914 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3884,(R (R Z7831 u64 64) u111 111),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4148 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1090,(R (R Z5144 u86 86) u120 120),Z1090,Z1090⟩,⟨Z1957,Z5667,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z6982,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4524 u45 45) u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1313,Z5251,Z1313,Z1313⟩,⟨Z2136,Z5777,Z2136,Z2136⟩,⟨(R u57 Z3011 57),Z7272,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z532,Z4927,Z532,Z532⟩,⟨(R u14 Z1508 14),(R Z5386 u120 120),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 Z2360 46),(R Z5866 u124 124),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3417,(R (R (R Z7458 u16 16) u80 80) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R Z5038 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R (R (R Z5484 u45 45) u91 91) u109 109) u120 120),Z1734,Z1734⟩,⟨Z2666,(R Z6642 u111 111),Z2666,Z2666⟩,⟨Z3754,(R (R Z7686 u64 64) u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4219,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1161,Z1161⟩,⟨Z1986,(R Z5695 u124 124),Z1986,Z1986⟩,⟨(R Z2885 u64 64),(R (R Z7068 u16 16) u80 80),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z329,Z4620,Z329,Z329⟩,⟨Z1340,Z5280,Z1340,Z1340⟩,⟨(R Z2183 u110 110),(R (R (R Z5793 u45 45) u109 109) u124 124),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7332,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4954 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5410,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2419,Z6162,Z2419,Z2419⟩,⟨Z3530,(R (R (R Z7480 u16 16) u80 80) u111 111),Z3530,Z3530⟩⟩,⟨⟨Z914,(R Z5059 u86 86),Z914,Z914⟩,⟨Z1787,(R (R Z5507 u91 91) u124 124),Z1787,Z1787⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z6784 u16 16) u80 80),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,⟨Z3827,(R Z7720 u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4306,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 Z1184 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2029 u111 111),(R (R Z5726 u45 45) u109 109),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2937 121),Z7123,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4677 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1407 32),Z5301,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2217,(R (R Z5821 u45 45) u109 109),Z2217,Z2217⟩,⟨(R Z3234 u64 64),(R (R Z7417 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4977,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1568,(R Z5443 u91 91),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6318 u16 16) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,Z7569,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5085 u86 86) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1831 4),(R Z5547 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),Z6830,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3866,(R Z7800 u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4368 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u57 Z1244 57),(R Z5217 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2065,(R Z5757 u120 120),Z2065,Z2065⟩,⟨(R u57 Z2953 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4905 u86 86),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1479,(R Z5326 u91 91),Z1479,Z1479⟩,⟨Z2254,(R (R Z5837 u45 45) u109 109),Z2254,Z2254⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7436 u16 16) u80 80),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z724,(R Z5018 u124 124),Z724,Z724⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z5463 u91 91),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2610,Z6486,Z2610,Z2610⟩,⟨Z3635,Z7643,Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5570,Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R (R Z6936 u16 16) u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨(R Z4064 u91 91),(R (R Z7847 u64 64) u111 111),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1100,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1100,Z1100⟩,⟨Z1969,(R (R Z5681 u45 45) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2844 117),Z6999,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z303,(R Z4540 u120 120),Z303,Z303⟩,⟨Z1320,Z5261,Z1320,Z1320⟩,⟨(R u46 Z2141 46),Z5781,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z3015 57),(R (R Z7293 u16 16) u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4934 u124 124),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R (R Z5392 u45 45) u109 109),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R Z5871 u120 120),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨Z3427,(R (R Z7462 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R Z5043 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R (R Z5490 u91 91) u120 120),Z1744,Z1744⟩,⟨Z2672,(R Z6678 u111 111),Z2672,Z2672⟩,⟨Z3778,Z7692,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4234,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1166,(R (R (R Z5170 u45 45) u86 86) u109 109),Z1166,Z1166⟩,⟨Z2003,(R Z5699 u124 124),Z2003,Z2003⟩,⟨(R u57 Z2920 57),(R (R Z7073 u16 16) u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,(R (R (R Z4634 u45 45) u109 109) u120 120),Z334,Z334⟩,⟨Z1353,(R (R Z5285 u45 45) u109 109),Z1353,Z1353⟩,⟨(R Z2187 u110 110),(R Z5798 u120 120),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3180 u64 64),(R Z7359 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z637,(R (R (R Z4958 u45 45) u91 91) u109 109),Z637,Z637⟩,⟨(R u32 Z1554 32),(R Z5415 u124 124),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2454,(R Z6222 u111 111),Z2454,Z2454⟩,⟨Z3538,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3538,Z3538⟩⟩,⟨⟨Z935,(R (R (R Z5065 u45 45) u86 86) u109 109),Z935,Z935⟩,⟨Z1802,(R (R Z5524 u45 45) u109 109),Z1802,Z1802⟩,⟨(R u53 Z2723 53),(R (R Z6788 u16 16) u80 80),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3832,(R (R Z7731 u64 64) u111 111),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4330 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1197 32),(R Z5193 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2036,(R (R Z5730 u45 45) u109 109),Z2036,Z2036⟩,⟨(R u121 Z2941 121),(R Z7166 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5305,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2225,(R (R (R Z5825 u45 45) u109 109) u124 124),Z2225,Z2225⟩,⟨Z3244,(R (R Z7423 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4995,(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1593,(R Z5449 u91 91),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6338 u16 16) u80 80) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3593,Z7582,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5090 u86 86) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1837 4),(R Z5556 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),Z6857,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3875,(R Z7807 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4390 u45 45) u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1270 121),(R Z5221 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2079 u120 120),(R (R Z5762 u45 45) u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2977 121),Z7221,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z482,(R Z4911 u86 86),Z482,Z482⟩,⟨Z1495,Z5339,Z1495,Z1495⟩,⟨Z2272,(R Z5849 u120 120),Z2272,Z2272⟩,⟨Z3331,(R (R Z7442 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z743,Z5024,Z743,Z743⟩,⟨Z1659,(R (R Z5470 u91 91) u124 124),Z1659,Z1659⟩,⟨Z2634,Z6506,Z2634,Z2634⟩,⟨Z3644,Z7650,Z3644,Z3644⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5113 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1907 117),Z5576,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),(R (R Z6940 u16 16) u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4186 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,(R Z5155 u86 86),Z1137,Z1137⟩,⟨(R Z1974 u110 110),(R (R Z5685 u45 45) u109 109),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2848 117),(R Z7013 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z315,Z4566,Z315,Z315⟩,⟨Z1328,Z5268,Z1328,Z1328⟩,⟨(R u46 Z2154 46),(R Z5785 u120 120),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3072,(R (R Z7298 u16 16) u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),Z4938,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5396 u45 45) u109 109),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨(R u46 (R u14 Z2368 14) 46),Z6006,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨Z3491,(R (R Z7468 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z882,(R Z5048 u124 124),Z882,Z882⟩,⟨Z1755,(R Z5498 u91 91),Z1755,Z1755⟩,⟨Z2678,(R (R Z6733 u16 16) u80 80),Z2678,Z2678⟩,⟨Z3786,Z7699,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4246,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1175,(R Z5177 u86 86),Z1175,Z1175⟩,⟨Z2010,(R (R Z5709 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R (R Z7080 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4642 u45 45) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1365,(R (R (R Z5289 u45 45) u109 109) u124 124),Z1365,Z1365⟩,⟨Z2193,(R Z5808 u124 124),Z2193,Z2193⟩,⟨(R Z3205 u110 110),(R (R Z7400 u16 16) u80 80),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4963 u91 91) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1558 32),(R Z5420 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2465 46),(R (R Z6294 u16 16) u80 80),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5070 u86 86) u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨(R u53 Z2732 53),Z6795,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3841,Z7757,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4338 u45 45) u91 91) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5206,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2050,Z5745,Z2050,Z2050⟩,⟨(R u121 Z2945 121),Z7183,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4696 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z5311 u124 124),Z1447,Z1447⟩,⟨(R Z2237 u111 111),(R (R (R Z5829 u45 45) u109 109) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3259,(R (R Z7427 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z716,Z5001,Z716,Z716⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5454 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2581,Z2581⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5097 u86 86) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),(R (R Z5560 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z6877 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3880,(R Z7820 u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4414,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1282 u91 91),Z5228,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2083,(R (R Z5766 u45 45) u109 109),Z2083,Z2083⟩,⟨(R u121 Z2981 121),Z7241,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4917 u86 86) u120 120),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1499,(R (R Z5365 u45 45) u109 109),Z1499,Z1499⟩,⟨Z2281,Z5856,Z2281,Z2281⟩,⟨Z3352,(R (R Z7447 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z5029 u45 45) u109 109),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u65 Z1694 65),(R Z5474 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z6529 u64 64),Z2646,Z2646⟩,⟨Z3691,(R Z7666 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5131 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1924,(R Z5584 u124 124),Z1924,Z1924⟩,⟨Z2806,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2806,Z2806⟩,(R Z4108 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4130 u86 86) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1069 117),(R (R (R Z5140 u45 45) u86 86) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u46 Z1942 46),(R Z5660 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2817 53),Z6976,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4502 u124 124),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1305,Z5234,Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5774,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3002 57),Z7252,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z517,(R Z4922 u91 91),Z517,Z517⟩,⟨(R u32 Z1504 32),Z5381,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2293 u124 124),Z5862,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R (R Z7454 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z811,(R (R Z5034 u45 45) u109 109),Z811,Z811⟩,⟨Z1712,(R (R (R Z5481 u45 45) u91 91) u109 109),Z1712,Z1712⟩,⟨Z2662,(R Z6626 u64 64),Z2662,Z2662⟩,⟨Z3721,Z7680,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1157,(R Z5163 u86 86),Z1157,Z1157⟩,⟨Z1981,Z5692,Z1981,Z1981⟩,⟨Z2882,(R (R Z7038 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z323,Z4598,Z323,Z323⟩,⟨Z1337,Z5275,Z1337,Z1337⟩,⟨Z2177,(R (R Z5790 u45 45) u109 109),Z2177,Z2177⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7304 u16 16) u80 80) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4949 u124 124),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z5407,Z1533,Z1533⟩,⟨Z2410,Z6125,Z2410,Z2410⟩,⟨Z3505,(R (R (R Z7476 u16 16) u80 80) u111 111),Z3505,Z3505⟩⟩,⟨⟨Z905,(R Z5055 u124 124),Z905,Z905⟩,⟨Z1765,(R (R Z5504 u91 91) u120 120),Z1765,Z1765⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z6781 u16 16) u80 80),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,⟨Z3806,Z7712,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4290,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1180,(R Z5185 u86 86),Z1180,Z1180⟩,⟨Z2026,(R Z5721 u120 120),Z2026,Z2026⟩,⟨(R u121 Z2934 121),Z7118,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4652,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1398,Z5298,Z1398,Z1398⟩,⟨Z2207,(R (R Z5818 u45 45) u109 109),Z2207,Z2207⟩,⟨Z3211,(R (R Z7411 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z658 14),Z4972,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u32 Z1563 32),(R (R Z5427 u91 91) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R Z6310 u16 16) u80 80),(R (R (R Z2504 u80 80) u110 110) u111 111),(R (R (R Z2504 u80 80) u110 110) u111 111)⟩,⟨Z3572,(R Z7566 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z970,(R (R (R Z5080 u45 45) u86 86) u109 109),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5540,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6823,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3861,Z7789,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4358 u91 91) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1235,(R Z5213 u91 91),Z1235,Z1235⟩,⟨Z2058,(R Z5751 u124 124),Z2058,Z2058⟩,⟨(R u57 Z2950 57),(R (R Z7193 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4726 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1475,(R Z5320 u91 91),Z1475,Z1475⟩,⟨Z2242,(R (R (R Z5834 u45 45) u109 109) u120 120),Z2242,Z2242⟩,⟨(R (R Z3311 u120 120) u124 124),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨Z721,(R (R Z5013 u45 45) u109 109),Z721,Z721⟩,⟨(R u32 Z1611 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2607,Z6406,Z2607,Z2607⟩,⟨Z3619,(R Z7640 u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5104 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1862 68),(R (R Z5565 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R (R Z6917 u16 16) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3886,(R Z7834 u111 111),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,(R (R Z5145 u86 86) u124 124),Z1093,Z1093⟩,⟨Z1962,(R Z5669 u124 124),Z1962,Z1962⟩,⟨(R u53 Z2821 53),Z6985,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z281,Z4530,Z281,Z281⟩,⟨Z1314,(R Z5254 u120 120),Z1314,Z1314⟩,⟨(R u46 Z2137 46),Z5778,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z3012 57),(R Z7275 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4929 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5867 u124 124),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨Z3418,(R (R Z7459 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R (R (R (R Z5485 u45 45) u91 91) u109 109) u124 124),Z1735,Z1735⟩,⟨Z2667,Z6654,Z2667,Z2667⟩,⟨Z3756,(R Z7687 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4220,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1163,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1163,Z1163⟩,⟨Z1995,Z5696,Z1995,Z1995⟩,⟨(R u57 Z2914 57),(R (R Z7070 u16 16) u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z330,(R (R Z4622 u45 45) u109 109),Z330,Z330⟩,⟨Z1346,(R Z5281 u120 120),Z1346,Z1346⟩,⟨(R Z2184 u110 110),(R (R Z5794 u45 45) u109 109),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7333,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4955 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R Z5412 u120 120) u124 124),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨Z2420,(R (R Z6174 u16 16) u80 80),Z2420,Z2420⟩,⟨Z3531,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z915 u86 86),(R Z5061 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1788,(R Z5508 u91 91),Z1788,Z1788⟩,⟨(R (R Z2718 u120 120) u124 124),(R (R Z6785 u16 16) u80 80),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3828,(R Z7722 u64 64),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4310,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1186,(R (R Z5190 u86 86) u124 124),Z1186,Z1186⟩,⟨Z2030,(R (R Z5727 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u121 Z2938 121),(R Z7127 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z384 u80 80),(R Z4678 u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u32 Z1413 32),Z5302,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2219,(R (R Z5822 u45 45) u109 109),Z2219,Z2219⟩,⟨(R Z3235 u64 64),(R (R Z7418 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4978,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1570,(R (R (R Z5446 u45 45) u91 91) u109 109),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6322 u16 16) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,Z7572,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z980 4),(R Z5086 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1833 4),Z5549,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z6831,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3868,Z7801,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4380,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1245 57),(R (R Z5218 u91 91) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z5758 u124 124),Z2067,Z2067⟩,⟨(R u57 Z2954 57),(R (R (R Z7199 u16 16) u80 80) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z464,(R (R Z4906 u86 86) u91 91),Z464,Z464⟩,⟨Z1481,Z5333,Z1481,Z1481⟩,⟨Z2264,Z5838,Z2264,Z2264⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z7438 u16 16) u80 80),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z725,Z5019,Z725,Z725⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z5465 u45 45) u91 91) u109 109),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2611,(R Z6489 u64 64),Z2611,Z2611⟩,⟨Z3637,Z7645,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5108 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),(R Z5573 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2761 53),(R (R Z6937 u16 16) u80 80),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z4066,(R (R Z7852 u64 64) u111 111),Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4174 u86 86) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1102,(R Z5150 u86 86),Z1102,Z1102⟩,⟨(R Z1971 u110 110),(R (R Z5682 u45 45) u109 109),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2845 117),(R Z7006 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z304,Z4552,Z304,Z304⟩,⟨Z1322,Z5263,Z1322,Z1322⟩,⟨(R u46 Z2147 46),Z5782,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z3036 121),(R (R Z7295 u16 16) u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4935,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1513 32),(R (R (R Z5393 u45 45) u109 109) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u46 Z2365 46),(R Z5872 u124 124),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3456,(R (R (R Z7465 u16 16) u80 80) u111 111),Z3456,Z3456⟩⟩,⟨⟨Z859,(R Z5044 u124 124),Z859,Z859⟩,⟨Z1746,(R Z5492 u91 91),Z1746,Z1746⟩,⟨Z2673,(R Z6702 u111 111),Z2673,Z2673⟩,⟨Z3780,(R Z7694 u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4238 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1167,Z1167⟩,⟨Z2004,Z5700,Z2004,Z2004⟩,⟨(R u57 Z2922 57),(R (R Z7075 u16 16) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4636 u45 45) u109 109) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1358,(R (R Z5286 u45 45) u109 109),Z1358,Z1358⟩,⟨(R Z2188 u110 110),(R Z5803 u120 120),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3195,Z7360,Z3195,Z3195⟩⟩,⟨⟨Z639,(R Z4959 u91 91),Z639,Z639⟩,⟨(R u32 Z1555 32),(R Z5416 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2455 46),(R (R Z6234 u16 16) u80 80),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3539,Z7501,Z3539,Z3539⟩⟩,⟨⟨Z938,(R Z5066 u86 86),Z938,Z938⟩,⟨Z1805,Z5525,Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R (R (R Z6790 u16 16) u80 80) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3833,(R Z7732 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4333 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),Z5197,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R (R Z5731 u45 45) u109 109),Z2038,Z2038⟩,⟨(R u121 Z2942 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4690,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5308 u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2230,(R (R Z5826 u45 45) u109 109),Z2230,Z2230⟩,⟨Z3246,(R (R Z7424 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4997,(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,⟨Z1594,(R (R Z5450 u91 91) u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6340 u16 16) u80 80) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3594,Z7586,Z3594,Z3594⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5091 u86 86) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z5557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z6861,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3876,Z7810,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4398,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1271 121),Z5224,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2080 u120 120),(R (R Z5763 u45 45) u109 109),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2978 121),Z7227,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4912 u86 86),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1496,(R (R Z5355 u45 45) u109 109),Z1496,Z1496⟩,⟨Z2273,(R Z5853 u120 120),Z2273,Z2273⟩,⟨Z3339,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z745,(R Z5025 u120 120),Z745,Z745⟩,⟨(R u1 Z1663 1),(R Z5471 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6513,Z2635,Z2635⟩,⟨Z3647,(R Z7651 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5114 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1909 117),Z5579,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2785 117),(R (R Z6941 u16 16) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4090 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4188 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R Z5156 u86 86),Z1146,Z1146⟩,⟨(R Z1975 u110 110),(R (R Z5686 u45 45) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2866,(R Z7021 u64 64),Z2866,Z2866⟩⟩,⟨⟨Z316,(R Z4574 u120 120),Z316,Z316⟩,⟨Z1330,(R (R Z5269 u45 45) u109 109),Z1330,Z1330⟩,⟨Z2164,(R Z5786 u124 124),Z2164,Z2164⟩,⟨(R Z3073 u64 64),(R (R Z7299 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4940,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u14 Z1517 14),Z5401,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2406,Z6022,Z2406,Z2406⟩,⟨Z3495,(R (R (R Z7471 u16 16) u80 80) u111 111),Z3495,Z3495⟩⟩,⟨⟨Z885,Z5049,Z885,Z885⟩,⟨Z1760,(R (R Z5499 u91 91) u120 120),Z1760,Z1760⟩,⟨Z2679,Z6740,Z2679,Z2679⟩,⟨Z3787,Z7700,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4250,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1176,(R (R Z5179 u86 86) u120 120),Z1176,Z1176⟩,⟨Z2013,(R Z5713 u120 120),Z2013,Z2013⟩,⟨(R u121 Z2930 121),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4644 u45 45) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1366,(R (R Z5290 u45 45) u109 109),Z1366,Z1366⟩,⟨Z2194,(R Z5812 u120 120),Z2194,Z2194⟩,⟨Z3206,(R (R Z7401 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4964 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1559 32),(R Z5422 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2497,(R (R Z6298 u16 16) u80 80),Z2497,Z2497⟩,⟨Z3564,Z7512,Z3564,Z3564⟩⟩,⟨⟨Z966,(R Z5071 u86 86),Z966,Z966⟩,⟨Z1815,(R (R Z5534 u45 45) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z6798,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3854,(R Z7760 u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4346 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1231 u86 86) u120 120),Z5207,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2052,Z5746,Z2052,Z2052⟩,⟨Z2946,(R (R Z7189 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z424 65),(R Z4714 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,Z5312,Z1469,Z1469⟩,⟨(R Z2238 u111 111),(R (R Z5830 u45 45) u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3260 u111 111),(R (R Z7428 u16 16) u80 80),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z717,Z5002,Z717,Z717⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5455 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2582,Z6358,Z2582,Z2582⟩,⟨Z3614,Z7634,Z3614,Z3614⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5099 u86 86) u91 91) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R (R Z5561 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6883 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3881,Z7821,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4418,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1288,Z5229,Z1288,Z1288⟩,⟨(R u57 Z2086 57),(R (R Z5767 u45 45) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2982 121),Z7242,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z493,(R (R Z4918 u86 86) u124 124),Z493,Z493⟩,⟨Z1500,(R Z5370 u124 124),Z1500,Z1500⟩,⟨(R Z2289 u124 124),(R Z5858 u120 120),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3353,(R (R Z7448 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R (R Z5030 u45 45) u109 109),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5477 u91 91) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6530 u64 64),Z2648,Z2648⟩,⟨Z3692,(R Z7670 u111 111),Z3692,Z3692⟩⟩,⟨⟨(R u117 Z1062 117),(R (R Z5134 u86 86) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1928,(R Z5585 u124 124),Z1928,Z1928⟩,⟨(R u53 Z2807 53),Z6964,(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4112 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4134 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u86 86),(R Z5141 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1951,(R (R Z5664 u45 45) u109 109),Z1951,Z1951⟩,⟨(R u53 Z2818 53),(R Z6979 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z277 u86 86),Z4520,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1310,Z5247,Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z5775 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3003 57),(R Z7254 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z523,Z4925,Z523,Z523⟩,⟨Z1505,(R (R Z5382 u45 45) u109 109),Z1505,Z1505⟩,⟨(R Z2294 u124 124),(R Z5864 u120 120),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3386,(R (R Z7455 u16 16) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5035 u45 45) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,(R (R (R Z5482 u45 45) u91 91) u109 109),Z1720,Z1720⟩,⟨Z2663,Z6630,Z2663,Z2663⟩,⟨Z3725,(R Z7681 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4214,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,(R Z5164 u86 86),Z1158,Z1158⟩,⟨Z1982,Z5693,Z1982,Z1982⟩,⟨(R Z2883 u64 64),Z7048,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z327,Z4604,Z327,Z327⟩,⟨Z1338,(R (R Z5277 u45 45) u109 109),Z1338,Z1338⟩,⟨Z2178,(R (R Z5791 u45 45) u109 109),Z2178,Z2178⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7305 u16 16) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4951,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),(R Z5408 u120 120),(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨Z2411,Z6127,Z2411,Z2411⟩,⟨Z3527,(R (R Z7477 u16 16) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z911 u86 86),(R Z5057 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1771,(R (R Z5505 u91 91) u120 120),Z1771,Z1771⟩,⟨(R (R Z2714 u120 120) u124 124),(R (R Z6782 u16 16) u80 80),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,⟨Z3823,Z7713,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1181,(R Z5186 u86 86),Z1181,Z1181⟩,⟨(R Z2027 u111 111),(R Z5722 u124 124),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2935 121),Z7119,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4656,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1400 32),(R Z5299 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2212,(R (R (R Z5819 u45 45) u109 109) u120 120),Z2212,Z2212⟩,⟨(R Z3232 u64 64),(R (R Z7412 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z4973,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1564,(R Z5429 u91 91),Z1564,Z1564⟩,⟨(R (R Z2505 u80 80) u111 111),(R (R Z6314 u16 16) u80 80),(R (R Z2505 u80 80) u111 111),(R (R Z2505 u80 80) u111 111)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z973 4),(R Z5081 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5542,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2740 117),Z6827,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3862,(R (R Z7795 u64 64) u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4362 u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5214 u45 45) u91 91) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2060,(R (R Z5753 u45 45) u109 109),Z2060,Z2060⟩,⟨(R u57 Z2951 57),(R (R Z7195 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z436,Z4730,Z436,Z436⟩,⟨Z1476,(R (R Z5323 u91 91) u120 120),Z1476,Z1476⟩,⟨Z2245,(R (R (R Z5835 u45 45) u109 109) u124 124),Z2245,Z2245⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z7434 u16 16) u80 80),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z722,Z5016,Z722,Z722⟩,⟨(R u32 Z1617 32),(R (R Z5461 u91 91) u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2608,Z6450,Z2608,Z2608⟩,⟨Z3620,Z7641,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5105 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1863 68),Z5566,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2757 53),(R (R Z6934 u16 16) u80 80),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨(R Z4052 u86 86),(R (R Z7841 u64 64) u111 111),(R Z4052 u86 86),(R Z4052 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4156 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1097,(R Z5146 u86 86),Z1097,Z1097⟩,⟨Z1963,(R (R Z5672 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6986,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z301,Z4536,Z301,Z301⟩,⟨Z1317,Z5259,Z1317,Z1317⟩,⟨Z2138,(R Z5779 u120 120),Z2138,Z2138⟩,⟨(R u57 Z3013 57),(R Z7280 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z541,Z4930,Z541,Z541⟩,⟨(R u14 Z1510 14),(R (R Z5390 u45 45) u109 109),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2362 46),(R (R Z5869 u120 120) u124 124),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3422,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),Z5041,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1738,(R (R (R Z5486 u45 45) u91 91) u109 109),Z1738,Z1738⟩,⟨Z2668,(R Z6662 u111 111),Z2668,Z2668⟩,⟨Z3763,Z7688,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4222 u45 45) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1164,(R (R (R (R Z5168 u45 45) u86 86) u109 109) u120 120),Z1164,Z1164⟩,⟨Z1998,Z5697,Z1998,Z1998⟩,⟨(R u57 Z2916 57),(R (R Z7071 u16 16) u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z332,(R (R Z4624 u45 45) u109 109),Z332,Z332⟩,⟨Z1347,(R Z5282 u124 124),Z1347,Z1347⟩,⟨(R Z2185 u110 110),(R (R Z5795 u45 45) u109 109),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7342 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z599,(R Z4956 u91 91),Z599,Z599⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5413 u120 120),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨Z2421,Z6206,Z2421,Z2421⟩,⟨Z3534,(R (R (R Z7486 u16 16) u80 80) u111 111),Z3534,Z3534⟩⟩,⟨⟨(R Z916 u86 86),(R Z5062 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1789,Z5521,Z1789,Z1789⟩,⟨(R u53 Z2721 53),(R (R Z6786 u16 16) u80 80),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3829,(R Z7724 u111 111),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4314 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1191 32),(R (R Z5191 u86 86) u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2032,(R (R (R Z5728 u45 45) u109 109) u120 120),Z2032,Z2032⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,(R Z4679 u120 120),Z387,Z387⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5303 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2223,(R (R Z5823 u45 45) u109 109),Z2223,Z2223⟩,⟨Z3237,(R (R Z7421 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z669 14),Z4991,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1571,(R Z5447 u91 91),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6326 u16 16) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z982 4),(R Z5087 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1834 4),(R (R Z5551 u45 45) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),Z6833,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3873,(R Z7805 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4382,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1248 57),(R (R Z5219 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2071,Z5759,Z2071,Z2071⟩,⟨(R u57 Z2955 57),(R (R Z7200 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z470,(R Z4907 u86 86),Z470,Z470⟩,⟨Z1485,(R Z5336 u120 120),Z1485,Z1485⟩,⟨Z2269,Z5841,Z2269,Z2269⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z7439 u16 16) u80 80),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R Z730 u16 16),Z5020,(R Z730 u16 16),(R Z730 u16 16)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5466 u91 91),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2613,Z6494,Z2613,Z2613⟩,⟨Z3641,Z7646,Z3641,Z3641⟩⟩,⟨⟨Z1018,(R (R Z5111 u86 86) u120 120),Z1018,Z1018⟩,⟨(R u117 Z1900 117),(R Z5574 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R (R Z6938 u16 16) u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4178 u86 86) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R (R Z5153 u86 86) u120 120),Z1129,Z1129⟩,⟨(R Z1972 u110 110),(R (R (R Z5683 u45 45) u109 109) u120 120),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2846 117),Z7009,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z310,(R (R Z4558 u45 45) u109 109),Z310,Z310⟩,⟨Z1325,(R Z5265 u124 124),Z1325,Z1325⟩,⟨(R u46 Z2149 46),(R (R Z5783 u120 120) u124 124),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z3037 121),(R (R Z7296 u16 16) u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4936,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R (R (R Z5394 u45 45) u109 109) u124 124),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R Z5970 u16 16) u80 80),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨Z3460,(R (R Z7466 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z864,Z5046,Z864,Z864⟩,⟨Z1749,(R (R Z5495 u91 91) u120 120),Z1749,Z1749⟩,⟨Z2674,(R Z6710 u64 64),Z2674,Z2674⟩,⟨Z3783,Z7695,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4240 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1169,(R (R Z5174 u86 86) u120 120),Z1169,Z1169⟩,⟨Z2007,(R (R Z5702 u120 120) u124 124),Z2007,Z2007⟩,⟨(R u57 Z2927 57),(R (R Z7076 u16 16) u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4638 u45 45) u109 109) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1363,(R (R Z5287 u45 45) u109 109),Z1363,Z1363⟩,⟨Z2189,Z5805,Z2189,Z2189⟩,⟨Z3197,(R Z7391 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z646 u78 78),(R Z4960 u91 91),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u32 Z1556 32),Z5417,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2456 46),(R (R Z6236 u16 16) u80 80),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3540,Z7502,Z3540,Z3540⟩⟩,⟨⟨Z950,(R Z5068 u86 86),Z950,Z950⟩,⟨Z1808,(R Z5528 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2726 53),(R (R Z6791 u16 16) u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3835,Z7749,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4334 u91 91),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1202 32),(R (R Z5200 u45 45) u109 109),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2040,Z5736,Z2040,Z2040⟩,⟨(R u121 Z2943 121),(R Z7172 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4692,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5309 u120 120),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2235,(R (R Z5827 u45 45) u109 109),Z2235,Z2235⟩,⟨Z3255,(R (R Z7425 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R (R u14 Z673 14) u16 16),(R Z4999 u124 124),(R (R u14 Z673 14) u16 16),(R (R u14 Z673 14) u16 16)⟩,⟨Z1595,(R (R Z5451 u91 91) u124 124),Z1595,Z1595⟩,⟨Z2560,(R (R Z6342 u16 16) u80 80),Z2560,Z2560⟩,⟨Z3595,Z7599,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5092 u86 86) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z6862 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3877,(R (R Z7816 u64 64) u111 111),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4406 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1279 121),Z5225,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2081 u120 120),(R (R (R Z5764 u45 45) u109 109) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2979 121),Z7228,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4913 u45 45) u86 86) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1497,(R Z5359 u120 120),Z1497,Z1497⟩,⟨Z2275,(R Z5854 u124 124),Z2275,Z2275⟩,⟨Z3341,(R (R Z7444 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z748,(R Z5026 u124 124),Z748,Z748⟩,⟨(R u65 Z1689 65),(R Z5472 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6515,Z2639,Z2639⟩,⟨Z3651,(R Z7659 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u53 Z1033 53),(R Z5127 u86 86),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1913 117),(R Z5582 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2787 117),(R (R (R Z6943 u16 16) u80 80) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4092 u45 45) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4190,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1151,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1151,Z1151⟩,⟨(R Z1976 u110 110),Z5687,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2878,(R Z7026 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z317,(R Z4578 u124 124),Z317,Z317⟩,⟨Z1331,Z5270,Z1331,Z1331⟩,⟨Z2166,(R Z5787 u124 124),Z2166,Z2166⟩,⟨(R Z3074 u64 64),(R (R Z7300 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4944 u45 45) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1518,Z5403,Z1518,Z1518⟩,⟨Z2407,(R (R Z6042 u16 16) u80 80),Z2407,Z2407⟩,⟨Z3498,(R (R Z7472 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z888,(R Z5052 u120 120),Z888,Z888⟩,⟨Z1761,(R (R Z5500 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2683,(R (R Z6749 u16 16) u80 80),Z2683,Z2683⟩,⟨Z3789,(R Z7704 u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4254 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1177,(R Z5182 u86 86),Z1177,Z1177⟩,⟨Z2016,(R (R Z5717 u45 45) u109 109),Z2016,Z2016⟩,⟨(R u121 Z2931 121),Z7085,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4646 u45 45) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1367,(R (R Z5291 u45 45) u109 109),Z1367,Z1367⟩,⟨Z2196,(R Z5813 u120 120),Z2196,Z2196⟩,⟨(R Z3207 u110 110),(R (R Z7403 u16 16) u80 80),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4965 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1560 32),(R (R (R Z5423 u45 45) u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6302 u16 16) u80 80),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩,⟨⟨(R Z967 u91 91),(R Z5072 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,Z5535,Z1816,Z1816⟩,⟨(R u53 Z2736 53),Z6819,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3858,(R Z7766 u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4350 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R Z5210 u91 91),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2053,(R Z5748 u120 120),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R (R Z7190 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4718 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1470,(R Z5313 u91 91),Z1470,Z1470⟩,⟨Z2239,(R (R Z5831 u45 45) u109 109),Z2239,Z2239⟩,⟨(R Z3261 u111 111),(R (R Z7429 u16 16) u80 80),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z718,(R (R Z5004 u45 45) u109 109),Z718,Z718⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R Z5456 u45 45) u91 91) u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2585,Z6394,Z2585,Z2585⟩,⟨Z3615,Z7636,Z3615,Z3615⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5100 u86 86) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5562 u45 45) u109 109) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z6886 u16 16) u80 80),Z2753,Z2753⟩,⟨Z3882,(R Z7822 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z225,Z4474,Z225,Z225⟩,⟨Z1299,(R Z5231 u120 120),Z1299,Z1299⟩,⟨(R u121 Z2112 121),Z5768,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2999,Z7243,Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4919 u86 86),Z512,Z512⟩,⟨(R u32 Z1501 32),Z5373,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2290,(R Z5859 u120 120),Z2290,Z2290⟩,⟨Z3355,(R (R (R Z7450 u16 16) u80 80) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R (R Z5031 u45 45) u109 109),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5478 u91 91) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z6531 u64 64),Z2658,Z2658⟩,⟨Z3696,(R Z7672 u64 64),Z3696,Z3696⟩⟩,⟨⟨(R u117 Z1064 117),(R (R Z5135 u86 86) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u46 Z1935 46),(R (R Z5655 u45 45) u109 109),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2808 53),Z6971,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32554 ok32554)
