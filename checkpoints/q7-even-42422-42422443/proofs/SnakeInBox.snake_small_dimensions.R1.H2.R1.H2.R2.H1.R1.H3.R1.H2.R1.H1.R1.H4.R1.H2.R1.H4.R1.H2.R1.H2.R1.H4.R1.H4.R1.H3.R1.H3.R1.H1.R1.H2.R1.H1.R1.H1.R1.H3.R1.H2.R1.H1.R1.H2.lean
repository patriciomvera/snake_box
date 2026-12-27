import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28919 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 918829987132964910) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629957) (lf 1022399588717477908) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 7010555462912068419604) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812045835) (lf 131948911755271) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 12482986042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1022431475628900388) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7010555466210603302938) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465171) (lf 112156226453511) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622825) (lf 9371864826031473524794) (lf 16711622825) (lf 16711622825)) (node (lf 15034196172) (lf 127558584336488) (lf 15034196172) (lf 15034196172)) (node (lf 2056379) (lf 14765293604) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 102260621656092) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 1144031961552732246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 82472901722126) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211559) (lf 8560226106682844512324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3506539) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 9371972905825460846638) (lf 1400875) (lf 1400875)) (node (lf 14966988943) (lf 1022401787874983958) (lf 14966988943) (lf 14966988943)) (node (lf 7584210991) (lf 999917874464882708) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797105876965343236) (lf 1080959577006932014) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450153) (lf 139651667968076) (lf 1450153) (lf 1450153)) (node (lf 122610110881943) (lf 1022425978875985968) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 104463939911706) (lf 8389566517) (lf 8389566517))) (node (node (lf 10256777027746147745798) (lf 1117010363385823237) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1126004372998078618) (lf 9371972912422530613306) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 6051198665889813790732) (lf 123710025212113) (lf 123710025212113)) (node (lf 1720444884832075838) (lf 127554489745446) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1288063580436119574) (lf 125351037141020) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 8486466154191170060422) (lf 1144052852273938522) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205353373736) (lf 7674638246268285353998) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391803) (lf 127557308317776) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 11879669901) (lf 8855274923874838855732) (lf 11879669901) (lf 11879669901)) (node (lf 62128917192781) (lf 1130500273828397082) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 90170020102166) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 13691297868) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 139652339056726) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 124809065988156) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 999900283083882528) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1080990363466727526) (lf 10268893333) (lf 10268893333)) (node (lf 17114325167) (lf 1117004865827717196) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 87970325725196) (lf 843875) (lf 843875)) (node (lf 3227913) (lf 855785088431390776) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1117019159478976540) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 9372063008604333998182) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579047833768) (lf 114358739402766) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227975))) (node (node (node (lf 1253511) (lf 3473791) (lf 1253511) (lf 1253511)) (node (lf 34637770711055) (lf 9371954894725486215220) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353741) (lf 1130500274231050272) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 114359276273686) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 16644087928) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 136354743648356) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043033) (lf 124809469542470) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 14899478560) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107389979) (lf 1135006070465789980) (lf 6107389979) (lf 6107389979)) (node (lf 13624713411) (lf 1080987063388209236) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 118756651761676) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227927) (lf 120960775290940) (lf 3227927) (lf 3227927))) (node (node (lf 8412526037914533249156) (lf 11677630510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921925) (lf 1022435872064864268) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941707) (lf 84672327663636) (lf 1941707) (lf 1941707)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3375461) (lf 286731) (lf 286731)) (node (lf 7046897705) (lf 95663552102446) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898132676) (lf 1022408384810631188) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980517101) (lf 990893083023835156) (lf 16980517101) (lf 16980517101))) (node (node (lf 11476770955) (lf 138547525812252) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 131953878499386) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308436063486509076) (lf 1022413883576811558) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056371) (lf 7969822186842263846938) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 125351037140997) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399027) (lf 1080966172667183162) (lf 34638710399027) (lf 34638710399027)) (node (lf 138553499295948) (lf 1818723) (lf 138553499295948) (lf 138553499295948)) (node (lf 1711436586065690684) (lf 96768163708966) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10478020865789331144716) (lf 1144016568389681180) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 990876589946519566) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 7969930297422576746566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 102266661453876) (lf 3959775267) (lf 3959775267)) (node (lf 14966939791) (lf 1130500273559961622) (lf 14966939791) (lf 14966939791)) (node (lf 16175194343) (lf 14899380244) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 1144009971924451374) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 15301640276) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 1044959919931719728) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 122060555894810) (lf 16980582645) (lf 16980582645))) (node (node (lf 117657878806662) (lf 139647037456474) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064504349) (lf 9372080998813587701818) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025113761) (lf 81373255860236) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555360443678942) (lf 120958090706992) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1318945) (lf 1026938369496236060) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 9372026976508780085344) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803303) (lf 999900281875922958) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 1818844) (lf 3522875) (lf 3522875)))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (node (lf 15906250893) (lf 9371864822732938641460) (lf 15906250893) (lf 15906250893)) (node (lf 12396644407632368042000) (lf 1022431474957811738) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 13577312605488510795824) (lf 999900282412793878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5436088337) (lf 688135) (lf 5436088337) (lf 5436088337)) (node (lf 33538661834773) (lf 16107044954) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426865737) (lf 1859644) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 122056528592928) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780629) (lf 1144046255204073479) (lf 10805780629) (lf 10805780629)) (node (lf 12819308705) (lf 9372026965513663807564) (lf 12819308705) (lf 12819308705)) (node (lf 1859747) (lf 7010555458514021908492) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 108863999754296) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1144046255204073500) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 9372081032898448162936) (lf 15638077641) (lf 15638077641)) (node (lf 893003) (lf 14899331086) (lf 893003) (lf 893003)) (lf 3457357))) (node (node (node (lf 1253509) (lf 95666437472284) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 9371972909123995729972) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132506252353681) (lf 1022431475360464928) (lf 132506252353681) (lf 132506252353681)) (node (lf 974931) (lf 14899396630) (lf 974931) (lf 974931))) (node (node (lf 3422773267) (lf 16912449543) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 136354877866086) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008925627905540248) (lf 1022435876628267088) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1121531563521933528) (lf 6789194542823244169252) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12483518602) (lf 688156) (lf 12483518602) (lf 12483518602)) (node (lf 1613893) (lf 1117018059967332436) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 127552744914956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 1802300) (lf 3490077) (lf 3490077))) (node (node (lf 10847144904496058220550) (lf 125356003328046) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 1044959917515800588) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958091) (lf 7674566191972782178324) (lf 1958091) (lf 1958091)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3506533) (lf 548899) (lf 548899)) (node (lf 15637749927) (lf 1116988373153251374) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 1022424877485293588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 120956211658772) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624270987) (lf 11678031918) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227842846736) (lf 13690896460) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12618104419557713788998) (lf 1022425978204897318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 855768595756974106) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810731505810817156) (lf 139646433132551) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 9150548933142830039098) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 15571116136) (lf 17114587351) (lf 17114587351)) (node (lf 1139548161054703836) (lf 120957419618342) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128795) (lf 1026932871938015260) (lf 4228128795) (lf 4228128795)) (node (lf 12027736542807803314182) (lf 1035953265466703962) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243913) (lf 7010483402019495477262) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277107) (lf 118760544075846) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1532075) (lf 12080332852) (lf 1532075) (lf 1532075)) (node (lf 16040845455) (lf 1022435872735952918) (lf 16040845455) (lf 16040845455)) (node (lf 17114718439) (lf 990876590483390486) (lf 17114718439) (lf 17114718439))) (node (node (lf 3154239499) (lf 1026919677798285319) (lf 3154239499) (lf 3154239499)) (node (lf 3959857203) (lf 17046683732) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571270) (lf 1022425979412856888) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 127553684439066) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410071) (lf 1035953267547095140) (lf 3825410071) (lf 3825410071)) (node (lf 1423171021246464028) (lf 1035940071327039564) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 123709622460577) (lf 990876589812301836) (lf 123709622460577) (lf 123709622460577)) (node (lf 9408965512754617893054) (lf 107763951239216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6509830169) (lf 138546787336220) (lf 6509830169) (lf 6509830169)) (node (lf 7047028805) (lf 9298240002412830916708) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 120955809005582) (lf 136904835899593) (lf 136904835899593)) (lf 3309885))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (node (lf 1062946280492531852) (lf 1116991671688134708) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15101206733) (lf 124809469181978) (lf 15101206733) (lf 15101206733)) (node (lf 132507057660081) (lf 120956345876502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456911) (lf 15301910628) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 125359358771296) (lf 33538661720085) (lf 33538661720085)) (node (lf 103971162662587912732344344) (lf 138003609010238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66528440295513) (lf 104464342564896) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14563942553) (lf 1135002771930857500) (lf 14563942553) (lf 14563942553)) (node (lf 12752191664) (lf 1035945568885194836) (lf 12752191664) (lf 12752191664)) (node (lf 57731139018789) (lf 101164465455116) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326221) (lf 14899675192) (lf 3326221) (lf 3326221))) (node (node (lf 55528894308389) (lf 98967723868206) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107521091) (lf 1022401787203895308) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 990874391325884436) (lf 909355) (lf 909355)) (lf 3342673))) (node (node (node (lf 1384593) (lf 5637373957) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 9150666023434607001652) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107603027) (lf 1044959918857977888) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 7010483408616565243930) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161191059) (lf 17046757502) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423310975000) (lf 138554572243056) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1117015867454455960) (lf 15235416144) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531562716496056) (lf 990893084097576996) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 18143888236557) (lf 15301640220) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 1117024657037197396) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 999880490666328078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211553) (lf 990910678028714046) (lf 3211553) (lf 3211553))) (node (node (lf 1035923583082487942) (lf 138550143057966) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 112713566560397) (lf 1022405085873045518) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 7010501419716539875348) (lf 2056395) (lf 2056395)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 12416589993) (lf 1080959575597465646) (lf 12416589993) (lf 12416589993)) (node (lf 14027415695) (lf 1022435872601735188) (lf 14027415695) (lf 14027415695)) (node (lf 1941709) (lf 104463537258516) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 95666437783598) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 125358016593996) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748167) (lf 1044959919260631078) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121131093) (lf 1044919782925107226) (lf 8121131093) (lf 8121131093))) (node (node (lf 98966248267908) (lf 1026938371845161046) (lf 98966248267908) (lf 98966248267908)) (node (lf 105015911276699) (lf 1116994970223067194) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556769360) (lf 6493893502061884063756) (lf 193520556769360) (lf 193520556769360)) (node (lf 2089087) (lf 114360350015526) (lf 2089087) (lf 2089087))) (node (node (lf 1812127759) (lf 1144026463994478620) (lf 1812127759) (lf 1812127759)) (node (lf 15503794375) (lf 1144040757645852762) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 87970459942926) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227961) (lf 8560262142076933308496) (lf 3227961) (lf 3227961)))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 136351522422836) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 15234940950) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718383) (lf 7969714098252183502870) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973581) (lf 1144013269854748677) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 15235219512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 7674638256163890004000) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893717) (lf 1117018060839911524) (lf 5972893717) (lf 5972893717)) (node (lf 8523341883) (lf 963882476483821644) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976714698912) (lf 720652910220017676) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3514795) (lf 122060556075056) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 1117018059967332380) (lf 15100813465) (lf 15100813465)) (node (lf 13490512069) (lf 9372081021903331885156) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063176) (lf 999903580410855438) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973))) (node (node (node (lf 335897) (lf 3359103) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 1080962874132348980) (lf 1433647) (lf 1433647)) (node (lf 16175079633) (lf 15234973722) (lf 16175079633) (lf 16175079633)) (node (lf 8892402629997261095088) (lf 104463671476246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940557) (lf 16107217008) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740197) (lf 138553498501216) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 15235317828) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466164312) (lf 118757993938976) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6107144219) (lf 98962086723612) (lf 6107144219) (lf 6107144219)) (node (lf 12349472928) (lf 123151745499220) (lf 12349472928) (lf 12349472928)) (node (lf 130307766132901) (lf 104463000387596) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277077) (lf 120959567183932) (lf 3277077) (lf 3277077))) (node (node (lf 12148056227) (lf 9150395804158429397038) (lf 12148056227) (lf 12148056227)) (node (lf 13758980235) (lf 1022418279878557708) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 693635710502256660) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473749))) (node (node (node (lf 1646761) (lf 125353386082332) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9372080995515052818484) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 999887088541499418) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 1116994971095728186) (lf 12013756563) (lf 12013756563)) (node (lf 12416622761) (lf 139654889193596) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 1044959922616074328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007707) (lf 120957285400612) (lf 1007707) (lf 1007707))) (node (node (lf 33537051025421) (lf 16912449564) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681115943860034904068) (lf 1026938369496268886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 6124994650483552600078) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195173) (lf 14899724350) (lf 3195173) (lf 3195173))) (node (node (lf 3288670247) (lf 8855274920576303972398) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 124809334865934) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613)) (lf 3490139))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 90119) (lf 90119)) (node (lf 7046766629) (lf 918829987535618094) (lf 7046766629) (lf 7046766629)) (node (lf 121509793800333) (lf 1022401787740766228) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693645) (lf 990888684977258516) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885787659) (lf 136348368306204) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 123157785346106) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308436063486623812) (lf 1022435873675477028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 990888685379911706) (lf 2023603) (lf 2023603))) (node (node (lf 29139004497941) (lf 1144026464598868044) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 963872580610719802) (lf 16711622809) (lf 16711622809)) (node (lf 16913268957) (lf 1859804) (lf 16913268957) (lf 16913268957)) (node (lf 1711436586065756268) (lf 14899511332) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10477894764999764770828) (lf 1026922976333217820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 8486529212276024311894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 5903651735997144842254) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309863) (lf 8560262135479863541828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 3154468899) (lf 9371981913024715604014) (lf 3154468899) (lf 3154468899)) (node (lf 16040730767) (lf 1022405086409916438) (lf 16040730767) (lf 16040730767)) (node (lf 8523735143) (lf 118757188632596) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797112474035109892) (lf 1116988374025961518) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16174686377) (lf 14362001492) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 1022431476434206768) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 114359544709146) (lf 7852564565) (lf 7852564565))) (node (node (lf 83573018345606) (lf 1117010364392734806) (lf 83573018345606) (lf 83573018345606)) (node (lf 1126004372998013082) (lf 9298239979323086733370) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025212065) (lf 666609714691473420) (lf 123710025212065) (lf 123710025212065)) (node (lf 14093884496544902529086) (lf 990893084902883376) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580436119566) (lf 131948912214044) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 8560081961807954444302) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440955) (lf 14765719640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 122887) (lf 3473785) (lf 122887) (lf 122887)) (node (lf 11476967565) (lf 9150422829054728552500) (lf 11476967565) (lf 11476967565)) (node (lf 53331750395921) (lf 1022418280818081818) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 91269531746326) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3288473613) (lf 13691314252) (lf 3288473613) (lf 3288473613)) (node (lf 31339638579237) (lf 15033172058) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 15235514428) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114800375) (lf 101165807632416) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805780631) (lf 1117019160351539302) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 1144026463994593356) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 90169349013516) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 120958627577912) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 1144040757645852700) (lf 2885984291) (lf 2885984291)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052578913616040) (lf 118756785979406) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3293511))) (node (node (node (lf 1384583) (lf 3506559) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 8486529193584326639668) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085556881) (lf 1022418281220735008) (lf 123709085556881) (lf 123709085556881)) (node (lf 958547) (lf 118757322850326) (lf 958547) (lf 958547))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 138553766936676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136904298930377) (lf 1044959921408114758) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 127554087092256) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102264984453258) (lf 1144013269854748700) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 1144037459110920276) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1044956069225103372) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293463) (lf 122060286918716) (lf 3293463) (lf 3293463))) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 124809334849548) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941675) (lf 6493974571253223391252) (lf 1941675) (lf 1941675)) (lf 3424599)))) (node (node (node (node (lf 548875) (lf 3391845) (lf 548875) (lf 548875)) (node (lf 11342766245) (lf 1008901980485746734) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1022413882368851988) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 101165002326036) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624254603) (lf 139646432673799) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022418281623388198) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 990893083426488346) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 125351037140999) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399003) (lf 1116994970223018042) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321431) (lf 1859806) (lf 15101321431) (lf 15101321431)) (node (lf 14020088513050675347516) (lf 990893084231794726) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799912972) (lf 112155823800348) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 56630687899719) (lf 9372026971011221946454) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 999883789201260558) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 8560226107782356140102) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 3959775243) (lf 112162266251316) (lf 3959775243) (lf 3959775243)) (node (lf 16040845511) (lf 1130504671606538262) (lf 16040845511) (lf 16040845511)) (node (lf 17114734831) (lf 127553281785876) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 12080685108) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686377) (lf 16107044948) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068487) (lf 15235153968) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114405) (lf 1044956070164627482) (lf 16712114405) (lf 16712114405))) (node (node (lf 1253401) (lf 1026943869403299936) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 963882476215369804) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 990874390789013516) (lf 123709890961617) (lf 123709890961617)) (node (lf 1148555360443678910) (lf 122057602334768) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214830105) (lf 125351037190172) (lf 2214830105) (lf 2214830105)) (node (lf 7047028807) (lf 9372081019704308629600) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 101164599672846) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195197) (lf 15571058792) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1171591) (lf 3375485) (lf 1171591) (lf 1171591)) (node (lf 15906152589) (lf 963869282075836468) (lf 15906152589) (lf 15906152589)) (node (lf 12396716465226405969936) (lf 972862188551864346) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074449) (lf 101165136543766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5436219409) (lf 14362386518) (lf 5436219409) (lf 5436219409)) (node (lf 33538930286629) (lf 16643981402) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865689) (lf 2056252) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 1044923081459990560) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393365) (lf 1144052852273938437) (lf 12416393365) (lf 12416393365)) (node (lf 12819243169) (lf 9372081008709192351820) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 7674638245168773726220) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 114361557975096) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 1135043453861691420) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 1022395190134030348) (lf 15638143177) (lf 15638143177)) (node (lf 892971) (lf 127552879132686) (lf 892971) (lf 892971)) (lf 3490125))) (node (node (node (lf 1384581) (lf 98965106622492) (lf 1384581) (lf 1384581)) (node (lf 97318524510375) (lf 8855473082258443518004) (lf 97318524510375) (lf 97318524510375)) (node (lf 8855446076609772716176) (lf 1022435873407041568) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 974899) (lf 127553416003606) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 16912539772) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 138553901154406) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454570648) (lf 124809335406672) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933496) (lf 8560081973902582349860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 102264984453258) (lf 14362001436) (lf 102264984453258) (lf 102264984453258)) (node (lf 55530505150531) (lf 1080990361923141716) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 6124985643284297842702) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1818684) (lf 3522845) (lf 3522845))) (node (node (lf 783718705347707014) (lf 126455514972206) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301387) (lf 15234859020) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958059) (lf 7969714097152671875092) (lf 1958059) (lf 1958059)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 1144009971320127534) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898083468) (lf 1130511268542185492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941733) (lf 1044916484390223892) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 11677319175) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 117661435084876) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788950) (lf 1022431475763118118) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 936833390257602586) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 139647037456468) (lf 83572884127876) (lf 83572884127876)) (node (lf 94905178124558541550600218) (lf 9371909862027747311674) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139653010940118) (lf 16846225512) (lf 139653010940118) (lf 139653010940118)) (node (lf 139105000128748) (lf 122056931246118) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2214780943) (lf 1080976068271767580) (lf 2214780943) (lf 2214780943)) (node (lf 98531217821732469624815622) (lf 1080989262411497562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 7674566188674247294990) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 14765572166) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 123157382692916) (lf 1400971) (lf 1400971)) (node (lf 1071978771065159878) (lf 124809334931478) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958119) (lf 999883789738131478) (lf 1958119) (lf 1958119))) (node (node (lf 11745239183) (lf 1080962875541815348) (lf 11745239183) (lf 11745239183)) (node (lf 3959840787) (lf 14362034262) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 1022431476971077688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443547829) (lf 90170691190816) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972893719) (lf 1035953267681312868) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 1080976068271833164) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 999883789067042828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162371) (lf 108863462883376) (lf 3162371) (lf 3162371))) (node (node (lf 6509830161) (lf 139646433181724) (lf 6509830161) (lf 6509830161)) (node (lf 5973352521) (lf 9372026978707803340900) (lf 5973352521) (lf 5973352521)) (node (lf 136904835899561) (lf 122055320633358) (lf 136904835899561) (lf 136904835899561)) (lf 3350935))) (node (node (node (lf 204817) (lf 3473789) (lf 204817) (lf 204817)) (node (lf 129754184630412) (lf 1135006070466052148) (lf 129754184630412) (lf 129754184630412)) (node (lf 16174948557) (lf 138003608715290) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 10066821142) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14026940559) (lf 15436128358) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593337380) (lf 126458870415456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048106303450790821912) (lf 15235268670) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528440164409) (lf 108862389141536) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14564139161) (lf 12080021532) (lf 14564139161) (lf 14564139161)) (node (lf 12752191648) (lf 1117010363385823316) (lf 12752191648) (lf 12752191648)) (node (lf 107598678076773038304280644) (lf 855760899175579660) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 127555697705016) (lf 3178773) (lf 3178773))) (node (node (lf 10773132748219717271556) (lf 6862999539014284247086) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107521035) (lf 1022405085738827788) (lf 6107521035) (lf 6107521035)) (node (lf 811083) (lf 999881590580625428) (lf 811083) (lf 811083)) (lf 3375445))) (node (node (node (lf 1646737) (lf 5637373959) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 9298239976024551850036) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 15235022880) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7674566195271317061658) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 918836583665713159) (lf 10403111059) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 139654083887216) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547387064394) (lf 16846028880) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1121530463204868280) (lf 8560118002699601379364) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 33537319477275) (lf 15435874332) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 1144046255204073556) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 81373390077966) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3244321) (lf 118760007204926) (lf 3244321) (lf 3244321))) (node (node (lf 1035923583015338118) (lf 139649654702126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1022413881966198798) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 7231862348601457147924) (lf 2056363) (lf 2056363)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 15637815465) (lf 1116988373153300526) (lf 15637815465) (lf 15637815465)) (node (lf 14966988999) (lf 124809334915092) (lf 14966988999) (lf 14966988999)) (node (lf 1957999) (lf 107762072190996) (lf 1957999) (lf 1957999))) (node (node (lf 42333143965709) (lf 963865986695086126) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 131955086458956) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 15235072038) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 10335256602) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237015) (lf 1035945571099918422) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 1135009369000984634) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556769312) (lf 7010402336126691033100) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832141422) (lf 118758396592166) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 4228079639) (lf 117653516222492) (lf 4228079639) (lf 4228079639)) (node (lf 14430036163) (lf 1135039055815114842) (lf 14430036163) (lf 14430036163)) (node (lf 66527500738633) (lf 90169483231246) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277113) (lf 118761215164496) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 138550545711156) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065127054) (lf 16845553686) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1958063) (lf 990879889018322966) (lf 1958063) (lf 1958063))) (node (node (lf 2214731791) (lf 1144013269854748679) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 16845832248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 990888685782564896) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825475609) (lf 1117018059967332359) (lf 3825475609) (lf 3825475609)) (node (lf 8523341871) (lf 8486466156383682871372) (lf 8523341871) (lf 8523341871)) (node (lf 1013431976446263456) (lf 7010483400919983849484) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3383707) (lf 14765391920) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1135032458745249820) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 9298240003512342544486) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063144) (lf 104463134605326) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342661))) (node (node (node (lf 598057) (lf 3383707) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 1116991671688183860) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206673) (lf 16845586458) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919390896) (lf 107762206408726) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879587985) (lf 16107044871) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 139653010145376) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930391) (lf 1022431477910601798) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872496543863466164280) (lf 122060555943968) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 50031738724379) (lf 1026919677798285340) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 131948912263252) (lf 1597507) (lf 1597507)) (node (lf 134705812644005) (lf 990900779068473356) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293461) (lf 13288128572) (lf 3293461) (lf 3293461))) (node (node (lf 12148088997) (lf 9297969756748374245422) (lf 12148088997) (lf 12148088997)) (node (lf 1663171) (lf 124803965485068) (lf 1663171) (lf 1663171)) (node (lf 1958125) (lf 7674539170375017906196) (lf 1958125) (lf 1958125)) (lf 3490133))) (node (node (node (lf 7379454317793767374980) (lf 126452897726492) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 112162668904506) (lf 96218744414351) (lf 96218744414351)) (node (lf 117661905731730) (lf 124805576097828) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007219) (lf 87971265249306) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 1135009369605242938) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 918836584202731578) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 15235481688) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 11006345252) (lf 1007675) (lf 1007675))) (node (node (lf 18143888187405) (lf 17046683676) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311491) (lf 1080981565830021206) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 7010438366023221690382) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227941) (lf 127556100358206) (lf 3227941) (lf 3227941))) (node (node (lf 3825541159) (lf 9150422825756193669166) (lf 3825541159) (lf 3825541159)) (node (lf 130306960662733) (lf 138003608616974) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194661) (lf 7010510426915794632724) (lf 7584194661) (lf 7584194661)) (lf 3539291))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 3825606697) (lf 9150503890549486485550) (lf 3825606697) (lf 3825606697)) (node (lf 130305886822541) (lf 1022405086275698708) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 96766955749396) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 136347495137287) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 125356808634426) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308436063486623764) (lf 1044959919126413348) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 8560081968405024210970) (lf 2056419) (lf 2056419))) (node (node (lf 46731190542357) (lf 9060434004) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116994424494424216) (lf 102260621869114) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 138553499295948) (lf 2056412) (lf 138553499295948) (lf 138553499295948)) (node (lf 14020088513050675347516) (lf 6789194543922755797030) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10478020867438799962132) (lf 1080966172666970140) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026932878448541828) (lf 9150611998930776129622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076843046387410583718) (lf 6125012664882062114830) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 14765555780) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 3959808043) (lf 9298239972726016966702) (lf 3959808043) (lf 3959808043)) (node (lf 14966939847) (lf 1022408384944848918) (lf 14966939847) (lf 14966939847)) (node (lf 7449927727) (lf 1044956069761974292) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797112474236461060) (lf 1135002772535476270) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1450129) (lf 737364) (lf 1450129) (lf 1450129)) (node (lf 119311441649815) (lf 1022435874480783408) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 999917874867535898) (lf 7852564533) (lf 7852564533))) (node (node (lf 963853893275631750) (lf 125353386082394) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1126002723126591642) (lf 9372026955618059157562) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025179345) (lf 7010429357724455305228) (lf 123710025179345) (lf 123710025179345)) (node (lf 140204310257855) (lf 8560118009296671146032) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288063580436086798) (lf 136347495596060) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 4899528773) (lf 8855464099248444571744) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 96766553096206) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473723) (lf 14899937368) (lf 3473723) (lf 3473723)))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (node (lf 11879620749) (lf 9371783757939645825076) (lf 11879620749) (lf 11879620749)) (node (lf 62128917192721) (lf 1130504671874973722) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992464) (lf 8560081966206000955414) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5435957261) (lf 688133) (lf 5435957261) (lf 5435957261)) (node (lf 31339638579221) (lf 15301640282) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769429) (lf 16846127164) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 855771894291857440) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393367) (lf 1144040757645852677) (lf 12416393367) (lf 12416393367)) (node (lf 139650796044462) (lf 9298194953222417596492) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 7010510422517748121612) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 12348522552) (lf 3293449) (lf 3293449))) (node (node (lf 3422855203) (lf 1117024657037197340) (lf 3422855203) (lf 3422855203)) (node (lf 15638012101) (lf 9298276037806919712880) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 122060555796494) (lf 909421) (lf 909421)) (lf 3342663))) (node (node (node (lf 1646727) (lf 3539327) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 8855464075059188760628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178579089) (lf 124805307662368) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 122060555862038) (lf 958515) (lf 958515))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 139653278580836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930329) (lf 15235334214) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641107641) (lf 8560036937906308562980) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10403070090) (lf 12482723868) (lf 10403070090) (lf 10403070090)) (node (lf 14161600707) (lf 1035953265466703956) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 14765096972) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326231) (lf 14496235580) (lf 3326231) (lf 3326231))) (node (node (lf 56628003282983) (lf 11677679662) (lf 56628003282983) (lf 56628003282983)) (node (lf 12249124497688531386436) (lf 138003474382860) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1958115) (lf 720657308266528788) (lf 1958115) (lf 1958115)) (lf 3473751)))) (node (node (node (node (lf 286739) (lf 3424613) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1026916379263664174) (lf 11879653543) (lf 11879653543)) (node (lf 8707800064226900869260) (lf 1022418280415428628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974509) (lf 855765297222090772) (lf 1974509) (lf 1974509))) (node (node (lf 10403045515) (lf 810743599364210734) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (node (lf 48934106587207) (lf 124805710315558) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859763) (lf 999900282681229338) (lf 1859763) (lf 1859763))) (node (node (lf 83418980840614172431630340) (lf 126452897726548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 1144016568389894202) (lf 33539064487979) (lf 33539064487979)) (node (lf 140202833862871) (lf 2056414) (lf 140202833862871) (lf 140202833862871)) (node (lf 1711436585663037500) (lf 8560118003799113007142) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214813719) (lf 963882476215304220) (lf 2214813719) (lf 2214813719)) (node (lf 56630687883331) (lf 9298276023513268551766) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500755045) (lf 84671925010446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 114362497499206) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 1433771) (lf 12080283700) (lf 1433771) (lf 1433771)) (node (lf 14966907023) (lf 1022425977131155478) (lf 14966907023) (lf 14966907023)) (node (lf 1974511) (lf 5903651740395191353366) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 837768495663366196) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 16643981396) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 16845766704) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 14765211674) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677910037) (lf 1035951068658057312) (lf 1677910037) (lf 1677910037)) (node (lf 68723570860061) (lf 112156226519116) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 82472767504396) (lf 123709890961569) (lf 123709890961569)) (node (lf 1148555360443547838) (lf 11811651632) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214830097) (lf 131948912263196) (lf 2214830097) (lf 2214830097)) (node (lf 5436416069) (lf 9298194966416557129828) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 855761998687207438) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244349) (lf 15571075176) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (node (lf 96768433094796) (lf 98962086985780) (lf 96768433094796) (lf 96768433094796)) (node (lf 12396716473473078722576) (lf 1022435873004388378) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507191877809) (lf 855766396733718550) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956877) (lf 1089626) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 16912449626) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769417) (lf 1022431477373730878) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 10737909792) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563877013) (lf 1144052852273938439) (lf 14563877013) (lf 14563877013)) (node (lf 12416589985) (lf 117653784674388) (lf 12416589985) (lf 12416589985)) (node (lf 59930430971973) (lf 96766418878476) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260685) (lf 118759604551736) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 1144050653250650140) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 5903633724897170210836) (lf 909411) (lf 909411)) (lf 3211601))) (node (node (node (lf 1646725) (lf 1089564) (lf 1646725) (lf 1646725)) (node (lf 105015240155307) (lf 9150620987438333214772) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 124809335013408) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 6493974574551758274586) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 17046741118) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 139653412798566) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 124809469624400) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521802424) (lf 96768029491236) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102264984453258) (lf 737308) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042021443) (lf 1117019159478976596) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 7010429358823966933006) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408159) (lf 15570108476) (lf 3408159) (lf 3408159))) (node (node (lf 8486285992611741450374) (lf 131953073193006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082829) (lf 1022399588314824718) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859787) (lf 999887088138846228) (lf 1859787) (lf 1859787)) (lf 3227993)))) (node (node (node (node (lf 1138821) (lf 3408231) (lf 1138821) (lf 1138821)) (node (lf 12416524453) (lf 9298122879135705120814) (lf 12416524453) (lf 12416524453)) (node (lf 14027415751) (lf 1022425976996937748) (lf 14027415751) (lf 14027415751)) (node (lf 16980484301) (lf 9932603412) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624369291) (lf 11678048302) (lf 13624369291) (lf 13624369291)) (node (lf 1369155862660448272) (lf 13690945612) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 103367511405016791359471638) (lf 1022435873809694758) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 120956614311962) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 1008923973335646294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178115550791936065562) (lf 1026922976333479994) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1843297) (lf 5903597691702104670220) (lf 1843297) (lf 1843297)) (node (lf 139105000063196) (lf 11140562982) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 4228128791) (lf 1117004865827602460) (lf 4228128791) (lf 4228128791)) (node (lf 12027736550504451858438) (lf 1144039658134208602) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 66527500755017) (lf 990879888481452046) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 14899789894) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3473779) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 125356405981236) (lf 11745452195) (lf 11745452195)) (node (lf 999913480043151502) (lf 124809469149206) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040911023) (lf 84672461881366) (lf 16040911023) (lf 16040911023))) (node (node (lf 783705509597364358) (lf 1116991672560844852) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11289668610479358230546) (lf 123159664394326) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076798002144061571222) (lf 1022435875017654328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 91270202834976) (lf 2023543) (lf 2023543))) (node (node (lf 2214797333) (lf 1080989263820882020) (lf 2214797333) (lf 2214797333)) (node (lf 4228341807) (lf 1117004865827668044) (lf 4228341807) (lf 4228341807)) (node (lf 8302034753247350751392) (lf 84671790792716) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3260675) (lf 114361021104176) (lf 3260675) (lf 3260675))) (node (node (lf 53328528777241) (lf 1035953265466703900) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047094345) (lf 9298276031209849946212) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 9529950222) (lf 136905372803273) (lf 136905372803273)) (lf 3547567))) (node (node (node (lf 335889) (lf 3506557) (lf 335889) (lf 335889)) (node (lf 129753781928076) (lf 1144013269855010868) (lf 129753781928076) (lf 129753781928076)) (node (lf 15101206729) (lf 1044959918455324698) (lf 15101206729) (lf 15101206729)) (node (lf 1085498367919587536) (lf 990896381692985366) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715085) (lf 15436144742) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337364) (lf 131956428636256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103972048137830297584074776) (lf 16845881406) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528305946681) (lf 990906277968871456) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 918833285130780700) (lf 1269787) (lf 1269787)) (node (lf 12752126112) (lf 1135024762163740756) (lf 12752126112) (lf 12752126112)) (node (lf 107598678076773038304280612) (lf 9395732492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 12751192124) (lf 3195157) (lf 3195157))) (node (node (lf 10773348921001831055364) (lf 810743596478529582) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679563) (lf 1022407284762116108) (lf 1679563) (lf 1679563)) (node (lf 811051) (lf 82473304375316) (lf 811051) (lf 811051)) (lf 3391829))) (node (node (node (lf 1384601) (lf 117656804573212) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 9372026952319524274228) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 16845635616) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 7969714100451206758426) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 1026922978548154426) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058262794264) (lf 138555109113976) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1558312547387064346) (lf 124809335472216) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1024123) (lf 101166076067876) (lf 1024123) (lf 1024123))) (node (node (lf 15944730714125) (lf 16107044892) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 1144050653250650196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 5682272792713718054926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277089) (lf 122060556189758) (lf 3277089) (lf 3277089))) (node (node (lf 1384489) (lf 7527109347266800336942) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 1022431474152505358) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 990882087907393556) (lf 1663147) (lf 1663147)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 15637881001) (lf 1135002771931217966) (lf 15637881001) (lf 15637881001)) (node (lf 14027382927) (lf 1044959918052671508) (lf 14027382927) (lf 14027382927)) (node (lf 7584211047) (lf 999913476418306068) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 963865986829303854) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11879702697) (lf 136353133035596) (lf 11879702697) (lf 11879702697)) (node (lf 122610110881991) (lf 16845684774) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 990896381961420826) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838675991) (lf 1080981567239487574) (lf 5838675991) (lf 5838675991)) (node (lf 102816351084699) (lf 1144016568389943354) (lf 102816351084699) (lf 102816351084699)) (node (lf 193520556703776) (lf 78074720927756) (lf 193520556703776) (lf 193520556703776)) (node (lf 14093884496544902529086) (lf 14765309990) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4228079631) (lf 6040485916) (lf 4228079631) (lf 4228079631)) (node (lf 15503777987) (lf 1144046255204073562) (lf 15503777987) (lf 15503777987)) (node (lf 66527500738601) (lf 7305658328797149446158) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309881) (lf 14765654096) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1220741) (lf 3408249) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 139650057355316) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770662473870) (lf 1022405086678351898) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 999887088273063958) (lf 1974385) (lf 1974385))) (node (node (lf 3288473615) (lf 12483338298) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 136353804124246) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 124807857881148) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 8560081971703559094304) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972959257) (lf 1144039658738401380) (lf 5972959257) (lf 5972959257)) (node (lf 12819325103) (lf 9371909871923351961676) (lf 12819325103) (lf 12819325103)) (node (lf 1013430876934635680) (lf 7674566187574735667212) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3178761) (lf 14899609648) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 1144039658134208540) (lf 123156108083344) (lf 123156108083344)) (node (lf 14564270279) (lf 9372026979807314968678) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 107761669537806) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162439))) (node (node (node (lf 79791760605869320014184452) (lf 3408255) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 1135006070466101300) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174948497) (lf 1022408385615937568) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367650955440) (lf 990900779739562006) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 126459138850916) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 1022435875957178438) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872496543863466033208) (lf 1044956070567280672) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 6107127827) (lf 1080962874132037660) (lf 6107127827) (lf 6107127827)) (node (lf 4765294659) (lf 136347495645268) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 114358605185036) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326229) (lf 122059749982268) (lf 3326229) (lf 3326229))) (node (node (lf 15369314469) (lf 102266258800686) (lf 15369314469) (lf 15369314469)) (node (lf 1663115) (lf 1022425976460066828) (lf 1663115) (lf 1663115)) (node (lf 1941731) (lf 990876590349172756) (lf 1941731) (lf 1941731)) (lf 3539285))) (node (node (node (lf 1138699) (lf 131948911755269) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 12482936890) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972369477) (lf 1022424878559035428) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1144016568389681157) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 918836584605384762) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218701) (lf 16846094424) (lf 139103322218701) (lf 139103322218701)) (node (lf 2072827) (lf 8560172045895129923620) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477269) (lf 918836583665713180) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907840344261) (lf 1117010363385856086) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 990874390923231246) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309861) (lf 990900782826569796) (lf 3309861) (lf 3309861))) (node (node (lf 7046766631) (lf 9297996778346138517550) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301325) (lf 15234875406) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389533805) (lf 990883187419037716) (lf 8389533805) (lf 8389533805)) (lf 3318163))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 9371864819434403758126) (lf 7046832169) (lf 7046832169)) (node (lf 130306960629901) (lf 1022407285298987028) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175177957) (lf 7010591491709087449108) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403029131) (lf 136348502523932) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 126456320278586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308434414017740820) (lf 15235055652) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056403) (lf 96767358402586) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 123154228576340) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1008908577555513402) (lf 1531963) (lf 1531963)) (node (lf 16913244364) (lf 127558584352872) (lf 16913244364) (lf 16913244364)) (node (lf 1711436586065756220) (lf 8560081975002093977638) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10478020867438799962124) (lf 1116994970222805020) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026932878649892996) (lf 9150621006130030886998) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870067985174806694) (lf 7010456380421731205134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211569) (lf 14899773508) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (node (lf 3154468875) (lf 9372026949020989390894) (lf 3154468875) (lf 3154468875)) (node (lf 13624729743) (lf 1022413882503069718) (lf 13624729743) (lf 13624729743)) (node (lf 8523735087) (lf 14765162516) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758472331) (lf 1144009971790233646) (lf 13758472331) (lf 13758472331)) (node (lf 1974449) (lf 15033172052) (lf 1974449) (lf 1974449)) (node (lf 135804250415255) (lf 138003608895536) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 118757591285786) (lf 7852433461) (lf 7852433461))) (node (node (lf 117657945956486) (lf 126452897726554) (lf 117657945956486) (lf 117657945956486)) (node (lf 9224227823600260169882) (lf 9372062984415078187066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 990873291277369356) (lf 123710025179297) (lf 123710025179297)) (node (lf 140203773386943) (lf 101166881374256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1288063580033433614) (lf 139646433132572) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 5436416071) (lf 8855473106447699329120) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 990893082621181966) (lf 128108608659657) (lf 128108608659657)) (node (lf 3506491) (lf 127557845188696) (lf 3506491) (lf 3506491)))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 15906250917) (lf 918833286070501428) (lf 15906250917) (lf 15906250917)) (node (lf 12396716473473078755400) (lf 124804905009178) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 13577312605488510992432) (lf 96767089967126) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 1089620) (lf 3288604689) (lf 3288604689)) (node (lf 33538661834789) (lf 15435874394) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287332377) (lf 127558583386172) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 936836688792485920) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 1144040757645852679) (lf 14563877015) (lf 14563877015)) (node (lf 12819308721) (lf 9371981929517390020684) (lf 12819308721) (lf 12819308721)) (node (lf 1859779) (lf 91268860657676) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 104465953177656) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 1135039055815114780) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 9372081028500401651824) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 14765113358) (lf 893027) (lf 893027)) (lf 3375437))) (node (node (node (lf 1187973) (lf 1105925) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122137102) (lf 9150611980239078457396) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132506252353737) (lf 1022425977802244128) (lf 132506252353737) (lf 132506252353737)) (node (lf 974947) (lf 14765178902) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 16912523388) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 131956831289446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867454570696) (lf 16845946950) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136904835801273) (lf 91270471270436) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12483518610) (lf 13690830876) (lf 12483518610) (lf 12483518610)) (node (lf 8338874188302428700867) (lf 1080989262411497556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 14899314700) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375389) (lf 127558113624124) (lf 3375389) (lf 3375389))) (node (node (lf 10846892702916925472774) (lf 123156980039726) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124496039062568972) (lf 124809469067276) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2056431) (lf 7010483405318030360596) (lf 2056431) (lf 2056431)) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 12416524455) (lf 1080959575597416494) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132620) (lf 124804502355988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 936830091722719252) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 11677319173) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 139650460008506) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106488855) (lf 1022424878693253158) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 101165404979226) (lf 1728691) (lf 1728691))) (node (node (lf 83418980840616371656237060) (lf 136347495596039) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 8412679170193105797178) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603743) (lf 15570108515) (lf 17114603743) (lf 17114603743)) (node (lf 139104664527069) (lf 101166210285606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 2214813711) (lf 112156226453532) (lf 2214813711) (lf 2214813711)) (node (lf 12027664485213765386246) (lf 9372081014206750490710) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642343) (lf 6493974567954688507918) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195187) (lf 8560262136579375169606) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 1400995) (lf 117659824472116) (lf 1400995) (lf 1400995)) (node (lf 16040648847) (lf 1022431474689376278) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 7010456384819777716246) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 1026919680013271092) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 124806918275128) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980549861) (lf 14899429402) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214797335) (lf 1117015861816655968) (lf 2214797335) (lf 2214797335)) (node (lf 68723570810909) (lf 1008918473160163404) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 693631312455745548) (lf 123709890896033) (lf 123709890896033)) (node (lf 1148555359906676926) (lf 104465416306736) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 6509830173) (lf 136347495645212) (lf 6509830173) (lf 6509830173)) (node (lf 5973286981) (lf 9371981942711529554020) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 936826793187835918) (lf 136905372803301) (lf 136905372803301)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (node (lf 129754184630436) (lf 1026919677798547508) (lf 129754184630436) (lf 129754184630436)) (node (lf 14027432137) (lf 124809334964250) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 936831191234347030) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715087) (lf 15033491552) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 17046683738) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526963769369) (lf 124809469476926) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 999903581618815008) (lf 2039929) (lf 2039929))) (node (node (lf 12416458905) (lf 11677319196) (lf 12416458905) (lf 12416458905)) (node (lf 104465954111648) (lf 1026938369496236116) (lf 104465954111648) (lf 104465954111648)) (node (lf 59930430971941) (lf 990893082486964236) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293453) (lf 14765457464) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 1144052852273938460) (lf 1351717) (lf 1351717)) (node (lf 6107537483) (lf 1022399588180606988) (lf 6107537483) (lf 6107537483)) (node (lf 909387) (lf 7969669061156398088212) (lf 909387) (lf 909387)) (lf 3244369))) (node (node (node (lf 1253521) (lf 1105948) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 9371981916323250487348) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 138003608764448) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 720660606801412122) (lf 679987) (lf 679987))) (node (node (lf 12013707411) (lf 17046683655) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 136355548954736) (lf 66524279119897) (lf 66524279119897)) (node (lf 9150593986187843141784) (lf 1044959922079203408) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9187586568371679461560) (lf 7010591500505180471332) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888236565) (lf 15033171996) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 1144040757645852756) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 990873291411587086) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490079) (lf 108864402407486) (lf 3490079) (lf 3490079))) (node (node (lf 1035920284480454790) (lf 136351119769646) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121509793849541) (lf 1022401787338113038) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859755) (lf 87970862596116) (lf 1859755) (lf 1859755)) (lf 3277145)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 15637749925) (lf 1026916379263713326) (lf 15637749925) (lf 15637749925)) (node (lf 14966989003) (lf 1022431474555158548) (lf 14966989003) (lf 14966989003)) (node (lf 2072813) (lf 999903580813508628) (lf 2072813) (lf 2072813))) (node (node (lf 7453250302387237781643) (lf 837765197128482862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450159) (lf 123158993305676) (lf 1450159) (lf 1450159)) (node (lf 122610110882003) (lf 138003608813606) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121131109) (lf 122056125939738) (lf 8121131109) (lf 8121131109))) (node (node (lf 98966046916740) (lf 1026938369496236039) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124557991190806554) (lf 1080966172667232314) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332287299617) (lf 6124958620587021942796) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139548161054703836) (lf 104464745218086) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4228128783) (lf 1135019264605519900) (lf 4228128783) (lf 4228128783)) (node (lf 14430052551) (lf 1135033558256894042) (lf 14430052551) (lf 14430052551)) (node (lf 66527500754985) (lf 999887087736193038) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211577) (lf 127556637229126) (lf 3211577) (lf 3211577)))) (node (node (node (lf 303109) (lf 3506547) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 131953475846196) (lf 12550791339) (lf 12550791339)) (node (lf 1071971074081079438) (lf 1044959918186889238) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2089199) (lf 7010483406417541988374) (lf 2089199) (lf 2089199))) (node (node (lf 1187857) (lf 1116991671687872519) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 1044959920468590648) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523817079) (lf 792721499374354464) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410069) (lf 1080989263955099748) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 1144026463994544204) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764448) (lf 6493974566855176880140) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3416479) (lf 118759067680816) (lf 3416479) (lf 3416479))) (node (node (lf 10625756950164750401552) (lf 1080989262411497500) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047159881) (lf 9372063007504822370404) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803241) (lf 990896381156114446) (lf 136905372803241) (lf 136905372803241)) (lf 3195205))) (node (node (node (lf 598033) (lf 3539325) (lf 598033) (lf 598033)) (node (lf 129754184581260) (lf 963869282344288308) (lf 129754184581260) (lf 129754184581260)) (node (lf 16174948553) (lf 10335576090) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587504) (lf 999903580947726358) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879456909) (lf 16107044869) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025196665124454420) (lf 136354475212896) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103972048137830297449857048) (lf 1022425980218163268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66527500640313) (lf 114359947362336) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 98961684070428) (lf 3959660571) (lf 3959660571)) (node (lf 104465954111648) (lf 1144031961552699476) (lf 104465954111648) (lf 104465954111648)) (node (lf 107598678076771388835266596) (lf 999903580276637708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227925) (lf 13153894460) (lf 3227925) (lf 3227925))) (node (node (lf 10773348927599102173188) (lf 8412526041208705155118) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13758980291) (lf 1022408384273760268) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 6493947549655459119124) (lf 614443) (lf 614443)) (lf 3424597))) (node (node (node (lf 1646745) (lf 125353251864604) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 9372062981116543303732) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 990879889286758426) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 14161207443) (lf 14161207443)) (node (lf 11511308765289616048152) (lf 139654620758136) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1558312547386998810) (lf 124809469689944) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 1040507) (lf 855774093315112996) (lf 1040507) (lf 1040507))) (node (node (lf 33537051025429) (lf 16643981340) (lf 33537051025429) (lf 33537051025429)) (node (lf 97926681079912863791333380) (lf 1144052852273938516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 5903633721598635327502) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178789) (lf 14765506622) (lf 3178789) (lf 3178789))) (node (node (lf 2751782949) (lf 837765194242801710) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1022435872199081998) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 8560027921910960783380) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 1144009971320176686) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16040845521) (lf 15234924564) (lf 16040845521) (lf 16040845521)) (node (lf 8523751535) (lf 114359142055956) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 1026916381478387758) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686383) (lf 138552156323916) (lf 16174686383) (lf 16174686383)) (node (lf 135804653084887) (lf 1022424879364341808) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389566549) (lf 999903581216161818) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838659603) (lf 1080981567373705302) (lf 5838659603) (lf 5838659603)) (node (lf 1126004372998078634) (lf 9371954898024021098554) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025212121) (lf 5682263784414951669772) (lf 123710025212121) (lf 123710025212121)) (node (lf 1720444884832141374) (lf 14899527718) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4228046863) (lf 123151745450012) (lf 4228046863) (lf 4228046863)) (node (lf 15503909063) (lf 1144050653250650202) (lf 15503909063) (lf 15503909063)) (node (lf 108807751488355205487591464) (lf 91268994875406) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359035) (lf 14899871824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3424633) (lf 1351813) (lf 1351813)) (node (lf 11879669925) (lf 837768492777685044) (lf 11879669925) (lf 11879669925)) (node (lf 1712209) (lf 1130491477735243802) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 87970996813846) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 12483354682) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 53332287348821) (lf 124808529051708) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 96767761055776) (lf 8523800663) (lf 8523800663))) (node (node (lf 5973155865) (lf 1080990363332509798) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 1080976068271882316) (lf 17114325179) (lf 17114325179)) (node (lf 827491) (lf 999887087601975308) (lf 827491) (lf 827491)) (node (lf 3211529) (lf 127555160834096) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1080990361923141660) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 9298276032309361573990) (lf 15638012103) (lf 15638012103)) (node (lf 9150634525732254580904) (lf 108861181181966) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 1187975) (lf 3441023) (lf 1187975) (lf 1187975)) (node (lf 34637904994319) (lf 1144013269855060020) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556937) (lf 1022413883174158368) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085497268139327664) (lf 108861718052886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14027202705) (lf 16643981317) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 131956697071716) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 124809335324742) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496542763149099064) (lf 14765260832) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6107127819) (lf 1116991671687872540) (lf 6107127819) (lf 6107127819)) (node (lf 13356277955) (lf 139646433181780) (lf 13356277955) (lf 13356277955)) (node (lf 134705543946405) (lf 990910674673270796) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 13959299132) (lf 3162391) (lf 3162391))) (node (node (lf 15369412773) (lf 112161863598126) (lf 15369412773) (lf 15369412773)) (node (lf 1679437) (lf 1022431474018287628) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 999883789603913748) (lf 2056429) (lf 2056429)) (lf 3359063))) (node (node (node (lf 1006739467) (lf 131950321729564) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 117660227125306) (lf 105015105872015) (lf 105015105872015)) (node (lf 46734814781461) (lf 1022425978070679588) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023651) (lf 7010510430214329516058) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1144016568389681159) (lf 1220629) (lf 1220629)) (node (lf 136901614280873) (lf 9150503897146556252218) (lf 136901614280873) (lf 136901614280873)) (node (lf 138553499295948) (lf 15235530972) (lf 138553499295948) (lf 138553499295948)) (node (lf 2089211) (lf 118758262374436) (lf 2089211) (lf 2089211))) (node (node (lf 33537319477261) (lf 102260219002908) (lf 33537319477261) (lf 33537319477261)) (node (lf 918844288368394372) (lf 1135024762163773526) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 999881590177972238) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162407) (lf 7969930296323065118788) (lf 3162407) (lf 3162407))) (node (node (lf 3288670245) (lf 9371783754641110941742) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323533) (lf 16845488142) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 91269397528596) (lf 7584194637) (lf 7584194637)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p28919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196a3d1c7a30ce143c6285853aa1df07dc64c50c980ba432405250ed8c561caa818d03107c9435636384db0dd1434e317829f0cad1196232803b007e43542f990d30ca60942407c82d101d434e2f390d2a1d7188c2b750d790721d0402e444d889a42fe85f805c88cb179c23290d3854e196a862c05d218a074a673c80d1082214244ed0d9113a1bb23afc8470ebd325e272807a913b053c86b4831909e20c43384465a1aa434c232867d0cea325c37686531fda33f465686870cfa17cc2f3804d0096013c0288c3b17fe32741428ce7096e0974247889c89af135c08590e98fd61d56424875489af0ebc26b50e780ba0274864c7490e7d1fb63f68839194f1dcc0db446588d211948644c978ca616dc874852521c6012c5fd8c97009e179c2f9804b050a439c6534c97809e325a874c4532191439e12e8894a1cb051c09150e389ca4386234807a94770ac451d50df8d4a20ce42088330ce1415e35e8623086e0e2439190570add1f9636084910fca15ba86ec7cd0e9321243a450db817e408a86cc15121af036c03d50d58bce0a9c32b50d38cfa179c33a85b50caa43461e386e8a19f037403d50cd83520d62865c2a706b1432627f8d04a18f1f4c24250c58ef21cfa861c4d70e8701743a187eea17f42fc3a050c18fda42fe41c87ce8ef720e43bd50bd81a601ea0b4c15300f5059e0b4802502cd42ee15682ab00f542e67d9869f0b921c0a27dc313216613ea85bc1af0a3942d615f82bd07b142ce3d487b50ff53f7e37f86c90c621caa3f8cfdf0fe1422e845872aa16321043f150af82a60864856c0df00f542ae3da87a8a1530a5c14150a7852e0a1a852c82d1031428e1cf85808e3b21643cf86f70e3a19ac18750a19002146a84fcfe31095427637d816109ed3f6e3808fdaa1371af4311871aa0ab201482a5099811a05927edcfdb063d1c4e3048712a12f0f542045095878a01ea849c47309e542463a1805c8f3320e43cc479d8ffa1e72249c4730925423e3058654a11b187c39d508b8d060c7a844c61f0e35421e317865a903f207c2ec50858c561ca2841c6cb0e511cde39b884ca08b1be41e78605208942063808237067a0c8a831c2370bed1cee37c880520aa1fc438d873b0cc2418a83fc85b0fe1415637c84f709ea173c82a50798df21fcc4269078a0fb06bc77047218dee1c8283dc07300ee06f2402c6f510b2217439d873710961fcc83c47398e72201283cc4f709ea17243318702a0ef03cc09444eb8a0a3ea2273c4e700ee13aa25cc7010d960cfc39644b389721a0425950758c5a17da839c3dd07b600c2838c6f70e0640e4837c6f70d7a188c38e506d8a8a18cc1cf86cd0b0d41ae1ea90468e1b1a7c38650698422082c2b1503f8bda01e4108820b207d419e2a2854903d920762ec884b10b62072832c60d202e093c14d81ec8ff31ce43fc506390961c0a830c84f0fe50f661ec83d70061417e38d8fdd9fba1fca82ec02d02c9416e30b824ea0b3162c2b85057a06e217a82ac6690e35414e2a385490061414635f871a8f9320b43e4504f89fa185438a504d8d3a1c12825c647209321344278826904b16ec41250478c324052822c85d0e6e1fcc42c873b10961c0c33184f2a087187c820c6f70e3940fe2f083d507b60dfc2b2503d90961cec42c871aa077150c3099014a07340b442c50379082205a81ac5eb0bce0c7a3f2c819105a1f92819c5d90fee20b440f471b8dee1c6a818c7f110b61f1a817c7f1205b216c42550298dee1c8c8148266a05720b43c250298f0a20b4430502783d618d40f75025809e07ac31a8ff6822300ec0778110a0470bd402e879b0e87208c3a14275809e15e413a81ec85d700fc10581c703c10b86170867b05d503c6027820d04e207aa077c0f101de1a42810c2b7063d407e01e86ad02314076341868f0961406e294865aa033125c24f8690a01315ec1df9008a02f0834105824ea02b1c0411885f6a02718cc808c3d50bed40260279008a01f03b4088500d840a0bc2805c0ed02960442804c1ef005e0e82803c4ab09521a42802c051077e01ea801cee30c863b5a7ffc03b1ffd40061a38ebe9fff03b416e81109ffb02ac7fdc619049d3fe61a4834d1e5d1de642487789fef082c02781c703dd000e027820d03e100060058003000201741c7873d0f7b211c3de4ff58dfe1b0c7f8445f88be01ea385c73b10961c2a7f9c6f50f3e1e9c39d873910961fe427a84f70cc617243854ff18c720d043954fef8dfa183c35787129fdb0c04181807a9fd70f2403d45c78b8e1c2c425873b0f3e20bc18785d50ce1171e2e385cb0ce20c3c3d1c83310821e8a7f4c0eb022d3f9e03784e89fcb12f428d4fe390b61e7a7f0cfc70a313f7e42d87fe9fbb1cdc42e4fdb8cf61c4a7ecc70104620c8a7ebc61704a53f5630a85009fa70adc1744fd1897e14627e7c5430ac13f3617e82e49f970f0c3744fc982c20c5a7e3c5bb0ffd3f163548fc38dfa185c3894fc18e0208c41924fbd8dee055c7de873b10961c1c33086650e3e0c447dfc85d0f43213c3d04fbd8dee1e7c42c83110cd61c7a7ddc2b1061d3ee637e87128e2f1bf430b87169f6f1bdc3f887f30e761cdc425885d0e06171438d4fb582c2089427a866f062d3ece37c847109e53ec61af83b90d560e0a7d7c6f902c20c4a2ddc85b10b116e62dc80790b75) (ReplayFast.packedGroup 6 0x7ce7d08f531e7e44b473541a39576049c37f86c30e5607cc5648e4703460664743876d867e059a0d1c6ff0d86068a0f9c6ff15ce1b044f686250a821bd456484730eda09742b88815109e1fcc83c84f303320f347218c390bee07340f9476d8dfe1b0c56481a38e560ccc19f8a8902c241e4427876d219a068a3a0c33b0e4516462ba8ae715761b044f686250a822bc437a88d9024e2bbc2c8869500e207d468985b90422150c81f87410ae232747218813102e1c1442d88411b3e20ec42f819f0db241bc2618af3109a2b5281fcae70a8227b455d88db11ae049c79a8cad1c8e1c1408e8da506c6067c0578f490a2a21342268af31e66109482b4f4995de2aec2778ad509863cda3a0caef15ce2aec36089ed0c4a1504093825b04ba1d047228af30e462164430885b105a20ec40c86d9091e15ba722caef15761bfc426870509de2b542618dc29a271b0431285411a26344479f8e6b0e0a372c12e8f210ae207cc409802f10b60e8441d8f97091e1b62426c6ff0a1e1ca41b1867f0e0915d657888d9109a39142ba8f09195a32ac0f88ff703e60734776802f0bee40fc1ea8adf0702154479845758d9e2aec46d88d7024e081c2ba8071016e07c478c8f0f1c860ed486d4575840e1b3c2c48ae715761b044f686250a821bd446d88d7024e3d2446f8af306761c8c430882d103215d41c483ab226207cc01380b5086e0f545649045153544c678c8e43225b032c86dc11d20453d2637a89ed15ce32ec7878cb903e607342fb88df07aa2bcc5648a9b0676411439147338e66004a742c0cb089939164268abb11b22bbc2c88da389da2b9c2c68adf0a8623646d186d71e363fdc0f990691dfe00ac3598115146e0b3c7114da39e9a343e2608aaa909b2b9c57888db11ae049c0fe856d109a1b3c6878f3d1e4e3cd47238f3302620ed421690db1b49343e2c486f1097a2b9c2b68abb0d8227b437a825b11be2bcc391885f10821f8c679c49108e62b2255cc1af12e9237e37886ff0d861ca428784e8909b2b9c0f1858911b22bbc2c8858d043e077456f47419b0230e461d87048b271d0406380cb1dad16462e08da30b2201ec2c98aef0b823af22c9caef0b26049c0f889ed109a3c3c36b84ed1e35213657385951576081c05b856d04ba190436b884d0e8204ec08e8e3e8e83236c46b829580ba1d0441c8789052921360678dc309de149c1b146419b563d242168f508b2707c42e089ed226a3c82226c3a7089916460f88641109a01bc09589ef15d2237c4718cf31e7e16442c981f11e123cd42b68f33074200a401680b50252369405f8ab899e73914147828d04ba33cc321859120463d2a679cfa11ea6372c81180b5074e00a41d08f96909b19040f8812700f602dc4f78ae911be238c4268f3f0b22164c55ccf271572391a426c12711c6237c57480b71c8a0a3412e884d0c8616447a58e61157304c4811484d824e2af4276912c8c8307c455c806f0c8244a40a881471d7e391c0c9818d1b4a44e4743464180de3914426864120ee050c7428128909b163c32189eb19e633c412e8dc10e0b02d404780910bed19060fc8047025601bc2fe8d0f1f423d4c7358641019644c425e8151029a3b8c71580e30e0a27ac12e818d1b9644e47584705806a1a5437a86b90db2210c41e882d109e2064426856f0e0a0e9c0be82cd2267017408487550e7d44c6037913104ba372c05a808f010a094a898cfa71cd6278c89684c30326279c0dc9002957307c403d8ab91d7b13b48944ab99c8a2ae42c7864313d609748998dc09573049c75e89eb22622ae275ecebd226b09746e59133819e0d6275ec6b9024e1a5475e84bd09de1b6441d885b10b23eb4844850f13e53af64f18e6b225a3e9c0c984c3200606ec4f34e85a26a3b8a6d1c1f10b8244cc5788da315e9391679086431e31368e0379137225205440a38aeb0b1e391475e818d03263a146d19139811a02d289bc9f115d6163c790825d226e050c1ac513795d6163c55f912d02a20d6289ac025016a372c0c78eb0a26707c42e0807b15e244cc57a8aeb0b1e3cfa899caf5024e27c45758abf0b1e3c84898c25d225a13bc897c1bb06b144b67358fa71b96123c7d6842d1f2d44ae2618e62a2533cfc79b86d71e4d0d8e21d843906c60e821b2c3a10a8e0d9434851278bde08f411d869108ee11e401851259d9a3d7c28b8f6489af04e401c84d6a247188c2b85121845a034c06c82851fee094288fc6770cfe1ba288ec6ab0b5e1ba288dc6f90dee2e82851c6c70c5a15142d490a2a233014425947238c4a1af43914fcb8a9217bc0f082508de736ec12e8f168ac31aac7e585608de31bc433986f2992f138c64b511782de05ec6985115828e0514376511389c212da73bc62d07aa10e271dc4e109650086031802103c1365673b8e3b03323652888c01d003e0592887c62d08a6196a886c62d08ba196a385c6f50e15442e2dd8808a09b1bd48265109807600fc883c2a704ad1c7637a871ca20b04dc81151038cf2126c376510190b6216483750ff8d3a180487ec6f50e0943ee36190eca1f318b422c843a8e0f1bd43834fbb844a3eea87bcdef1a8205d473d502d8c5a116432d4e6f8c52195a69cc47309e91c76382902d0e3934be3cf8d3902ea39ba3cfc16f02f634ba385c70b0f3d135e24084d6a1eb126434850f38bd6)) (q (ReplayFast.packedGroup 6 0x2124555502182b225d221ac5e908693ff646e88d901a20d8e150807a815f2374057861711ba02bc7fe900115de2aec57383630b12163456f86af1f9e158c7fb84ed1c8a3d24807850f09862b52807cf1b0ada3e427a4cf510dae3e92722c35f07410d8e46e80af1ffa18dc8008aef0dfa2aec4f683630a1e3d2456a84ef098633ec7d385c100e20844722825d1e350d8e7d683631a1617040388704a0031aa436186ed0c2e16cc31b87290a3e13a27fec8dd015e2b9c55d86c113da2bcc19d872310be1ff48008aef0c2e3ee434986af15563ff456f500b8b1a2b7a800c8dd1f8a02ba08fc11d023e1ccc39a4ffd8b1a3f2e26086d89f9313f454d8fbd95562b247ddc3cf1f651136024844c9f6b00cc86444fb8df613ea69cc3351f69171e37a85c68e0b012c38242998532448242dc5431f951f962a087e4909f119c87148498dea42e2423c04f20c904460a481109083189c814483f80763ff22b0c5430ac120e637f908a906f0cb47de48358df63f223a0c6f70e811c8e37b8722905f1a04881479f82fa1e7a416c6fb1f7520ae2a090ea9047183488348218dee34e240fc6c72225202e37c9092900f0d2480045738a8215ca189c6fb0625154e29f8552821300d4084456f8a8215ba0eac03703a9074e01b81d286ef00e41bb437580720dd2050c0330141028e01980a2813b00cc04e409f8066027a052c033014904860228120821b00d408641e9808e07a20f3c04703cd043e01a810e86f300e41bc41d7806e075a085c03502150e460248390872701241c9438f80920e3a1cac04907291c7e37b871e8ae315042b847d5909e1f523efc84f10151d1e42d87468f83216c3ef40139046004a3a6c8230e991e2e411878a8f7320e43dc476190721d823abc8390ead1ed641c87c08ed71ed43b547e7900e1f9a3edc8070fb51f2e40387ca8edf201c3b74769900e1da240dc82d103d2036416882a8ffb210441f479590821e523ebc8410fad1eee420880c8f671ecc3dd47d18f661f423e2c7b30f891ede3fe881a8f631ff43d8478d8ffa1e323c1c7fd0f051df63fe877c8e8b21243a247ab90921eda3c8c8490f551cce42387328eff211c3bf4671906e19c23c7c8350ce11d1e41786708bb320842ec42b58f220ad23a2c78f056901763a3805c8e7f1d1402e473d8e7e017239ac73d00b9004e39a801290cb0dcc30186a307ce026412a81cf0aad1ea63d487b510ca4102804c61d0a8241623f9c33902c20c4433786f70626175c33585d12082217442787f309f10c3e37d830e862f1bec18b43118df60c4218ac6fb06291c0e37a87028e131bd438444f78df213da279c6f909e513d637c84f489f31be427c45558a7e15522abc53f0aad3ffe02690e49fe71bfc87d4ff18dfe43b273bc4531ced3fa6305910e88cb1bf423247138dfa1c4a7d8c6ff21093c6637f908284eb083413a4ebd84164092742c04f204d368e2a190689a2708c482d4cf3809a41da64ec6fd209d21663809020903300f48054817842240223f1c03d201d1e160a58ffe8e631bfc7f841eb809e07aa0f6c04f03d907be02781ee874301441d0472d8dfe1cb2395c6ff0e551cbe37f872e8e531bfc39447158dfe1cc2193c701064d02ae01d80aa86cf151c1b34117807a045a089c03d0225161e2a285868e2300f47f44125809a0492094c04d0251049e0268126816b012c05a4115807a0452091c04d0245046601e81188ac7150c2b145678a86159a2c2c5450b09160e2a285828b0315142c041e1807e07821c0c04107010dfe020837e870b01041c2438380820e0a1c3c041070d0c7e380831e86431c0419043238e020c8a192c701064915962a185648ad3150c2b446418dfa1c522d9c6fd0e21164637a911a804300fc0104575809e419a133c0411f6102be57880af157607ce56485f90dea184c30c8adf15361a741e78703205e424a0f8c1611fe63eba057cae715761b044f68af1024e15d42c8863715e60cec837885f10821f8c0f985890de212f4679812715ce2aec2c8863703e627b4579833b20de218441687850d9e189446d88d7075615b40f88f271c8e099c104811d015d07c60938ae71576164431b81f30ada0eac36788db11ae081c2d9807103e244c478745b3824e2b9c55d85910c6e07cc103856d07560e2436785e911b201ec2d980ad086a162437884e90a4e0d622d9c5eb11b6235c320901701963c620f9c9ed15e60cec8378861105a206436786c10c4a150446d88d70ade448c1c581e503e63c9c7238f3d023a10c46d280af815e408a0f9c8d711b61b3c4f68af3067615048378861105a2064360912303ca18942b7838b03e6236412e881315be16cc03d80b70c8332742188dab21b636022c8cae715761b044f686250a82236c46b812715de1a5431b8af3067641bc42c886110b620b441d88190b2215bc36c86db224604fc24784c303ca39847428e468b232b9c4f68af3067641bc42f88410fc62bbc46c85910c8207c403d8f0f0dae44bc2778f1a8c832bbc6d18aba8b232bbc573858915761b042b68ebd04ba190436b8cf2843f077410f457595ce2bc42ba85910346049c46b88db15761b3c4f68af306761504360906f10c220b440c912303ca18942b7838b03e623644098adf0b6601ec40b8515016e144c64ece6921b63d4240bd12f15a9204e300869d20e1) (ReplayFast.packedGroup 6 0x2b7c2dc858d1f4d43b687590ed015d440e1588316a1f713d43f8c7f10a3543b67fa8512908312fc42050eb95ce1444872caf31592426c42e9061155611c4871d02109e9433624187db1021420e28085b29fc3181438148df8d961cc2391caef15922a240b08ad5155613c426281671d4d068e1129082815f02bc4f68ae703463f842288a9b11be4324849906915e60cec39190cd21b73fbc57850cda08a2b22864caef15ce2b7c85cc5b90b1a3eb285bc6952115424e55d8aef155613b42608fa4a117181482d9085a05e1c0a46fc50f15e62b2419d872310ba418446f5083865a43f4832d09f06253f860d180af087e27b45738ad51fc2419c8349064a0f318547dc507795aa2bbc55584f1098a3e92834c6371e31419e56a8aef157613bc2618fa49fc310fc4f684211fc140a62628518a00303740de4fe195aa419456a8aef0a22049c55d84ef1592130c2398dc31cc614640cc880120c213d27dec49d09dd068e05789ed15ce068c82b8af306761c8c2288a9b10ba41847de48df9f762aaa0d1c0af15ce068c11189ed15e60cec39188630e722b5421f88de834702bc56a843f13da2b9c0d18af10d523f8480085129fc31b1c28886ed15e612f419d8fe10e45068e0578ad5087e27b4573902903464196579833b0e46218c39c88dfa16e25d20d1cabb015e107c46e88d911be16240f981a301be086c03d50298a2240a282dc47320b30f3c27950578d86403e31b850f0e51402e757818d1cd106966cc81951b0102be05781a51ea71b2c288904e90271aa437547e5843616f21b1c2a506c51b5624185978fae1fd21c5c6cb0a1a413a0f2c0f3024506964f68af3067602bc573872310c2217c85287fd0daa2bbc0d280030bb20e2c57881e51fde2b7a0f2c6970b1a07921c5caef13da2bcc19d872310c61ce442f87fd10c2429434a81e507162bbc555850b15aa1136262884087170e2c7a48f1f094a15b47ca41e595e61af44f6833b0c4a235c7a98fa10ae215bc7bd86d903ca0d2c09f8ee30192145c22641a58daa2bbc4f68af306762b9c0d285f90c2e2bc434a9070834b1b5457789ed15e60cec573872310ba418442f87fd10c2429435e862511ae236c0d28af10b2e1f9456f86af0b66158c7e48ff715aa2aac27884c522523e9c7d2900f1e3609742168dc28fcb1a5c2c686db0db23e842b78f3f040a0ea409f900a8b2f2bbc2c485b90d5e16cc7e48ad51556164e34c84c50db10bbe0ac821f879e13da0d2c6d515de27b4579833b15ce1c8c4318739034a2b5455584c50fc9069657386d515de27b4579833b0d7a1c8c43090a510be1ff405781a510262b7c2c985950b2e087c3598a3705de142c7a442ef8d2a235c46d84bd0dba0bbc2858f3d1f3e402e0658294843f237446c85631fee087c897807a8b271a5431288dd11b23d4c7d085710ade1b6479f8205074e078c09f825d0b26087c6e580cf00f50696577869506762b9c39188630ede217c3fe8861214a1af431285890ae215bc36c8389097a069456a8ffd898a2aaa0d2c33b0a1612cc79e853b023609740d481a4957312cc258847902451b5605789ed15e60cec573872310c61ce442e906110c2203c3638aab20162ae436a8af10d3e3ff446e88d904360a9403d500b95561b1c2fc900b15e21aa4307861515be2a6c35183730dd616242a9500b8bf21a7c83846d58d8e27b4579833b15ce1c8c431873910ba418455c86d515e13ff637586ab15be18048384ab98d5216cc3768fc9097a2b54420cab90a351b5657389ed15e60cec39186c710c61ce436a86ab0dda12f426d8ad50fcb433428d46d593da2bcc19d8ae710262b7a2b2c6ab0b79047e351811d86e6154a057cae713da189409380af023e2bc4420900115de176408e860f15be1a5c2c68ffc823b02bc08f8af1108240042ec8aef00062aec0938ae713da18942b28f211ea63ff40f286630daa04743f24841815e047c5788ae71576049c4f6862515e60cec391886110be42943fe8fc515de176430b8fb90d261abc805903e823f02bc08f85d915de1a540938ae713da18944208ffd0b1a2b7c309856595ce2bbc2c68adf0bb2000c82b90590bb22bbc55d86370a1e2b5427784c31f2210947228564a0b32bbc1c4856d1e1e1b5c28784ef201d415e0018ae7209e3c7c339856d1f9e39147ca4ffd95de2aec7d68e6b1ffa123c7d3850f09dd3ff65738abb0d8215bc852850f10862b54426c4c30db1047655d81271cd604747d0884d091e14542778fa69edf089418b484d95aa237446b844d0c6e02dc42648418d2a000c5738abb0d82049c4f6862515e60cec391886110be210485287fd071640fc2c6856d15be3dbc21584251c8a15942fc90708acb150c7e785650cea08fc2fb4f6f93da2bcc19d8f6f1cbe3ff41a58dbf03263b4a81fc6c10ade1b642478e6a8bb3086c2e0438b93da2bcc19d8f791cd23ff41a58dc9044f064c77042238d86413a08fc6f5015e2b9c55d86c113da18942a088dd11ae236c46c903f0d8618dc46f8589043616f4564807b0d5611cc05b80d10dda12f43f2838907160e3421b83cd07aa202c54d87f70fea1fe430290a5216217642b88493044e088c0f2811ea09f18dc394502995e60cec814484186760a2c78b88411c860d2c0c98eb4a07f27b4579833b15ce40a6391902790ba1cdc8308ac9204b))) (q (q (ReplayFast.packedGroup 6 0x158a0d1c157034540fe34a86bb207e13047d983890fea451c2c050eb8d2e11cc2608ffca19313f488950b78c621b241de83cb0b01424e41987f509e541a631886c90b0e160410885c2888f1a742234fc989c616b4374437986f23ee2226c21103d5111e3009084871b215438143798d4611320f9c4811c5102be05790eb08aa2b2428a81f315ce3e7c8348abb22422bbc864837915e2424c7e48af30ff2218c84d43798a961b041d190b71536111c1be87cf1f0e1ee41bb8379071a0f4481f51218446448c5795069a1d607cc0578ae720d24484579912f219144de89b885ca12711cc0f9904f0ce62aac2609092a2830cbc87e512d8d3e3f82890c0770d8e137c1cb8ab8a1d72b540f980af00ee01cc4ba81bd20f907ce57390eb157607cc28791208b67183c35785b283e743ac89690eb03e62bc43548ad515762b248a08aaaa04f0ef41df86e8889b17e430a855306e62a6a0f9cae7204e11340f9912c889b2aac0f98aef0a222bcc56a844d15cd451e3fe85890db107ce0f98aaa90833b64769848f1c7d07ce5738ad5228e2aec36080af00e607cc4208af2a28f02bc57386c715561a7c8a38703109616ec288909b15e5451e2fc860115be15862d88560a28b32747f78a9b1ffa2b7a8a1c61106fa3f3a2b2c60f0ac9450623984bf21273fbc7dc8adf0c2a1a8c54d8ffd86e61b522e3c08d0169165639b883c815f2b9c2ca8ffd0b8e02bc864909320d22bcc897d09b10ba41847e4912ea1272aec849814f028a054c7708e691f4a14ec0c9848f1b9244fe20e8f94a04b1cdc8309024a27703cc833c14502453ff62e380af15aa16545778ffd15e641a455d90670986054c7d245958b8e2b9c2ca8abb04464486579909b22422b222cac5c7015e088c2ca8af28b8f171c573850b0a1e2bcc84d8ac910ba4184579911b1575436e0dd8feca08b08742de45c7815e2b542e38af31ffa16542894ffd95ce426c42f87fd0d7a0bb457788d715be436c34a8ffd0db9235e34b858d0db5165656486c715ce426c17e8301146e235c57886a90b29235e42e8737208a44ec54d45c78b8e144489645c7959202bc18185111576171c57884e911ad171e36186370e5611cc57386c10b8e02ba850d0e52141171e19982fd067e28dc54486a106560ac42e345958b2a44f63548fb8a2770bf451b86a10e0e1c0c2fc88dd11b20bf41818fed146e0d8c054832b04a608c4544513988e612f42488aab0fc241847d95137a0c213ca81fc47309823ecc24890b10fe91e363c6873e9e9308dc18f48db8e8213da46bc6a9015e1b0c374821d1fde16f2391c02702c516563078615153616542de86e88b2b1aa425e86e7155611c43539136853b03bc08a40af853a02bc095806f00ea2b9c46b88db1ea21c8c57785c11f5a3d24104859502a2051c7708e69031a064c0ca8eaf1b923de404680b504ee096479e80c705271cfc3c682928e472b9c0578723053a40fc55d86c109ca088c3788fa515e61624311909b10c242942b7848f1cd2050c0a08cf31dc238a4757816f12e940fe03a903e823b180c08e5137a0ee1b5636a8fbaa26b077c171513190ba41847dd503f858e137457785c11a1f3d247d6429d8e4602bc03a8ae70a1e142c5798abb0c46426c430885f10ba42943fe9061053a2bbc2e0902715e23f2456f903f0b1a051c6878fa6a04f143c579902721350a76391850b15762b9c2878af3213602bc03a84e50de216f414e912fa04e2bc23a0d02f21f90a7631186c11f921fe4431874120820a744f6512d95762b242398ad515de130c87d4841a136218c39c88408e471c8c55d8ad515922aac2399129897e43ee7e8897483e73fd40f94fd1835e056487d41f3959212fc23986370dfe1a7c0f9908b15360f5487287e11002124c2488fd10a360e2421f818d086e02d4382808d18b143968308737109141de1b4837315be183c7e7482b82421d7c39a444da136218c39c844c8e472b5457380af00ea0b1c57785c11ea62bcc84d885d0e6e418442f87fd0fae2b2455586b9098a1a642388fbb0db221242418a9b0b1a2bc41b4861515be15963578fce858f1b1c03a84e10de2159437640af95ce02bc39190e521da2bcc1638abb212618ec564909b10ba4184239907707122aac7dd882a858f02bc39190e5058e43b45798ae71a1a342c84d90c9159221748308fc915e218ec8228a9b07aa1844883c22d0bed0b1e87282c7159143965738ac921ca2bcc883912315753f26357860f1f9216ca81fcaef15ce2b7c2dc86970b1a40fa891d09b22432174830911ba0422082889c6150b65441e2858722a1cb143c391482b95360e2e22883d508650b1e37c872315ce15041c586c709b62bcc55586f115721bb435e84710b120e2434986ad0d521aac4158a3715e22b7c40a86010fbe1cdc1638830a0ef1b04430885f214a42c441584910b1212f437842c78aaa0b1c87e47238e4641dc3918ae70446439214ec6a911ba23641998339151208dc1a88353063e0a74341889ca1db0d0467ec6390e5d1c8e56a80af21d62aec8768aef09de130c883812709de2aec56a8aef0986398c67d8cfd1592144c239911315e2183c3918a9b079e13cc83f87ff0a3606541a08f728e4718ec1ea90630e45444e56484c319f633f431d90b715360f5430885f7046e2a240b3910f82c23a9a883caef15ce) (ReplayFast.packedGroup 6 0x32405f8d8ea3e70ecc67751218d4244828f8c22504c939161dc8e44a3df1ff442f51ed8382074a8f5c14d023147a60a884e900e606f28f3cfc30462479633d8324a3c70afc19251e18286049a8efc6330bed47760438164a3b73f547dc4d91833236428ecc327057e04a28ebc6950e0d475619083230d0617ac39551d3897e146a8ccc603233147461e783e6a39f041c24351cda12247328acc6b70e3d11ee07d847b005205921a1c34322b147363f784d2a3971afc38f51c990c62154390871f0b8a471e3308702a38b05848d951c38d6e46428d9c7fb0ff242ac43191b2a383073c2aa51bf8c661b341cf8580a37b0f2c2e151bb820e27228dcc161233546de0ac84f4a36b0cec38f51b386721c848d8c71f0ba219ac18b51ad867646b28d7c32b105946b63138720a3571a7c3834839867e456c41c8fb8a3531ae441951a781b606f28d2c6b11f7120d619a82251069468e1168252a34308b4143519f82c20c528cec159233711c427a519986e6155a8cbc1df05d146561e7909ca32741cc2fb47898f121e6417b51358d6644d28c8c703231f40e438f5127a24e0c922c2c4710b09463626d9172a31711448c4c3d521f718cc87d47c18d561f028c3c5d309e546160b38eaea3071cb4397868320694606361872ca2ff0214018511b8c72446a8bec55d0b7945ee3628586a2f31b148b65177867a45928bac33d052e0d528b9c6c722d945063509140a2e31b0c8b6516f8c0a1d028b6c6ad05fa1bb28b5c2b7064145a6402871e847b08f419151678b12160a8b2c23710b1458e19786a10e0d45860948cf301ea0c828afc74710953f363568fcc964717d41294a73828e049a520ca4114e60ca45914a41865e0cb4520515d80e201d40de48398bb6178c41c515b8ce619ec81a872aa2b318e411b8838a2af053c0de80710609453e81784f6908b1ce4422514980de11aa8a3c1570621451615b82e4a25f050c091511b86821c52871c7550e79436e0ef86130ad142fe03784f0a0ef0cfc08f4fe18d3e3f848178fbaa0430ac418a4fc98c7617da41bc339106d3a16118831e9a130adc3484a9b8fae1ff44198485058a1b723f0c3b504121b5685f844a8b0b1adc88d43798c021a74381411f84622162057cac906f2342408f8585015e4094579914715de1b545788aab0fc22a6c27e8fa88dab02bc1bc902515e6047c8a386d4823f047c56447d583b2093a08fc11f15de0de46848585015e409457987d515e2432454d8aab0fc31adc37b84710d323eec3fa87f91066218c157871f06660ce419d8a891e9227b23eac0af06f24094579811f0dab408457742c988e2452208fcac9023e0b24578411f8b0a02bc564863315561b148648a9b08e23eec3fb87f5101e42c408f86e920ee160425e84db07121b5455d866109211f06362912e859302bc2c28379228a2aec555902515e61afc31986c51f921bdc2388e8515be14fc30082c915363eec3e087f7097a203c87142c991ba236422883d508660e2416484bd0dda436c29d42c98d3e12443f087d50e6e0b228a2c6c509b60e7c37683031571438e3628fc911ba236437486ed023e436c7f68a9b08c614ea2c2cad50b0a438c56450fb873e10ca871d14715de2aac23884c521f5204e894851a8b0b2b2405783790c662b548128af3155616145778699204213145788fa520f2139c54d839f0d9a0f3c2c08589229d16161bc8aab015e18cc8128af30d8a1614578907915363eec3fb880f023e204c374858102a60ef41cf84e8823f169408f860315bd161636284712292438c35f8adf157616941cf8584a04b1b24318872886f30de434990250a1e142c5798ac9157611cc8a38aef22ae2bc455584c12289455e23986bf0d2640f28a3c6a90d562aac57890e315bd40961bc902515e21aa456a8aef15561314564847121f5409656a80af06f2455c577902515e6408456450258d2619cc319851115762b2423986bb098640943f0883d228d455e3558aab15be438c5644a37867a3d221bcc3790a1e142c5798ac9157628dc555515588e61afc88dc695207b3edc27985c90b9e40f43814a3788e61afc37b911b0fea1fe4431871f0e360ccc19c833b0b9a2a244f6823710b23d2451b82af22a71a9c41951498d3e43947db84f310ba45228a8c2fd0dd5453e35b86d9107a20ec42290610b761ce427b871f0322146a810c6b70d2a3edc8109054a29b130c28d437986f22aaa894c8010ffe1cdc2dd87030b8a1c6a1bccad5015e18cc564847122522bcc289839f0d9a16042c4837915de1adc26286990db220f441d9061229716ec27991498b9e1c6a1bcc0af0c662b5456491290a261b341cf85810b4a2b7c871837915e1438e35184710c021c0c425907f21c544a6238851122522aea8a3d1470db1047e2c485a5023e2b7a3e0c3730c061a8c23784830fb21f4c40787c10aa6451e24891398b120e242c04379a0f22a6c05786c50c662b242898fbb073e1fdc2c0880f0b1216941bc8adea25f16942c251138ff213d2742c69f0d8a11cc37a85a50b0a3a1437483890fc212f489c87d50e6e17242e982c9859220c22c2c5810b0a176c31a8da3222607aa891c589097a1b62890c107065e121c87e87db10a90b26157869f090a43f407f82c91f9a28da742c6c50b4a1ba437584bd060212441c485810b0a176c7429113838e)) (q (ReplayFast.packedGroup 6 0x1b5c3cd82f6a5eb0304979c08101394bc62a1854924014bbe0a684f0a5db032c05e8bf4a5d70b940f04a71828203ac0894a6d94e229b2607d2eb181e0b2c60352eb859a0b3c63d52e981a60214973c3fd01554b9610181fd18ed31f601c803718f943160e090c498074b940be817318054b96607816f188d4b8e06080c917bd4b8686b873d0e96484e3aa9212a5bf100c1c24b5196a22d4a608c03500723042654cca917b605ec6074ca982fa32a296ec01d00be02aa96dc24f05bb0b7496552d999de145c67c5017a02e07ba654c17f179932266448ca903f23262644c20703fa322295cc3bd25714b5e60c8517182d4b560a983bd09e14b4e3299044980330542478c00a5a305bc07284d6a59f26d468852438bf6490a4dac5430a8a26d2966c149023127160c287690f4d26fe0768116936b27144df858f0b3226d2538c58b14e14b2e2a18549121d2e9e5d28ba30b322e9a5d2c58d0b1e2e92616c049008a30b25a8c5430a8a2d442c68b4ea59319fc34584b7083612d265ccd1119f61b5c65c49bf8a8615144df858d136d4b1e2a2854903dd4b162a185492587085c0f052c199b2120467d52bf88e613d2154c2a90cb54af62a185470705216e033807101b2037c42d52bb8f6e1cfa95cc5450a8e12741d052b799f633c428b8c72a56b0fd41e08380a5670a8c10e8656916f00f445b49c58a8615144dc89c50b162702955c14b023143462a1854500ca018c2de502797c605ec60d4cf78f1a0a42670c2eb050530d633f86770792434248bc67f0cee409a487c21503c1242e6708cf7091e30d245bc0ed010e414a458c5430a8a01dc03a85bc8e871fec85583108dcb187c35b904084cf01141338d808aff1d0c268457d822a35ca2afc6131f9d12961af838284cf01246df92b304ce01dc09342678afe370c0248dbf008e367c40b8dcb025212940248dbf005a00ac07583a11ae6099c2af86b3070636f4240890f12161b5c2a88dab05be366a2afc4a5008e367c9178dab0dae243c45b8481059e36f46cd855f0705099e0248dbf008e367c2be86730d5a099c35592ab1b7a366c2408551121515fe0248dbf008e367c40b8dcb094a051c1de812509da03ac35682670dca1aac6b98dbd1b560bac6cd82cf0aa222c2252c0471b3e01246df8bff17fa245c0a384a5077a049401680f70afe0e8248bc917009236fc959c4ad1b914ac63b8893b8eaa042248bc0471b3e01246df89170afe2ff45ff80f70251245e6e180471b3e01246df8e451b7a4ac47fb88171b36159c6e585511216245c260893aa563205c95881450de14ac6092881700561bc4957c20f03dd4ab60758141024947ee23991faa557078417582170b0508ee15e823b063d4aa62c3844d0b014a9e2b482171f9d4a9630c8254a4a71a5c92952a381ae037c20652a1898a3f1e35b8fc70a354a7e06785c68c9b194432685f6a53b19741a686f0a5373fb403d85b70de143ee1ea845321f54a6631485a90ca94a5e26290a0a52b18ac93c52938c1246928b7c83b0db940f635f84732079416e8b7905a9fb708c47ed465fa176197632f85db0cb94a4630584610ca94a3e3418e84a51b1aa4389528b8a1e1cba944c6bb09864a1e38192858b2a1b62941c39f237e49f425d85871ffe084401581eaa5030514093527f90a62034322527d873e1b342584ca7a1ae329a93dc61304a5404e2cc86d89f0f151480941f39f0e07cc7d25279867e1caa93bc85f0ffa1b62928d2510aa949d63a5809c8f0f030c148809d0e921e1a939d2510db149c630b8640a4df1b6c3fe8828a4db18a432a526b8c563c62934c80f0fed1f2e3e58810858b0b143a35267878a0e1a932c61f0bfe110432252638c2a4692921c61f0d6e16649219040a4c3093c12a82a50155497e2289096a4bb085c2de525b8d060b8a927d24f10c149660ef8613049d495e3ef8826a3ff47fc42f52558b32155492886daa4a716642a952518fbe20f28e0c80f2381076612b825303b208cc018524f901a191a926c1551f81492e2fe8702a4931a8419590fc9f8f3f1c38d52478bfa1a8438152458c321022921c8250c89490634f8702a47f16dc884807a8dc31b8c3708690a47b03bc91840f781ee03d4348523b810a033405580b524530f5431d9228a2f7176c2f4840c882716f48bd85c28817104c2f0840aa473101c1f985f6a46f003c1bb5235857a08ec192523382120bc43adc79d0eb5489e1d2835d0216489c1ba52318292044a917c145041e0c12808c38306fe1844808477f8efe079c12c80b48e4700ac391522d82f6042a3f6c05b00b201543f684d08ecb181c2df443b8f8a1d9221ac43508751c5631887148ea30dd43d98750a457176c2f4840ea453186488352278f661d727d6c6431f5948960798ffea09717f482552238756435a1ffc5e10bea093a1f6c3ed07fe17da910c201006e01140989090a43f15741c1521d81f21a4290dc0e3021548660e581e08ab7156c0f05217841607aa90ac55d0b85484e0848007013948460768112a41f136c092477d8efa1d3a906c0e502ea042a905c087015548260498164a40f4104902cfbf061d480e04480d90155480610981e0a097412c38151dfa0e6477a84ac0412129304e01a8039182547fe3fe86daa3fb1a8c352869714a147ee35d84c3092147e66738552a3ef02f405d8eb8a3eb) (ReplayFast.packedGroup 6 0xadc1924bb1978a2ec42c68bba880b16645df43f187e210142fb53e58d460dcc9f293ed88e24fa29f5c1071c21219640787c910c949562fd9254a7d30f3c27c53e7811202aa930d261010e09529f2d2690aad4f8e1e18382a0bb1a8c2fd859908e20dcc1e7855324d213e23e0c02920b9158e02e87d108910d7e35585a50f82158c2b383b906be18441bf53e18d76130436e53df829a04529eec58b17854f6e31d8282a7b3163c5d753d788e213e29ead2a90bd20d9a8ddd1bb14e94f4e80e8fff09754a9e95385c11f9d20c637c8471106144de8288473226d4f463588fc2a383166434b85fb16b61b9414588612382093a9e7c2a7279b183432d525b8ce6496a3eac22f0fa90506940812702820b929e5c6b71559453e300869d0aa9118e1e7914f06f1117e231845e84d32d6c372828d051e21849e5902b008e010c13453cb8dca2184407925310be1ff45ad85990d6e4f0436c813f1a3e1e6c80653c982b241529e3c60d278b08c412753c3a77248d29e0c59923fe1b92927c6091fe219cc7dc4b5b8c3e17ec3728599249d2c2658489a302b62d6a9dfc6c30e554ef6116860d0bed4eee0b087210e3e17442e7866909f5480630c92a52402094a9dcc0270056059246dc3cf11b54ede32087170bb619cc395526f8dee189c112833710361e943fb83170cde13e2924d26f0c8d3f6e30b8fdaa1c3119c870509fa492427c8d7514785620ca48a350ef8b3243ba91fc5b5247d477e2a291dea24f1c0489350e9827243a2051c1f701451e0e0fe8782a5d717749755233826e48ca1b2c05106c934e637d8d38a76b01bc908539d827e4e727fec6a31ff90b1e03b82c6a19f0134867428984320a22050c0c301414c060fb9300a5671834959522d826a48b246bc6b911ad4ece1e184eca6a7085c9a95397842e4e5a2adc2170ab54c960a89324a63f085498f531b8a4a4c6a90ac217242947b60fb91ec90b7177442d52538bf6494a657c5dd195d4bd60b892f4a76303d47ff51f7817e47da8fac0cb23e94e7e066939ea75f052490842678086099a252c3b909494eb61e192bc8e2b1b2438a50db8d66436a232c5df08c93af60e38ebc9b53064c6d4538385764e0a987c139261d4eae85588570e0d4ea63fc84f6a74f42cc18a53a59fba41029d1c3cb09e105a610c8168a743086c2e15353878a4d4a9cfc0850c7602d29cec6d705e94e6e022813321ad07560fe8551038207529ccc63b086d4e5e2ae81e0a72b04fc86b46598c1a19629c9c0d10b8d4e462f585f508794e3e3a4936ea71b03641fe920aa717176c2f5824ea7131e2c3ba4feb84363faa9c3c095012617da9c2c0dd08d54d7e06c935ea7070ae40185217838e485a9c0c62d07aa182c2fb537f8c0a0f3c1f250cf8286433a9bec6cb1fe134263808d08a6f7182c1ea8e7726f309bc9bbc0d10e094dd635490c8a6e719e434086ec905f12cc363882f09614dc637f86390e5219fc2fb4289842a0932140c2890bd60a0290ec2b71f99025e1198096a43704b490d4125895a04923f7d0910fde13521b0c37f26760d84219408b81160e8207dc0fb24394dbe03f80b9013d4db612185f6802300440ea536b87da02aa9b4c039075a42429b3c3bd00f52e965d28ae6802f033c00b53658092329a874c10b21d2134a9b1c39526c31f1402e535f87f202aa9aec52302ce0cfc28952e781b24b9a9adc74b013e0f7c1bf53598a5a0544278425787964d52126c24d0bc6095a21dc12108760e4a9abc2c102194d560a8877ca6a715742df53518ad607ba9a7c17b269b06dc9098770a5634ac40db534b82ea4cda9a4c3c507054d1e1df83a0a68b157c0f0534381aa4d0620180aaa67f054c37383cb09d94cf606a80aa927724ec3df533b86be0ee41bf5339818a0f8c04f53378102027a99ac6cb0a221cb2999c3a7071d1e7610e807a8ec71e743b153318bc210f2913c3e3244d4cbe2d786070cad4cb63b881b6a657021406680aaa653085c80253278c6e1cba992c3c70a6213ba991c087107d4c36076930ca44701249114017802e007c03d5321802a007403d42df81de044a16cc2df05b21a42909c74924251d6e3ad810e87030d841c0531f85b2078298ec21d0b7d022e31985828113022404585f6a6370f1c0a384a109d1487e1e2921ea5fb00d497e4983806a04e41d992fc92b7260c4ad832b13750aa630682a88efb00ec06a807a885f106421185f6884f0e941ae838f06ea1eac3df4279884e10bc2fb426f84de09e42fb40a381461df48f6531980ea01dc2bd85c0a42b0f1490a53178a4606f298ac14709420492989c04726231cfc3ce82f08f07011c1d5856d0e7e07a63c181e8a61f042c87484d0a61b05340894fe780e63f9a7f5c0df1fd5347e01c83af21211e7e3cf8d1f02e6348a985c6b10d5e07825edc6170cee3ee25e8cbdb02fe05cc5e8530983c2093a61bc48f186d4c1e0469052a607313428b8c48995f17bc9814c798a2e32d2607cc0f18f232bc1688c0ca60b02ec5fa530384aa4bc412952e5980a04e463550ef8b1e2d92052c3e3018a0292532c2cd026e0422531c5430a8a298c533858f14c9321697290ef19094c0616891eca5ff04f409a8c18a5fb42443ac810aa5f70334623c08501692f6e623817117b54be601f803b04a94bae2f7868d0a86152433b8253049e22dc97552f7a122)))) (q (q (q (ReplayFast.packedGroup 6 0x5236230865aa917114c219548986660c5aa43c21705c1521623094838c564f3aa40c21306b151fe830880a892b01240228494a6bf1ecc52f525988e211bc5c045958b2a0de2307c60f2835436e15390db03be49649c5882304664d7c9e745958b1a165285fc073217d51f60b381571d591ece30791a48b2b16542c9475d8f661d74084526b8a1a49aaa32c6cd28c951ee9e88a58a8f308bc0f554778c5a10daa3ac4410bfe1922a39c61f0c89464e3169192a8e30a9ca37c60d205951b637d8627044a206aa35c50110ad404e34b9012a20f1bf48835131a2624102a34c2fb21c1480e30682a7049a4e2c9015467845a093a901c24f24064f3a9ddc7f31f7e4eeaa2cc46128b14fa60ad93e8a8cb0e7c25d508f8c5a423a869c60d21a5518e30490d2850b08b414249db8652276aa30c07100de0c12a2cc60b210d49ee11f82470bed462e0bc8d40a0cb0d640788352a0a3118432e4ffb8c5e4f3a56cc50b23151c5e1188ffa861308c493d42d595862b644b787171466041c16a8adb10722a0c0ad832928990b5623886f906120ccc35b82d515060cf44f3862702b2414256cc30928b20cfc541834113ce089456c83330d3225bc7eac32d0e0e055c83247178d6246947ea8716a8bf0564756545d81fe0b82a2dc2312381515e0ef90db080609322d1c6290d9a168c2c0542fa0720de2a16c62d26f549ce00f942ca4af03d4094470b8c1a195a187c70b061d416e34c837324e52b562f48284956b166492b430986122ad456c883915b61adc34c86cf158611c482d8ad50c3e3a141579186a5670564a17871aa2c70564a214ab5a8ae4acc519896f020e458c42887d727e24cd455a53f18d324fc2853c639214d50b60308114a2bf14fc8af8378a567047c1844ad3829e06f2184c30915061bec9598adb1fbe2b4c35c8ac312de0b5451991a51faa4edaa09c29728a94d860ad84f4a20f18ec88352b395062b0c9598ad512de056c8cd87f910c6512a999d361266520ce41986e4a5671b3c184905b8c124694153835506a2053c1828a97842a4e2c95943098d3250b4541945915b22b0c1848ad50bfa1c0c425907f23710c2634c8fdf26fa2b4c55a8ac308e20cd40b089e709ea0a7c3fa8fe928262a5c184905aa8b32b64a2bcac30b0a2b6a847c453211d51561169258a4e716649399252a8971adc8445051a89641027eec8211fba4142a29c61f20a151461538fe8a30f1be438d885f230e2172a27c5450b723442a26ce15137e3a6a903c0872679421e14f90868e8f1aec3a350c7866e189c11292068e8f1a6423784c10e8e431a161c5990bf61adc34c886110be20cc40787fd0aaa0b0c36d544b9fba13d2a02c86323693ebe313905e8b2f12142cb84f29067166429f86b70dee1a64430885f101e1ff4a02883290af182432045d382c23ebc3d390ab0ff2215c2e954498c6e1caa3d1c2a706a9174e87e85c927ad0b5623881070d320ac40ad832905aa13e42eb85d30f460c52a1ac4712869511e2f58252a88b183412853eb90a21f5c242512386f60d9a5d1d1bf224649f23cac60d04a51b4e19793ea8ce344e442845d58b322e8a16ac2b10d321fd43fd87f90fae1e54855848505aa0c5436985d50ce11c1e1968706a2731aec260846f21621ff424891391f954eae19593aaa88740bc8cd519f9fc6467aa20c335213d50fe7b28f6d0dae3d12a1ec03f007a0ba2a1dc39f0d9a18cc9545439a2621c7a82fd05f1f75442e372910b27ed50de2d191bea86b05848d984f4a2cf0dcc8b35187906641848c35433909616ec372543182b250be7ee919aa85b140c7bb53aba75620b2a15cf651eae120470a53bd8c5e4ef2278c3c309e14dee9bd8fe8846b12d425986870d1611e423b80510469398e6e181931cc550a676f8e2702f6359211ac2350bed509e859919aa84b114ca11c3d508190e1e1e083868fe31fc48cd54218c621602883c61717b6441a700c1611c01507e3078568a83b131434c93f70b324334407866910861b62a0dc041007e15a2866c69906e643349fb54198516073c6895417819e1c127fec4711ff94fc623793f0a35315048d446d18fae1a7c37a853f023a0dcc41986d10905459e425907f27da11c442887d710a61f248b391d0a82b056c27c54138d3e1bd42378238a82305840ab89b2a81f15441bb520f89ca483aa06c3b521ad502e3628580a81304dc242540783323712a02c6d908fa494aa01c04f00a2161a132c18f09e6175c13250dda1ba1122a00c1c703d94ffe30e858f0d7215c29fec0350072121a131c7cf0f720dda11cc54104c508d611c8235006118fe1b986a30a7e0f3c2ff880f0f92206c08e863f07c91f2e3e591d0a7f741fc9f64fcb8d323f2a9f0c69927c14fe62eb8314a7ef0dcc92953f5810e05aa9f9c76b03093f2e35d8fcaa7df01dc03a85c2a4af494c92b8644a74f4e9c9f6516782ea121a131c6c11065078e815880d04c6191c0f191669c0311c431082250df617fc9f68e010cce19b49f745838c621b242c153f1898212129f7c6fb0fea1fec41990ab0baa0c5a700c3cf1c01465e01f803b049940ce26585629d83055c0b089b089f705841e784fa82db00a40b643e187c2121a740c45107aa103a0b6c02d02d9392635991969c0340cc9f64d499c023a040ba8d489b533b046d48e48978b052c9084bbf8462) (ReplayFast.packedGroup 6 0x2e8c35b826910260b54339871b0c36189c3f991390f1629fc8bb89e28fe72a1c8bb89ea8f17142c400426984d22e8c35b826306721e2c8c790fe8f170ce43c5915917451e2e134885d0f421fcc186c6b1159909a65d1881323220b54134946f054e09a61318ba3232209a42658baf015d09a61318ba3067209a45ad80ae84d32e8c8c886930582098c19c80af0d6e187c41993c124860c34102900d019609a43cd878b052146461318ba30d6e4a5c8c893b5065a25a28c8d19114f94ed687f884b0b764aa619c871ea323464494b48e9a76a4c8a409c8e90d62204c557919197461adc13186930c02464419d917713c1204e4748ba30d6e098c34992a90c02204c8c881af067651a68bb894ea5532e8c47486b122ee25e44f881af0c4e4a825d7c6b7289647bc80948e984c62ebc42e873706f223a494bc6b1155d23a65d788630e72217439b885f04c63ca45d182630ffa1adc2c9859d0b361a4c26286dd0fae1ac4160848911d2112a5d7cba30d6e426c38d871f0b8a186c19c8ba30ce6415453e8baf10a2490282ac6b115192ebe54387fd2272164c2c494a497472ebc1318ba3252e4aa43568379109641fc565815b20a94aa63568a8b0d5a2ebc5d1826306f2212c2dd91ad22ee27ba94bc6ad12ed3ca630092409e230a9c8164db19e5236c412e8f108b3f059c905823104a50b6635986ad0cf219dc33a86730c1a0a9c8cb835905b20be417d859f271643842338657280616fa941c60d054e51a291bc66b236946ae2df865ca14311c41b984868b3f18349c5865a87cf0f3c238860306e61bdc29f94b71f763ff43fb87f5101e1f2440d87d7023a0f9c1f28623090e080c1da80c50272167a818c5fb06e60f3c7dd8441206140fe35f82c8a05f05545df4ff18c3e1c825d1cff10d5a2b5c5d190298ce6403a7f8cff10d5a2ab27f8cbaf1746098c3568379109641fc7f8847109ea0584814833f151540a61318379109641fc23884f502c205548ce86ad0cf60c844c34ff1975e098c1bc88550e722e8c3568ff1266a2df48e981af135d3fc65d18341067e0ccc3568b190d5a286c1318baf0c021a4c0d186ad135d2ebe35886ad15e92e8e3568af696e319141b4843f295d2c3e1ce92a884c71ab4359826315c126a683f8fe31a71098e359826315512126339873090031a4c33c8ba284c7098c35b94bc86ef05545c9426384c62ebc1bb902487a30efc10b85c286ef0f445d786b306ee41dc58a437787a20ddc16a8baf0a1a098c3188b710d661d7483b8b0e8ebb1a4c339903f22721724428870287a30ddc16a8baf0a1a098c3188b710d6619cc3ae816123361fd43fc913910aa0f423aec67316f244e442894c886ef1acc1bb8ac48e0f17f492043d18e0e26a21bbc471098a2dc41608693252e0f44428884b0fae41fc242837702de466a1e8c6b316e2131494b84710d2646ac42487f50fae12140be897086ef11c4872884923363eec279880110a20f4428c87d7090612141d680e5026a1d741bb4fd58c664a0a5d7c6b315c92e4e9f6902f2259122601a803909112e46a21924084c7098c5b886b317222e4c2c28bae97271ae41648ae497231acc56242638ce6098c80782d48897146c28c813b01924c42131c44b04c652fc1128b710d661a4c3398adf1fe20ccc7ea8970889713145b886b30d264e9456e426384c62dc43599077098a428458a4263898a2dc4359869304c62e449d28b150d6619cc19f8ff11725098e23884c516e20b04349867b1fc24394400902901923f440d8844b1096098c83f93a523362a1c0aa833f0641112e7f084712356212419887f50f5a1f5c3ab87b9090a120c08483ad246d098e238885110961f5c83f84831f660eb422583d104c552fea5f86b313d1530619f915aa97f5304a5f86b315ca19cca61c6390e55530635994bf06822b92a5fd4bf0d66530ca6294c116e21acca6294c710ba1cdca64c7071355531e8378b90a98b1adc1648b70a98752fc8bb86b306722a12a60d177162952fe5b886b30d6e0b2450b54bd96e21acc1648ac4a977128427353a58d7217f42c79286a3ff4e944104b718d621acc5714b6b8d6e47fca254b6796ce2dc42c68b6a976b163c2c58bb4a57701dc03a85bd0de11586355862b0d8615822cfd2bb0b3d52e6161944aa96f3eec934919890271a7c26286b7102545a621990af877a0e82303c2a70f29158630385af265e44742b08655215e1baa1c6c80520aa45a439087f90cc217141c6479d87921e72a2fc16728bd44de1e79136a96b41fc7dd54b3854e1972a58c6b70e3552be2818408a95b1c84872885ca9570e5c21a54a99f0e529e10681cd04d607aaa52d1bf14fd43160fb90c4a947049c09186c701ed528679b8e0509023cc2a4fc1490fc50c9e15f8326a93b1d6408647cb823a0dcc3e54fc9846e3f22a46d14f19ce0de2a27c60b29194eee1e7881a952f0ce49dd42a385462a5aa12c543289d1c1e34f8706a81f0ec4a07539d84124e728ccc6a323314c7e3059424823b1a8c08e41cb83964c7aa4dd00500f6012c21a4a9b8d362a6a989c0372625521e17c9486a9330a5c1ac5467852e519a2c0c5890b1a16045de549780e2170aa4ac58d1765291e9e88a46a8d30d6432d82f928d1524e3398fb0a9231cb439786730bb63ee2a10c6c92841523e230840f081648ac1eb93492521)) (q (ReplayFast.packedGroup 6 0x1a4c1318ba3252e1664300801303ce0de442988511096203c852880d0ffa41fc92980e9038a19142208a01000a2cc421380a083cf1ac41318ba3252e06ac2cc86010c32140c1bc88531096203c406907f24a60da40e28645087e425a0e2c5cf0c42427450441aba052004a0c1c8490025057e1bc88550e7221443fe86010d764a24261859b0b3a112c36e4105a982004e0098269156103a635d884c81431ae4312856e80271ac40098269174602842608b8f0996132425e815f0a2a098c0f38bc70bf6252c4a680e90d2619e4339850b24fa12c45e183890d7218742b78815206e42943ef882910864fdc2aa86470c8a235c10080cb0ac502860af851504d2004c3588ba108e216444a5894d03ce2f1c0748ba304c60b0434989cf02b243345a581050142210c7e59013171e1ae456c8bc2814317ec29f880f0aa615541b880a0820b11c42e7861d09f22f0c3fa8ad90ffa3f2c5c740a1901a056423886470c8a07fc06584490f9e1f343bd90d70e92111c0d58105103612141e987dd01421dac0c1415f84d2004c3588463174105760d78fcb108a474a009c26306f2079c38a8ba302be19a4009859504c61804074869310a6203c2a98371229e00dc42887fd1f96212c83f87d703ce09a435986ad0ce607142e7861b08fa057416a82d90dbe0ad44008745089e15c23a2cfb31731113e1cf91bf0b0e08442e1844f07963e6c7c8844526c515c61348ac0888f07fc0e1c1c303a507165d1815f0cd203a442887fd0fae214c406880f04d2098c160869308fa23bc30086470c8a032c8a781ff0aa60dc401b844721ae1f3c22484c5038a1b7a23ec4cb28121b7a15ac26911dd071630086470c8a032c8a781ff0aa64da43cd88e882bf03a43498013174621443fe86d905b216547e5815d84d22b0456c8aec8027098c30080e90d26214c407855306da453c01b8ba310a21ff4425907f0dea079c13482c10d721b6423e915f038a15c42e7861d12922e7427c815f02c2057400982b48ae31a4c1318ba310a21ff40748853101e180435c85530db2132c25e857305aa0dc47e5880d214a079c13486790ce615bc1c485710c8a2e2c28584b08ae32e8c35c80e910a642942b888510ffa1a4c131880f11ae20048a7826905824c4c065904b15e51656131860101d21a4c429880f0aa60dc48a788510ffa2034852844703ce09a45d182c1169206b45a386b90c3a402446b86d90c8e19140fb84cb01964c4a2b9c6b90b29079e3ae86f528a203a41348ba304c60b0434986790ce60de442988511096203c85287fd20fe04748a78fcb035a2d0c59e8b4708e21ae446b91a90b2a1b6440081c505aa12f428584b1071215bc2b985cf0c4a079c27c878102c205743a2475da8a203a413482630d622d2c08e880920fe2e849f68159139d0c560ab83148dab140c7d4446388e2118c5d146d185b20b54300924110a6214440787d70ffa453c2c986df039e19a4176945d0909118e16a82d91fa2273a223c833023906c61bc826281d309a43498263174606c436a844701d206b4231869304c62e8c13481b10daa111c07481ad1fc205545df8b0d02b6269a074c59d0b1a166c1608b47128e25145b7837308e218048968b9310a621448b3880f0f921f5c368937f23a2428424180e9018a04e489946d584d22b3a2c0c3350345111e13181b1174616342cc858904d219cc36a844715ce2dcc5ce8ba91e52214485886330b0246fc1c491fb1715111e1318ba30b1a09a45768589088d1b562c486d50fe62e8c13185990e2b09a457946d584c62e8c2c682690b3251445de44478c16114c93641b1974609a43588b7704c616645e3858d178616245d091bf211e2e3c8758b4a835b09a4550800597460014548902905a9001622381ad04c6001457d8b2d06f20584425907f1fc613d484e8a1d0cde175ca4440058d26111c5d184c504c63ca442887d70912215439c884b20fe06b4160851b0a3206bc0d981b1000a166c2cc859d0daa24048dc88f2800b131479488510fae122442a87390ffa214c40786010b26154c8a786df0cd20dc410084850896001491944478d622a7a0d6c6b1035a19cc1348b4b0c6249e45a541ad977e09a40d68b4302aa06b4131844704d2466c59b41ad84c62e8c3188a25035a0cfc1bc875d109641fc8cd8159266a26320d6c33f144a18c40d68ba304c61acc35686b10ce61c541bc885122722ce428682d909fe3dc485b849d252a41a2512cb2d04c619ec19f8379109641fc50e81550641287627a8473266a2caa4f5c1af229906b61998fdf04d22a820c3c1ad0136061a474c80105e120ce673912c902718b421948018b3a08048a7478ba0fe452a16cc4c505a909a6400826923220b6442e9061205e466a16cc8010f162e8c35b86b10e36189c8bb89f084d31e2c13486b105b22c6c40991771065204e3588ba304d21e2c16c8b1b0d6e512c38f833b22ee289216cc78b04d21ac458d91911746204c16a86b30d5a2efc118860d05b20a9c0dd93af278e094c0ed808701561184a27865d0bd218a42df9353079607cc291840890671e2c3588a1d10c21e2c5d182630d621a4c313880d101e2e6c2fd859916d6191c2aa82ed0516073c170824d177e08c447448018f1609a482a478b84c61e2ca17909a8fe718a4948478b84c61e2c42883788f17098ca1787fd2322) (ReplayFast.packedGroup 6 0x2bba40ac9b1031a063c5f647cd8c8e41241b641f7943a1f3433f867703ee1bac37683cb11e2150c2f785dd0a8a0d640a88815144616f240ac5e50bba196c06e923e8f9b28742f285ef0bba205432b865b0f9a288e10b824e943b07dc50e82a71001287615388158a8a2bb42a18ae5102a2bda400c67f0a86151433b88010dd5282e2a28549041a07ba4d8cc2303322fc2458c98902b22c72419c03d0a92151c04680ed0061199610881ee891b12341978329165112364e7832b131107de0fb8d1103ee17942f785dd0cca12341538af28ccb150c2a4865713620c0417e9308891b20cc17e848d0a92150c18081e10cee17747dc88b10bde1a342a2885b068e0c7c664832b0cca2c824a5c94b19b525264a48c66936320cc2a1854515de52545de498d931a0edc1da8ce8931b47cc67c494d8a86151c95a494b99de15b4649494998ba15b463848c5918a34424a3c5450a924aba4a2ccd70aa231fa480cc830902301a462cc9b0ada3392458c5430a8a2312454cd1119b21544643484d909a3292453cc1f25a231620fbc1f7128a0bf4962885b8bde177412741f7914e4344424821d116242544a282fd258a31f42a18545208a245c1e483a310b61b9c367854903de17bc34685dd0cee0d1c1a6831f1f722bcc0fb8c8d04732be451e832b151d07de33b85dd1f721a342f7831f0a8615140238ae515da2be451e8a8f0bf61a74158832b18f632f40fb8238914f25142ee88a9114e240418182ad247d24062f285ed0096014421b48a991e225142da885b0bca177432d846911da3fb242dc9010bca216c2f785450a9208740f790a8914f150c2a283c925a5216e4a286e70a8a150c48082fd06062b6c45483c9208a251c42d894919a5216e453885a9293150c2a283c9208a194c12d8caa928f15142a4821d03de326a480c9450bde177417e8347258a093a44ec21d0cfe150c2a28677208a227448048a9928a0bf496286e70bde177495b834d049d216e454885b253525162a285430b7208743e685e5279d24ee10d83d2920f17bc2ee82a7049d24062f285dd0cb523ce9608c1e91df30845f78193187907b610881ec91d319fc33b86ec91af31dc2a88c8e91931b5c81148c5a7ba2ee2246c5430a8a1232428c0370402329a37ac6210c3a288a246ca690b1629ba11cccbf19821bd428a8c65019204f487e87ef10a2123411c484d9816120464f48498a861514422c07300e216f2419c545106616642c58bc09067150c2a293d9176d20763218caa9037001c91648158b1a5092400c6ed07961f923f9c0f3260d1f7e1e585bc8fbb0b341678ef88ed71dac56b47cfa3762dca3e6c3c907a51ea64e68a77020e2dd23c0ca79139e041c5bb476b85aa2d8a3aec3c721791d1616a8ad68e3b02640c447159dbe3e8c28b8f9c8dbf0b5448346d1878a0d82359c6b70d320b643c5916e8d6316d42db807a8d5b3b7c0bd81711c4e484475646758bb64cc2338c695274919962c58a868c7318c436494028b3b0ef41e384328b2b0cbc1b64581807e4ca225dc04d00a212ea2b9c68327a515c614b82508adf186492f455384de1c12288c48f1cd1132e055860d011112c60289366892b51841a74491867627ba244c1071c5111f61fd85f6820b0d0408243918c4e0e42237c17b1aa508f605a85c70479118e0c78db8889f174482043bb87760e82187c2b10d420c3a225c6bf2081111e238915288830ca40ad902087a715142a185be87231c741c8866524090e4682086610e390db62fe90fc861b180c82642698bfa427a082c22d0209098e10e8304838b001490b81eb041e0b8a0d8ce53032636d20d6d07f0b7613dc27a85cf0cd241020d5c6a7020e0b5a0c1c117137e478a0aec6052281041631c90a881cf2efc15b8e49178a44d2050c0870061004e3378669066e1ea47b7400585821a4c1318ba30306001435d846f0982004c37c81050c020de48af885310a2212c40787d721621ff483f80a10906121436e86d906da039c09b858d08de12448cd839102b224ea082cba3000a060c26080130d761a4c0ae86d9107a1e8483086b1020a071469c8a8c82bb098c5d1858d0b3216240098005030643ac0d6908f04d1004e0ae8ba3000a060c00986310ce619c40d8830c82bb2e8c002818304c61ac434982c103560b540ae83d3172d05760c181ab1746001416a82630d6216342b9815d136106b635881ad16890f4e23786bb09821804794885310a2215440787d721621ff439c80a1091212547e593e10b3a112a0f3c3d52915060e0f381830ce6004c94a84408307098c1e9860103061a4c53f858112d5110655d83d3000a2e8c13186930b3206ac36843d38d622afa15acdab1c96064c76142698d622bc20c1c18313c6079e7a98012838b004c35886730e6227c20afc047218902861b8859b0aa500160508005155502860d58263252e004c5d182c10d2619cc7d88aa7119223140af8511154500160508005252e2e8c13185990c02004c349867325122a8c288911a8143028400286770cea48a2050c1ab165e0414583929704c60de4425907f232a2d62002d297174606ac13186010dea041429f86b1000a2d645838a0b044a18840508b2f06f20f3c40e40a187aa18842cc860106f2214c407880d0c322dc492940058d26098c5d18105252e16643008013000a4a247a98b02800b))) (q (q (ReplayFast.packedGroup 6 0x10443bf85310a5631b23bfc0c519e1104633f868b0822142c25a441197d6043c3bf881b0822248446b8c230a5e30ca490cc6b0a5e33d2208c00106d217b42ee84110a5e31ca46bc515018602e4087805300ae00042a18545110a2fc462f8c670aea09cc1ae848f12920e4c59d8b830f7a0dcc3f484d0910b14bc681481b97d603140878c6919d6148c676477f97d602e406283bb17ea10b46764777829206f22b1c149262d07060a485290379043e08780c101762f2c971842117cd043e08780c9016e158c5dc804b010a09cc65f8c9303821ddc62487d1032233323bbc245190222dc9808c16838303242b1810f048a32045dc8273192607040428055016e1dfc3bb456381762ff42b1938d084233fa3f2c00106d225142b688d68ac7021421085628fa309dc05a4563821e02dc2b18c508aeb0f243f24563832202d413b8cce870b0d741c7410f818e32aa000ccd9275a000204fc7490eaa206c04f4059874e4242005c10f0eaa4cb2000ccd90a86151c9a485630002002c67c81fd128e3252005c0010ac615d4000800b03fa0e142b18cd91a06253458387d11926145c02c47d1928e158a02cc05900aa251c6048bd7190a4b2c160934e80170e14000805900aa158c66c8d03129a2c1c96c8c1d00164b2c1608cc702fa1f449a68be88fe7034450e47d18ac600042bac00b048a251c64443858002158c16e800b928e3212000c563160e0004005814b242231340c68a711861002e0008c3719ba002c5838cd91a06253467480c919f2150c2a392ff183200d49118773070a100c3e88be080173364681894d160e06a495b400199b2340c4a68b070aea2c1c000856319b2340c4a6898d186e221409e85430a8e1fcc01a873d00ba1d243aa87c5070a3364681894d186e2c1c28b8cdb07be100c5ef817b013e001c005922d097e0e3a3f9cb070002145c2b18cd91a0625344c68c37110a04f417685430a8e4b5c96f814b070a302c4908bdf07be1cf43a4894a800333642a18547176e340c66c894d131a158c61b80008fa32c1c0bd81b680032214583813d05da33644a680410a86151c95e838500ca01dc20192e312421cf402e87490fa2112466d8bdf1296302c624817b013e4dbc0008bf5091e1fcc617494b82e24cda490c035006e00cc5ea8bcc910b251c5e04575816e2ee497180852681158e66c8d030a86151c44285750ac64b7c5f4456399b2340c44285750cfe19dc3778b07177a25344c685430a8e0e1425283df08062f745f08bdf17b2012436b8517019224845388bcd006a158a490cbdd00922f8433f868b096e2f3c24789210fdd22162f785dd0a8a1524442820903fa405c645488583ea15142a48cb703f607bc64c457592962c1c5de8cd91a0625344c68575110a2c1c060803319b2150c252936519c522165838cd902f605c460e8ad918a915d65838cd90aea22140bd8171181a2b64621488599b2340c4a6857512962c1c0608033177a26345a29365196115d64a58b07018200cc33f86770dde2ef466c8d03129a26342a18547171e221460c92bd070a129403b83df19ba48449118c4d0e9605c42ba4885960e03040198cd90a8622140b884a5129a150c2a392bd070a01dc1ef8c0b0ac601246168a711829302e60b92111891221636b8885160d2e3e4a58b07018200cc33f86770dde2ef466c8d03129a26340bd8b45171e1b5c442c885194d2e3e5c78cdc92972c1c5de8cd91a0625344c6854325b2302c96b894b196a2e3c2528cdc971f0824583817b0182336402485430a8e0e145c3c3df1f69252e5838cd91a06253496c8c0b25ae05ec06080330cfe19dc3778bbd131a010434585450a2e32cc36b8209184230dc66d804924461cf43a5875518ee12fc5c792bd17ea019403c87f3258e12dc4a58b8698ef17942f6921b185e01343f98436986f2d1466c4c21960e05ec66c8d03129a03049818c21168a336a610c0810066150c2a392230e962edc04f4c0b960e03040198bbd19b2340c4a685430a8e4af41c284a500ee0f7c9089303010205c404f874b1816488c66e851719b5302e605820918f12fde10e90948aeb027c9b7808117ee15d46264bd597aa0b745ec4c0b8412080c65982dd1901301e627817319852fbe1d98449218213425f6c1b727120a425e1c13d025e30c25e0c049008e32425dec13d027632d25dcc0c9260929b667c8c3719c529ae2a1854922ba0782531c54514c629b4478859914d52ede1ef8384974f148c685481d903a3442128d35304a129b62a28a6d14c528965128ad6974719549674ab58bf62ad25ccc67f0bca0d2c3954b978bba17bc129486b981e21aa5c9c8c512352b6e2948ada971f150c2a3838519d60f7c201936f17bd1f962a185450fc92e2e2988b2c96e30ea49ca47e58ca61f925b7ccf5091e30ca5b1ccb915de2d66688881d19e12d162a184a4927717942a185dd0a8a16e449d865a960f2c1c6854b31809a03cc0504b2f81ba2cb60a881bc960f336463992bd00e601dc98b8d02960703540de4adb8292400256cc0ed257a01dc0894abb8cfe1a2c555c04d00a212da551c04b22fd29be1fe8508944b150c2a28ba690670ff45ed85048aeb012c41943bb8a8a151c1dd40a18a92151c01d80a084e708341398574943b09dc2e3410981ca04224d8c68d0cee0b949784109826a0422478c58d0b16) (ReplayFast.packedGroup 6 0x12fc999435f80e601c42e042e38d2a1a7c5ae4057829a015a162c6bb0986404a149c13f019615fa11ac29723420a0475e938a83ef005434490b520c5078e70a817b1aa905a600282e2811704e4064851702fa4ac2036c00505760ba2035c617049a094c033c1c903c1014e00a807b02d2086c375403f802a037c7f581690dd500ee34f874127ad005602988ed00ce0054002943d0d0600ec01f9197068e1cac034c5db0bd60952033c015007e2132020c695209500f66e58f7b04c23c8200dc5f50819005602988ed06be005200cc5fd2881005646d88d9007a22ac00a89310bfa0ccc84f833f1179005631b928b007e010400a86730d8601b446d806b0d9217042b39335007a183c466829311561a8446d8703109641fc00c8aef123a24d40f19288803322ac35088db0032412c11a88e0803307dc2e786211016226a00ac637002a07dc03380b5266a00f4465806b03ee00640f588ab0d42233423988f5003601b42fe924b10a6212c406907f09e60f342e7904b0c92162421f808b086d00f64738fc5058a00f401f806905c222aa034d3d100d201ac18242c580d200fc03582c11f8a0b141c88efb059e0c147a243919f8a0b0423f42c59f8a0b04034803d00d60e4470a42938dbe24ba11ac74303c716642c6893e80a721a47e2805310da22d430b92f9046223e40f183291105078e16288691f8a014c30b92f9046223e419b82351272236c57785fb0bd608848cb828b10da22d43138377105a1ad435e87a503c6250a029c86900a6185c47d405390da0a4c029835f8516465a149c6b711b60b1447b88b306ee0ca443f405390d208d435b886d058a0d7c0298293115e0ddc194887680a701ac46d806d10d208d436785c30d6e0b14313803d0d2e17ec2cc8b5b0c8e492419b8829115a1eec029855490db4f44434c35f11cd11fe034806b072311fc182839088ff00f401f82cb059a37e21c8c03d007e3bd41688e0a86ef0ac486342c5858a07dc1af93d111490b161af81f7114a223416288a10c120ddc1c8886886ef07dc446803d11320ddc70a42c583ee0b1444c439183ee0ca497c8231112d0b160fb888d03ee0d7c4528235113e17ec30f863d0d4a00f401d803f00d601b4126828b1f8a228c2e182c50d6e166492480538596014a162c1f706be229411a889f0bf618f4352853f0dee00f401f804100d601b445185c30d6e166492a85551bee3bf4404847f05890dde083886886bf07dc448839106ee0d7a334c58920950dde01d803f04624a921afc92106be0ccc46388c11fb20ddc466435f86be23d446388c111c250cc896435f9242235c46088ab0d4223d42fe803f249641c442588d3118e16ec1af904311a219a41b9912110d924c60fb8890924307dc4488391917a23d42fe8391065a21b2480c10727e10e4619b839091f708c497c4391844a0e4247ac8d911b7183488448d7807a00fc3f2c0051fa507de0fb803b007e1f920fbc8cd03ee231c7f088c0910b422481c924a909b00f4170482b9bda387428b8e20903b00148a8481b8c3e191a3f2c22d0c3215c20fbc1f711cd1f0e022882a8eff16eca2547438b1e24c2394c53f21bd183e2fc86010bfa506c49a443b8c0a236a213c1991c79104628f8728877739c46c88e3685cf1d0c27a42dd9a4637940b88dd8852723d411a88fa84e71a5494442358d5e183a0fbc22d0c2e4be20f4d0dd26dd00462a88011281d070612e82908137190c1da829280af47ac00282de80ab1d144cf4053859e384a006c81b00a6221440d80b7165a015c02a80531036003433f868d0cee4b241dd8cf519be2dbc04d82450aea0b8c3778d01259a24045a8409b9036015405b85dd0bde093c34686770eee0b94535405797b6014c537800c80ab206c0298885016e2b4a029c81b001a01540e0805701361a2c2f7868d00a603f41a4831f02cd070600083690bda1774204932b19d602fc5fc405780ae2f6c283405780aa206c006800106d219fc2f2868b0d1a19dc02b824505ce070427e852d0a461bb425a872903ee303c4798a4d149629448aa8a5283832f6c281405780aa206c006803b016e1a2c34680570096021402980fd17b602d4281867f0bca17b42ee85450a8e14b4291823508660e8403c92ea80ab206c346867700aa4b34171800d103601540e080b7004a2f6c2ee85ed00020da405584090cfe17942a185450cee0914281852d0a46513c37685b919722bbc40e8cec83830524346867700a6045402b824505c5015640d800d00aa014c04dc34d00af4bb45f980bf1945015616e881b001a02dc2f78025069a20fa029c03b0a92151c551400d97d6030c20888d70efe4b241dd800d1942309c0618ca5091e043c62f80b70eee030c0008369109a266c04d8426801b07045f580b9021e0034139834d17e100360e0877f0aea235c96483bb021e014c02b805500021f941a68c6b18ba2524633835d091e0e4c21d87c3001a07a23f2c1c1021e0d3461141c18efe15d446b92c90776043c05b8a0b038219fc33b86ef1242318a0e0ca0b0cfe15d433b86ef25920eec0e08cb90a8615145708ae9157a1f9453649218a8a31ac63889490dae2ba20e0c9b10cfe15d433b86ef25920eec65c8abd0382242a480c0010a86240424082d9183a30042a88b848eff1dfc5f548d7882202dc596881b821e31ca208cbeb021e)) (q (ReplayFast.packedGroup 6 0xcf40b347cb857e059222ac45b08aa01ea351c6a30d4e29a2237c46f1a763b140c08de688df11bc0be87ca96770bf492d82e100ae45b2575c3730fee1fd43e487d723a206044604ae78a463daa551ce871d46299e3218eb094bf0cec4e84a11866a0cec54749ed82c24afa418c11d22022022279c4f3079e13d40ac897c883309f420c85f68f4b0ac441845478f4a151ca16437786520dda49acef71e820b3c706446f88de3832471c1af25410e3619c8161071922f625e8670905b06ec0dc882d0d62138c298865e905b06ec0dc89350d62119c94e481188d2119c26386f10ca60d5a3edc205194d0c4e112833706251d463ed93d1193a3fbc3a8883914be29245348a55105a22f440881cf115629d2416c15912c5204641c875114be41747e28a768fb74f447e28751107229dc41c875114be298452a87db12c51fc616c87f08ea33fbc3a847e18ed62b3c57b8ab112f61f6e23887d985b23f423e5cde702fe34923a8cfc510722b9441c8af7046220e43e587d90ea22bca3ecc7cb039e20e44bd86a50bf616642aa88110fb62ac441c8acf0d4a11c408388c1090a1f8455047cb907225ec56786a50c2e08c44558d1304aa2bcc145829701322ac42fd859913e611c408387cb0c422a8464e82d9090a191c40687d88fc3327416c47518e26215c15391e71fae4e349e1855b0cb91c8603b91488e3f0ac439446dda3fa299c3538b688cdf08b4a3c42b982d20ae40f5466b81c62992121c0d904861986044936a8b9f0c9491a868d057e251a2e6c0c90dba1b6441687e0889f173c2e6909287ff4ce41f1875087cf150c35586908623444c0d6409b840e026a0d6c8631fe2472405783ff062206b4431871f0d7e0f9a1ffc1ad089d0c460d6886322b219820d6c1ad24e10b9e0ad82e6835b06b47e2866a85cf218c3d383110cde0b9a0d6c86322b23fc4577866b11c606b48378b5316da1b34390822d07fd1c860d6886322b2284431393cb208119ae43191590cd6198642a871f0e4219842e2870315e919ae4318ff110aa19ac471871f0e4219842e2870307ce2bc2471c863239519ae431872110c621542e2844f238e1c7a227c86320de2baa0d6c515035a140a1f3d0a3157d06b623888630e3e198439085cf09e61fd43eb93fd0d7e113c0d68ff122b24a341f391590cd50f9e1f388e302b625da227c8631fe202ba0d6c44f10c6456455181ad0fa611c48ac8ff10e3e1c8433086bf0b8a4ff45c883e7151a238e544928d15150f9e31385d10a2a1c0428189ed046e02bc9468609157a238c7c39437153a0f9c57049ed93da4a344f74aa390c641bc28a8aa30e42187c573928d0a052a8e431866ba0de2ba2227c8630f4e46c4431872087ff18247dc80050a8a2a8c3148fef054e4f3c1ff82eb082a161a173c2e7062619ac2274b078c12195256cc20b28012a8e37e86290c1217da537c6090cb529ae1e4846a94a71be49dd436787ae0d9a528c033006e00e401a8df51a42100c6f94a4b867e3fca50ec6c709b644724d8c6c30dd923ee15f88fa933f0a2c1ac498d88c252ca4a6c03700721a942ab475d859a48ca00ac0150eb9227600a889c8d63005435844b1802a12c22b0c0150ac1197e00a865e929700549414949802a526a4a3c0152325117e00a845e928b00548704943802a433a49fc015270524e600a8fea926b005494d41d9802a0762498c01523bd24be00a912686c700541b14921802a325a427c015109d247600a90ba91f7005483943d9802a0f6247cc01520a523de00a900480630054018407b802a01ea47ac70102cd23b6002834b069223b47e688b305c21a0c15d916d0dd6054410b85b50c1a23d4990816291eb005402f80d502da0762476c0ed02ca0d2c043860d01da482412948e7a6163ee2470c015078e42b20d2c1a5033e065c71f46b38a2a1aca46dc17d1e5901660248058888f1be4223479d8f3a485a23fc15108fd027e060809e8023080c00848d980922dc2187c32b061d15ce347857282bf00dc0af48d785aa2a9a469c6bf23fd23463438056919b1c047e448cb828606f2463c143262d165635085948027189c00948c18d4642823e5c6030f9522f630193e491231a5c448474181ca1d021c2c3a5070904260b78108916b0adc0b447d181a21f42446c341111922ce0029144915f001468442e9800a0ba2172c00505c922b60228e688ab700142ad48ab854e4f1a132c19104c922969c381649147182ca4745d38d3e174a450c02f27a905060028140913f4af4808489b8d9a3f5244cc6a1275518fe37c863e912f1a5c92a48918d6e4f02446c22d214d220e00a83cb0436436243fc0ed21310166064805890ef3b847bc81971b9121b673381991b8d21a60c78d7c8f1b063473341c183f21e340e0484d8ce619e425b482d827a04ec36e42279b92089c734480b9f7649a408e4547a11e3fa4229860b07aa18b42a3854500024d1c1b48437263e4a8c14d8c468f4b00548478fe90436114c31683d51cee10cc9bd80d1077e401433b868b0cfe0f4c270911509691e767fb85a921a51d0e21884290bed1d060bb8a648dbf12845394649828a048c09384af01ed183e21893768b5716ac7374567810a4cf2263c0151fd912fe00a879c88ff41ec277438f8bf617f4571437f8066435c39a874b0f7a4dbc1c783df06b60dfa1c8c049098e) (ReplayFast.packedGroup 6 0x31fa694c17f02fa34a270fc1350276382a70ec52d1af5109e2138eae9c273ab471381751ac9383e45781669c1b039c92e88b49b5f36bc0c98e4e836306c47664c5f98be3b8a207c50f081d37de72381951e5d103e20784e69aeb35d462f8cb10c86323a6f9c0bb01823472051c2cb0145184e3098cfe9b7305ec6a64d23857a00c2207c40f0d861db4a244c8f991e3b5a205d3b30815103e287840f078e10842738bbd26363f142818868881f139c7e286c3081e4cfc69183472891360e0b7817d1d35103e8f48d8307aa103c27386ff0c7a37cc4008619048236e41a94df3a3d20d626bcc12d026e392a207c4e71f8a360c28183d5081d348e2818d7a91df35d45518d7902de348a40ac81511dd319e0638c669bcf012c91d808511f137960ba81771aa9374e30c82529b9f04bc09d8e4a98ef39ac72386431cc12fe65fc8c769b1f0bf40b44d838a1e139c6c18d8e9b731c9c2fb4d8f9b1e149c8f44da19b823a8c0cc8e6090db21b47564d9d9dbe3da40b98eac80a7035c0294d95805242ba62acd751546063462a8cab0c8639aa6b4c17302de384a6aecd4d1ad2190c6ae4d9380ca01842774d7f9afe38122a9c4290aa5364639084ee9aff38ac3218e1e9af73e7479d86431f5532466488d7b1afd363e539878c9b073f142844d7f9b1a064c71a4d7b831e06346c04d7781a2014a3c6c78d1dbd348e70286431c5532ae6558e868f1b1e347564b919aee3afa434cd23172221a46ca4d219a423b7a6bccaa31aea05bc70f4d779c0a05bc7434d75a0063afa6b5c705016a178401491689ac7358c0bc8f668037178c00d4d53a75a10226a5c17d1d3134f60b382dc9a77011472e44098bba17b42044ce399c63b2a47cc68d0d1623e249fc93f05c934de17282e10d1a2eb2692c0791a4934be039806f09d9349e1e585c11a4b01d42764d23972238c2666cccd1da9348688b8ddd02e2349a68cc15306090b7616e90f69a2b0ca41978a8c9a27272c4c3832b12bd34265e88c6c9a034ae45e64cff804e078267ac241049217da676d245015533ae707816f1d25339e76e8f6702fa3892671ceb70c863b1a591c5e11645337e2ed944699bb06bc2ea4cdb859e057a207c619081d2ed62fd869724a2404a5d6c24b26d90db62fe927f06d910165da840517590db6350836c9987012402380431b3915962b283cb1985324e66d80c71925336e64980cb018634f266cc58b0b322ba2640c435077a320266bc153042a0c12669c3bd1f79333e1ea843697fb12742c343bb97fa0eea47cc0fd11f1333675d86431db932d60228cb4998717042dc8217283d320631b8439086a0f6c1d04bf9818e32021ddc3bb17f2360c0cf8e2c98ef31dc6404cc1831a065474f4bed818e2fb263bc0cb18ed32fe9c38030997b08041048eea8eb70b343ad4cb5808e010c6bc4cb39b4a3a1c0cc8e4699633afc6d281931c8d32ae75f818d1c8d32960d28dbb1da2064c72c4c478412311a2eac5d515ad328e398872d0e56176c3074ca18eb21d349a54bfd97f22ff40cb81951ae9327e0ed82f905c1325e64b8fa107563e3264bc3b5074e3e5a649cc93018203246a54c939a6e031475c4c7f98fe363c05c8d36992339ec6cc81991c7d323e6e081931cc1322602580cd00f532068fb91f51b4117562c785d4801704d40054c7f818202ec68c47cd8bfa1a543e64c7da1fe1a748fc4c798262375262acea31dae06347304789826a31523adc1370eb60bda148c789052131de05e8d9298d30e9c7c743b980a20ee403d4c67817a030c68a4c6381c6048262fce6b0326372a62ec1931ba5315609c812d1c713146097813d1b9d313613f921698930e8c9884c47876e4bda621c25b04be35aa61bc4ad025130ce30986ab1f9d30c6247891a87ff0eb41ae83fe8d2317742f6840c85b7001416d8690985f18ec1a24c2d985a30bc10381f91e1930be6168f0503fa3c92616c1fb041208147834c279e1e07e47934c21838e03c260cc2cd05a23bba60bc2cd0661214609d8850982b051c2584c0d841250321fdc52107f61c82605c20d03d530263d883308ec71d8c17846b388e21aca2b9c2bf0ae51e7e238831085bb0b740bf879e98031b3425b48fb9fe2512c24848cd867a28dc466823b11f50b7669782dc97fb38bc73881931b0d2fe65fc819d0322066c6bb4bf98776063c0c68d7a884f2fe4213818d1afd2fe673c84271b2d135e26b8481000e003c1ff4bf59f3a35941f18f8497e708041028eec889f113c8c34bf1a04a2a1a5f4c3c108d52f9e17e835297bf2f7c5f3833912f52f9e5ef8be106661a0ca614be1866a253a5efc2b712c9213e2879326902320442338469109e131c15583568d4f1a9c8e743d987b2411a5eec14f01ba12fa5ecc22d17af150c30985f683ef1a340fb4bd581da477200ac04b00290026004809c979f179c2f88436979b17b42f28436812702340498286979700d4970455d8806482a1c0c1c704ea013c1e2855d24f60f641c04bc1891e038c8744bbd82a213a25dcd21704220ae2213c18f084d112e8a38fbf08952e4608d8d95031a064c6c44b8f856228f25c2c5171c3d2e0e2898b718c6e4efa5b7cec31e9a145c7a54b6d8ffe146a5aec04f042201ea5a9c16f1dc12d460d7919d02b24fcc3fd49c5835e055c4e2831485cf056c19493a905cd2d16068835494d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8c2fb4241848248e2764cec91d353be60a4829c9d93379470a4b6d8f162db22e4c073015509ce7ae85171d9103a60748273107a1724a3f4ef78a2a1b5277ac50124e1274e009831092a32544197832d13a53bce45593c303c13bbe35585b122852af62818f688c4b15043128a52874300bc1d046c18d822bb231ac6bf157907de31a81f6850f18d41434495854a12525dac59917692af635b8abc9dd73fbc5ca4e9da7a229320b8cecd1aaa05c474d4bb19aca3da40c08e26880b10145d843998c660e642d6940a9cdf0d8c1364b118d6e1afc58847478562041c3a341e7a63e39140f34b6185aa2d8272bc619175a103272ac6830dd938ce317829b265d389634a928523ad35d6737865a9a93300c632416f9c2a3b340b78e9a85230814148470d865a17f43864a4194823da22cec62d1c4a35242ce865e9a9317842f48654997b00141728c2d8d061baa5d2ccbd185a3bcc0ff8f248bab2b5c2ea8ba4998335fc6ba8d5c84b7096c6a44991932233047674deb98a21e246f54e31806a438c3a04db783f608147844d899be602e46cc41c98392156a6bec2a70e152d761df931916b930b61038c2c8d2300041b4869085b72e5c16d824c99c333846db8e5503323a72670ce311b12066c6be4bd9916605b449f478797b208b46704371840a1e1a0bdc59b06e205ea4c8ccc1132136ce66f932f00cd362e13b834488c73cac6d9825d1e25065e0cb819108c5065e74f81971b15330672b8cc11c6529ae06f865314d5395e0c8818d1cad317662e8d709dd308c43034ee58e020cf414b8a37069e09345918cdf17b2072a76ec29701693b5637886ed0d56499a768c2092445266e26284c313352f7e5ef82e49c7b3e8c733848f1f25264673c819b1c79019e153860d1046094c144806692ab26544c5895529722642765c33912c93b1603b83049d773da475ccedf02fe3592520cedf02fa389a4e3c94f067625ea11cc2391a2a271c19b89d094531234522832d14f1271e68a8a2892bb29044ae89c70656261275bd22906893aa606c920a9d3301cca4b4e938d3e29526fac9f91be939fe1d58f88988f04fc6234a4f8d3e1a743508a4e9cef45b43418fcc9c7312344b14dfb86722a324fec20f28f1276e34a91c28db71a5c36d495192a2276c4fe471f8df61c7a6c3c61f1fb9361611780309adb183483a4d1b8bc217a432d4d178c5a114c71c8fe899433abc6b381751c51168e17585a31fed310e1f6865a93f30ce44fc425b9886096a12fc20703fe07e4772425b9942096c12f8d169943328468d4c43988605d46b6825b04be36126b6cd8704ba39fa621cc431bf609746b64e719ae609746ff4e6f8c5239248d54e658bca177449d8654889f11c42274e618c564f3272ece65280e3aa2718c19d033e38c265fc72302da03cc65f4e4f874e0eb47be4e4987960f1c32e4e098c16382271cd379086d38d688883ba9c4b012c02884348b2f11c42cb4ccf8c5a333a70ec6230d7a44c21f5c3eb0cb538268bd865a98671e2c3ff45a58b4a30ca4fcc33b13f137d65928335144d371646289329aef012c6bb4db98bfa42326cacedb1cca064c6e246f38de6096c12f8d9e9b1b38646ac81751d4131be6378d8d033606746c04d8d9b1a067c71a4c6f9b7639640cc8ea098a736e47024bfb98de314c0c78bfa9b23316c0c68c3a9aeb05d45514c2d8406082461682eb1dd135ae7e2850299a333446374d0181e6477263ecf771cce067c6e341e9874e07a20bdc60118f9027e0bd809e8873340421c4c63825a318a65ec205197935a60a48b0298a304d462843d787ae448a0f3c62d03cd234634088d086ff02e41bf41c1808e070201fc3c7007d15c6116857083d303140f4409b8196026a668ccd10322314a6a5ceb51c86064c6cf4d4586760ce44ee4d3b809234ea693c5e70be210f2384c7090d3e4faa67ec8d715ad10e62f685e50871328612e8d449903399c7bb819b1d5931fe0628ca0904b3e7c7d68f3c8edb4bec99583d5220d14e6821882510350a0e2ed85e30505139e7088e09059637d222dc0352209073601381cd107d103e8058ee0880f402c76f43dd9dbe35940b88eac82d7021c076816a84db0bf41ac402994e60f74207845b0a72139c014840707e609b497d876c98ab3b8c6b48d4b1bc1139e22d840f18fe139c014426d99fa09b49b8453988b60f7431e8c7f0a72320420790250dfe18f46b5939f019a4bec827932704fa19fc91c920b1a4e31526b5c40f204a18f46938d748a73103c7d444e78a72114427345398a72139a640c3fd1c49116e22d840f069646041ee847f0696460c296816721da4bec436445b8c7a31fc20790251a4e4c9470e847e881702fc0658da487bb29cc1ee8c7f081e409487684e71a5e102c05a86371b2a0e2a205c40b18fe139c296840f0ed9102e20783dd18fe139c22d8151264a102a22dc4510a710f765398029881e409463f90ed005218f41ee8e251b22116c64085c70f19320663f840f204a43b4014876c87bb103c8128c7f21da413c33f86370dfe32046978d6a805318dc9928c81019e02d401483dd22d11db6652876d084d38de29681bc9c5f10643824d91878e3642716c0c3018a3cd20f1c1e31d9938961e3852b1b21336e7a78f011c4e3c7409b8cda8b7b0f2c0ef85bc9c4308040fd8ee698ff103c1114c6798ce) (ReplayFast.packedGroup 6 0x1b42658d9c80db0e0c315806d07da520a036c62b0dfe05ac9fa806d048a4f34125824287e70fcc1c180050e26140a5d2c01f00c2044a265c0d907fa132a1f9cd9d07a6059c5ea870124760e0c15b800514824e342898501200e0fcca3b492d82ce482442c43d3854e05c41e9835492570edc9cd44d595ae24ac2c6892c87a73aec26a816680c7019403183d2944b31cca1281af14492e66315836696c310a4316842126f2196a533d17b086d1e8e098813b1c7d0fae30583eb0bed0e0e1c18bdb0c82150c2a28cc9284a298c19784048c83179448382a7258a1c2a1c1c0fd07e2479c28183828bab36dc613457984ba3c3a1c1c3f10706375c6b48d9c87db1c04754823107d90fc61c1808701fa1c042ea915d01aa481c118861907e23fbc32091dd24724ee415f857920690fc628183f08af307841a5883e87e303f438083830baa41ec90382310f46299c30c8b0302a23adc8ae949f2476425c13383f11ed23e746e38f4f1c4e3e8c1d980bf006a0b346238fab0b8248542bc8cda94cf107c1f647a381fa0e0c2ea8231240e1c049c0476597aa29022eac38301fa1c0491d87650f463fbc41c87511f86185c8ba86730cf2477405793b90a2608bc07988fb287641ac43185b908561ce462f84b70baa33747f247a387062f546f547859baa064c6b947658f4603f41c184d511560a9c520878506b10e0e1c180fd1fb20e0c07e876513fb45741a589fc94a3372c551819918ed27f691a88ef99be23ba4a3d06d0a2523be1268b232076078246dc33f251d22364f789e30986279a3b2c38302e118a631685f7082e196a267cca917a631940c08c04812b02540b2447da04e31b21c1ccaf01fa0e0c7ed8503099d0e0e3b2907b099e1f0407e87010636140c7f783830a0218541ea840d083e11f226ac62909a91db69c99099057e3d223b2c9bf1a5119be7f783828c531c0418d938089ab51ac28244cf9e0a3aea205c027003a009411989468553183431593e701b20aa20b7c16f1b06378c6f743bba79e1974314931c873701dc03c8304839719ec2af81ca86cf19743b2865a86af42fc59642959b5a39340cc8e9084bf196c32e86290b7d05161da83b318d103f60b380fd04be0d340b880fd04be08641a3834d052e0a540a28304852b059c97d83ba84bf097c14a839b06ce37cc7e186732891097e289816706ce03f41ab839b01b62cb44658295052e3b246c6825f04710e6e1ab80fd01b6232c1cd829517321bfc91d816718dd0e6e1ab80fd01b62cb4465836702ce144c1248ddb0c823f0c628842b10990d9e07e835701b61dda1abc353052b03f41a58167052a05c212fc25f1de90a5607e834b052e0d143938e090492314432041b5a63e0f547228d1681fb0a540da80fd02ce455c16e4295a55606d20b8cd3502e1097e30a8fb91fde19cc33c84b708361294a11422f8a0219020dac0fd036a3b148ae8358836b06d407e81670a06384a0dad2cd06b103f61ab839b0dfe059c617876d1f862f6c9388617111a3fbc33c867b0a02100c1fe83f30152029c730840b15a60d546758bf90e4e37c46bc85f714a2395c4778c55045e27f457783b516c203f49408145297612b41829125198607d446d8295036a133c6f781771ce903f66758c55076a23bc5fc80fd196a00c41b392d509aa449412f88da88170e6c61792710a020ff473080a907e6100c7f7861717b61db41ab86ff06b20d448ae907b26b2232c0de87270b8604ac2fb8a511cae2e943378cb50762059c6d08f0d081632cc67b82951ce205dc5334eb781aa2b4a617cf2b06af4aac1cd8d6906ae0d0497d81671ad21c44648439b9d6e03544658b2d15a635a428981671e821bf43b68fc317b649c41a886730cf219ec28084b7185e03f41fe839b1e253d0675b8d691e57059c6ed4f29804a045a75bce090dfa0d545ed92711d6e1402704c1671c11184e657824d0f0e02d4309870484bf097c14a4f25839a07aa600c39f18013c4e05383d5247210dc117805100613c3632e8f2d1ebe3db474d942b0c862c22783c289060902265ed861727160222762cfef00d535e610e8ec50b8531e66bc8c789cf700d401c8e1a9a6b34d48c58e7a9a6b05cc0bf8d349c17382c7a24f05a93e2ec2705cec302fa382a736d38d1a5138262818d9c9b07360c0bb8e7a9a5334a40f14df38a062ec2694cd291a8206046f74deb8a0629026c4cdf31b1235026f1c1731bc1376e2818dd79c4e3ab40bb8f6884c31bcc7978f0904c236926e6c6c726e612da128d44f08c218a41288d4f8bc643ca128c65d0c1a09447044c518dfa2f6c609c0d704824f9a0f6c57b03d9198606c8660982312d45ae868f125d2eb67a18e8b02f2353a576c6b915d909ce1398f6291b7376c46d81731bad29466088a5118262eb226acc5109a92d76339867909691e2635b86bd15d1128e25190f489ab1e246f581331b990ec678284d51f320ec47bf435f96ba15ec1af4ddb9bc639b2675cddb19d53c161d983ad076a3e0a26ac3af076e3e02224c3b30892430426a4ec789c2137c03d4ceb99d63b1a77ec495241539ce5e88c649c0f39cc7424df180c601841824c19983237c41658e069bc705dc6f141cd838e0732739c1cb278937a65ed8efc9bb737a40b9817d1bb537a673981771bd113561d984d49e030ebc0e0c0bd03813bf6118861719be)) (q (ReplayFast.packedGroup 6 0x150c2a28875110e21e443d858d14d9004600680210002018c03283c700a64bbc01f801080a700840318051009a150c2a28abb256e245426a8a6c801b0084000806300a2013c026867f0d16151400684bb00a614ac4858b9280a70004006868b0cfe12ec0308065004213b429d400d804200040318051009e019428f85211cca014c5ac81051a223324122800d1369014e55d802100c6014402685430a8a247c49b894111e229b201fc0210d1a0e0c267824505d100065ed8000802300842f285dd0cae289401085e50bba195c96740018a0600042908d0a800307545ed8ba700010036639817f17d50006039805314e2014c1d685150042000401c867f0bca1a3434285430bba151433b800d063e00fc12280d7014205a4505824b021e195465c840d0e7a046408b8077004a02ac0af83df09160d945368405136a298c008832f18f5043e010893b00ee0462050c053116e00842f285dd014219549678c73199205cc62c40a180a600fc95582c10a861524122831f001a17bc1d680210a8a16e4423814a807f17bc2ee92db007d014e029868d16622f34050824505d2043c1e3c0210bca17745d1410f8a8600842a286410b71028601080010bca150c2ee85450cb616e44da8b5919f2307424089a280a7014c05080e1001a0fcc1d680210bca17bc34685dd0a8a152421c824505d20f1c32a84d7181e405c65c8a63021e257c638817d1839135e34683471d0a059a1e3c68d05d200341f983ad004217bc2a185450a9216e41e38847181e052a21cc02100020da42f285430bba151432d803f0b722d6421c92cb0582135c47980210a8615145b344d7804215142a185e50bba196c2dc8cc719f231c4677808b183910e604380210bde1a341749461107d014e5e688f90042179434685dd00a60914174843917460f1e010893b00ee0f1a21cc68d05d2303c4a943c7843600841824053814e014a039c6910a0d014e01085e50a8617742a2865b0b72135a01fc0210bca150c2ee85450cb616e45b1402180e600fc00f923100a61a342a184391f9a0084435403f8aea01cc2848151087203741e3807b0bba19fc2f78677007e288c37545759a061424039867f0cee15d42f688830dd517b628480730a5a15d40a8867f0bca177433b86eb0cb621240de457580e60d3437385e50bba1954029800106d2150c5ac89b705fa4b2c45445098cee19fc376843980e60d342ba440d881a08240fe8c8a881b32dc0fd8c9880e71ba4039868d081a05a412285ef0c0e2002206c6e900e620049788906820b00041b485430a8a22a46e2407380e6041468186e90a921a3439582e9048a151495785dd0cee01cc10c86e702a6014c00083690cfe17b421c92a3081a00fc25887aa887319dc2ee8fb9087214223d5c545118a21ea395c0730dce177437492f10cee3ee4029800106d21a342a183471d0a3324454895a8dd30d642bac2fd2596216a26bcb590002150c4d189b706e6264a21cc07303ab147c68540739a063f14281807311d1057e0008039190a1cf43f78779190632540ea8cf880e701cc33f85430bba151433b86e9186a15d4816904480e719dc33f86ed081201ca0a5cc8702be326a087cc7b02be3232039c5150296447c2f285430bba151421c8b31021e091432d80732089043e28a868d05d2043a21cc6cf0a2a31cc00088a719f50c7e5e1831e875b00041d683af19d10fce97f92e48297000467d83af00a61b3c0008cfb19e2307c26b8bea821f014c367800100720da42a18cfb11e631cc6438c1f075e04e44ab88731342043c0e890c280e7245c1d180530d9e00041b48cfb11e6339460f8bc11871014e039805302a2052c8d3814b00e6014c5cb83ed82a22c0a029c07307e60fb41f9805300e6052c419930d0f550fb6986847c820b0bf48f5405387e619fc33b80530dd60bf421c40539a1604140a5800106d217b42ee8053081a44f428483ed1a11014e039814d07961b9c33f85e50d1a150c2ee85450cee10e45d280530cb605a410b87de887347ac0394105899e01cc95c814b0d16177408284a1227a207c40a85031aa50416039814b0cfe179428984390e564bec13f8104902b01cc1e5867f0bca177433b92dd2656014c32d8849241602ac0129315102901ce03988e88f57301c636407380e6102617e92aa80e719fc33b86ed07e61024039805f01ba227488f4409829619fc33b8ad30dd90fce5208fc50296140a008c7790f5600420a5c14b1a150c7e63581331845092e02380451849052e125831f0296147c1f98d08829719fc33b86ed178a052c204916d0fc52f1618f824b099d0c7e18f83ed08110c7e18f851f1a050c7e18f84098bde10243468324863f19dc33f86ed081217bc346831f068e092c5e2808725ce19fc33b86e90d1a2f4c7e692c4881319dc681867f0a3e1bb42048bd097a717942f785dd0cb6212441f4bd182ce092c5e6cd49180630f40bb8c04978b19fc2f285430a8a19dc374853d0dda0f242ba8ea9289e411223ecbd11ce62f4c0bc8c3c881345b495543f388fa0fb633f8677261a0f4e5e286ec849700041b4867f0cee148c2938529223e1bb4204821d029e092c06a932b11ee2f32125c5270cee19fc37683d30a46059c12582fd25990f4e2f7868d06920c7a125cc4f17c605d460d406d854e01b473083f280db0fcc37f862b07a6) (ReplayFast.packedGroup 6 0x4c4fc904110ba41841898b1706ee51ea189c3cf1f762c2427b4013a896217483082ef289621743d0885f0fae218440785ff0d6e0d9434c93f70982055c009831318ae3a8c6c183e128d913067f78b1486cb2c141bb8e9c85cf1adc17389f9141e50e450c42e7a896218442e880f20c21e841778a0913ee4fdc19c9147142e1ecc4ea401180222d0c5808a07166e056419a919b0ff642ac8a393d11491004600682e7144e2dcc5ce8b251bea0d94238822509f600447f78bb285cf0b9c3338b5f163a504428586fb1702496426090cd18962e543a3935e8ccf05641e784f70fee1fd43fd87d7215618842ff8667161a1a442858b128d2343ac4808b210f662912333c225106a19b452942e7943e284c0ac905d1fde2882006cfc515de2bdc0068a0515fe2d0436087fb0ff242ac4319237106900367e282e70c3e3f143338b19001a142c5be400d801a1a369e88a5a8ccf17fc1e7815909ee1fe443191b50cce49bc2858b1085cf27ec50d8339079e0b9c9e889d883ab3f1427e81d50a163fbc27e875127a23f1431a868d0c4e1a84348833b20821b8442e8b2b167241848ce46e18c4e410405786e114ae2d341618b788dc3189c82f8b4f0c2e516a348c68d0d42189c31a869115224acc54a46918c4e02bc89b8aa5158a1a4488546a18c6a1a82360cb35233a2d02350ca9d155a3ebc565468d8c6a02bc346869186663f648b083550eda0692346d04310ba41844f089df1f762792345d46106b1171e2e38226813f027c3f54685820a1144283440b82c23aba000c0010815132e00084ca87e300041f84661800219821f5c00107d506d600081b48cff0004a0b406d800201b2314c0010c51128e00084a28cef0004609465b80023be214ec0010539195e0008cf48cab00046b6464d800232fa324c0011885190600093e68c470004717460f8002383a2a9c0010aa517de0008ca28bdf000446643d980020f6220cc00108310e0600083808bdb000459d42438002090a2f2c0010c911776000860e8ba300043a145cf800249ea2e6c00111a1015e00080568b8b0004a51458d80024e1a2bac0012451159600093bc8a9300049c04545800222ba217c001085d09be000826e81f7000407d42df80020b7a13cc00104f1150e000864c81ef000407b4539800248ea284c001247913d6000923889e7000437044ed80021c12077c00101dd0446000811089af000480c44d58002405225dc0011149112e00085f687fb0414283852107fa3b846b3817f1ed5103617c82fb12890416082896d081a04144bc810512d214ec285897b207e25aa082c105081b143c29d44098e3a508a1c8c60b25310416878810484830a9c779830106b10416283810504810b8e41d85cc848309041718acd04820b8c1c8815908122d545c68b8923361adca2c87f9280a2852204c1590d7e20843fc8863236a2bc4a2c89f08723187c0ac8d8716aa2e34187c6b725650b8e1c882e3061e492c42585bb2896514c5be439188720e44a288aee84832be45678241061f514405742418bfa0904842824a84831a5434f8b74820b000428381050c1611947f4862d253209040da424b82b2466c95f8b56820b04141258409061e2e845bf8b9b14ba2c6c30f800c861f2be4187861f015d10268bc8acd15f20c3c30f862317750c3e0ac8dfb11a62afa125c0af159a2be455f861f02b2234c19d917513e1041618784090496112c08280ae849739dc8bc916d05fa092c136925b078a086c8be430f897613542068b9d14b22dec58b800d067217442e2830e89ab45b417e86b50de216245678ac90bfa187c8448861101a267c32344bb897602ba267d141147912ee25d8439158112ee239843902b213d45478ab10ff211f642a870c8897103405744098a0e02bc2048105081b2b3c206884b0b7610eea298ab2881b492c923869f149910261ea8e7717ce45e4136824b177e1f043f98bd5268e299a082c5fd020a10e45ab840d21ca209c204440d881a458c5ab44398bfa10ea204d17922da1ad4204410588e604144139061236d04162fe843922f204142044439887240f481f86a1145910262048be68877187c0ac873a887311cc206884b20fe46da206d24b248e3a4a204c33d066639dc136824b0516162429c86f50c8d101635b897687e7000431685e30bea0fca154c0010dfe0aa20eac1d521010fce5b08436878f0bf4a4c43ad82b23b0458d43918d6e1a547db93c886ff056421d40738c1a08c4039436582b24afc27b83cf0a162cf218fd36109e50bce62e8dec85d31c647659177138d092e20486f083ab0cf48bb8efd1dc9065e925869f0d2a26920b9c173032e39e40ce8d9682e7065c767415f8cf639520a5c82d1021050692b8140822f0bb463c402182620082087c6b715d9041635f86c08087010c1bf40a1874e0e42039c7010b9d018e28a87f080a71abc2b2403f82fa305a010c1fb05e500463018aea801b0ce422540019a060004030800d00be38dc010400d97b600040068011007d00860008abb0042018c028804f009a151467d8c39118a30c4672403f8042018c028804d0cfe1a2c2a185450976364c48589231232246c2c68d06802300fc000801d00224b9c029403f800200842a185451112221c43c887b007e1a541bc86b90b1a12f494240538002444423e403f957600840318051009a))) (q (q (ReplayFast.packedGroup 6 0x88c15380af01622b0c4f38413065628cc8b882a505423b1c0144413844a174c553422381460ae41a3834106963d4c1118411854e02ba111c5150d861bfc145863d005245c437686f10c6e088c34986ab0b12086c2088417083629ac1e485cf0cae186420994a704a91046892832b209618844e842c58c561042051c2a705720d0419980af01463f144f88acd02c23f147a9802922e228ec55794271edd028e057834b014602c67a9850f0e31028e67e8f53015e0ccc1a58341068e0ae416285fb098202bc014833306960d041a382b9058a17fc2fc86ff13e22bd455f8a9f09863e947b28ed91e9a1c9c2ee83d5035e370c22585cf0cae02c4a538eff1ac2028c78d42c5815e0b147a9802909822bd455f84c31db22b340b08ea7099e33cc6e18193225513067a980291fde2b8455b84c31db206bc00942c5815e0a2c26089f115ea18842cc864710521ff41628f53157d130605784c113de188437f828b09ea191ca3a858919b22a742c18615295113d64f7882720c21e8469c8aca8983152c05785990982223c4498f5313c6223401486bb1eca3e9c76c8f4d176a4e8409d81b30596080462444c18b321a5c14586210c8e20a441387bb0ffa1e842aa81cf058a08947a98ab302c220d488182af02d228ba15cc639068e0d0419f834b051627742608a8305722a347e28fef15162a1427a8a890c4217ec2cc864710521ff41628f5314fd13d67e287130ce61bd47d842b989820a9c54189dd05162a243108669151613d40208f4f0b12163c36b8a871f46409415c942089eb1a542fe89dd0c421bfc14580410e0616242c78853150e2034318858328ea485ca538a7b09ea4a92334ca8913ba188414586c30cd21c167a980288cd31bb437886930cd1130615384c120ae2a2a260ca890e0a2a344ee862105162a0438686950982412c286858f17e11c6601486768e1b517c4b247059f8a3fbc64e8a8b150a2a0453e8a7b20ba05644b244118e26215c33984108df740943188bfc8cef003429b42b9893a00a2106c20d0571092612486768deb01b40094639867e22fc1a3834b0dea18e47e288eb065a21ba31cc63911ca2354025804d00ca432c46e85d90b1e317a37ac04d0696012c0d846e9993a00421fec5230a3e0ff2370c04d22311b2669f8d330322355a360c6c70a251a8607b81288d3f00a48b84691801a14d22d5c47116d91046208800c89270cd419d8988888f47bc2c941ad86723872009c013088e25d434f80290d22124c364873110723f1402a81ad12d616ac4d7469f907225944b684930d921cc4812850d1f8a06b402a4493892625ca2d5c4c302ce443c4b644939f8a25dc2238975088e3f142c78fc31fde19cc2dc8f530052124c8078054888f111c31589731f861abc94986090dfa49c415393cd0b56132c035469190722592223c83912ca3f144bb854125261ae44b48953056225b422387f51ea627b44b541ad835a253a249c99b1f4d0cde3fc87390fce4afc28d818d092506b60d68225066a05849e8896b257e1fec855910312a506b67e281ad066a05847a989d3139906b67a9897b066e45640d687f910ba1e8469c42b9a42e0ae2342c2fd2195199e3798f2e8b8f08cc6c243f79bda35c40c78dde87d30fdc1f4844a8a771a549434521a82222c227dc51f00191306125800d0982147c6978a7322ea10ea27bc20f27b5133e1a987f306b11306006851f02ce29cc207443b8b8e103a1bbce491731092e21d83770bfa003426d802909ca138c567897b04961fe442a8e6f099d10ee00684db14e60ddc28f843b154a10e44b4443b8d3e492c207884b02aa16ec6dc843a86ef0ddc057440b92f60f864b28337129d0eee50889f286ef003427284e30a56247432f86e706b10d9630684d4863f058434f82b1065643f401d884b0bae467a189c5e50dd90b9e30f94ac83ab3f144d74067a7a2290a006c685001a004e8148fc2801b1a1400684fd27a218247e28fc3054e1abc1ac920300ce0a8c473802725ce17241dd4011a786185c11891e724c2239c03882130b3d003634284fd001a14840088167002607544be840b131d075617381d48027059c0b8816f25ce4f447944011801a148421f8fc509fa4f443a88fef070e004c187801112aa264a008c7511f8a00444d789ad133a26ac30f8312802300440f989a286270dcc55a430f9cda05ba009c9bf23cd003627e800d00260754173897d131650d44c742e79f8a0b9c4d789ad1302267419c910b1fde26aa173c2e7062647144c242e7879e187c17386b72896417c42e897f20c24272173c61f1f8a261c4d28339080a44c20eacfc5133227344d989c9134e26240b0905d1fde26f2009cfc509fa4f443a88fef015e255400889af133a2564a5c89aa802300447dd896880231d447e287f910c6512c4bb400d8a7613f40ea8167001a0b9c009830f167e004457e430f815e3f1418f861f15fe0c3c57d401385ce00340098ac906ca00460ab801086cb3f1458c8b052896218440793f70981004e00980ae863f056c00842e795e600340098b1d28220042009c15900233f147e1829727a21abc5518d7906b1003629d800d00221adc00982e70c4e0c7c4fc8b33167e50c4820431f8d6e512c42e9061063e2bf41bb8a46863f0c7c23984710a162caa173c9f51402280c0ab91b32335004e35b82e70c4e) (ReplayFast.packedGroup 6 0x51c8df93a30c6646fc8368211007251940a386e3029600546938064829710cc2f885c4807346fc1e5906d04221b34319940302964e8c03d803901be005406c86752722094a0a5c49b0cf218cc0a584332312178413d414b9c7619e48df814b21f6193c13dd08309d5052e3438679237e41b431993ef0e420f54308843d089609ec0a540398cf200e421a40b3a37e0f2c83682110d9a18cca0184db071613748de845500f610cc21a86d10bc202cc44d92170cf215a2185c3d50c32112a077c0050466171c077893e85ff12941f942bb8a4613ea0fbc33d03ee3d2213fc13b018e1f6a13ec2050412191a111cd450775067e04785d082ff033c3bb4133884e29c41fb40f79cf23a5c0be817f1bbe34cc5388539084d03ae89791e10d9603da032c223094e29ca02cc2b71b1d01460a1804f94e2048c15d82e4804321bc6da80211b3205f45d28d72804300846d5804f069a0d2401782810de62252010c051174a35cc0268d810042013c63181311b3e07ec3b1405180a201646b9402180c2007c01082c10afa008402cc2cd1b6901461609272804301346c080511b7e37242478dc30916013c6cf806100ca03ac02c879b00421b3c277851f1b8d01660288dbf1b820e9c027804d10ce36046e4848f1b86367c0fd813104ce01648488d990a4e233c222844311ba333c46140eb809a36040288dbf1b92123c6e1848b00c2019429284e8816f07ec3e140778a7205c2017c02f1d7e02dc72380eb00ee32cc743819b1e5e0d2479381311e7a033c0228cad0eee2cb429c84211e5a381479b8d4d1e6a38b41668035188e0ecc79f8e310baa2fcc13f81c7089901de79e8f3b00ee00bc75f80b701d6059c281850110723f1483c851306ae213203bcf3b005e3afc05b8e47085a36940cf8f2f01d64d74534915d2772122c24e84ab09523cb47fc8f3700ee3c9c0f581331c0a1754166876318c503d61df81ed0af60e8205bc1911d0e29c47028143035203ac79680f5100e3c9c09b87410ea61ef409191e10056122c79e84ad09423ccc79b8049075245740de80b71c620e549a885d481eb3cb40c88e870286048c07a83211e5e0c2c5388e0502ee25920fec24d19be2c8c3c3419181e644ba075c0eb005e3afa075cf3d0a463cea052c3f9240d022e00282de80ef183ca4f402f835232b403b8cab196200bc29c887f18a500be79d81a900ee32c4656827d00ee391c0d48cb11e7a37dc23384211e6a03ac2098045072200bc79f8191194e14545c38500805f01dc72381a9195632c479e887f1c0a038c79680a508423cd40fe82ff1e6e528404582c105a23bb490f802f272d0bfe0a9851f0dce4e8a0fec0a5035201dc6588e471e7a108479a84130722038c90d87550ee206dc28a85171e6e054c3738cd309e23ccc9138f308323080c0fe8eed189a3c22052c077035232c423381911e4e06a403b8cab1962119c7238f3d08423cd4075808d0826012c02283910a2e0bfc79b8d4d261a38145ec8f2d0cd61d643a6922121223bb42ea8209038e3cfc9cb80a51e61119e656803304fb14e46a6419180ee391c79e81a91962104c1c88f2708423cd4075804510a23bb46fb8ca7189a1752075c3a7085a3cca03bcf3d00ee06a4833835880ef119c79b8391035200b401280e101d603cc5c88e87031e06446d28f2f082610c4210842d1e6a3ccc28b804908d24a040938e051e6e32b403b806f016a09fc13e85d51306227ca5044699e6e0ecc0758e0501c200b4656848b095e142c98780f705aa528456b84490d562eda233c6df1e79104e06484211e690e4609781351c8e29c470242ff995a14e2000c60d00010b3e0719221059e527215cc16502ce03e47424241843a23da10ccb851c4507c60d48c8f0a2e398a0f3d4930e25052e319906d0896368ca3c4105837606e403d40b19f761fd43eb94b705a2230202ec4db0d8e02c486a867915561bc402e865d08ce11a4263405d820a136c05886f104321b1c86a867915560c0c006894500b9041626d80b10de20d3426d80b10cba14a408240b19f8a02c208ec605149e43f2058c0b1143a0474416918d048102c626d811d24d6008c232882d016211a4329864f0c96052c1a286410c460a143ce8570823b008c46184db004649ac50e858903e201343638051096e11b42d481e706660ae482c87f70ff2203c431906f121a047449942b9924a249c418890483cf079c026804b1c69079e26d86e1009a01446e6852303cd07c648189131252202c49e41e7809601341a4911119c1008e0118465032f0f5431686571fd10416370882c819701346484023a6ea032c082882d131a16bc2308023269245ec9e7410588c202c2065c98d0b5e228c230839109b6147c0f340b1820a14f202ec6f1069a14f201cc49b093211dc23c84970d0e137c36384e11aee136c24584330bc217d41ea8fb9113e13fc7ce8f3b1f263e147338d3b1c9e032c1c280390f7e1f143a480b103ea017409681311c4e3d3c17f93de8163138426f804b19123b1c6b280cf0d5a0292051c52320f61f04337850280830e0c757401985720d1c1a08333014602c4153828b015e065c4f28acb0c420064518820d008216242c78583158d065e0b0819713de1a54925884b1ea641fc95f89e2832f08940f8832d1352212c0cb422381ee3ffa058c0a3057218e41a0834b0666)) (q (ReplayFast.packedGroup 6 0xf9406282d1076e222c39e874925e6027404193a68357269c5bb815b23a202640fb86170882088412a41039562006ca5a8fe320fe2cdc4cc84410bae061a080c1c30bae040483f8103166e26640c3c4712829040ea5b8ab08203070c114822b0b96006c15881550d4a20243b387930356155c4a6919906de0dac4d3891102b60ca416b82d3020604041048733030e1cd20e1c01b038611c454889a702b611040fbc7a70ff2087a0e1c1c3003620240d5919903ee269a08ec32b023907de9f490b3088106ae3c982b1166e266419481aa8387006c7f184411332006c7f18441296e269a0b1c01116950556550880b0271051e3a889888273006c4d3815902722ddc0088b0d02ce0ca474a850105763a5a09cc6a5134e0cbc1bf401b8036292202ac47106e6230409c84828037180c52a8373079e22e445d853f1f76202c7fe94b70fee1fd43fc858904060edc3e487d710aa0f948e888c1087e031409c873d0ef2070c529863f0c3629d4583837914f1004600d80110bf61d4402a8fc527964224430880f101a051c34b85990aaa506440d414780aa3f1455640118022006c02a8751154a051c7e28cfd0c2a3fbc30f8b69134252c4430885d10c6429483087390ede06bc0ac91b713d63f1c28e846d0cc611d425e84cd088a055423481a1067628320aacb4f1212046c60090ef16ca2dac05b93fe828f1d4402a8aa50036187c7e28c9d1fde2a445b486b70e36217483082ef134101567e280550dd21d1202ac01b0ea24f447f78055028e145416c8baf1589051e28a82d90d321adc30f86f708e252c422781630b56051c5d7886110be217433682af0c8640ac8308a9b146e466c13289d680ab4f447f787510036187c37b8fc50dba015438d885d20c20554227919b055e49320aacfc527a228e428a8231135e060c1c1848880ab3f1400d8acb0ea21af47e28fef0a2a055457480550c2a07da0aac7511f8a124431a87890f3e055491a943a80ab33f454e903115c1006e00d8011015e32747e286fd25260e0c2a3401b8ea23f1400883df193a01541718fef0dfa006c2a343679f8a25da171caef134626b4440887d0d6e131434c847105c616aa1b0d1eb259a0032033c2c100cd0b8e3c582e302c507ce7e28c9d0fc23fbc64e8fc519fa0e0c938861906c208c49e18fdb03064804199840303e62ab48e08aa886c3059c83e92cd06233dac71481771d5d0bfe8ee846e83b3029c0ec42c5820e11c40ac83111bbe0ccc53892cd13210aae0b38dd883e70e0c7148f6b03e605f41ab8ee0844b089419482b1138903e615584a501f10aae3198b0e853f0ce47f842938d2e16642fd86b710c2217c407880d0ffa1c7c929855528e6206c80986db08e60ebc0e88292835b2d7420d884c826b35f41e493ce821f119c32e853d055a0aac03040938c56079c9278609058a006480d405f85fa0adc7e680e7177e4ebc986921122f21a1495d403980720afc51b40398c5e0cf4840829f0126059200ac4db097a00e402f810f026a06b44e689c9139e19c400a89c2835b143425c4135821e49ac4bd410f92da043c02f8978821f25a42c2805f12d2136c4e589af080a0b2202fc6e90071014e7dd89aa807300e400ac50b002900e64b484dd09b2136c25e8515007249ac02f80530d3206b412c94590c5e0bfc0fa810f12da259c1e783610a5614c42928f390b2e3b6c09a8bec86c318bc32e908714de16242fc853b12f10bfe1c58366835b00e426e84d9035a11641fb41ad8072137426c805f035a0d441aa821d020906b601c926b0689014e01c84db1382136c93589cd00a626544c38969035a26ba029c4dd09b2017c7f440398072136c4bb403992ea25cc4b482ff12ca1a6425e85410d72163c02986d9107a0d8419c803886c325e4009926313661e944b140538b1e187435c896905fe259434c84bd0db2210c406839f094e17fc82d8645087e25e40098053129e089431289b280a7136426d8013137a014c285863b06c1129e4cb801313310e7e35c858f12d21a6425e86d90efe20ea17fc8bd12e500561cf8014832f0ecc1db8f8a81a717ac2f180d309d903a619e9177052e08d429c81fc81671a54074401b8a92114c0cb82ff0035007600e80b281df007407741f7803a07da082c01d0209129600e85c6881b0074206424b803a092a039c01d00e5126e00e8bdc893300747634497803a304223cc01d0c9911de00e893e88d300742f743d9803a0f6222ac01d08a9119e00e882c88bf00745fb4447803a2382221c01d26a910f600e88828827007425f43f9803a1ac21fbc01d0cbd0eee00e8560874300744a54391803a117a1c5c01d12890d8e00e877c84af007412b430f803a24e20ecc01d03b106d600e909481f3007449840cb803a24ba03dc01d06c5018600e892080bf007448e4031803a00c2026c01d00f5012e00e84c68043065c0da401f861e290200ed11100c2017c00e81bd0195007607c80210a46007c00e804b009a05944364021803a007c0b2802084f714a42978fa88423149c2968fa882c730cc28c414b9f4a14447ca40b7826202da01ec58f0079051ea2586b7088d0086025804d004239a40cc8eae81f34444065c04b019502ce07c8d2302c500e635b92770dc90056366863320da46fca0182110796005426e80b308aa01ec87c843301a2346a00ac03928ca) (ReplayFast.packedGroup 6 0x394c0458e15025a00d402281b1031a06540f18e9b1eaa1fcc01781ff194e031c02481a91ebe3dac0d883a7031507fe0fc81ff1e2a313477d40c7818e07420f1c08b199614e40f1421f806a4bf484883830eb24d5a0e8c0491ca6087c766818d1d3606c40e88ccb0a723da428181c31fde14043e0870f27c6508a10fc3571f8a2af2101c1c30a060014354838283a32cbc0d4cf6b084201240d8408b81163a6c0e881a9019e36d402481991ca507a67b688171e2907467b481a90ac63daa045cf69035203b4a4f808b1ed64d74496413d8a5e4002045cf6b035207a409e8f5b095606a40a48ccb0116046209ec049027a0e2442681d083d3148c7b441ab87be14020d4c1a91ed601240d584fb0a7a10840d841ab835626fc00281d19ed2070e8ed850283573a6c7668049031a394a0d4cecd0092394c986818d1d3504f67b58ccb093e015a064c13d01922fbc16a844882f703040e18d54824b15b478a404980923daa063c52d1ed1012636f80c70092355405c80c50441037e2108f5e818f031c6aa8049809205ec7b440c781be3d147b2813f03d206ac74d80490286031c7ad84ad03a2049495680e11c2a106c7af8203030a0f8c7ab81a9013e4bf2101c0331e8a3d9409f942b035210b404f933b1b6a1cf41ef938e818f07a474d803301be3d147b281ab018e23643a592f2818f07a474d80810356037c7a28049028608141048a71013e3cb47b680c7061e3d7a0f4c191009106ae0248a711c2a3a6c6eb8de502f7035446340df81be36d402483491eaa06740c88e9a81bf012406788c71ed1031e7ab942b07fd01260248cf31d9a031c36f821f2249031e36f82030491027e7a2820101bd012676682290406122c25084ad095e3d947ad813d00920ea45388e15006a092c7a282551aaa031c13f8f2d1ed2027c0bd87ed0afd05ee132942a81bf06ac77d409f9c2a3d941d48ccb07be027ca1583f508020fbc7af81e91b6a09bc2ee409f827a027c26840c79eca0ea40248ecd027a14548928f69018e108406f8db507be0fd49b78f5728561d2c3dc817a818f449421080c681bf3d1470a80351eca29ac06f8f6d287e082439f91cd0f6e50ac1c38be90a9618f42d04255849629c425084ad1eb63b34257820304aa44942108f691b6a4e340c78e9a84ab38547b283a909163da412a942b0806099676a800d19f9095698780e101ca477474d424b89423b3412591252276087e74d818f043d092e10184a104933da4006896e8453032405d82219ebe087e2108db4840729c40b78d011a5107de36782c1070507461d9841b1ebd031e6da8ecd1e8a063c0d88f6b1d3603cc98a8f651d9a00bc03f8033040a031c61b8f5b11b249d20e1c0c901763da47af92e91b6906ae7a28ccb03f608141048f151e5a3db41c0802d243d06a60248267031710b47ad41898506519a0c3c3bd0a4e12745de418598fe48320c1c2f9290205a2097c13b025e30aa0bdc35d074a0dd20b1c21b036905562968b2c828f140c7ba4017a2ba41ec0a18017225d04e620f8248823b34b468e81931a81040e4de801b1365040637586ed042e1394082807b06b103f64b5897712de1aec3158d7d0b12130c71240ef8be603ba04cc52f0019020e14d822d288900ee1c191848037006ca2880fd1f8a2be455880fd1f8a006c041803b0a961a8c30081010462060c9e192010132040c28186d312f5040e3008103065e25ea081d0fd10aa1da44bd8107031638440d4824a820326242909443228103f60808083156203f45e389c90c02458c8a040fd9562040407e8083007611c400d83df0bf6040c47e88ff165227fc5938989091a18842cc810702f61f341b68709051e0a3426290328207006c558808301fa04040818bc9139a1ea419781592899040e4f98af90c4216642a586a32096523414581cf0e2d040601d8147010600ec558801b0a96041c3a88b25164e14840b38599020213f46ee8eab27de0462080cb2708e21f6458f40fd81fa004401d8a8e81fb020c01d8ab108e2006c07e8b25165217ec290861913121234083914122422d4442a8369163e1da4228840881fb006c30c854b067a0a5c7038350810700ec5228a7512c62ac48ce87f910aa1c1c0088a7880ab13f4756403b92f60c1c0b38ab100aa00ec53a8bc70c020c7a01dcab1060e059c02a80fd010628a400d861902c211c42a586a3007629e43c082b102021d9c3e98189030a121404c81a9097a00347404101a0fe3f8c9fc8186807717ec0b0854b0d4643f401d884b0bae3f8c5c7831481fb0c1c514919d16a21fe43e7847d0f01020e5308ba9175617ec18f405582c20c1c558801b193a3f143b580fd035e3a5c194806314ed006e00d81391521006e080837308e2015400d808313121a9c29093fb0fa5020e0808373079e11c400d86a5046204743fb87f50ff2203c3eb88552332020c24382d1061a040c4e7411d9f760402081c61710c90406238805502aa162400d8b010e0208c4080854d1332056408e84f9257e0f3459e8655237e040a08ec7f910aa45040b14103968e162c5a4410180aa2c0400d8101133211c48908162820318040b1405582aa006c080855102061f4c02a8b371332020e23886a680ab040c42587d30f8e05540808551003607442a78037039e0ac4352854b079e04740d5847123a21a9c46080550906)))) (q (q (q (ReplayFast.packedGroup 6 0x3a147ec80a507e23de40728af9065e28f2072c33b13e20cbc52f40b98022036c01a877727a200741a58297054e02bc11181f3018e481c05c40df802225ec06f829707c1037e7e289771fde25c41458b5b054e25d205fc96512a60cac4bc40bd8696047a001c34b1fbe0a5c00140ada2b6028636180a1136102960af867b0d06028621e86ea813f00d406d88ca806b0d2c06d8297006a027c11e82bb1fb2064463e409f81420a5c1a5801d015a027c052884f047102b601a82bb06963dda052c0c5044500d614b80db069a0d2c01a9181054201840af8e85017900d67d4803502160294296834b109e06e40508119052e0d341a5822301be039451c4035848e084c082852f052e036c01a80ad225e009405a94aa815b084c082852d072e12ca01ac297242e084c08581b90142046406d834d069602b494f92fb016a213c01388e7017e00d2056c10b015a1c8c8f0834b18dd02b6109810507460a5c08581b9014204641a6834b11ce0a9c12280f50ce61cb405f80ac81eb028410991e1014a06e406d934507720074085852d01e9043604382b882170d2c7ec834b014a08ec08582bf0cf606e4050831d0022141c0b2808700f6450c900410b86963a12052c52d0372036c1a5821b11ee029434786811572042c23d8320814b086c08280db037223dc0b180a1052e0d2c05285a7021608ec7ec8e8503d6078434182bf0b0e01a445080870061042e14b80a506963f7c05e40a581b6086c0dc88f70a5a0a5c1a580a5021647840c8901d064202f2085c01d0a5a036c10d81b911ee0a5c297834b054e16e47f7810b01eb12cc050814b01e9042e11e843481eb25ac68a8a2e81cb3d1c7b986d71ef5037e60c8934818f3a840bb8e18818b524415d93b6817f007411c80b99ab2060470c40ad929e124c00e8f471ab238646dd82671a26257471c8033059a04dc05c86e50c42258498888610bfa203413e4035929e124c00e8f471e2e3a846ac8e1903f60b3401a40a183720d3405680a5069645ac0508297017b088c7bc40a1869602f41a68051052e06e406d80a10226009405a8c6e814302f405082bb1bad02f605082bb069a06e490882e1048a2ec2050c34d00a206e405080ada42222cc0b340a1800a149c14b834d06960a2c8b580a5015a1bb433e80a124b502b604f894f12f610148da862718de2184056902b23e22592052c34b109d028e2fb8c6e814331bc12385dc813f2f844b2409b82b2055c58c40438086341429c40439d5a010c1ee404988461064069842e8087033c04d83491c2605245d68a7100861ddc04f80a50092028c21485290a1610b4050848f259a05a405e8217036a49145fa8a928147026c0678e1302920124538804306922eb41a587770a66115420e84b30142123c05180bd80921bc46b186d702b22df2052c09f019e05241a587770692149c29892cd246205a401280b5067a02942ce8d7b02b2055c58b40a58796085c4a440a3842e093204fc09f069619ec341868f05b6196a050cf5902f2356a04fcbe502f2331204dce1314e23202045c68105bd01266af81791ec1010e69581791ca100d607281752465007600e8ccb006a36d405f80b9017a3d7c6aa8f2d1ed604e47b44035999614e400e8d55018a3d7c2108f6a803b022c0638035285606a40218f6b1ed2449400e8db50092394c0cc80a31d3500d60638f650352010c7af8f6b076614540248e5301163854071812d008a026c245848f09863d6c01a810b021a0b041c180a11e8a027c22d40a18352031c02191250a2a0124729808b1c2a038c0968035021604341608f6b0706026c24583491705027e06382ed03f608143788f151e5a0a5c07a4035818e3d940248e530136123c7ad80431ebe3dac1d9808b1c2a04b401a804519961d64848809f1e8a0b3c0fd820504123bec78a8f2d1eda071c0f6842b048e1094135844a813f012472980450116385401a812d018e3d940218f5f07661d64848809b091e3d6c24581a9224a0d34017820703f207a204dc0491ca6022c70a81950092394c0458e15025a038c0638f65035214540218f5f07663dac085810d05820e0c36784d303161fa2021c01d1b6a06a428a80c71eca0124729808b1c2a04b4050809f1eb6123c0d881991ed6037474d80df28560f0404d80a51ed23554101804281bf007402480c71eca394c04f8f5b091e022c70a80a1036203747b581a90a2a038c096804501be026c7ab83850f7e1ef43aa87e9021604340fb84d281bf00d48e686cf043d02860638f6507523d6c04fc41b1ed5007600e8f6a81370f040f1401d818e3d9400e83b301bd00760d480c7085a3d6c2108f5f224a026c046929f02ce1f0400e8a368137033c0638f650092394c247808b1c2a04b401a804519963a6c6f38d55030a028403c83c501363db405a8027013e1cd43de81eb024a0e5204fc17b013d02860c281a9018e3d940458e150092394c0f180e3025a00d4022817501024bf40e8835b0141078e0fa809f029e01320e8c03527364d6a04dc2590092394c0458e1501c604b401a8045078a3db404d8f2d069a027c3e14185818e0124729808b1c2a04b47ab942b07c606120d4c1a9009207440f181b083a33da47b58523040506a67b481a915ce25ba0d4c0c7049106563a9818b8ebe318a0bdc207069a3cb2063c1d1018e3b340bd85150092) (ReplayFast.packedGroup 6 0x9344ba81df12f625dc4488970831314e411a894f1e4a0982050ccd5014214e411a894f04c2083c79240a183fa093466f8289129e485c050826083033b2c4bd410d846e4f6a03bc077192103de1fc865c8113056407b403d88e21e2c41d87d30d320b643598593007a121410482b1056648ca042c14f06920214086808882d318b41f5413d8006008208bcd7f1aba060400e4089831202141a480030112059a085c5292001022611d88ee810b045c06a8eb70312022409e849b08be09040858539010a4cac1ea816907fa33b2085c11703120d8c1a480030216065c9c581b0832f000c1a48197050202247ec81a90039065e08b80d5027a06241b18003039a0c142d692ae8217045c06a813d08be0d240cb82eb038e042c637419781120d247ec8003032e007414081a98472199c4a841978692045c06a813d08be126c0c483631d6e065c8c093bf0b620aec2f481e1004e33b20cbc189060904f60448117032e062475b8003027a0d247ec81a8811306247f780888353007495581a883634efc1cd41a992ba068e6bf8177154504f606a813d072202ac01281151bad065e08b8eb70006065c32e9051071608549014197822e3adc23382628113045c75b80d5193a022467f80aa822f06241828117032e0d2400192ab003a337c7ec93bf047236320c4c1a300e208548ae81890113000c37e8197193a022405541a3803a083c8ae821500e20d2414488f50006481c9918539193a08c411681a283130c04107834900063c1c7ec818925f600740d1c26112a1065e7e28f06832b337c385849b279d06261a48003042a083c0c4411780060d2411682530bbe07f2080c003069208ec0f581ef046e0a1c06783990099029e3ee8ef105a23d0a030ce031bfa09746b7402181a208c40308021014e03549919207020208ec08f80a3121e3bbc025410181a208c40308021014e035499183490de2085c18c8bd51f9a0cf490b87010a721f049e1921f0ab607842d88363020a04ac0e18196814f0c8c192834902bd008606880210462040419282bf225e004484092fb0a0e21b2010c061046204041928683057e44bc24b8bbf0e0219ec32d868f06460d2491a908101a2186405383d9278a00c475e811703c20dec1eb855f077e15dc01085c0822f01d410b92fb10da04f49a181168203034406a8231264604040ca8075042e082c0ed8b03293e03443808539240e064403080d501a21144299855d022f0ec408b419581a2035411893230202481c30c87010a72064403080a3067a485c5ea88b3032a00ac47381e11dee33f408283a306fa045e00e802f1cf6068c7a88f1f022e07020d1cdbd1b56370c6b98481059a28b20cbc02f1cf63c747c28fa31e02371a0cad1dd01a104060a78349042a047c182406181a20354118806102020d247ec811f19ae4c8a080c0d101aa08c4080883f2646021419293b102aa21b2080c15101a203541188701020242045df832525f6485c0aa867b0d060a746eb8953129e00740178e71059a3d42080c0d1240e0544581810120a206140ca4101842e095a030c15101a203541188101064a481c9918b03030a008c0308217032b2094057410181a2035411881010dce012c1a483c31fb2072c9914101857e1a0c33d80d101aa08c43808195032e138c90781010a724c8c72e419787da03420cacfc50a5a140a0c5c07111dd03461188dd301a2141c7d4418581ba2e2a0bdc01926f905d65fd80f716a604ca0b4c5f10bce115421941639166052e16689528287149c7d44139857649c209bcfa900220d840b38310821f119c02e83030602043c1c5933f0259043e181838b021d04c67e280230a0d04b6006853c824b1b2c94a4119802a14da010c60b0041042e91785a50cc903d6294838281d70bf41538359014623b4233809f04b20d1445982b702920c948008d4e81b315e4017409f81b20f7c04f80eb08ce3fcc1a482a70c1a398490182a904a603740e48b2d1361036652580d9054e3fa453d40d981b23fcc19983bb1f8a514454f8a990d3a18040d1896681d7027c2338ff306920a9c3788e491ea62ef206ccff5054e3fa44ef409f854e0d64181862b054e3984385809f01b2104a071c0e30eb9039633d8c2c8193145c06440df8046094204fc2fd013d00d62188034811719e404540db8d961bea069c6ff01d503463808de8818f0aec28140bd8576141205cc3a9032d02b62f980d2814b18ac6be40998a560262051c35100060d4a050cb230c25027e1538db2807b1be4227403581a2154a001c34b013e3f7c01a80db069a41ec8ae80a112e6000c11d8343015a253c0f7823d12ee0a9c05785d90079028604f8035069a0d2c0509183015a02f41c140a182ce027c01a834b01b606f40a186ff014219cc05140a18696027c8ea8003006a0d3406d81bd0eee02940508383264d02961a5809f02861bfc1a682e50d06028a001c09f006a0d2c1a680db037a050c3bb801d0026000c05f8bdf018d027e05280df017202f41a5823b014a027c00e8035069a0a5c7ec8c0b293e271c063cf47018e0b3470c40b9814a027c01a834d069602e414b82c1003a083411180c781b63d1c72c8f17026207ec17887970eaa19ac3bb8e188173029405f801c814b007401a80db06961ddc05282970446059c06340a58172036c01a8777003a0d341a588b3052e)) (q (ReplayFast.packedGroup 6 0x29c273406b803a019e3b28eb880bb004402e83fd00c7010c436405d80220ff45388dd680730de401c40558d2a1aec261815d2495004e04380d08023004400940018002152488680aa80a71bfc847854908a63fa42a383f3055a00641df81830145006e1a280a28023014c008801b02ce056409c8eae80a73f1464e80531fde49c402a93d106c21ba40b3801b00ba34f4001806b049a085c00e8cc100cd017600d816700ba000c0b7405d80363f0c03181670c2e4f4437e805d01561904013938b0ab6239c487807906b24d64a1f81a300cf29641948b1680bb01c403780d500ba0d6202ac61700a63fbc7e193cf054e480c66f865d0ab6085c01385c904bd014e04c9270808306449128676807b03545d8403b94e203cc8ee9428800f001c93a40298026140a011c27319d605a40be81771cf1004e00d80630026004446b93d11f8a059c011861f11c6010455240238022059c03188d7035e00a455282d90046146a014d3d11f8a0102011c01300c61adc40187ff0ffa16ec2c991590b1202bca318d4480370044009896900c6006c4b6896f0d6e00f44b2401b803649c427e89668037006ca38801b0c120f7c117401b9f861abc00d89b70c0614fc4d18063000a254c34980130d6e1bdc00889ad12ca0f3c238861705621e3c432946d045a253a00dc06300261adc008896500360ce4821401b80c63f0c002895300261abc00d885d004641841618052804700444b28063000a254c357801313422a9443988710525006e4b4861f0d6e417ca0e89aa8027006c009897a8037006c01192710ea24f441b0816702dd006e93880230a464f4409b401380464f4401d80c50052004c93882bb06c21d440b380191e3205bc2ed801b24e20aec1ef852d1f722d748978025267a337a014c01324e20aec8128fc50032152c0318029001a021404985b91a1d00a6812852b005234941bb80ae8047006c0d592708037006c01d802280830564020403b9fde0492011caa10036019c7758751004613f42d989bd02b6059c02a40238036019c77580230f663f143a8897b02b600ea033c01b0ea22c8458086af21921ecc3a8898902ce14840318fc5163e0e0c0d78e7906ae2c3416c8ea480371d4400d80670ea22a3a033ca7b0a96018c7e292630112004c64e8383204a42e4543401b8ea2006c0098067013602c427e947c8163004c931854b00c63f141c190250b72059c057859902ae3ac204dd3d1002628ac194801c80cf004c7e292930126019a044c01325263f1464e80678706079a00dcaa1159e3f1400d800521921f82031cfc50dfa018c9318a390022327456b83670706026c0b38067011206545528b9f020e43b411289e4811328e404480b11d2e02141668e8c816302249668dde80cf059c04d8a391d2e0ca458582c51631018e7e2806300ce00444c3406780223bd40318fc500ce3f1458592710136059c15d8a3906c202c20cacfc500222c62031cfc500c6065493881b103522b5a0d8c3071f8a2a9434693d10652041c1b0809b055506a628a8ef4832b0754031cfef00c502c60838dde80c700747e2819500c602c44d24195937202c619480b080c73f1403180b1a7a228e2031cfc5065202c44ca405d9f8a4694182402380722b8c02e8adf024a2b940118ad112e206bc7e28ae1158a05640318aa880732b1401c8ae5024b02cc0d4403980720e34542403980ba2b7c562812515ca25c40ac8805235a00e44f4412581662adc02e812515bd02ce0d88ae3032a02cc57289710d7e06d45708695225227aa0dac1b115c602cc5728971036a20dc54241b580ba2b7c0ca81b115c602cc4b882a70a2a122c00e832f146a09b42898020816706c4571819500ba2b7c04f8ae1014a16240598ac483633f1457081b5032b2b4402e8adf00462b94315819515c618240d8872f003240b20d8c05d15be008c2878ae4832b017456f802315ca065404f8ae0832b1a5402e8adf00462b940ca8a9921162b120cac05d290a2b7a0aec33710a9017602e8ae50e0a0174572819506820cfc4f48a8502ba3f148b881b082bb0174572815d15a22b847a98ab7036b2b1426184731fa225c20d8cae3071e510451a419582ba2b4402e8ae50c7a3f7c56e819515c216e42c78fa7098606a67a98ab6832b01745b88ae482bb2b1402e8ae5032a0ccc1a0833f13d22a140ae8ae31f8632743498a991c022aa20aec05d15ca065419f815d1509065602e884f15c9057600e832d12e101760ae8a3500ba2a144b88329152e2b120aec97127a22b8c21c8ac480bb01740088ae280bb25c451a8595109641fc9e48ac48047065457080231f8a2b8a011c19515c2017455b802315322b1423990590ff22154233897102ba1a1451a41958d6e2b140ca8ae305922aa20cac6091e2105a621f882a821b0654342810d025a05a438a8cfc82d304340ca82a71a9e04b4949870102d213fa0cbcdd1032635ba0cac2a7056e04346a783250cba346c0028701261a0b9499f84d70946204a0c4c5cd07a5060e17d82f90099053e09e8676821b117415b8231064a043417c8183275e22ca086c10d08ae0132086c2fb11660524865410181aa1902050c00303760d2405089c7030206241a48003029e08dc08684f702020c120c4c23b22ca0adc4a7823d038a0982050c00303760d2405082f905fa33541768189032a) (ReplayFast.packedGroup 6 0x7c420f8068808f00740d18171000600dc1238c3b054a0a5c21d8035192209146968e3f0182360403f809d0e961d5c0488047011600c41ed85ce812303840768a651ba9022e00181a30f4638fc0b88037048a34b4060824718760a9414b843b006a360403f809d0e921dc40db874f0f621d2c1338033003a006404590d7074601ec1a28307007e37540a6841f03e1011e00181a30f4638fc0b88037048a34b4060824718760a9414b843b006a360403f809d0e921dc40db85150e9632441338033054e00641a380270b1a022c86b83a300f610ac20f8c970a2609d44a38046811708240fd8e6b04ea390a034c3a31876106c2358e5f07d20e9472d4047858e176201bc171034600741a3800305420a9c0d38307116a011c1338069011604ec05d80370122052c6fc409194e2064c7204037803a00dc165820106621eb43cc877b21ae0bdc0d481d723da0e8c367859b037e152c2e190651e41022e00e8d9b05960cc43d6877b035247b40df90651b3d01a600e8eb305960cc43d6877b035247b40df90651d69011e0d38231068e22d43808307054e0a9414b81710346007400c80030fe602d40d58325011601a4012807d012240ec02380a70596254a053ceb30182350a023ce21035e06c47598e7d1a863b9c019804702761a0c33d818d1c823c0c39e842124ae3ffc0918313095a4fbc05341b185960cc43d687af0ef61d348f6809d1a8d06be3a48791013a0cc41658d4283530b2c10081d2834f0a5c0cac019068905c6001819502de05c40d58a71192106560d3801d000606540a38066832b1fcc0018195034f1fcc00181a71a5229041018d010006089a0d3c0030fe62f5400e8eb914e2080c11341a3868e000c0d18e0b14e2069a0d1c347034635440018ec3035636ac0c781a91d1d06ae13b92fa83530d1c00181a7034634046a841a3868e32ec0018ec30346069c7a886df16de3d3c2108dab031e3a3c20b841f03520c6c0f2854307f6112a0d4c003068e2dbc7a88ec31e9e32ec2108dab031e3a3c20f81a708f219441fd81e4834f392c76182b5031a1fcc74741a3868e000c76180c1034e068c0db41a79c3e29c46e741a38ee21d24979809d1d1e01fc3f98daa8343053403d419b8f0a37ba0c2c0291c2505a6538840e8137026c0aad39306a90506067912f026f009405a412f833639a2030cdb100c20b346d38f0b04ba3c8a095c2cd1afe02ba08dc79705ed03f6604874e81e3324c2108c6681d70bf404240df8bea2b5206dc21d01be1184054804d0a790326051805b06a9022e13880f1246a0d12029c8b312a5013e029896a8097014c4b5804b00a625ac027808a80971b1c02582fd0dfe45c47fa881d1772015c2f680db290e16f2025c1550095022e02a8155015d0156363804b12e9013e029896b231a25bc17e86c70d9e25ec30f800505822594174829f10c2218c406876f00aa0964a0980b302ce03f4045811b009e069c0d0812b09c202ec377858924ca206c32280c905223a22059c5fd0bf603ca045c97b00aa03ac4b2829f10ba1e84174822d052e0964029896b231a0bf44b2816701163f341578317045604bc29c8575016504be6e980c51d0634c41b88e8a81170a5c029896b231a1b1c1e38d690292022c16d40eb852e0964029896b231a25bc17e86cf0582177c34488f523463f346b480eb01fa311461f812f03660a4207ec965053e217439b8161026e1c1c55240eb985231040c68c6080ab0bf400d405380aa014c4bd40838c321f540ec803080ab2594084838d12d9014e245896500a601547fa869f129e254c19a8269021101564b2805512de25b4287816123090156029810912ee01544b640538212014c057896f02d251ba029c9650a2a122c0b380af010603f419580eb12a6014c06280b31f521e34216847f1c7903ae195814112a502ce062886c81071b0c025c109013e2594025894f081603ac44c8952809702cc4b5804b030a45b2025c62f054e119486985b50b6e16a43068ffb0aca020c14c84150b46012c24c8285084220ba0c2c685030a3fea059c0b3013e25ea059c09f12ca068c42e87a10e6e0de40598e330b5e253c205881d235e254a0d1c6bf255102fe16080be820f041c4bb41958082089a0c0c1751a02089a01dc17500763652083c195020e060483b833f11b60e0c3964107820e2bdc21c8aca832b041c545832d0039060619f884e82e7001403241698032213a0a2c11f010902e689d832720cd029e0a280a701723e62041c62f0c1a08b47fd8661010505560759468814302840dd8fe682873abc73481991b9102860aa81431659016e04280a08017016c166875b099a002a0a9c14d088d01361e581530099057653888688023004436a415b80220eb205fc011017d051e00883fc827300444f840c78022031a05ec011017904de0088ec0824b00442c84109802225e2083c01115e903ce00889ba818b004428240c38186439a058c2bf0061029e1da83b71cfd026e4c8809b014e4cd40a040a799a205cc29c86c9013645ac160899114e20b740c08ecf1d3e385c08487590e9a4bd204dc1731322029c8c0809a814f33440b98539014e0a5c0fe40a782e62d140088cd102e614e44c88a7105ba271c05a80251ffe19dc0a3409ba66a05040949281092a009476e834e812700442834089829235a48d3879480f3))) (q (q (ReplayFast.packedGroup 6 0x93c90c83d706f6157c2bb8581077e046c0dc807f001e0aec057407d824a271c4a98071015620fc30c81dd042e040c0da840511f6022442f91c10e5226bc23889a4804f08c419282bf246a00d403380d111de093415d80750512485c08a807c804b019c3808539031602d2009c095000e011c0398701002614e4068850b0031004e01a8013004a001c0238067004e01e402d9067192101e61188325006a019c3808079057605f203cc6830cf60184088815c80c3254c03e921700f1009e5918096802700940138007129e019c4a98013011a021c15d88ef049a01d41449217022a018204ac07300ce08c47ec8e850f960234041c0470192028c001809480e7011c0398035129d01ce12c806712a608c4380808300f60384208814b031a01cc0628bd50b3e4cac90b946100c1020e0338083020d025605c8ca4810704244a9869b12f61014442407d92a601844a74067a2ee2efc3e0823110b2001c0738067116622d4007817d01da2f5456d929f012a020c0c78cdf017a10dc09b8d7a80cf2efc3e0823110b2001c1608307069244ec00e806702ca020c03e8013011a021c07880bd023a3aec07e809c80cf08c442c8349021a041c5df913b05da011c19980e7000a1c0407680fb0fca1ad40e7889700ce26f405989db01e5019e00e80671a5214e40638226811326f44d580f30592268203fc14b001e335c0a7404b81b236aa016c04b017d006e05f841100f641ec8ae8089005a3adc00d82e105ca077c34481bf00fe090a016c089017e104403d87d522ba07ac83d818d014e337c2f9823303be19fc09380dd1286060c00d847705ca00b40b686830272029407c85be82730d14111829504b604e419689dc824f104466f8170811310440a480892002066a090c07b0822049c0078121035e067c096417d8042003a0accce702b233340adc17d032d05667968ce30c8636ba071ccdf049a2f5c961408b80f6012404580e2817f059c05f409f9ef206746e4401b813e006a05fc0bf003901fe03f801a82af15d41a240bf82b202fc0ab80291d5905660e080bf1d5e055e0ab815902b60cbc51f41c1817e036e0a38dd70e22018a05fc953017e007202ac055009d02be06d80ae825718f40954131826202ba000c001015d043608680ae8113022405741bf84be02ba087c10f015d03de07b80ae82f705ec05741bba8e202ba04fc09f015d06dea3780ae826b04d405740a5814a02ba0dac98d015d06ce1b280ae83631a1405741af881a02ba039c073015d06ae7fd80ae835318f470641a7899602ba0d1c63d27dd01b603680ae834318a4057419f9aea02ba0cdcd4f015d065631e835e832718f474c418f9dd202ba0c6c607015d00fe01f80ae82e34f3405741638c7a4e120a9c63d1089053623380ae829722ac057413b91da02ba09bc63d07a104a61d080ae824f436c0574123a4d602ba090c2a3015d046e31e92a681d3159405740e3a79e02ba070c549015d030632c80ae817718f490a40b78c7a0b1a058d10d015d029e41180ae812318f42e0408f8c5e02ba045c62d015d01fe31580ae80f71834057406f853602ba034c63d0b85014e15e80b0809b049c094806f026d011e46d833f2891011610e804c807f182c3244037873a161a007c00f06b100d638080e8803325a44b5810912da40fc4bd400f800e028a005c8b3068900266d482cd05e5001e0038037003200243f987d1004a023c6c581290e020c94123819f04f215ca004c037000e0064001800b052e003c004834500ca489411f91e48013000c00e81a302e2001c14b8019068e0024538834502c637ba004c01d03460a5c00480ff059a05c400c834700a60d12004c007006a00245388e22806b068c0038037184207ec5388dfe8013002c0c780bb034604ec0018171000e00dc133800f052e00246f08e29032a079401f8035036d00fe18d82191c4e105c2a1841f07f6135201ac7730eea1e6468f82f5273a386c3678e2b054e4852007cc75031e23d462d400b8346000c6cc813b04ce001c01b821302e2007414b82a5048a362468e92171b3e07ec0078dbf182a370c5388d73059a2f2c00592130992046a007c1a3006e0a5c90b8d9f03f6091468e80031b120a9c6cc813b02e200740048d73059a484c3cb826717960bdc1d583a50d9e372c90a8dbc801329c4003c037042605c40d1801d00060a5c1528245048e00fc21d800f0326011c01a80071b12047462f9217041200cc02287a31a96038c0cd80091b7e01a46e183b7119101a60a684b0801300cc76887830e960022023cbff0fe63642003c03f001e064c00182a5052e10ec01b8247048a068c3d18171003a00d46c48c91023a485c6a581fb01c6066c034808b1b8636fc0fd8033008a0ea424780b721ae001a007c003054a0a5c21d803f006e091c12281a30f46084c0b8801d18ea350401a80331b1232446cc807f013a1d2c3da87570ec219ac6f780471dc601a476c807b0242003c0458ed3075223641c981fb0ad62b6475a408b885603b412384ba80f731d4420842b084a173a034c3cb0341011e0228209181a24ac76b81531db100fe0018e3f006e091469680c1006630ec11f8247054e0a9414b81a30f4605c400e8019087600d41338d8100fe02743a5874f0e921ec43b881b70a2a011c0e38e4303f6435c1d1807b068a0c1c01f8dd5029a) (ReplayFast.packedGroup 6 0x7439383490682000c37f80cf02fe14e433f81bd05c2045c2ac81a2804b009c0058047017e0014029802102ce00941ea801d0e4a1c9c001915d20f60d2437f843714a201a404881950c2200dc0778f86803b011c00a40058016011c05f8005004e034c0b3803c802f00a46eb400b804e001c00a80270016001c05f800522ba41ec028894323c2005c2568bcf0bc9002e013800702ce008400e80bf000600ac1a2800b28aa00ca005c027000e059c0058027000e02fc1a482e50d12055a015c0a3007631ba005c021003a009c00380bf000629c46b4817f0eee31bc06e8345001651540c94027805200840048ebb1b3a05ac5204021804e008401680be8043009c0078701004e010c17e871110320082013c0430292000c013915d1ad2001c05f804f068a0134089802b03de45e436291a30bbe015a027c149203e1bfc3618508809b001c05f8043029240040bf802700060d1406f81670022144c8b981872731010e021800722ba03ac05f816705ca057c65e82570309010e00e804d0e02010c01494291a0214e40ad8ede809b059c021cd6b1b3900f6014803980863382019c00322ba41ec0b18069154631dc00581770332159c6b48d72804b0314031402180ee0002003c0070011002e55181791ab9001e00c83490016001c0728fc0800f002c0088021008e144c01980190042002c0038151037a03544fe4007808e008428986c7001600641a48007067a057c37683250bc600940cd80b1119606b2012c7010a261b1c0af937307ce48d42268947016e054c0de40218032002c1a4821102be3f02005c00b027a006402f80250001002e00c800706924f0c0058059293e00843638191063600f49b984b5018e00e201ed15d20f6110c47740218032001c01080470a25002e83d915d278600641a48007067a011c01e800b03c21aac01088ef08861b04376403d803241ec1a4949f027600cc050917903521bc201cc001007a00049918bb08033002400c8001004f03ac0514019823e3f6400c80011d0a0afc051881905fd00661998fd90666006401a81550666009c89d80a2804f069400cc01900020ccc0a240198666028a000c109004e00644b6800100aa1014164896880031c0400c841100f608c4000818e804f00644bd805b017e2594027817b11be059c4a7896d02c226a4756884b0126515c01c4019804e013c0238018805b0bf40074027804e00b401a8027005a013402dc04712f501364a7833b021225b4173896880671b1c00282b70a8a032c0c4921c804f00244b68f5312f625941c68108803f00cc294804d003e001c1368026806714a400f852900650136294801f0a5210845388ca480934c3429e403385763aec004816a804b02fc012831927721c0400480330092001c05f8009057609344778075042a085c3f1942904221bc2024c2bb0a163aa49038bd5241614e468080d708f60564279853c806702fc004802505760c6c9dc8701061611442b7843124562f54680800727164e5c0ac8211010a1bc2012c007036d00360b3800c802b059c0084013808e048c42786ff02ce02fc0278011000a0aec39286a100c50046006800300220d240be8011004a003402980be802300946868a710022004c29c8ca08027027c75740119ef20044427800d004a3abc00a8013013d005600a8964804b3abc0978f79003a050c00683491ea20034001802f004a04fc4568eaf040a0124019808102f2030c1d983a9227e3e7a024cd0d0a72359a012c00d002208447d24013828208dc009401586721482006cd0d002219dc006813301fe109c0088a7302de0052006c1690a72004401280991a420034008809902310096006853900221a4416e8014801b14e400680bf004a264400380d0804b00940088a730d21009600680bf083a0094024805b067a013202dc0110132101a024d1d913210036008800d00b614d429c8d21009e0adc03089910092178c1924061801a14e4690804f22ee013202dc00d000a0194203400d881e00440b9800c80a70d24028404b818a341201dc0cf15a500962f585f5046e02b4219401383220c9c89740098012019c0128383002608c401a8007054a08f40414025802600d40038003013621da009c06700121c0400983830042034429c81808027002438080130042034429c8025001a00ea012c175244a089a009c1bb0012004c0338231004a009e40c949f06b100960a38a41176203d406a92072646186484b80bb1af5004e009850b028e019c1188701064a19ec34192571922196c6eb4013828e019c11887010a7210840c78b23002648d40718d7a802700d40468024801300d404a800700260024012d3c3004900260138013012a001c03382310e0200240c78b23049a0c249e1816503c2038c076890f00ea00d490b8007009500260138013012a001c01a807300ce08c4004807100ea02ac41f87e3242e085410b81b500970d640038035129e019c4a9802102160074095804a801302540138013000e011c039806700a6002402d8d1908a204b2004c035278607ac0138bd51a020254003894f00ce254c03080210012118a030c067012a001c0398035004e2f5415d806080a702ac903868a804f004c04a8007006a011c039806704620c9491a82af00a60094013807d00fe02aca30807880ff0afc347867b00ce08c430c83d90152)) (q (ReplayFast.packedGroup 4 0x340d08d94801b0014001938d01ee02a4062400b80160aec006800302620022005c00b000610441ac810f0011002e00180bf0362000c09080be800b000c002800b002a0484008800b177e000c00280130a16051c29491e103560d1401c4015800600140a680148017001406d8010800b001400a8003002e2efc00d4005800a0054001807b0016023c037818d007e0402002c01d000a012a00ec701002a000c00d40058e0202fc344801500160014001806f1ba63adc1724015800a05ba005c00b002a17d42f58003036606c405f400b800a17d42f580030366002a00bc007017d005600184110bea17ac2f98005001202fc00581291b3a0b740368cfd034e34dc0628023018202a4022400b817e327c2f58003001604d4082400b8be617d400180e900350016002800b028e0042005c029000b29c403140038006002c15d80171482000c0028017002a002c15d8048802f00540038166802b000c02e800b802e002c00a80110f824ee40768031011a001c113401794e2002e00a8003000e004401a8041044e10ec0668d28800b000c13d80030132001433b801f1b39001600185250022026403540038016011c0138167000640040a480168007002c0238005004e059c001802f017e014c00e8da10c86009200ec00b000a00840138047017e) (ReplayFast.packedGroup 1 0x1000a000c003800582ce0012001c009000601ec0028019063623d4005800f0822022c0c6913b0606))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28919 : (runProg 6 (evenMask 217) (s28919,get4 s28919 0) p28919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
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
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h46 h47 h64 h78 h79 h86 h91 h94 h96 h103 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28919 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z5248 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1967,Z6102,Z1967,Z1967⟩,⟨(R u53 Z2758 53),Z7109,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4035 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R (R (R Z5423 u27 27) u91 91) u109 109),Z1176,Z1176⟩,⟨Z2151,Z6378,Z2151,Z2151⟩,⟨(R u121 Z2937 121),Z7334,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z446,(R Z4483 u109 109),Z446,Z446⟩,⟨(R u96 Z1438 96),Z5531,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),(R Z6694 u46 46),(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,(R (R Z4818 u78 78) u109 109),Z669,Z669⟩,⟨Z1761,(R Z5795 u109 109),Z1761,Z1761⟩,⟨Z2660,(R (R Z6916 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3500,Z7806,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z5302,Z1023,Z1023⟩,⟨(R u103 Z2012 103),Z6170,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u53 Z2810 53),(R Z7164 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z251 u22 22),Z4238,(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5453 u27 27) u91 91),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2222,Z6466,Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z517 u27 27),Z4609,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1496 u94 94),Z5576,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2482,Z6734,Z2482,Z2482⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7632 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z4862 u78 78) u106 106),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1815,(R Z5837 u109 109),Z1815,Z1815⟩,⟨Z2692,Z6976,Z2692,Z2692⟩,⟨Z3591,(R (R Z7842 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1105 86),Z5336,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2044,Z6248,Z2044,Z2044⟩,⟨Z2869,(R (R Z7214 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4322 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5480 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2245,(R Z6550 u94 94),Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z7441 u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4696,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1588 96),(R Z5684 u109 109),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6792 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3353,(R Z7688 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z4895 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),Z5867,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2717,(R (R Z7026 u64 64) u128 128),Z2717,Z2717⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3884,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1146,Z5402,Z1146,Z1146⟩,⟨Z2070,Z6304,Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R (R Z7282 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z387,(R (R Z4358 u27 27) u91 91),Z387,Z387⟩,⟨(R Z1335 u94 94),(R (R Z5496 u27 27) u91 91),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2278,(R Z6642 u47 47),Z2278,Z2278⟩,⟨Z3086,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z615 15),(R Z4797 u78 78),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u65 Z1692 65),(R Z5770 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R (R Z6877 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3425,(R (R Z7759 u46 46) u94 94),Z3425,Z3425⟩⟩,⟨⟨Z914,(R (R (R Z5212 u27 27) u91 91) u106 106),Z914,Z914⟩,⟨Z1925,Z6010,Z1925,Z1925⟩,⟨(R u117 Z2740 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R (R Z5269 u106 106) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1971,Z6118,Z1971,Z1971⟩,⟨(R u117 Z2781 117),(R Z7124 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4044 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,(R (R Z5427 u27 27) u91 91),Z1180,Z1180⟩,⟨(R Z2162 u46 46),Z6402,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2941 121),Z7348,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z461,(R Z4565 u106 106),Z461,Z461⟩,⟨Z1448,(R Z5547 u106 106),Z1448,Z1448⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z6705 u47 47) u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4825 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1765,Z5812,Z1765,Z1765⟩,⟨Z2666,(R Z6928 u46 46),Z2666,Z2666⟩,⟨Z3547,Z7818,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),(R (R Z5313 u27 27) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2018 103),Z6188,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2833 117),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u86 Z270 86),Z4252,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u86 Z1224 86),(R (R (R Z5467 u27 27) u91 91) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2226,Z6486,Z2226,Z2226⟩,⟨(R u121 Z2973 121),(R (R Z7392 u46 46) u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4648 u109 109),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1506,Z5586,Z1506,Z1506⟩,⟨Z2489,(R (R Z6747 u64 64) u128 128),Z2489,Z2489⟩,⟨(R Z3258 u128 128),(R (R Z7648 u46 46) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z758,(R Z4870 u78 78),Z758,Z758⟩,⟨(R u4 Z1827 4),Z5849,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2697,(R Z6989 u47 47),Z2697,Z2697⟩,⟨Z3596,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1118 86),Z5362,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2052 u39 39),Z6270,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2883 u64 64),(R Z7245 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4331 u27 27) u91 91) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1294,(R (R (R Z5484 u27 27) u91 91) u109 109),Z1294,Z1294⟩,⟨Z2256,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2256,Z2256⟩,⟨(R u121 Z3036 121),(R (R Z7450 u47 47) u94 94),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4719,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1638 96),Z5704,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6820,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,(R (R Z7717 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4900 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),Z5872,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2724 53),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3982 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,Z5407,Z1155,Z1155⟩,⟨Z2076,Z6326,Z2076,Z2076⟩,⟨(R u57 Z2921 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4363 u27 27) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1339 u94 94),(R (R Z5500 u27 27) u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2290 u106 106),Z6654,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3099 u128 128),Z7501,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R (R Z4803 u27 27) u78 78) u91 91) u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R Z5776 u106 106),Z1712,Z1712⟩,⟨Z2611,(R (R Z6883 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3456,(R (R (R (R Z7765 u46 46) u64 64) u94 94) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5216 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨(R u117 Z2744 117),Z7076,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3782,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z5274 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,Z6138,Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R (R Z7133 u46 46) u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4194 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z5444 u27 27) u91 91) u106 106),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2210 u47 47),Z6422,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),(R Z7353 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4587 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1470,Z5556,Z1470,Z1470⟩,⟨(R u103 Z2444 103),(R (R Z6710 u64 64) u128 128),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨(R Z3205 u128 128),(R (R Z7593 u46 46) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4843 u78 78),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1788 u39 39),(R Z5823 u109 109),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2672,Z6937,Z2672,Z2672⟩,⟨Z3559,(R (R Z7826 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2023 103),Z6214,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2843 117),(R Z7184 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z295 15),Z4291,(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u57 Z1242 57),(R (R (R Z5472 u27 27) u91 91) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2236,Z6506,Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4674,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z5667 u106 106),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2498,(R Z6775 u46 46),Z2498,Z2498⟩,⟨Z3263,(R (R Z7666 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4881 u78 78) u109 109),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1834 4),Z5858,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2706,(R (R Z6997 u46 46) u94 94),Z2706,Z2706⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3876,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5379 u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u103 Z2058 103),(R Z6282 u47 47),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2901,(R (R Z7253 u46 46) u94 94),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4346 u27 27) u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z5488 u27 27) u91 91),Z1305,Z1305⟩,⟨Z2264,(R Z6592 u47 47),Z2264,Z2264⟩,⟨Z3060,(R (R Z7460 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u68 Z590 68),(R Z4782 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5756 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2576,(R (R Z6838 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3380,(R (R (R Z7731 u47 47) u64 64) u128 128),Z3380,Z3380⟩⟩,⟨⟨Z879,(R (R Z5193 u27 27) u91 91),Z879,Z879⟩,⟨(R u53 Z1888 53),Z5966,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),(R Z7049 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4009 u78 78) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,Z5412,Z1160,Z1160⟩,⟨(R u57 Z2089 57),Z6342,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2929 57),Z7298,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4368 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z5504 u27 27) u91 91),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2294 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3103 u128 128),(R Z7518 u46 46),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z654,(R (R (R Z4807 u27 27) u78 78) u91 91),Z654,Z654⟩,⟨Z1726,(R Z5783 u106 106),Z1726,Z1726⟩,⟨Z2635,(R Z6898 u47 47),Z2635,Z2635⟩,⟨Z3470,(R Z7787 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5220 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1957,Z6042,Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z7086,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z5288 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2007 103),Z6150,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7144 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨Z228,(R Z4214 u106 106),Z228,Z228⟩,⟨(R u86 Z1211 86),(R (R Z5448 u27 27) u91 91),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2217,Z6442,Z2217,Z2217⟩,⟨(R u57 Z2949 57),(R Z7360 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4600,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1485,(R Z5563 u109 109),Z1485,Z1485⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6719,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3211,(R (R Z7622 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z716 15),(R Z4848 u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u103 Z1797 103),(R Z5831 u109 109),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2677,(R (R Z6945 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3583,Z7835,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3854,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z5324 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2027 103),(R (R Z6230 u64 64) u128 128),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2847 117),Z7197,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z335 4),Z4309,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z5476 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,(R (R Z6530 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 Z3001 57),Z7428,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4682,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u15 Z1569 15),(R Z5672 u109 109),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R Z2504 u128 128),(R Z6783 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3337,(R (R Z7682 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z803 96),(R Z4891 u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u68 Z1848 68),Z5862,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2713,(R Z7006 u47 47),Z2713,Z2713⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3880,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,(R Z5393 u109 109),Z1129,Z1129⟩,⟨(R u103 Z2064 103),(R (R Z6290 u64 64) u128 128),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2908,(R (R Z7264 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4354 u27 27) u91 91),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1316,(R (R Z5492 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2273,(R (R Z6626 u64 64) u128 128),Z2273,Z2273⟩,⟨(R Z3073 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4791 u78 78) u109 109),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5761 u106 106) u109 109),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2599,(R (R Z6855 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3417,(R (R Z7750 u46 46) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u86 Z895 86),Z5205,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u117 Z1907 117),Z5986,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R Z7058 u94 94),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4028 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5417,Z1165,Z1165⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2933 121),(R Z7304 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4410,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1431 96),(R (R Z5508 u27 27) u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2320 u46 46),Z6682,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7527 u46 46) u94 94),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z660,(R (R (R Z4811 u27 27) u78 78) u91 91),Z660,Z660⟩,⟨Z1738,(R Z5790 u109 109),Z1738,Z1738⟩,⟨Z2646,Z6904,Z2646,Z2646⟩,⟨Z3489,(R (R (R Z7795 u47 47) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z976 4),Z5231,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z6086 u46 46),Z1963,Z1963⟩,⟨Z2753,(R (R Z7094 u64 64) u128 128),Z2753,Z2753⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z986 4),(R Z5250 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1968,Z6106,Z1968,Z1968⟩,⟨(R u53 Z2759 53),(R Z7114 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4038 u78 78),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1177,(R (R Z5424 u27 27) u91 91),Z1177,Z1177⟩,⟨(R Z2157 u46 46),Z6382,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),(R Z7339 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z452,Z4512,Z452,Z452⟩,⟨(R u96 Z1439 96),(R Z5542 u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7565 u47 47) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4820 u78 78),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1762 u106 106),Z5802,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z6917,Z2661,Z2661⟩,⟨Z3505,Z7810,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1036 53),Z5306,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2013 103),Z6174,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u53 Z2817 53),(R (R Z7166 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z253 u22 22),Z4242,(R Z253 u22 22),(R Z253 u22 22)⟩,⟨(R u86 Z1221 86),(R (R (R Z5464 u27 27) u91 91) u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2223,Z6470,Z2223,Z2223⟩,⟨(R u57 Z2954 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4612,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R Z1497 u94 94),Z5582,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2484,(R Z6738 u94 94),Z2484,Z2484⟩,⟨(R Z3237 u47 47),(R Z7639 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z4864 u78 78) u106 106),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨Z2693,Z6980,Z2693,Z2693⟩,⟨Z3593,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3862,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1108 86),Z5337,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2045,Z6250,Z2045,Z2045⟩,⟨Z2878,(R (R Z7226 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4324 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1290,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1290,Z1290⟩,⟨Z2248,(R (R Z6554 u46 46) u94 94),Z2248,Z2248⟩,⟨(R u121 Z3026 121),(R (R Z7443 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4698,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,(R Z5686 u109 109),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6805 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R (R Z7693 u46 46) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),(R Z4897 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2718,(R (R Z7030 u64 64) u128 128),Z2718,Z2718⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3885,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5403,Z1151,Z1151⟩,⟨Z2071,Z6306,Z2071,Z2071⟩,⟨(R u57 Z2917 57),(R (R Z7286 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4359 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),(R (R Z5497 u27 27) u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2285,Z6646,Z2285,Z2285⟩,⟨Z3092,(R (R Z7488 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4798 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5773 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6879 u46 46),Z2608,Z2608⟩,⟨Z3428,(R (R Z7760 u47 47) u94 94),Z3428,Z3428⟩⟩,⟨⟨Z917,(R (R Z5213 u27 27) u91 91),Z917,Z917⟩,⟨Z1937,(R Z6014 u46 46),Z1937,Z1937⟩,⟨(R u117 Z2741 117),Z7070,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z5270 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1972,Z6122,Z1972,Z1972⟩,⟨(R u117 Z2782 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4047 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5428 u27 27) u91 91),Z1182,Z1182⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨(R u121 Z2942 121),(R Z7349 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,(R Z4567 u106 106),Z462,Z462⟩,⟨Z1450,(R Z5548 u106 106),Z1450,Z1450⟩,⟨(R u103 Z2432 103),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨(R Z3183 u46 46),(R Z7584 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4839 u78 78) u106 106),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1773,Z5813,Z1773,Z1773⟩,⟨Z2667,(R Z6929 u47 47),Z2667,Z2667⟩,⟨Z3548,Z7821,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1043 53),(R (R Z5315 u27 27) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2020 103),Z6192,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2834 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4254 u27 27) u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),(R (R (R Z5469 u27 27) u91 91) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2232,(R (R Z6490 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u121 Z2974 121),(R Z7393 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z546,Z4652,Z546,Z546⟩,⟨Z1507,(R Z5663 u106 106),Z1507,Z1507⟩,⟨Z2491,(R Z6760 u46 46),Z2491,Z2491⟩,⟨(R Z3259 u128 128),(R (R Z7649 u47 47) u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4877 u78 78) u109 109),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u4 Z1828 4),Z5852,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,(R (R Z6991 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3599,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3873,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1121 86),(R Z5373 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2053 u39 39),Z6273,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2891,(R (R Z7247 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4334 u27 27) u91 91),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1299,(R (R (R Z5485 u27 27) u91 91) u109 109),Z1299,Z1299⟩,⟨Z2258,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R Z7451 u94 94),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4729,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1640 96),Z5707,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,Z6823,Z2560,Z2560⟩,⟨Z3375,(R (R Z7722 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4901 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5954,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2725 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3988 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1156,Z5408,Z1156,Z1156⟩,⟨Z2082,Z6330,Z2082,Z2082⟩,⟨(R u57 Z2922 57),(R (R Z7292 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4364 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),(R (R Z5501 u27 27) u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2291 u106 106),(R Z6658 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3100 u128 128),Z7510,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z4804 u27 27) u78 78) u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1718,(R Z5779 u106 106),Z1718,Z1718⟩,⟨Z2613,Z6888,Z2613,Z2613⟩,⟨Z3458,(R (R (R (R Z7767 u47 47) u64 64) u94 94) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5217 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1952,(R (R Z6026 u64 64) u128 128),Z1952,Z1952⟩,⟨(R u117 Z2745 117),Z7077,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z5276 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z7135 u94 94),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4195 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),(R (R Z5445 u27 27) u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2212 u47 47),Z6426,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,(R Z7356 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4588 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1471,Z5558,Z1471,Z1471⟩,⟨(R (R Z2450 u79 79) u109 109),(R (R Z6712 u64 64) u128 128),(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R Z7594 u47 47) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4845 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1789,(R Z5824 u109 109),Z1789,Z1789⟩,⟨Z2673,Z6940,Z2673,Z2673⟩,⟨Z3563,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3837,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R Z5320 u27 27) u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2024 103),(R Z6218 u46 46),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7185 u47 47),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u103 Z317 103),Z4298,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u57 Z1254 57),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨(R u121 Z2981 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4676,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R Z5668 u106 106),Z1553,Z1553⟩,⟨(R Z2501 u128 128),(R Z6776 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3317,(R (R Z7672 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4882 u78 78) u109 109),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1836 4),Z5859,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2707,(R (R Z6998 u47 47) u94 94),Z2707,Z2707⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3877,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5380 u106 106),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u103 Z2059 103),(R Z6284 u47 47),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2904,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4350 u27 27) u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1310,(R (R Z5489 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2266,(R (R Z6598 u64 64) u128 128),Z2266,Z2266⟩,⟨Z3062,(R (R Z7473 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4784 u27 27) u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5758 u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2581,(R Z6839 u94 94),Z2581,Z2581⟩,⟨Z3412,(R (R Z7732 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R Z885 u22 22),Z5194,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u53 Z1891 53),Z5970,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2731 53),(R Z7050 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4011 u78 78) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,Z5413,Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R (R Z6346 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7301,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4375,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1418 u27 27),(R (R Z5505 u27 27) u91 91),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6672 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3104 u128 128),Z7520,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z655,(R (R (R Z4808 u27 27) u78 78) u91 91),Z655,Z655⟩,⟨Z1729,(R Z5785 u106 106),Z1729,Z1729⟩,⟨Z2637,(R (R Z6900 u64 64) u128 128),Z2637,Z2637⟩,⟨Z3471,(R (R Z7790 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5221 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1959,Z6054,Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z7087,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z5289 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2008 103),(R Z6154 u46 46),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2806,(R (R Z7151 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z243,Z4218,Z243,Z243⟩,⟨(R u86 Z1212 86),(R (R Z5450 u27 27) u91 91),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2219,(R (R Z6446 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z2950 57),(R (R (R Z7361 u64 64) u94 94) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z493,Z4604,Z493,Z493⟩,⟨Z1487,(R Z5564 u109 109),Z1487,Z1487⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6722,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7626 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4859 u78 78) u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u103 Z1802 103),(R Z5833 u109 109),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2680,(R (R Z6958 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3585,(R (R Z7836 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3858,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5325 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2028 103),(R (R Z6232 u64 64) u128 128),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7198 u46 46),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4311,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5477 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,(R (R Z6532 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 Z3002 57),(R Z7430 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4683,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u15 Z1573 15),Z5675,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2505 u128 128),Z6784,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3341,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u96 Z804 96),(R Z4892 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1851 68),Z5864,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2714,(R (R Z7008 u64 64) u128 128),Z2714,Z2714⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3881,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,(R Z5394 u109 109),Z1134,Z1134⟩,⟨(R u103 Z2065 103),(R (R Z6292 u64 64) u128 128),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2909 u128 128),(R (R Z7271 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4355 u27 27) u91 91),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1322,(R (R Z5493 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2274,Z6630,Z2274,Z2274⟩,⟨(R Z3074 u64 64),(R (R Z7483 u46 46) u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z609,(R Z4793 u78 78),Z609,Z609⟩,⟨Z1659,(R (R Z5764 u106 106) u109 109),Z1659,Z1659⟩,⟨Z2601,(R Z6865 u46 46),Z2601,Z2601⟩,⟨Z3418,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u86 Z901 86),Z5206,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5990 u94 94),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2737 117),Z7062,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4032 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R (R Z5419 u27 27) u91 91),Z1167,Z1167⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z6362 u94 94),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2934 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4414,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1432 96),(R Z5522 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2321 u47 47),(R (R Z6686 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z663,(R (R (R Z4812 u27 27) u78 78) u91 91),Z663,Z663⟩,⟨Z1744,(R Z5792 u109 109),Z1744,Z1744⟩,⟨Z2649,Z6908,Z2649,Z2649⟩,⟨Z3491,(R (R Z7796 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z978 4),Z5232,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1964,(R Z6092 u47 47),Z1964,Z1964⟩,⟨(R u53 Z2754 53),Z7098,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z987 4),Z5255,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1969,Z6110,Z1969,Z1969⟩,⟨(R u53 Z2761 53),(R (R Z7117 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4039 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,(R (R Z5425 u27 27) u91 91),Z1178,Z1178⟩,⟨(R Z2159 u46 46),Z6394,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z7341,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z453,(R (R Z4560 u106 106) u109 109),Z453,Z453⟩,⟨(R Z1444 u91 91),(R (R Z5543 u106 106) u109 109),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3180 u64 64),Z7567,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4822 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1763 u106 106),Z5804,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2663,Z6919,Z2663,Z2663⟩,⟨Z3540,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z5308,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2014 103),Z6182,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2819 53),(R Z7168 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z254 u22 22),Z4246,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R (R (R (R Z5465 u27 27) u91 91) u106 106) u109 109),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z7389 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4628 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1498 u94 94),Z5583,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2485,Z6739,Z2485,Z2485⟩,⟨Z3256,Z7641,Z3256,Z3256⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R Z4865 u78 78) u106 106),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1822 4),Z5839,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,(R (R Z6981 u64 64) u128 128),Z2694,Z2694⟩,⟨Z3594,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3863,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1114 86),Z5339,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2050,Z6252,Z2050,Z2050⟩,⟨(R Z2880 u64 64),Z7236,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4329 u27 27) u91 91) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1291,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1291,Z1291⟩,⟨Z2254,(R (R Z6556 u46 46) u94 94),Z2254,Z2254⟩,⟨(R u121 Z3027 121),(R Z7444 u94 94),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4705,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5700,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6809,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z819 1),(R Z4898 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u68 Z1860 68),Z5869,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3886,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,Z5404,Z1153,Z1153⟩,⟨Z2072,(R Z6310 u94 94),Z2072,Z2072⟩,⟨(R u57 Z2918 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4360 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),(R (R Z5498 u27 27) u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2287,(R (R Z6650 u64 64) u128 128),Z2287,Z2287⟩,⟨Z3094,Z7499,Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4799 u27 27) u78 78) u91 91),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R Z5774 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2609,Z2609⟩,⟨Z3430,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3430,Z3430⟩⟩,⟨⟨Z924,(R (R (R Z5214 u27 27) u91 91) u109 109),Z924,Z924⟩,⟨(R Z1945 u46 46),(R Z6016 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2742 117),(R Z7072 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z5271 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1973,Z6126,Z1973,Z1973⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7128 u94 94),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4190,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,(R (R Z5429 u27 27) u91 91),Z1189,Z1189⟩,⟨Z2191,(R Z6410 u94 94),Z2191,Z2191⟩,⟨(R u121 Z2943 121),(R Z7350 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z464,(R Z4572 u106 106),Z464,Z464⟩,⟨Z1452,(R Z5550 u106 106),Z1452,Z1452⟩,⟨Z2433,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2433,Z2433⟩,⟨(R (R Z3184 u46 46) u64 64),Z7586,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4840 u78 78),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1779,Z5814,Z1779,Z1779⟩,⟨Z2668,(R (R Z6931 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3550,(R (R Z7822 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z5317 u27 27) u91 91) u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2021 103),Z6206,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7173,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z281,Z4258,Z281,Z281⟩,⟨(R u96 Z1228 96),(R (R (R Z5470 u27 27) u91 91) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2233,(R (R Z6492 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4656,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1510,(R (R Z5664 u106 106) u109 109),Z1510,Z1510⟩,⟨Z2493,(R (R Z6763 u64 64) u128 128),Z2493,Z2493⟩,⟨(R Z3260 u128 128),(R (R (R Z7651 u64 64) u94 94) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4879 u78 78) u109 109),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u4 Z1831 4),Z5855,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,(R Z6992 u94 94),Z2700,Z2700⟩,⟨Z3601,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3874,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5374 u106 106) u109 109),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R Z2055 u39 39),Z6274,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2895,(R Z7248 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1300,(R (R (R Z5486 u27 27) u91 91) u109 109),Z1300,Z1300⟩,⟨Z2259,Z6578,Z2259,Z2259⟩,⟨(R u121 Z3039 121),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4731,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1649 96),(R (R Z5753 u106 106) u109 109),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2572,(R (R Z6828 u64 64) u128 128),Z2572,Z2572⟩,⟨Z3376,(R (R Z7726 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R Z4902 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z7038,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z3990 u27 27) u78 78) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1157,Z5409,Z1157,Z1157⟩,⟨Z2083,(R Z6334 u46 46),Z2083,Z2083⟩,⟨(R u57 Z2927 57),Z7295,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4366 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5502 u27 27) u91 91),Z1394,Z1394⟩,⟨(R Z2292 u106 106),(R Z6662 u47 47),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3101 u128 128),(R (R Z7511 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1720,(R Z5780 u106 106),Z1720,Z1720⟩,⟨Z2623,Z6892,Z2623,Z2623⟩,⟨Z3462,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z966,(R (R Z5218 u27 27) u91 91),Z966,Z966⟩,⟨Z1954,Z6034,Z1954,Z1954⟩,⟨(R u117 Z2747 117),(R Z7079 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3786,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),Z5283,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2004 103),Z6142,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2787 117),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4196 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R (R (R Z5446 u27 27) u91 91) u109 109),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2213,Z6430,Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R (R Z7358 u46 46) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4596,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1472,(R Z5560 u109 109),Z1472,Z1472⟩,⟨Z2454,Z6716,Z2454,Z2454⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7596 u64 64) u94 94) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4846 u78 78),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1790 u39 39),(R Z5827 u109 109),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2674,(R Z6942 u46 46),Z2674,Z2674⟩,⟨Z3566,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3839,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5321 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2025 103),(R Z6222 u47 47),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2845 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z328 u79 79),Z4302,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1256 u27 27),(R (R Z5474 u27 27) u91 91),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2238,Z6514,Z2238,Z2238⟩,⟨Z2999,(R (R Z7422 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z557 4),Z4678,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u15 Z1567 15),(R Z5669 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2502,(R (R Z6778 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3323,(R (R Z7677 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨Z771,(R Z4889 u78 78),Z771,Z771⟩,⟨(R u4 Z1837 4),Z5860,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2709,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2709,Z2709⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3878,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5381 u106 106),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u103 Z2061 103),Z6286,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2906 u128 128),(R Z7261 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4352 u27 27) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1311,(R (R Z5490 u27 27) u91 91),Z1311,Z1311⟩,⟨Z2267,(R (R Z6600 u64 64) u128 128),Z2267,Z2267⟩,⟨Z3068,(R Z7475 u46 46),Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4787 u78 78),Z599,Z599⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5759 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2582,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2582,Z2582⟩,⟨Z3413,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R Z887 u22 22),(R Z5200 u109 109),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5974,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2732 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4016 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,Z5414,Z1162,Z1162⟩,⟨(R u57 Z2102 57),(R (R Z6348 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2931 121),Z7302,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4398,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5506 u27 27) u91 91),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6674 u46 46),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7521 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z657,(R (R (R Z4809 u27 27) u78 78) u91 91),Z657,Z657⟩,⟨Z1734,(R Z5787 u106 106),Z1734,Z1734⟩,⟨Z2639,Z6901,Z2639,Z2639⟩,⟨Z3472,(R (R Z7791 u46 46) u47 47),Z3472,Z3472⟩⟩,⟨⟨Z970,Z5223,Z970,Z970⟩,⟨Z1961,Z6078,Z1961,Z1961⟩,⟨(R u117 Z2751 117),(R Z7091 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z5290 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2010 103),Z6162,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2807 53),(R Z7160 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z249 u22 22),Z4220,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R u96 Z1213 96),(R (R Z5451 u27 27) u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2220,(R (R Z6448 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z2951 57),(R Z7366 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4606,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1490,(R Z5565 u109 109),Z1490,Z1490⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6730 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u103 Z1803 103),(R Z5834 u109 109),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2681,Z6964,Z2681,Z2681⟩,⟨Z3586,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3859,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5326 u27 27) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2029 103),Z6234,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2859,(R Z7199 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4314 u27 27) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R (R Z5478 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R Z6542 u94 94),Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7432,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4692,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 Z1581 96),Z5679,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2506 u128 128),Z6787,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3351,(R (R (R Z7686 u47 47) u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4893 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u68 Z1853 68),Z5865,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,(R (R Z7015 u64 64) u128 128),Z2715,Z2715⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3882,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,(R Z5395 u109 109),Z1135,Z1135⟩,⟨(R u103 Z2066 103),Z6298,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R Z2910 u128 128),(R Z7274 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4356 u27 27) u91 91),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R (R Z5494 u27 27) u91 91),Z1328,Z1328⟩,⟨Z2275,Z6634,Z2275,Z2275⟩,⟨(R Z3075 u64 64),(R Z7484 u46 46),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4795 u78 78),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R u1 Z1663 1),(R (R Z5765 u106 106) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,(R (R Z6873 u64 64) u128 128),Z2602,Z2602⟩,⟨Z3420,(R (R Z7756 u47 47) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u86 Z903 86),(R (R Z5208 u27 27) u91 91),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6002,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2738 117),(R Z7064 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3715⟩⟩,⟨⟨⟨Z175,(R Z4033 u78 78),Z175,Z175⟩,⟨Z1169,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1169,Z1169⟩,⟨Z2138,Z6370,Z2138,Z2138⟩,⟨(R u121 Z2935 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z436,Z4417,Z436,Z436⟩,⟨(R u96 Z1433 96),(R Z5524 u109 109),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2388,(R (R Z6688 u64 64) u128 128),Z2388,Z2388⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7544,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z664,(R Z4814 u78 78),Z664,Z664⟩,⟨Z1750,(R Z5793 u109 109),Z1750,Z1750⟩,⟨Z2658,(R Z6913 u46 46),Z2658,Z2658⟩,⟨Z3495,(R Z7799 u46 46),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z980 4),Z5233,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1965,(R (R Z6098 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2755 53),(R Z7103 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),Z5257,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1970,Z6114,Z1970,Z1970⟩,⟨(R u117 Z2780 117),Z7119,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4040 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,(R (R Z5426 u27 27) u91 91),Z1179,Z1179⟩,⟨(R Z2161 u46 46),(R (R Z6398 u64 64) u128 128),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z7342 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,(R Z4562 u106 106),Z459,Z459⟩,⟨Z1447,(R Z5544 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6702 u47 47),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7576,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4823 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1764 u106 106),Z5808,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2665,Z6923,Z2665,Z2665⟩,⟨Z3546,(R (R (R Z7816 u47 47) u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1039 53),Z5309,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2016 103),Z6186,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2821 53),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u86 Z264 86),Z4250,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R (R Z5466 u27 27) u91 91) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2225,(R Z6484 u47 47),Z2225,Z2225⟩,⟨(R u57 Z2956 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4632 u109 109),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1499,Z5585,Z1499,Z1499⟩,⟨Z2487,(R Z6744 u46 46),Z2487,Z2487⟩,⟨Z3257,(R (R Z7642 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z4867 u78 78) u106 106),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1825 4),Z5843,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R Z6988 u46 46),Z2695,Z2695⟩,⟨Z3595,(R (R Z7848 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1115 86),(R Z5355 u109 109),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2051 u39 39),(R Z6254 u94 94),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2881 u64 64),(R (R Z7237 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4330 u27 27) u91 91) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1293,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1293,Z1293⟩,⟨Z2255,(R Z6562 u94 94),Z2255,Z2255⟩,⟨(R u121 Z3028 121),(R Z7447 u94 94),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4707,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1637 96),Z5701,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6817 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,(R (R Z7704 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),Z5871,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z3914 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1154,Z5405,Z1154,Z1154⟩,⟨Z2073,Z6322,Z2073,Z2073⟩,⟨(R u57 Z2920 57),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4362 u27 27) u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1338,(R (R Z5499 u27 27) u91 91),Z1338,Z1338⟩,⟨(R Z2289 u106 106),(R (R Z6652 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3098,(R (R Z7500 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z4801 u27 27) u78 78) u91 91),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R Z5775 u106 106),Z1706,Z1706⟩,⟨Z2610,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2610,Z2610⟩,⟨Z3451,(R (R Z7764 u46 46) u94 94),Z3451,Z3451⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5215 u27 27) u91 91),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1949 u46 46),(R Z6018 u47 47),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2743 117),Z7073,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z5273 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1974,(R Z6130 u94 94),Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R Z7131 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4193 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1192,(R (R Z5430 u27 27) u91 91),Z1192,Z1192⟩,⟨Z2198,Z6418,Z2198,Z2198⟩,⟨(R u121 Z2944 121),(R (R Z7352 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z466,(R Z4579 u106 106),Z466,Z466⟩,⟨Z1469,Z5553,Z1469,Z1469⟩,⟨(R u103 Z2435 103),(R (R Z6709 u64 64) u128 128),(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3201,(R (R Z7587 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4841 u78 78) u109 109),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R Z1787 u39 39),Z5816,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,⟨Z3555,Z7825,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5318 u27 27) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2022 103),Z6210,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 Z2836 117),Z7179,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z289 15),Z4290,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1235,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1235,Z1235⟩,⟨Z2234,(R Z6494 u94 94),Z2234,Z2234⟩,⟨(R u121 Z2977 121),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4662,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1519,(R Z5665 u106 106),Z1519,Z1519⟩,⟨Z2495,(R Z6769 u94 94),Z2495,Z2495⟩,⟨(R Z3261 u128 128),(R (R Z7659 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4880 u78 78) u109 109),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u4 Z1833 4),Z5856,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,(R Z6995 u94 94),Z2703,Z2703⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3875,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5376 u106 106),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u103 Z2057 103),(R Z6278 u46 46),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2897,(R Z7251 u94 94),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4344 u27 27) u91 91),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z5487 u27 27) u91 91) u109 109),Z1302,Z1302⟩,⟨Z2261,(R Z6590 u47 47),Z2261,Z2261⟩,⟨Z3052,(R Z7458 u47 47),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5755 u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2573,(R Z6835 u46 46),Z2573,Z2573⟩,⟨Z3378,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z864,(R Z4903 u78 78),Z864,Z864⟩,⟨(R u53 Z1879 53),Z5962,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2728 53),Z7048,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z3992 u27 27) u78 78) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,Z5411,Z1158,Z1158⟩,⟨(R u57 Z2086 57),(R Z6340 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2928 57),(R Z7297 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4367 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1410,(R (R Z5503 u27 27) u91 91),Z1410,Z1410⟩,⟨Z2293,Z6666,Z2293,Z2293⟩,⟨Z3102,Z7513,Z3102,Z3102⟩⟩,⟨⟨Z653,(R (R (R Z4806 u27 27) u78 78) u91 91),Z653,Z653⟩,⟨Z1724,(R Z5782 u106 106),Z1724,Z1724⟩,⟨Z2634,(R Z6897 u46 46),Z2634,Z2634⟩,⟨Z3465,(R (R Z7781 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5219 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1955,Z6038,Z1955,Z1955⟩,⟨(R u117 Z2748 117),(R (R Z7081 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z5286 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2005 103),Z6146,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z7142 u47 47),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z225,Z4198,Z225,Z225⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5447 u27 27) u91 91),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2216,(R Z6440 u47 47),Z2216,Z2216⟩,⟨(R u57 Z2948 57),(R (R Z7359 u47 47) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4599,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1473,(R Z5562 u109 109),Z1473,Z1473⟩,⟨Z2472,Z6718,Z2472,Z2472⟩,⟨(R Z3209 u94 94),(R (R Z7604 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4847 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u103 Z1796 103),(R Z5830 u109 109),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2675,(R Z6943 u47 47),Z2675,Z2675⟩,⟨Z3582,(R (R Z7832 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3840,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5323 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2026 103),Z6226,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7193,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z334,Z4303,Z334,Z334⟩,⟨(R u121 Z1268 121),(R (R Z5475 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z6526,Z2239,Z2239⟩,⟨(R u57 Z3000 57),(R Z7424 u94 94),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4680,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R Z5671 u106 106),Z1568,Z1568⟩,⟨(R Z2503 u128 128),Z6781,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3331,(R (R Z7681 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z784 u32 32),(R Z4890 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1838 4),Z5861,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2710,(R Z7005 u46 46),Z2710,Z2710⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3879,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5382 u109 109),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u103 Z2062 103),(R (R Z6289 u64 64) u128 128),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2907 u128 128),(R Z7262 u47 47),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4353 u27 27) u91 91),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1313,(R (R Z5491 u27 27) u91 91),Z1313,Z1313⟩,⟨Z2268,Z6602,Z2268,Z2268⟩,⟨Z3072,(R (R Z7478 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4789 u78 78) u106 106),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5760 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2585,(R Z6853 u47 47),Z2585,Z2585⟩,⟨Z3415,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z890 u22 22),Z5202,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u117 Z1903 117),Z5978,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),Z7056,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4026 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,Z5416,Z1163,Z1163⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2932 121),(R Z7303 u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4406,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1420 u32 32),(R (R Z5507 u27 27) u91 91),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6678 u47 47),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7522 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z658,(R (R (R Z4810 u27 27) u78 78) u91 91),Z658,Z658⟩,⟨Z1735,(R Z5788 u106 106),Z1735,Z1735⟩,⟨Z2645,Z6902,Z2645,Z2645⟩,⟨Z3488,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u4 Z973 4),(R Z5227 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z6082,Z1962,Z1962⟩,⟨(R u117 Z2752 117),Z7093,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R Z5291 u109 109),Z1018,Z1018⟩,⟨(R u103 Z2011 103),(R (R Z6166 u64 64) u128 128),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u53 Z2808 53),(R (R Z7162 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,Z4230,Z250,Z250⟩,⟨(R u96 Z1217 96),(R (R Z5452 u27 27) u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2221,Z6462,Z2221,Z2221⟩,⟨(R u57 Z2952 57),(R Z7367 u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z506 15),Z4608,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1495 u94 94),Z5571,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2481,Z6732,Z2481,Z2481⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4861 u78 78) u106 106),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u103 Z1808 103),(R Z5836 u109 109),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2691,(R (R Z6970 u64 64) u128 128),Z2691,Z2691⟩,⟨Z3589,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3860,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5332 u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2030,Z6236,Z2030,Z2030⟩,⟨Z2865,(R (R Z7201 u64 64) u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4316 u27 27) u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),(R (R Z5479 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2243,(R Z6546 u94 94),Z2243,Z2243⟩,⟨(R u57 Z3011 57),(R (R Z7433 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4694,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1583 96),(R Z5683 u109 109),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6790 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3352,(R (R Z7687 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z811,(R Z4894 u78 78),Z811,Z811⟩,⟨(R u68 Z1854 68),Z5866,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2716,(R (R Z7021 u64 64) u128 128),Z2716,Z2716⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3883,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1137,(R Z5396 u109 109),Z1137,Z1137⟩,⟨Z2067,Z6302,Z2067,Z2067⟩,⟨(R Z2911 u128 128),(R (R Z7277 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4357 u27 27) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,(R (R Z5495 u27 27) u91 91),Z1329,Z1329⟩,⟨Z2276,(R Z6638 u46 46),Z2276,Z2276⟩,⟨(R Z3078 u64 64),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4796 u78 78),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u65 Z1689 65),(R (R Z5767 u106 106) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2606,(R Z6874 u46 46),Z2606,Z2606⟩,⟨Z3422,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u86 Z908 86),(R (R Z5210 u27 27) u91 91),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u117 Z2739 117),(R Z7065 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4034 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R (R Z5422 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2145,Z6374,Z2145,Z2145⟩,⟨(R u121 Z2936 121),Z7323,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z440,Z4419,Z440,Z440⟩,⟨Z1435,Z5529,Z1435,Z1435⟩,⟨(R (R Z2395 u106 106) u109 109),(R (R Z6690 u46 46) u47 47),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7560 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z666,(R (R Z4816 u78 78) u106 106),Z666,Z666⟩,⟨(R Z1760 u106 106),(R Z5794 u109 109),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,(R Z6914 u47 47),Z2659,Z2659⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z982 4),Z5234,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1966,(R (R Z6100 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28919 ok28919)
