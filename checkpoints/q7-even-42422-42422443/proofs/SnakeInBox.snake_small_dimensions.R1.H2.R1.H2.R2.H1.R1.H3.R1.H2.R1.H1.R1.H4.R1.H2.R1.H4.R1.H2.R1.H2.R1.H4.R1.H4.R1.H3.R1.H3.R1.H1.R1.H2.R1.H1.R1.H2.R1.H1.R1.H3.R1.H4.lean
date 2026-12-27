import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s34842 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424597) (lf 16845930564) (lf 155655)) (node (lf 12416589993) (lf 1080976068271767557) (lf 6936723459416915230756) (lf 12416589993)) (node (lf 130306960629901) (lf 6862999539014284247086) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056395) (lf 9298185936127558189114) (lf 2056395) (lf 2056395))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7231970430594467725324) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 1080981567239487574) (lf 14765555780) (lf 12148170915)) (node (lf 5704933443) (lf 1144039661355434030) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 9150593980134220103758) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 95666437783598) (lf 6789095454835348815892) (lf 810731505810817156)) (node (lf 12550758555) (lf 139654620708869) (lf 12550758555) (lf 12550758555)) (node (lf 1117015867454570648) (lf 8412724202890844700724) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136905775456473) (lf 1144050659156230230) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270359) (lf 117653515976709) (lf 91269531746326) (lf 270359)) (node (lf 127008023044291) (lf 112156226453532) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798886) (lf 17046388790) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490077) (lf 1022420479438716948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3539291) (lf 7674485122781442850828) (lf 1597603)) (node (lf 4094042149) (lf 1026933971449659397) (lf 14765293604) (lf 4094042149)) (node (lf 114912858300615) (lf 1035923578652377134) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980517101) (lf 963882476215369804) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 102263507337244) (lf 990873291411587086) (lf 7600842263877932630150)) (node (lf 93091568025196665124454420) (lf 131950321729626) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308436063486623764) (lf 7527109350565335220276) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056403) (lf 1080981565829988436) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 1135002771930857477) (lf 990882087907393556) (lf 3825410069)) (node (lf 16980091061) (lf 1008901980485435420) (lf 16980091061) (lf 16980091061)) (node (lf 794711) (lf 918836583665713206) (lf 794711) (lf 794711)) (node (lf 2089211) (lf 1135043453861691482) (lf 2089211) (lf 2089211))) (node (node (lf 2617548835) (lf 17046093829) (lf 6493974574551758274586) (lf 2617548835)) (node (lf 7047094345) (lf 1135020364117164060) (lf 7047094345) (lf 7047094345)) (node (lf 62129454243913) (lf 7600977394952135344186) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440943) (lf 846761398985261082) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1368199) (lf 3178857) (lf 990874390789013516) (lf 1368199)) (node (lf 11142328842871013457934) (lf 117653516222469) (lf 7674728336952530599984) (lf 11142328842871013457934)) (node (lf 62128917192783) (lf 7600977388355065577518) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 8412724216084984234060) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 125351036682245) (lf 6789122473134578204686) (lf 11879456911)) (node (lf 31339772796951) (lf 1035953265466703877) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415255) (lf 8486421107193269551156) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 139653009899604) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959660571) (lf 98964972666932) (lf 7969876226739257507860) (lf 3959660571)) (node (lf 12416589985) (lf 1035926877187244060) (lf 12416589985) (lf 12416589985)) (node (lf 123709823844560) (lf 1026932871938015286) (lf 123709823844560) (lf 123709823844560)) (node (lf 9335178535360133824700) (lf 1144046262049177700) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 810740302977712260) (lf 963872583899070522) (lf 7969840201240773361690) (lf 810740302977712260)) (node (lf 5302214667) (lf 1117010363385823260) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388457) (lf 9150512904345811009594) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178809) (lf 1022420480512458788) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3424627) (lf 8560009903114404757516) (lf 1384593)) (node (lf 7583703087) (lf 136347495596037) (lf 107764756545596) (lf 7583703087)) (node (lf 123709085556937) (lf 1080959575597416494) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 1008919572671791182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403111059) (lf 17045880839) (lf 8560172033800502018062) (lf 10403111059)) (node (lf 12416622761) (lf 1117019160351539302) (lf 12416622761) (lf 12416622761)) (node (lf 66526426865737) (lf 1035926877187506228) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130791) (lf 1026938369496268886) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 1116991672560844852) (lf 7674539171474529533974) (lf 15944730714125)) (node (lf 97926090784102505085681668) (lf 138546787041308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 125351037141046) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195149) (lf 1022407284762116108) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 1135009369000722437) (lf 90170691190816) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 1035953265466703900) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 9298122885732774887482) (lf 909355) (lf 909355)) (node (lf 3260741) (lf 16845766704) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 15235416144) (lf 1204357)) (node (lf 385067) (lf 1135019265209892940) (lf 96768029491236) (lf 385067)) (node (lf 8707854109071898132620) (lf 8412526041208705155118) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1144046259230605370) (lf 1941613) (lf 1941613))) (node (node (lf 5167620109) (lf 8926167047) (lf 103363488743436) (lf 5167620109)) (node (lf 837768498751226002) (lf 1117010363385823239) (lf 114362497499206) (lf 837768498751226002)) (node (lf 6107586579) (lf 1144050656471875630) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 1144039663502917710) (lf 679987) (lf 679987))) (node (node (lf 5838921751) (lf 963865986829303854) (lf 8559982885914686996500) (lf 5838921751)) (node (lf 33539064504349) (lf 139654889177093) (lf 33539064504349) (lf 33539064504349)) (node (lf 12765696388194831515674) (lf 1144037462734798900) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136904835801273) (lf 1117015860944044122) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 221199) (lf 125351036895237) (lf 101165136543766) (lf 221199)) (node (lf 8486466154191170060422) (lf 1080976068271767580) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 139653009899574) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522851) (lf 1022408384944848918) (lf 3522851) (lf 3522851)))) (node (node (node (lf 303109) (lf 3514795) (lf 6051198665889813790732) (lf 303109)) (node (lf 11068316686594471133196) (lf 1080977167783411717) (lf 101166210285606) (lf 11068316686594471133196)) (node (lf 131405666967695) (lf 139649654112302) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 1117004865827668044) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 113254932381701) (lf 6789077437138304417806) (lf 1140973581)) (node (lf 103916265447573) (lf 138547391594586) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 837768492777685044) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 123151745499220) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 139649654759470) (lf 6936768486617095995412) (lf 5973155865)) (node (lf 2089135) (lf 1116988373152940060) (lf 2089135) (lf 2089135)) (node (lf 745551) (lf 102260621656118) (lf 745551) (lf 745551)) (node (lf 14020088513050675347516) (lf 9150621011627589025888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11208532131) (lf 918836583665713157) (lf 990879889286758426) (lf 11208532131)) (node (lf 14564270279) (lf 123151745450012) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642313) (lf 8265060181606887161914) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 10335576090) (lf 3195187) (lf 3195187)))) (node (node (node (lf 598057) (lf 3441003) (lf 6493947545257412608012) (lf 598057)) (node (lf 97318524510351) (lf 123151745449989) (lf 114361021104176) (lf 97318524510351)) (node (lf 62128917192721) (lf 8412634127599762243630) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718383) (lf 1144037464345411660) (lf 17114718383) (lf 17114718383))) (node (node (lf 14026940557) (lf 126452897726492) (lf 6125057700878335901710) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 1080989262411497479) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 972895731106496662) (lf 927840484922605620) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980549861) (lf 1135032458745249876) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738724379) (lf 98962086723589) (lf 108861583835156) (lf 50031738724379)) (node (lf 5570601027) (lf 139650056749084) (lf 5570601027) (lf 5570601027)) (node (lf 123709555343520) (lf 963883575726948406) (lf 123709555343520) (lf 123709555343520)) (node (lf 3416479) (lf 9298240003512342544486) (lf 3416479) (lf 3416479))) (node (node (lf 1026919682362613892) (lf 1008908580038639674) (lf 107762474844186) (lf 1026919682362613892)) (node (lf 13758980291) (lf 125351037190172) (lf 13758980291) (lf 13758980291)) (node (lf 136905372803241) (lf 102260621869114) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309881) (lf 1022420480646676518) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646761) (lf 3375481) (lf 90169349013516) (lf 1646761)) (node (lf 16174686383) (lf 17046339589) (lf 114361826410556) (lf 16174686383)) (node (lf 132505178579089) (lf 1144031964773924910) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 139651801841742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46731190509587) (lf 95661135872005) (lf 990906276760911886) (lf 46731190509587)) (node (lf 136901614280857) (lf 1135033558995271782) (lf 136901614280857) (lf 136901614280857)) (node (lf 103972048106303450790821912) (lf 8412679166894570913844) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 1135024762163773526) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537319477269) (lf 1135006071204577332) (lf 84672461881366) (lf 33537319477269)) (node (lf 125907840344261) (lf 102260219002908) (lf 125907840344261) (lf 125907840344261)) (node (lf 130307766132933) (lf 117653784674358) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195157) (lf 1130485979371716622) (lf 3195157) (lf 3195157))) (node (node (lf 3825541157) (lf 139650460065850) (lf 990893083829141536) (lf 3825541157)) (node (lf 121510062301387) (lf 139653278367772) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 1035930175722438714) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3342663) (lf 12348842040) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 16846094424) (lf 1204359)) (node (lf 3959775243) (lf 139651667558407) (lf 7231970443788607258660) (lf 3959775243)) (node (lf 5436465223) (lf 1144013273075974190) (lf 5436465223) (lf 5436465223)) (node (lf 925805) (lf 927853679062138956) (lf 925805) (lf 925805))) (node (node (lf 112159649513604) (lf 95666571690012) (lf 114358605185036) (lf 112159649513604)) (node (lf 33538930286629) (lf 139652338728967) (lf 118761215164496) (lf 33538930286629)) (node (lf 117661905731730) (lf 927840484519755828) (lf 117661905731730) (lf 117661905731730)) (node (lf 2007267) (lf 9298239990318203011150) (lf 2007267) (lf 2007267))) (node (node (lf 963853893275631750) (lf 1026916379263352837) (lf 6936696429023057936404) (lf 963853893275631750)) (node (lf 68723570860061) (lf 810743593928343580) (lf 68723570860061) (lf 68723570860061)) (node (lf 16913268957) (lf 1144039661758087220) (lf 16913268957) (lf 16913268957)) (node (lf 9187586568371679461560) (lf 1080989262411497562) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6509830173) (lf 126452897726518) (lf 8560181045397803286550) (lf 6509830173)) (node (lf 4899528773) (lf 113255335444508) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 1135032458745249846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375405) (lf 1130512368188047382) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1351813) (lf 3457381) (lf 7674512144379207122956) (lf 1351813)) (node (lf 11068532865973654683660) (lf 1117005966212005966) (lf 103365233573926) (lf 11068532865973654683660)) (node (lf 1071971074416656526) (lf 7896044228741662457902) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584210991) (lf 9298122895628379537484) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 117653515763717) (lf 82472901722126) (lf 2214731789)) (node (lf 134702322458773) (lf 17046757466) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 9297996781644673400884) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131109) (lf 136347495645268) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563877015) (lf 837768490630152197) (lf 96766955749396) (lf 14563877015)) (node (lf 1548465) (lf 837768490630152220) (lf 1548465) (lf 1548465)) (node (lf 6510288929) (lf 1116994970222805046) (lf 6510288929) (lf 6510288929)) (node (lf 1711436585663037500) (lf 1144046261780742240) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013854883) (lf 927843786745823290) (lf 90170288537626) (lf 12013854883)) (node (lf 15638012101) (lf 136347495596060) (lf 15638012101) (lf 15638012101)) (node (lf 136904835916005) (lf 1144026468021010490) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424565) (lf 1022413883174158368) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253511) (lf 3285391) (lf 990876589812301836) (lf 1253511)) (node (lf 131403519221903) (lf 125353251864660) (lf 127555160834096) (lf 131403519221903)) (node (lf 114912858317001) (lf 8855364992568851546158) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856716849) (lf 9150621000632472748108) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252850316) (lf 136347495137285) (lf 91268994875406) (lf 7674638256168252850316)) (node (lf 66524279136309) (lf 1135032458745249797) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108003719927611542) (lf 8855364995867386429492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 139653412601940) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1026919677798285317) (lf 1044956069761974292) (lf 102264984453258)) (node (lf 13624729795) (lf 5637586972) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 1035941170838618166) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 1144052859253260390) (lf 3547567) (lf 3547567))) (node (node (lf 88858040197222780681601030) (lf 1026922978682372154) (lf 114359544709146) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 138546787336220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9150634525732254580904) (lf 1116994970223018042) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473723) (lf 11140882470) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597722763) (lf 3473785) (lf 7231916387398939181068) (lf 9597722763)) (node (lf 1466419) (lf 117653784674309) (lf 14765490236) (lf 1466419)) (node (lf 8265082710607389065360) (lf 1116988373153300526) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 1008919572671840334) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801187861) (lf 837765192095219717) (lf 14765113358) (lf 46732801187861)) (node (lf 1531963) (lf 139653412872294) (lf 1531963) (lf 1531963)) (node (lf 136904298930391) (lf 9298122882434240004148) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440164409) (lf 1144037465016500310) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10478020867438799962132) (lf 139650057429044) (lf 990879889018322966) (lf 10478020867438799962132)) (node (lf 1026932878448541828) (lf 1026922976333217820) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1117010363385823286) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3326229) (lf 1130512367651176462) (lf 3326229) (lf 3326229))) (node (node (lf 7046897705) (lf 112159112200268) (lf 103364830920736) (lf 7046897705)) (node (lf 121510062301381) (lf 139653412601884) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 139650459713594) (lf 1941707) (lf 1941707)) (node (lf 3490125) (lf 138003474776124) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 15571116136) (lf 1335435)) (node (lf 837765199679471754) (lf 963883579015348302) (lf 990899681167441956) (lf 837765199679471754)) (node (lf 5302214727) (lf 963865983540707374) (lf 5302214727) (lf 5302214727)) (node (lf 8389501005) (lf 8486430127586663841868) (lf 8389501005) (lf 8389501005))) (node (node (lf 113811198713999) (lf 98965106622492) (lf 14765096972) (lf 113811198713999)) (node (lf 64324987297813) (lf 125353251864666) (lf 14765719640) (lf 64324987297813)) (node (lf 48933972254741) (lf 1008905279020384308) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 1144052857642647630) (lf 2023651) (lf 2023651))) (node (node (lf 1677910037) (lf 1080959577006932014) (lf 6936714443421567451156) (lf 1677910037)) (node (lf 8389107741) (lf 927837185984806940) (lf 8389107741) (lf 8389107741)) (node (lf 6510305367) (lf 9298239976024551850036) (lf 6510305367) (lf 6510305367)) (node (lf 1024123) (lf 139653412601946) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 136348502523958) (lf 14765178902) (lf 15100813465)) (node (lf 5436416069) (lf 1026933971449659420) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243941) (lf 139654083772470) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506477) (lf 1022408385213284378) (lf 3506477) (lf 3506477)))) (node (node (node (lf 319495) (lf 3408231) (lf 81373255860236) (lf 319495)) (node (lf 26941189316623) (lf 139651801792517) (lf 127554489745446) (lf 26941189316623)) (node (lf 44535523156041) (lf 8855274920576303972398) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 1035940071327088716) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436088337) (lf 8926216220) (lf 6936669404126758780942) (lf 5436088337)) (node (lf 9002839869819446395028) (lf 1026943869403299936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 7896125296833490157620) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566549) (lf 1035951066443415636) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416458905) (lf 918833288956182580) (lf 990895282047123476) (lf 12416458905)) (node (lf 1450145) (lf 963869282075574300) (lf 1450145) (lf 1450145)) (node (lf 123709890961617) (lf 112155823800374) (lf 123709890961617) (lf 123709890961617)) (node (lf 1139548161054703836) (lf 9150621013826612281444) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6778331173) (lf 102263641767994) (lf 6936804518712649908250) (lf 6778331173)) (node (lf 1663051) (lf 1008923970718318620) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 8265069188806141919290) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408183) (lf 16845635616) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1253509) (lf 3457393) (lf 6936696424625011425292) (lf 1253509)) (node (lf 16040452239) (lf 126452897726548) (lf 1044956072177893432) (lf 16040452239)) (node (lf 123709085573321) (lf 963865983540953134) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225344864161882050265136) (lf 1144050658485141580) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10134659219) (lf 138547391594524) (lf 101164599672846) (lf 10134659219)) (node (lf 11511025036863824265240) (lf 139653278638180) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 963869282075836468) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 1135043453861691476) (lf 7986798679) (lf 7986798679))) (node (node (lf 102264984453258) (lf 1035926879268028468) (lf 6493947550754970746902) (lf 102264984453258)) (node (lf 55531042021443) (lf 125351036895260) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 139651801792566) (lf 1859779) (lf 1859779)) (node (lf 3227913) (lf 1144052860461219960) (lf 3227913) (lf 3227913))) (node (node (lf 1035920284480454790) (lf 1080966174210916410) (lf 14765211674) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 1080987063388209180) (lf 42336231399437) (lf 42336231399437)) (node (lf 893003) (lf 8265105217603160948794) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 1130512369932877872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10403045515) (lf 3375485) (lf 6936804511016068513804) (lf 10403045515)) (node (lf 3691405347) (lf 1026938369496236039) (lf 990906280384790596) (lf 3691405347)) (node (lf 8855446076609772716176) (lf 9298167915131978907694) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958563) (lf 1135020364117262414) (lf 958563) (lf 958563))) (node (node (lf 83418980840616371656237060) (lf 927837185984806917) (lf 7969669061156398088212) (lf 83418980840616371656237060)) (node (lf 94905178115550791936065562) (lf 139654083944560) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 136904298930377) (lf 1035926877187555380) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466033208) (lf 9150666042126304673878) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214813719) (lf 112159112134710) (lf 6936714444521079078934) (lf 2214813719)) (node (lf 98530627489893313900199942) (lf 139650459451420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074083391570215076) (lf 125351037190198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293463) (lf 1022407285298987028) (lf 3293463) (lf 3293463))) (node (node (lf 15637749927) (lf 112159112249420) (lf 114359947362336) (lf 15637749927)) (node (lf 121510062301325) (lf 1135043453861691420) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 9298167921729048674362) (lf 1958091) (lf 1958091)) (node (lf 3244369) (lf 12617474108) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 548871) (lf 3473749) (lf 15235334214) (lf 548871)) (node (lf 15637815465) (lf 1080976069681348684) (lf 91270471270436) (lf 15637815465)) (node (lf 8707854109071898132676) (lf 810743596075876398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 1144039662160740410) (lf 2056363) (lf 2056363))) (node (node (lf 1155085) (lf 3506557) (lf 7969840193544191967244) (lf 1155085)) (node (lf 12148170899) (lf 1080981567373705302) (lf 127556503011396) (lf 12148170899)) (node (lf 5704933395) (lf 1144040760867078190) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 9298167932724164952142) (lf 974899) (lf 974899))) (node (node (lf 98966046916740) (lf 95666572001326) (lf 6936669407425293664276) (lf 98966046916740)) (node (lf 9224218816401005428890) (lf 139654620815480) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117012018962432152) (lf 8855446060660679245876) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 1144052858179518550) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 270351) (lf 117656670355510) (lf 7674638250666331865110) (lf 270351)) (node (lf 127008023109831) (lf 1008918473160097820) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214755541699262988326) (lf 1026943867054456886) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3522845) (lf 16845537300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 78074720927756) (lf 7158066364012550996100)) (node (lf 3288637453) (lf 1026933973664432206) (lf 8560081975002093977638) (lf 3288637453)) (node (lf 114912858300559) (lf 1080959575597170734) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177933) (lf 112156226519116) (lf 16175177933) (lf 16175177933))) (node (node (lf 927837190414786694) (lf 102263641554972) (lf 8559955861018387841038) (lf 927837190414786694)) (node (lf 93091568025198314593222676) (lf 136347495645189) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974708232082422267924) (lf 7600896326860307644468) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056371) (lf 1117010363385823316) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 1135002772535476270) (lf 90169885884436) (lf 5972893717)) (node (lf 138551150198964) (lf 1026916379263352860) (lf 138551150198964) (lf 138551150198964)) (node (lf 794703) (lf 927843783054671926) (lf 794703) (lf 794703)) (node (lf 2056379) (lf 139654620708954) (lf 2056379) (lf 2056379))) (node (node (lf 3422855203) (lf 17046741046) (lf 6789122479731647971354) (lf 3422855203)) (node (lf 7047159881) (lf 139651801792540) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642341) (lf 918836584202731578) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1022420479841370138) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1630343) (lf 3309929) (lf 82472767504396) (lf 1630343)) (node (lf 11142328842871013425166) (lf 117656670355540) (lf 990899681972748336) (lf 11142328842871013425166)) (node (lf 62128917192781) (lf 918829987132964910) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 8486511192379956658252) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 125353251864604) (lf 6936696425724523053070) (lf 14026940559)) (node (lf 31339772698647) (lf 1035953267547095140) (lf 31339772698647) (lf 31339772698647)) (node (lf 118211661586583) (lf 9150503893848021368884) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 1035953265466703956) (lf 16980582645) (lf 16980582645))) (node (node (lf 6107144219) (lf 98961684070407) (lf 990899680093700116) (lf 6107144219)) (node (lf 103366442483872) (lf 1080962874132037660) (lf 103366442483872) (lf 103366442483872)) (node (lf 1013430876934635680) (lf 1117004865827602486) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 140204511772910) (lf 9298276031209849946212) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1026913085091496068) (lf 102260621656069) (lf 990895282449776666) (lf 1026913085091496068)) (node (lf 6107521091) (lf 1135024762163740700) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899593) (lf 9298086856935755857978) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 1130506871569350692) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1646737) (lf 3473779) (lf 87970325725196) (lf 1646737)) (node (lf 62125695688745) (lf 136348368306260) (lf 990900782289698876) (lf 62125695688745)) (node (lf 132505178579145) (lf 1135002771931168814) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 1035941170838667342) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013723795) (lf 17046757404) (lf 107761669537806) (lf 12013723795)) (node (lf 12416622745) (lf 1117019160485757030) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 1080962874132299828) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712130775) (lf 1035945568885227606) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025429) (lf 1116991671687872519) (lf 7969687076654419230742) (lf 33537051025429)) (node (lf 97926681115941660810297348) (lf 17046093852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280612) (lf 131948912214070) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244301) (lf 1022418279878557708) (lf 3244301) (lf 3244301))) (node (node (lf 3288670247) (lf 1135009369605242938) (lf 91270202834976) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 1080989262411497500) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 1144031965579231290) (lf 811083) (lf 811083)) (node (lf 3342661) (lf 846777891659677752) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 16846028880) (lf 1335429)) (node (lf 483371) (lf 1135019265344110668) (lf 6936804524210208047140) (lf 483371)) (node (lf 8707854107422429315212) (lf 8486313017503677579310) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 9298276008120105762874) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 138547525812229) (lf 7674728317161321299980) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1135024762163740677) (lf 118760544075846) (lf 1482805)) (node (lf 102157552558725185994768402) (lf 1144052855495163950) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111830139851395718072385586) (lf 9298194954321929224270) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 95666437832750) (lf 84672327663636) (lf 84023517546404981246148614)) (node (lf 68723570860085) (lf 139654889250940) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 8486529193584326639668) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531563521933528) (lf 1135030259721961562) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 188431) (lf 125353251864630) (lf 990895282181341206) (lf 188431)) (node (lf 8486466157489772093574) (lf 1117004865827602460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 1035953265466703926) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 1130494776001740822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3375461) (lf 6789068428839538032652) (lf 565253)) (node (lf 11068532865974057386020) (lf 1080977169192976462) (lf 7231970444888118886438) (lf 11068532865974057386020)) (node (lf 1071971074416656582) (lf 7527109347266800336942) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1957999) (lf 139651667624012) (lf 1957999) (lf 1957999))) (node (node (lf 2214731791) (lf 113258757996572) (lf 6936651389728249266190) (lf 2214731791)) (node (lf 134702591025317) (lf 17046388741) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587207) (lf 8264979113515059462196) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056518695862450) (lf 125351037190228) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 139649654775854) (lf 7674638249566820237332) (lf 10268893333)) (node (lf 17114292399) (lf 1135002771930857500) (lf 17114292399) (lf 17114292399)) (node (lf 712783) (lf 1008908577555300406) (lf 712783) (lf 712783)) (node (lf 1711436586065756220) (lf 9298194964217533874272) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11476967587) (lf 918836587491065914) (lf 8560009910810986151962) (lf 11476967587)) (node (lf 15638012103) (lf 125351037141020) (lf 15638012103) (lf 15638012103)) (node (lf 108807456308923179341512744) (lf 8412634134196832010298) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277107) (lf 16845586458) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760605869320014184452) (lf 3457387) (lf 6789095450437302304780) (lf 79791760605869320014184452)) (node (lf 11879702695) (lf 123154228576340) (lf 118759067680816) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 1144026467215704110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040714415) (lf 8486529206778466173004) (lf 16040714415) (lf 16040714415))) (node (node (lf 11879587985) (lf 131948911755269) (lf 6936714440123032567822) (lf 11879587985)) (node (lf 1515577) (lf 1117018059967332357) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 927840485325258804) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980549813) (lf 139653278367828) (lf 16980549813) (lf 16980549813))) (node (node (lf 6107127827) (lf 98964972716084) (lf 114359142055956) (lf 6107127827)) (node (lf 13356277955) (lf 102258474139676) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 113255738097718) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3449251) (lf 1144046262183395430) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 1008908580172857402) (lf 990900780007997466) (lf 1368103)) (node (lf 13758980235) (lf 126450683035676) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1008908577555513402) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 1022425978204897318) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7379454317793767374980) (lf 3408249) (lf 6494001588452941152268) (lf 7379454317793767374980)) (node (lf 16174686377) (lf 17046741076) (lf 990910677894496316) (lf 16174686377)) (node (lf 132506252353737) (lf 1008901980485795886) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 8855401038958056620110) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 29139004497941) (lf 95666437537838) (lf 114358739402766) (lf 29139004497941)) (node (lf 16711622825) (lf 139653412601861) (lf 16711622825) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 8486466143189543338036) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2039929) (lf 139652338761814) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477261) (lf 139650056749061) (lf 6789122477532624715798) (lf 33537319477261)) (node (lf 918844288368394372) (lf 963872580610506780) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644037) (lf 1008923970718318646) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 1022407284896333838) (lf 3227925) (lf 3227925))) (node (node (lf 7046766629) (lf 139650460082234) (lf 101165807632416) (lf 7046766629)) (node (lf 114912724082829) (lf 1080990361923141660) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 1080966172667232314) (lf 1958125) (lf 1958125)) (node (lf 3375437) (lf 15235219512) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335431) (lf 3293529) (lf 1802339) (lf 1335431)) (node (lf 12550791339) (lf 113255335444485) (lf 7969840206738331500580) (lf 12550791339)) (node (lf 44535523106831) (lf 837765192095285294) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 7896134317226884448332) (lf 8389501029) (lf 8389501029))) (node (node (lf 112159850864772) (lf 98959536390149) (lf 990910674673270796) (lf 112159850864772)) (node (lf 33538930286613) (lf 139652339130454) (lf 14765654096) (lf 33538930286613)) (node (lf 48933972369477) (lf 98961684086836) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 1144046260572782670) (lf 2007251) (lf 2007251))) (node (node (lf 117657945956486) (lf 1026916381478387758) (lf 7969714097152671875092) (lf 117657945956486)) (node (lf 4094074909) (lf 95661135872028) (lf 4094074909) (lf 4094074909)) (node (lf 138553499295948) (lf 8855473082258443518004) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531562716496056) (lf 1117018059967332442) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6509830161) (lf 131950321729590) (lf 990906277297782806) (lf 6509830161)) (node (lf 5436416071) (lf 963883575726948380) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 139653278367798) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391789) (lf 10067140630) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1613957) (lf 3506533) (lf 7969660049559096819724) (lf 1613957)) (node (lf 11068532865974057336844) (lf 1135020364117164037) (lf 8560172046994641551398) (lf 11068532865974057336844)) (node (lf 1071971074416623758) (lf 837765194242801710) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7449927759) (lf 1144031966787190860) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473613) (lf 117656670355484) (lf 5903651735997144842254) (lf 3288473613)) (node (lf 6936804533563976614036) (lf 1026943867054456837) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 1144016572013559860) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131093) (lf 138546787336276) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780629) (lf 837768495663366196) (lf 6936804515414115024916) (lf 10805780629)) (node (lf 1548449) (lf 918833285130780700) (lf 1548449) (lf 1548449)) (node (lf 6510223393) (lf 1135009369000722486) (lf 6510223393) (lf 6510223393)) (node (lf 139104664527037) (lf 9298276029010826690656) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8338730055520019054755) (lf 927843786880041018) (lf 6936723453919357091866) (lf 8338730055520019054755)) (node (lf 14564335817) (lf 138546787287068) (lf 14564335817) (lf 14564335817)) (node (lf 136905372803303) (lf 927843783457488954) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473717) (lf 1022418281220735008) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384583) (lf 3375473) (lf 8559982881516640485388) (lf 1384583)) (node (lf 96218744414351) (lf 125351037140999) (lf 990895284463042616) (lf 96218744414351)) (node (lf 123709085573325) (lf 9150512897748741242926) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 9298194953222417596492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 136348368306204) (lf 7674638246268285353998) (lf 1543675923)) (node (lf 66524279136297) (lf 1135032459349426276) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777753) (lf 9150512901047276126260) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1117024657037197396) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403070090) (lf 1026919680013271092) (lf 14765162516) (lf 10403070090)) (node (lf 14161600707) (lf 117653515976732) (lf 14161600707) (lf 14161600707)) (node (lf 811043) (lf 1080977167783411766) (lf 811043) (lf 811043)) (node (lf 3383707) (lf 9298276037806919712880) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427555) (lf 1035930177802911802) (lf 990910675612794906) (lf 127005338427555)) (node (lf 1679437) (lf 17046388764) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1135009369000935482) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506491) (lf 15235072038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10403029131) (lf 3539321) (lf 7674638245168773726220) (lf 10403029131)) (node (lf 3691421747) (lf 117656670388310) (lf 127555966140476) (lf 3691421747)) (node (lf 8855378520966094717072) (lf 1135002771931217966) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 1026933971449757774) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 83417800140907063963435012) (lf 837765197128482862) (lf 127552879132686) (lf 83417800140907063963435012)) (node (lf 11585104750433446281258) (lf 1135039056419192944) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123709622509721) (lf 1144031965176578100) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 9150611998930776129622) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10478020867438799962124) (lf 102258474139653) (lf 8560009908611962896406) (lf 10478020867438799962124)) (node (lf 1026932878649892996) (lf 1080966172666970140) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1135024762163740726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162391) (lf 15234875406) (lf 3162391) (lf 3162391))) (node (node (lf 11342766245) (lf 963882479369502796) (lf 107762877497376) (lf 11342766245)) (node (lf 130306155323589) (lf 1117024657037197340) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 8412724206189379584058) (lf 1941675) (lf 1941675)) (node (lf 3440975) (lf 1044959920737026108) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 16846225512) (lf 1597579)) (node (lf 3288686629) (lf 113258623877198) (lf 114360215797796) (lf 3288686629)) (node (lf 43435743043599) (lf 95663551856686) (lf 43435743043599) (lf 43435743043599)) (node (lf 1024109) (lf 8855365009061525962828) (lf 1024109) (lf 1024109))) (node (node (lf 113811198697611) (lf 8925921308) (lf 127552744914956) (lf 113811198697611)) (node (lf 93091568025198314593337380) (lf 126450683035653) (lf 127557845188696) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 1035926877187260468) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023635) (lf 117653784674388) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 1116988373152940037) (lf 7231862348601457147924) (lf 3825410071)) (node (lf 12685107381) (lf 95663149137948) (lf 12685107381) (lf 12685107381)) (node (lf 6510305359) (lf 1144046258827952180) (lf 6510305359) (lf 6510305359)) (node (lf 1007707) (lf 1117024657037197402) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 138546787041285) (lf 127553416003606) (lf 15100813457)) (node (lf 5973286981) (lf 1035941170838618140) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755045) (lf 1135043453861691446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522861) (lf 1022413882771505178) (lf 3522861) (lf 3522861)))) (node (node (node (lf 581639) (lf 3424615) (lf 5682272791614206427148) (lf 581639)) (node (lf 25841409253391) (lf 139651802243150) (lf 101166881374256) (lf 25841409253391)) (node (lf 53331750412365) (lf 9150422825756193669166) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 1080976068271882316) (lf 17114734831) (lf 17114734831))) (node (node (lf 5436219409) (lf 9060433948) (lf 990876589946519566) (lf 5436219409)) (node (lf 9002857884217955877012) (lf 1117015860944044039) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 918833286070501428) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566517) (lf 1080987063388209236) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563942553) (lf 927840484519739397) (lf 8560136008302017871892) (lf 14563942553)) (node (lf 12685090993) (lf 98962086723612) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961569) (lf 963882476215304246) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703804) (lf 9298194966416557129828) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 55528894308389) (lf 963872580610506757) (lf 990893083426488346) (lf 55528894308389)) (node (lf 5302231115) (lf 1026938369496236060) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915945) (lf 8412643141396086767674) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 1022408385884373028) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384581) (lf 3482023) (lf 7231844329804901122060) (lf 1384581)) (node (lf 8781442908838841073806) (lf 131948912214021) (lf 14765457464) (lf 8781442908838841073806)) (node (lf 132506252353743) (lf 95663552102446) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510795824) (lf 1144052857508429900) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 138547525812252) (lf 103363622961166) (lf 10403094675)) (node (lf 94300641405253634983526424) (lf 139653278367751) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882073) (lf 98962086985780) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 139654620708948) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 1080962875541815348) (lf 6789095455934860443670) (lf 18143888236565)) (node (lf 55530505183301) (lf 126450682740764) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 117653516222518) (lf 1859747) (lf 1859747)) (node (lf 3260681) (lf 1022399588180606988) (lf 3260681) (lf 3260681))) (node (node (lf 1035923583082487942) (lf 1116994970222804997) (lf 127553684439066) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 1117015860944044060) (lf 44535388872717) (lf 44535388872717)) (node (lf 892971) (lf 8412679170193105797178) (lf 892971) (lf 892971)) (node (lf 3178821) (lf 936845486160740400) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11476787339) (lf 3391869) (lf 7674674273965792755724) (lf 11476787339)) (node (lf 3691405331) (lf 1035945570965700694) (lf 8560226106682844512324) (lf 3691405331)) (node (lf 1728595) (lf 1144037462332145710) (lf 1728595) (lf 1728595)) (node (lf 958547) (lf 139651801890894) (lf 958547) (lf 958547))) (node (node (lf 99516071190675) (lf 927837189676056622) (lf 82473304375316) (lf 99516071190675)) (node (lf 11585104749883086422042) (lf 139654083772423) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930329) (lf 1080962874132348980) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643491687329514818043960) (lf 9298239994716249522262) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214813711) (lf 113254932594693) (lf 90170020102166) (lf 2214813711)) (node (lf 98531217821735768226848774) (lf 927853678659469340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 131948912263222) (lf 1892455) (lf 1892455)) (node (lf 3375389) (lf 1022408384810631188) (lf 3375389) (lf 3375389))) (node (node (lf 11879653541) (lf 1008918473160097797) (lf 118757993938976) (lf 11879653541)) (node (lf 130306155323533) (lf 139654620708892) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 1144037463137452090) (lf 1958059) (lf 1958059)) (node (lf 3342673) (lf 16845865020) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 16845946950) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 1117004865827602437) (lf 7674638258362913259556) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 810743596478529582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 1144040761672384570) (lf 1663147) (lf 1663147))) (node (node (lf 1946296333) (lf 3539325) (lf 990895281510252556) (lf 1946296333)) (node (lf 12550824099) (lf 1117010363385823237) (lf 990906280519008326) (lf 12550824099)) (node (lf 6107619411) (lf 1144046258425298990) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 1144037464479629390) (lf 811091) (lf 811091))) (node (node (lf 98966248267908) (lf 963865983540641797) (lf 7969687075554907602964) (lf 98966248267908)) (node (lf 1548349) (lf 139654620708871) (lf 1548349) (lf 1548349)) (node (lf 9150593986187843141784) (lf 9150593965840568942644) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136905641238713) (lf 1026943867054456922) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812127759) (lf 8926216246) (lf 96767089967126) (lf 1812127759)) (node (lf 7896134315035445444742) (lf 1026932871938015260) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 1117015860944044086) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211553) (lf 1022401787874983958) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106501) (lf 3440993) (lf 5682263784414951669772) (lf 106501)) (node (lf 4094042125) (lf 1035941172919189582) (lf 96768163708966) (lf 4094042125)) (node (lf 131405666967751) (lf 1116988373153005614) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484325) (lf 1026932871938080844) (lf 16980484325) (lf 16980484325))) (node (node (lf 927837190347636870) (lf 112155286536197) (lf 81373390077966) (lf 927837190347636870)) (node (lf 103915996995749) (lf 136348368306266) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 837768492375031860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 1135024762163740756) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 1135002772669693998) (lf 6936723450620822208532) (lf 3825475609)) (node (lf 1532079) (lf 1035923578652311580) (lf 1532079) (lf 1532079)) (node (lf 6107619407) (lf 102260219002934) (lf 6107619407) (lf 6107619407)) (node (lf 2072701) (lf 139654889177178) (lf 2072701) (lf 2072701))) (node (node (lf 2886000675) (lf 17046093831) (lf 6936696432321592819738) (lf 2886000675)) (node (lf 13490512069) (lf 117653516222492) (lf 13490512069) (lf 13490512069)) (node (lf 66527500738633) (lf 7896125300132025040954) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522863) (lf 972862188551864346) (lf 3522863) (lf 3522863)))) (node (node (node (lf 204807) (lf 3359083) (lf 5903651734897633214476) (lf 204807)) (node (lf 11142328842320922066958) (lf 6040485893) (lf 8560172052492199690288) (lf 11142328842320922066958)) (node (lf 62127843418129) (lf 918829987535618094) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 8855446073854818779212) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715085) (lf 126450682527749) (lf 990879888481452046) (lf 10805715085)) (node (lf 11437512781245968695334) (lf 1080989262411497477) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116066455) (lf 9298077846437966217268) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 1080989262411497556) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437539397651) (lf 963869282075574277) (lf 8560172037099036901396) (lf 32437539397651)) (node (lf 1597507) (lf 1116991671687872540) (lf 1597507) (lf 1597507)) (node (lf 123709823844512) (lf 139651667558454) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162371) (lf 1144050660095754340) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 102263641817146) (lf 8560136011600552755226) (lf 8412526037914533249156)) (node (lf 6107521035) (lf 139652338728988) (lf 6107521035) (lf 6107521035)) (node (lf 136904835899561) (lf 1144027567532654650) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227961) (lf 15235055652) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1384601) (lf 3506547) (lf 6936714439023520940044) (lf 1384601)) (node (lf 62125695688721) (lf 136347495596039) (lf 108864268189756) (lf 62125695688721)) (node (lf 132506252353741) (lf 139649654358062) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 1080977167783460942) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161207443) (lf 810743593928343557) (lf 990900779202691086) (lf 14161207443)) (node (lf 16711622837) (lf 1135033558256893957) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 139650057011252) (lf 66526963769417) (lf 66526963769417)) (node (lf 17114783975) (lf 1080981565830021206) (lf 17114783975) (lf 17114783975))) (node (node (lf 33537051025421) (lf 1135006070465789957) (lf 990876590483390486) (lf 33537051025421)) (node (lf 97926681115943860034904068) (lf 918836583665713180) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598382910851810972958756) (lf 138546787287094) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260685) (lf 138003474382860) (lf 3260685) (lf 3260685))) (node (node (lf 3825541159) (lf 1135009369739460666) (lf 7674638256163890004000) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 1117018059967332380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 1008908577555562554) (lf 811051) (lf 811051)) (node (lf 3162439) (lf 1022420481854636088) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 14496325720) (lf 1597573)) (node (lf 3959808043) (lf 139651667558405) (lf 990893084097576996) (lf 3959808043)) (node (lf 8707854109071898083468) (lf 9150395804158429397038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389533805) (lf 1144050657277182010) (lf 8389533805) (lf 8389533805))) (node (node (lf 79174300680324) (lf 17046757381) (lf 8560172032700990390284) (lf 79174300680324)) (node (lf 31339638579237) (lf 1135024762768031830) (lf 14765572166) (lf 31339638579237)) (node (lf 14430134467) (lf 837768490630168628) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 1144040763014561870) (lf 2023669) (lf 2023669))) (node (node (lf 118207768879251) (lf 95666572050478) (lf 6125039689778361270292) (lf 118207768879251)) (node (lf 4094124061) (lf 139654889177095) (lf 4094124061) (lf 4094124061)) (node (lf 138553499295948) (lf 8855464075059188760628) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121531563521933496) (lf 139653009899610) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 125353386082358) (lf 103364159832086) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1135019264605519900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 1080989262411497526) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211559) (lf 1130500273559961622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3391845) (lf 6936642381429482881036) (lf 1155205)) (node (lf 11068532859376584917004) (lf 1080977169327194190) (lf 7674692302657953431590) (lf 11068532859376584917004)) (node (lf 936862535504150670) (lf 7600896323561772761134) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 963882476483821644) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473615) (lf 5637373957) (lf 7305586271203111387150) (lf 3288473615)) (node (lf 134702591025301) (lf 17046741082) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401671) (lf 8412553066105004310580) (lf 5973401671) (lf 5973401671)) (node (lf 2007157) (lf 126450683035732) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 98964972421172) (lf 990888684977258516) (lf 10805780631)) (node (lf 17047175342) (lf 139649654046748) (lf 17047175342) (lf 17047175342)) (node (lf 1843297) (lf 1026922976333217846) (lf 1843297) (lf 1843297)) (node (lf 1711436586065690684) (lf 1144040764222521440) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013838499) (lf 918836587625283642) (lf 87971265249306) (lf 12013838499)) (node (lf 14027399365) (lf 126450682986524) (lf 14027399365) (lf 14027399365)) (node (lf 108807751488355205353373736) (lf 8855355991966666555450) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375413) (lf 1022407286104293408) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1106053) (lf 3506539) (lf 6936669403027247153164) (lf 1106053)) (node (lf 11879702671) (lf 123154362794068) (lf 1044956071641022512) (lf 11879702671)) (node (lf 101553901283135817486237712) (lf 927837186387722286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1974385) (lf 9150611993433217990732) (lf 1974385) (lf 1974385))) (node (node (lf 14027071633) (lf 131950321729564) (lf 7674584203072756809742) (lf 14027071633)) (node (lf 31339772813353) (lf 1117018060839911524) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 8265069185507607035956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443547829) (lf 1080990361923141716) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127819) (lf 1008905279020367877) (lf 8560262109091584475156) (lf 6107127819)) (node (lf 13624713411) (lf 112155286749212) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1008919572671742006) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 9298276032309361573990) (lf 3482023) (lf 3482023))) (node (node (lf 56628003282983) (lf 1026922976333217797) (lf 108861986488346) (lf 56628003282983)) (node (lf 13893198019) (lf 131948912263196) (lf 13893198019) (lf 13893198019)) (node (lf 9150666052579048063144) (lf 1026922976333430842) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 1130512369261789222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 6936723446222775697420) (lf 1006739467)) (node (lf 16174686353) (lf 17046339591) (lf 118759872987196) (lf 16174686353)) (node (lf 132506252353681) (lf 1026916379263713326) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 9298122896727891165262) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 46731190542357) (lf 95661135872007) (lf 990910674807488526) (lf 46731190542357)) (node (lf 16711622809) (lf 139653412855910) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 8855401024664405458996) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66528440295513) (lf 8855446079352376918102) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 33537050976269) (lf 139650057412660) (lf 6936696430122569564182) (lf 33537050976269)) (node (lf 8412634141899923931268) (lf 102260621656092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1026938369496236086) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 1130494775464869902) (lf 3277077) (lf 3277077))) (node (node (lf 3825606697) (lf 927853682350473292) (lf 7969840204539308245024) (lf 3825606697)) (node (lf 112713566560397) (lf 1117019159478976540) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1116994970223067194) (lf 1941731) (lf 1941731)) (node (lf 3440973) (lf 16845832248) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 1859804) (lf 1597575)) (node (lf 12550758563) (lf 113258623828046) (lf 103365099356196) (lf 12550758563)) (node (lf 7449747535) (lf 927837185984872494) (lf 7449747535) (lf 7449747535)) (node (lf 7315693645) (lf 8265069198701746569292) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 98964972404764) (lf 118756651761676) (lf 1171471)) (node (lf 31339638464533) (lf 123151745499141) (lf 127557308317776) (lf 31339638464533)) (node (lf 48933972369429) (lf 963869282075590708) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 9298276019115222040654) (lf 2007219) (lf 2007219))) (node (node (lf 117657878806662) (lf 1035923580733145134) (lf 990879888884105236) (lf 117657878806662)) (node (lf 8389107765) (lf 837765192095219740) (lf 8389107765) (lf 8389107765)) (node (lf 16913244364) (lf 9298194940028278063156) (lf 16913244364) (lf 16913244364)) (node (lf 1121530463204868280) (lf 139653278367834) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528777233) (lf 131950455947318) (lf 114359276273686) (lf 53328528777233)) (node (lf 5973286983) (lf 113255738097692) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 139653412601910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 16845553686) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3539301) (lf 990873291277369356) (lf 122887)) (node (lf 1433647) (lf 1135020364721520718) (lf 118758396592166) (lf 1433647)) (node (lf 1071970524325265550) (lf 8264979110216524578862) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449927727) (lf 1008918473160212556) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 117656804573212) (lf 6051225688587089690638) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 1026943869269082208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 7600977391653600460852) (lf 5839052823) (lf 5839052823)) (node (lf 8121131061) (lf 17046388820) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393365) (lf 837768495797583924) (lf 990893083023835156) (lf 12416393365)) (node (lf 1515697) (lf 927840484519739420) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 139650459451446) (lf 53332287299617) (lf 53332287299617)) (node (lf 139104664395965) (lf 1144050659827318880) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351717) (lf 102260219002885) (lf 91269800181786) (lf 1351717)) (node (lf 15638077641) (lf 17046339612) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404873) (lf 7896134307331279798330) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506485) (lf 10738229280) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1646727) (lf 3408241) (lf 84671790792716) (lf 1646727)) (node (lf 11745452175) (lf 126450682986501) (lf 103366441533496) (lf 11745452175)) (node (lf 132505178595533) (lf 9298086850338686091310) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 1144040762880344140) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 136348502523932) (lf 96766553096206) (lf 1812111379)) (node (lf 66524279136281) (lf 1135032459483644004) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348821) (lf 9298086853637220974644) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 1135039055815114836) (lf 8121147479) (lf 8121147479))) (node (node (lf 12483518610) (lf 1026919677798285319) (lf 127553281785876) (lf 12483518610)) (node (lf 8338874188302428700867) (lf 6040240156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1117005965339246646) (lf 1876195) (lf 1876195)) (node (lf 3178761) (lf 1144050660901060720) (lf 3178761) (lf 3178761))) (node (node (lf 783718705347707014) (lf 1080966172666970117) (lf 118757591285786) (lf 783718705347707014)) (node (lf 44535388921925) (lf 1026943867054456860) (lf 44535388921925) (lf 44535388921925)) (node (lf 9150666052578913616040) (lf 139650459664442) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522875) (lf 16845684774) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476770955) (lf 3187075) (lf 8560081960708442816524) (lf 11476770955)) (node (lf 3959857203) (lf 117656804606038) (lf 7674737355146901635140) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 139649654407214) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 1035941170838716494) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 83418980732527781374738436) (lf 837765197262700590) (lf 5903633724897170210836) (lf 83418980732527781374738436)) (node (lf 11585104750433446281242) (lf 1135039056553410672) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 136903762043081) (lf 1008905279020679220) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164312) (lf 1144039664039788630) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478020865789331144716) (lf 102263507337270) (lf 87970996813846) (lf 10478020865789331144716)) (node (lf 1630279) (lf 1116994970222805020) (lf 1630279) (lf 1630279)) (node (lf 8707908163813707907236) (lf 139652338729014) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211543) (lf 16845488142) (lf 3211543) (lf 3211543))) (node (node (lf 11879653543) (lf 963882479503720524) (lf 108862389141536) (lf 11879653543)) (node (lf 114912724033677) (lf 1135039055815114780) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 8855446063959214129210) (lf 1958115) (lf 1958115)) (node (lf 3178833) (lf 12617277500) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335443) (lf 3473755) (lf 5682236762817187397644) (lf 1335443)) (node (lf 2885984269) (lf 113258758094926) (lf 118758262374436) (lf 2885984269)) (node (lf 5302181903) (lf 1008901980485500974) (lf 5302181903) (lf 5302181903)) (node (lf 893005) (lf 9150512914241415659596) (lf 893005) (lf 893005))) (node (node (lf 783705509597364358) (lf 9060139036) (lf 5682263785514463297550) (lf 783705509597364358)) (node (lf 93091568025198314593337364) (lf 126452897726554) (lf 15571058792) (lf 93091568025198314593337364)) (node (lf 12544308436063486623812) (lf 1116991671687888948) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 1008923970718318676) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 1116988374025961518) (lf 7305649324896429572116) (lf 5972893719)) (node (lf 16980091067) (lf 963865983540641820) (lf 16980091067) (lf 16980091067)) (node (lf 794715) (lf 1144050656874528820) (lf 794715) (lf 794715)) (node (lf 1007675) (lf 1135039055815114842) (lf 1007675) (lf 1007675))) (node (node (lf 123156108083344) (lf 138547391594550) (lf 6051252716781923729434) (lf 123156108083344)) (node (lf 7047028805) (lf 1080977167783411740) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 139654620708918) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359023) (lf 828747000475746330) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1171591) (lf 3457383) (lf 5903633720499123699724) (lf 1171591)) (node (lf 11142049619144025096206) (lf 139651801792519) (lf 8560136023695180660784) (lf 11142049619144025096206)) (node (lf 62127843434573) (lf 9297996778346138517550) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 1117004865827717196) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 123151744991237) (lf 84671925010446) (lf 9731956877)) (node (lf 9002857885867424645268) (lf 1135030260326170720) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415303) (lf 8265060178308352278580) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 1117015860944044116) (lf 7852564565) (lf 7852564565))) (node (node (lf 14564139161) (lf 927840488210939956) (lf 103364025614356) (lf 14564139161)) (node (lf 12685090977) (lf 1008905279020367900) (lf 12685090977) (lf 12685090977)) (node (lf 123709890896033) (lf 112156226453558) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054572732) (lf 1144040764490956900) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6778429477) (lf 963872583764852794) (lf 101165404979226) (lf 6778429477)) (node (lf 6107537483) (lf 1035945568885194780) (lf 6107537483) (lf 6107537483)) (node (lf 136905372803301) (lf 8486430117691059191866) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473719) (lf 1022413883442593828) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646725) (lf 3359091) (lf 7969714092754625363980) (lf 1646725)) (node (lf 1450033) (lf 131950321729620) (lf 127555697705016) (lf 1450033)) (node (lf 123709085573265) (lf 1008901980485746734) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312604388730732592) (lf 963883575726997582) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 17045880837) (lf 7305793436785970806798) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 139653278654564) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332287332425) (lf 1008905279020630068) (lf 53332287332425) (lf 53332287332425)) (node (lf 7986667575) (lf 139654889177172) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236557) (lf 1080962875676033076) (lf 6936669408524805292054) (lf 18143888236557)) (node (lf 55531042054213) (lf 131948911968284) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 6040485942) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1022401787203895308) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583015338118) (lf 1116994971095728186) (lf 6125057710773940551712) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 1135030259721961500) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909411) (lf 8486466146488078221370) (lf 909411) (lf 909411)) (node (lf 3195205) (lf 936845487771353136) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13624270987) (lf 3416479) (lf 990893082486964236) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 1035945571099918422) (lf 114362363281476) (lf 92484965266054652776169490)) (node (lf 5839167571) (lf 9150611976940543574062) (lf 5839167571) (lf 5839167571)) (node (lf 958515) (lf 8486511193479468286030) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 927837189810274350) (lf 5903651739295679725588) (lf 810731505810817156)) (node (lf 12685107379) (lf 1135043453861691397) (lf 12685107379) (lf 12685107379)) (node (lf 1117015867454570696) (lf 1116991671688183860) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 13872496543862660726840) (lf 1144046261109653590) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 270363) (lf 113258623778870) (lf 6494001593950499291158) (lf 270363)) (node (lf 127008023060679) (lf 112155823800348) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 136347495645238) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440925) (lf 1022418280415428628) (lf 3440925) (lf 3440925))) (node (node (lf 12416524453) (lf 1026932871938015237) (lf 14765260832) (lf 12416524453)) (node (lf 121509793800333) (lf 139654889177116) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 8855464078357723643962) (lf 1859787) (lf 1859787)) (node (lf 3162451) (lf 1044942873944719428) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 1138821) (lf 3539285) (lf 13959454800) (lf 1138821)) (node (lf 1400875) (lf 1117004866700378188) (lf 990888686051000356) (lf 1400875)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 9298239979323086733370) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5167521805) (lf 3383707) (lf 8560136003903971360780) (lf 5167521805)) (node (lf 12550824083) (lf 1117010364258517078) (lf 8560226107782356140102) (lf 12550824083)) (node (lf 6107586627) (lf 9298276001523035996206) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 9150611994532729618510) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 963865986695086126) (lf 990876590349172756) (lf 1237015)) (node (lf 4094124085) (lf 139654620831864) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454455960) (lf 9298167918430513791028) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 136905641107641) (lf 1080987063388209242) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 221207) (lf 9060433974) (lf 6936804516513626652694) (lf 221207)) (node (lf 8486430125394151096454) (lf 1035940071326973980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 1135030259721961526) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244321) (lf 1022405086409916438) (lf 3244321) (lf 3244321)))) (node (node (node (lf 172037) (lf 3490145) (lf 5903624713299868942348) (lf 172037)) (node (lf 4093943821) (lf 1035941173053407310) (lf 6936804525309719674918) (lf 4093943821)) (node (lf 114912858267791) (lf 1135002771930923054) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676941) (lf 1035940071327039564) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 112159112134684) (lf 5903633721598635327502) (lf 1187857)) (node (lf 103916265447589) (lf 138546787336197) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308436063486509076) (lf 7896044232040197341236) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 139652338729044) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 139649654046725) (lf 7305658332095684329492) (lf 5972959257)) (node (lf 2089147) (lf 1080959575597105180) (lf 2089147) (lf 2089147)) (node (lf 745559) (lf 963872580610506806) (lf 745559) (lf 745559)) (node (lf 1711436586065756268) (lf 1144039664710877280) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 87650737709102135901454371) (lf 17046757430) (lf 7969714100451206758426) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 6040485916) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738601) (lf 918836584605384762) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309873) (lf 120956614631450) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598023) (lf 3391851) (lf 6125012663782550487052) (lf 598023)) (node (lf 11879702699) (lf 8926216276) (lf 107763951239216) (lf 11879702699)) (node (lf 62128917192777) (lf 8265060175009817395246) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 9150593979034708475980) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456909) (lf 126452763508764) (lf 87970459942926) (lf 11879456909)) (node (lf 11437512781245968695318) (lf 1080989263820882020) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108004270019068102) (lf 1144026467618357300) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712114357) (lf 1117018059967332436) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437539397643) (lf 963869285229969460) (lf 107762072190996) (lf 32437539397643)) (node (lf 4765294659) (lf 1135006070465789980) (lf 4765294659) (lf 4765294659)) (node (lf 123709823778976) (lf 113255335444534) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260675) (lf 1144052859119042660) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682161262724) (lf 1008908577555300357) (lf 103364428267546) (lf 1026919682161262724)) (node (lf 13893214411) (lf 123151745499164) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 963872580610719802) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277113) (lf 16845668388) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646745) (lf 3252619) (lf 7674584201973245181964) (lf 1646745)) (node (lf 11216124826914795094032) (lf 138547391594580) (lf 7969930291925018607676) (lf 11216124826914795094032)) (node (lf 123709085556881) (lf 8855401021365870575662) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 1135020364117213262) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1220629) (lf 810743599364210734) (lf 108861181181966) (lf 1220629)) (node (lf 136901614280873) (lf 1135033558861054054) (lf 136901614280873) (lf 136901614280873)) (node (lf 103971162662587912732344344) (lf 963869282344288308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 1117010363385856086) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888187405) (lf 1135006071070359604) (lf 8559982887014198624278) (lf 18143888187405)) (node (lf 125907840311491) (lf 927843783054671900) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 17046339638) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178773) (lf 16845471756) (lf 3178773) (lf 3178773))) (node (node (lf 3288670245) (lf 139650459451397) (lf 96767761055776) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 1135032458745249820) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 1026922976333479994) (lf 614443) (lf 614443)) (node (lf 3211591) (lf 1130512370469748792) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 15235481688) (lf 1138823)) (node (lf 3959775267) (lf 139651668025420) (lf 101166076067876) (lf 3959775267)) (node (lf 1695823) (lf 9297969756748374245422) (lf 1695823) (lf 1695823)) (node (lf 7584194637) (lf 1144052856300470330) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 95666437472284) (lf 990900779068473356) (lf 918813498284261508)) (node (lf 31339638579221) (lf 139652338728965) (lf 127556637229126) (lf 31339638579221)) (node (lf 14430134419) (lf 918833285130797108) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 9150666037728258162766) (lf 2056437) (lf 2056437))) (node (node (lf 83573018345606) (lf 1008901982968873006) (lf 6789122476433113088020) (lf 83573018345606)) (node (lf 8389107771) (lf 139654889267324) (lf 8389107771) (lf 8389107771)) (node (lf 15034196172) (lf 9298185932829023305780) (lf 15034196172) (lf 15034196172)) (node (lf 1121531563521802424) (lf 1035953265466703962) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214830105) (lf 126452763508790) (lf 990900779739562006) (lf 2214830105)) (node (lf 1646665) (lf 139651667558428) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 1117018059967332406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260711) (lf 1022420479572934678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1220741) (lf 3424613) (lf 7231790286609372577804) (lf 1220741)) (node (lf 11068532865974057385996) (lf 1117005965339246597) (lf 990895283255083046) (lf 11068532865974057385996)) (node (lf 8781587041621250719886) (lf 837765193840148526) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7584211023) (lf 9150548943038434689100) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 8926167068) (lf 990874390923231246) (lf 5435957263)) (node (lf 103915996881045) (lf 17046388743) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401623) (lf 8855274923874838855732) (lf 5973401623) (lf 5973401623)) (node (lf 8389599349) (lf 131948912263252) (lf 8389599349) (lf 8389599349))) (node (node (lf 12416393367) (lf 98965106638900) (lf 8560081965106489327636) (lf 12416393367)) (node (lf 1548473) (lf 98959670804508) (lf 1548473) (lf 1548473)) (node (lf 6510288977) (lf 1080966172666970166) (lf 6510288977) (lf 6510288977)) (node (lf 14020088513050675347516) (lf 9298240000213807661152) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11476983971) (lf 927843783054671877) (lf 6936714446720102334490) (lf 11476983971)) (node (lf 14564270277) (lf 131948912214044) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404901) (lf 9150503897146556252218) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391797) (lf 1022408385615937568) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1187975) (lf 3539307) (lf 7969687071156861091852) (lf 1187975)) (node (lf 16040468655) (lf 125351037140997) (lf 14765391920) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 8486430111093989425198) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 1144039663368699980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 131950455947292) (lf 90169483231246) (lf 14027202705)) (node (lf 31339772813337) (lf 1117018059967332359) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270018969750) (lf 8412643138097551884340) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1135043461982748852) (lf 1135033558256894036) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6107389979) (lf 1008905281503756340) (lf 118757188632596) (lf 6107389979)) (node (lf 14161584323) (lf 113254932594716) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1026933971449659446) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 1144050660229972070) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 1026922978548154426) (lf 990906277566218266) (lf 56628540203047)) (node (lf 13893197963) (lf 136347495645212) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1080966172667183162) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 1022435873809694758) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 7674593209172499939340) (lf 1812045835)) (node (lf 1080961229026295952) (lf 17046757460) (lf 1044956072446328892) (lf 1080961229026295952)) (node (lf 8855446076609906966728) (lf 1080959575597465646) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 1144031966921408590) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46732801155093) (lf 95666571755566) (lf 118756785979406) (lf 46732801155093)) (node (lf 1116994424494424216) (lf 139653412601863) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 123709622509769) (lf 9150548929844295155764) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 9150593984532266614870) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10477894764999764770828) (lf 139650056749063) (lf 7969714098252183502870) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 1008908577555300380) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 1080981565829988406) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 1022420479036063758) (lf 3293461) (lf 3293461))) (node (node (lf 7046832169) (lf 112155823800325) (lf 990895282852429856) (lf 7046832169)) (node (lf 121509793849485) (lf 1135033558256893980) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 1135009369000984634) (lf 2056429) (lf 2056429)) (node (lf 3457357) (lf 1022425979681292348) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 2056412) (lf 1204363)) (node (lf 12550758539) (lf 963883578881130574) (lf 7674728330355460833316) (lf 12550758539)) (node (lf 5436465167) (lf 95663149203502) (lf 5436465167) (lf 5436465167)) (node (lf 893029) (lf 8412643151291691417676) (lf 893029) (lf 893029))) (node (node (lf 5301985295) (lf 98959536390151) (lf 1044956069225103372) (lf 5301985295)) (node (lf 33538661720085) (lf 125351037190149) (lf 1044956074325377112) (lf 33538661720085)) (node (lf 46734814781461) (lf 98962086740020) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 1144050658619359310) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1080959575597105157) (lf 87970862596116) (lf 1253401)) (node (lf 68723570810909) (lf 918829986595848220) (lf 68723570810909) (lf 68723570810909)) (node (lf 138553499295948) (lf 1144040761269731380) (lf 138553499295948) (lf 138553499295948)) (node (lf 2056315) (lf 1135033558256894042) (lf 2056315) (lf 2056315))) (node (node (lf 10625756950164750401552) (lf 136348368306230) (lf 118757322850326) (lf 10625756950164750401552)) (node (lf 7047028807) (lf 1008919572671741980) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 1135039055815114806) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 1022407285701640218) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3359079) (lf 8559955859918876213260) (lf 188423)) (node (lf 26941189349415) (lf 1135020364855738446) (lf 14765309990) (lf 26941189349415)) (node (lf 1712209) (lf 8412553062806469427246) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 1026932871938129996) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288604689) (lf 6040027141) (lf 6493947546356924235790) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 1026943867054456839) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 918833285667848244) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566565) (lf 1026943867054456916) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877013) (lf 918833285130780677) (lf 101165002326036) (lf 14563877013)) (node (lf 1515681) (lf 98961684070428) (lf 1515681) (lf 1515681)) (node (lf 1585320401054597152) (lf 927853678659469366) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 139104127525053) (lf 1144052858850607200) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3557105701) (lf 102263507550266) (lf 96767358402586) (lf 3557105701)) (node (lf 15638143177) (lf 117653784674332) (lf 15638143177) (lf 15638143177)) (node (lf 132506789404841) (lf 927843783860142138) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522869) (lf 15235022880) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3441009) (lf 6789122472035066576908) (lf 1187973)) (node (lf 11745419407) (lf 126452763508820) (lf 118759604551736) (lf 11745419407)) (node (lf 114912858316945) (lf 1144027566727348270) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992432) (lf 1144046260438564940) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422773267) (lf 138546786828293) (lf 6936804512115580141582) (lf 3422773267)) (node (lf 66524279119913) (lf 139653278367749) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882133) (lf 1144027567130001460) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 139654083772500) (lf 8121147447) (lf 8121147447))) (node (node (lf 12483518602) (lf 1035926877187244037) (lf 5903651740395191353366) (lf 12483518602)) (node (lf 1613893) (lf 123151745204252) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 1135020364117164086) (lf 1892579) (lf 1892579)) (node (lf 3211529) (lf 1144052859924349040) (lf 3211529) (lf 3211529))) (node (node (lf 8486285992611741450374) (lf 1080966174076698682) (lf 1044956070164627482) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 1035951066443415580) (lf 44535388921869) (lf 44535388921869)) (node (lf 893027) (lf 963872580879171642) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 1022420481317765168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3219847) (lf 96766418878476) (lf 13624254603)) (node (lf 3959873587) (lf 1026938369496236037) (lf 990900782826569796) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 8855446057362144362542) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 1080977167783510094) (lf 974965) (lf 974965))) (node (node (lf 83418980840614172431630340) (lf 918829990421299246) (lf 7305586274501646270484) (lf 83418980840614172431630340)) (node (lf 11585104750433446215706) (lf 139654083772421) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136903762043033) (lf 1026919677798596660) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466164280) (lf 1144040763551432790) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478020867438799912972) (lf 102263641554998) (lf 6125057705276382412822) (lf 10478020867438799912972)) (node (lf 56630687948871) (lf 1135009369000722460) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003056068993060733092) (lf 123151745499190) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227927) (lf 675621314609987604) (lf 3227927) (lf 3227927))) (node (node (lf 12416524455) (lf 112156226453509) (lf 990906277968871456) (lf 12416524455)) (node (lf 130306960662733) (lf 139654083772444) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 9150593969139103825978) (lf 2056431) (lf 2056431)) (node (lf 3211601) (lf 15235252284) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597587) (lf 3490139) (lf 5903597691702104670220) (lf 1597587)) (node (lf 4093992973) (lf 1008919575154917454) (lf 1044956070835716132) (lf 4093992973)) (node (lf 100949364581849158054887438) (lf 1026916379263418414) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175177957) (lf 1144027568740614220) (lf 16175177957) (lf 16175177957))) (node (node (lf 927820697673220230) (lf 102258473926661) (lf 5903624714399380570126) (lf 927820697673220230)) (node (lf 93091568007182266614972436) (lf 131948912263173) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12544182333624451366932) (lf 139650056765492) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056419) (lf 1035945568885194836) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 1116988374160179246) (lf 7969732111551181389844) (lf 2214797333)) (node (lf 139100906021045) (lf 95663551791132) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510272591) (lf 1144052855897817140) (lf 6510272591) (lf 6510272591)) (node (lf 2072827) (lf 139654083772506) (lf 2072827) (lf 2072827))) (node (node (lf 1335331) (lf 138547525812278) (lf 6125039693076896153626) (lf 1335331)) (node (lf 5973352521) (lf 1117005965339246620) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642343) (lf 139654889177142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 1022418280818081818) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1237127) (lf 3539303) (lf 7969669056758351577100) (lf 1237127)) (node (lf 11142328842871013457958) (lf 139651802259534) (lf 103365904662576) (lf 11142328842871013457958)) (node (lf 44535523155985) (lf 1144016571610906670) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 139651667673164) (lf 16175194287) (lf 16175194287))) (node (node (lf 10805715087) (lf 123154228576284) (lf 6125039686479826386958) (lf 10805715087)) (node (lf 31339772796967) (lf 139653010202720) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 8412634130898297126964) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 1135030259721961556) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 98961684070405) (lf 7305793440084505690132) (lf 1269787)) (node (lf 12685025441) (lf 1026919677798285340) (lf 12685025441) (lf 12685025441)) (node (lf 123709622460577) (lf 1008918473160097846) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548160517701820) (lf 9298240002412830916708) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229469349) (lf 963872580610506759) (lf 7305757414586021543962) (lf 125906229469349)) (node (lf 6107553867) (lf 1080981565829988380) (lf 6107553867) (lf 6107553867)) (node (lf 132506789388489) (lf 8855364999165921312826) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522871) (lf 1022418281489170468) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3391859) (lf 990879888347234316) (lf 1253521)) (node (lf 3288719377) (lf 131950455947348) (lf 8560172059089269456956) (lf 3288719377)) (node (lf 132505178595473) (lf 1026916379263664174) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074417) (lf 113255738146894) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 17046741020) (lf 7674728318260832927758) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 1080990363332509798) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1026919677798547508) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114800375) (lf 1008923970718351446) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537319477275) (lf 1116991671687872517) (lf 7305604289999667413014) (lf 33537319477275)) (node (lf 55531042086981) (lf 136347495350300) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 123151745450038) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326217) (lf 1022405085738827788) (lf 3326217) (lf 3326217))) (node (node (lf 1384489) (lf 1116994971229945914) (lf 6936714450018637217824) (lf 1384489)) (node (lf 12248998395249496195084) (lf 139653009899548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909387) (lf 8855401027962940342330) (lf 909387) (lf 909387)) (node (lf 3227973) (lf 15235153968) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13624369291) (lf 3441021) (lf 101164465455116) (lf 13624369291)) (node (lf 12550840499) (lf 1080981565829988357) (lf 8560262135479863541828) (lf 12550840499)) (node (lf 6107603027) (lf 9298185929530488422446) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 8855446074954330406990) (lf 974947) (lf 974947))) (node (node (lf 83572884127876) (lf 95663149137925) (lf 6493947549655459119124) (lf 83572884127876)) (node (lf 12685107355) (lf 1135043454465704056) (lf 12685107355) (lf 12685107355)) (node (lf 1008925627905540248) (lf 139650057060404) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496542763149099064) (lf 9298276023513268551766) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 2214780943) (lf 5637586949) (lf 7305658333195195957270) (lf 2214780943)) (node (lf 118211393151171) (lf 963882476215304220) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 138546787336246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473693) (lf 846758100450377748) (lf 3473693) (lf 3473693))) (node (node (lf 15637749925) (lf 1035940073407561804) (lf 127554087092256) (lf 15637749925)) (node (lf 130305886822541) (lf 810743594062610478) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859755) (lf 9150611983537613340730) (lf 1859755) (lf 1859755)) (node (lf 3375445) (lf 13154345028) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p34842 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12d47c548ef808217dc301803d04b63f644778fe69f171c845494f6d808200f401f8f6d1f163f3425a841d14314db69ad845526da17dc01e86030082096c01f8fed1fc23e547ba8fd511df0b0c11c88eea6db01ac27b93638e424d8c9b5d36b0a32146c737536b9d0a149477853638e423c34390851f9dd6147c73d4fc3a03616cc2e48add0bee4dac3388fc30d2e1a3c38785f70c061c8458786a10c024db49b1825b03b2008400e937d070e4dfc9c0c131021d4d8e34b868f0e1e4de49b1536d8d2e1a3c3878721161e4de4645938126c7030c03584f726c64db29c0c721161e076c7ea8f7504723f829bfc4d126d94df622f806b09ee4dee1c48434a6f313ec9bbc46d00d53f0e80d85c915aa0b942ae81c926f23f0c9bb53798e42347a7e1c307037a0cbc7e153778e4632c40de8fc6a6eb21bc3dd53738d7e218643788610d151ebe43e87aea6e3219c407536d8e423c9474c85251e054dae56e936b0d2e1a3c9b6870ea6df4d2c3e8536d8e422c3c1769356a6d7406c33485c90e424dac79b87211e4a18042fb851b0a323a64781842b086213dc06092e8a6d72b7480d85c90e422c3c79286690c0217dc27d84f100d63c0c06084310a4a3a623b0c8770ec14da609d80cb819601aa80dcad515ba17dc336866b26d200c4019901b1f8e157c8005369819e1a3c34b870d04024da4390869f0bee01ac97680430b222bc480d8fd50afa401256acadd0d3e1a5c2fb868f26d62b542de866d0cd615c438685730402033c019806b0026080417281c095bb1a5c2fb868f0b8e19ac1d9870a95ab2b5456e872326de3fec172936d062a32b29b6c30b26d94dbe3908f46a6cf03340354ad5a6d62b7434b868f0e1a17242e38ffb26ce0c1c56a53678bee1c8c4e889cf26ce4dbc0354ad58d4617dc347936d056e00bc1878ad500d64d5c9b7c671019a0d0a9b6c30f1a1d4dae56e86a30d2e1c8c34793690b7a3fec176870f1fda04dc15b8f830526343c1878caca6d31a5c347870b027a1c329b1c45526b7143480b4add8d2e1a3c9b1870f15ba13ec288901695bb1c849ad868f0d2e4d8c38685c90b8e4d7478a8add15b21c3c2fb936926ae3c9c338845f0a363a229b4c72115ba2b642fb84fb26ba4d5c236867095731ffc2504ab5956a2ae4035536793a2273c9ab5365a55e1ee29b1c2e50e460c8a3adc04b0eb620429afd35f0eb14d86407935f90ce1fe29aecad915ba01aa9adc6970bee1a3c2de866d06761c329acc0c300d5055e09e806a82ab055c00b8154a6af09b4135806aa6ab082c18782f68fab1f543ec8820901321bc4045353827a08049a8c0cf00d54b6e38e814925b54d3e3ec87d4a69b1ef49a5c85b10794d2638e827705e54d1e23a8878a0070ddc801534586ee15fa9a1c07902a51cee310873aa587187404492c2a68302241af83e4a67f1154217533d878e100a99dc3b100d54ce63ad804a8f8b1e1c43387c48f93208c3e453378b1217423a9c7530f214cd6311866aa66718fc338484b909617a2998c63b0e8521ee37387428e931d2443d532f887a196a40bc887102d4c0603180670339209e31e866a8e9f1d3c413450180964c0416f44fd81c20452267c4fd00ce1402264c4cf0d361322996c3cf079a008a2c2c54f0b094cae2ab864307061ba42ca47318d721cc2994c1f903e615ca422c753108a17a2423c5e9047e211c43e879ea64f1cbc2f48879110e211240fc74f103d206643e8818a64b0f2c1e48022a647007c0a953218b32160298fc5590ab6008a3f7c85b0fdd4c7628586290e7d4c6e308843d077602241f153198d6e1ca298bc657262b21ec43e8854a627184498686570f9b1e7444388528f4b155436486250ae51d36130865a8837153c3e687d10e921d343cf8839109609142c2841b0bd11d463a887a4a6231604987c7a1107721bc41d530d8412098411f52a5a54a17a2985c5e9103a216c4255309841a09dc17d5307902e221c43c530590b61e8a981c2dd00964c063e3875b90a21d6a97fc34b070d0af601881f303520712159c2b30d2a0af297ec04103ea092c0ea40df81be037435552fb805e1b1c08252f98d3a1aa426352f7805e04d403552eb8b120eac97552f58352070c0e086cd056d4bce0d481c2a5e3190c977c3c70c0d4bae02092eaa5db01040fb806a81fb036c07e52eb83b200841c452e980860eac03552e7a3fe194c8fc408d805a0232972c1f3008206a40ec52e384964b8602081f503b51f9643a87e4a5bf1d4c96ec8790e5d4b6e17c86890a114b660de83130e954b5e38f86250d921cea96ac2eb05da01aa969c3b500d54b46968872f10f21d4c3e5885d05e6179434552d18bae176c34582f3259f218443787cea59b0364081474b86be1af4044854d0ace20bc3a592cb8f2a1fb4964d2ad258f179c1f252c580be13fa426c7f10bd21d3c4264475910e1f2a237c46f00c611d2961c43b07760f8a956c61d25594a9e2a686bf0c2e4a9a960c6290a1d4afe13f82baa57b205c23f835f0ea61ffc24e52bb8aaa15c295cc313037a03c488c52b785ca0ada95ac3af0e154ace0a782fa8e7b1c7c39e52b18d76186c18a8728a55f21f43e652ad811208c2955c27505e54aa638f873aa54f06f42b352a590fa211a951c27705f14a861a583a50d8a0dba94fc71b029e0bda2e6c08902e5172e2e580690b99) (ReplayFast.packedGroup 6 0xc9c0aa53bd89b243ba3a2c74500094eee05d93b6a7733f3412253b787261a5a9dac09d00f601f430353b3809603cc3b48756a76343cc0bd91daa75f073c9d6c59f2471465e26c9196a2fb04240e7917ca4a3494492586f324750d4e1c4855906a61aaa9d5d03d21ea05848ab53a9891a123c01153a7a3e249a429a926ca74b498c2be922ea747030c21193a2884310841a8c351070d4e8e03e809ea74300f4020825aa73f1b142de870aa73b185c0de822a8e2b1c549cdc043099115c636292b50ae14e5e37184cb0d261c3a9bdc01b079e4dea38ac6e30992132c1a983868e271c4c3468714a71f152c484c4f912114c660ad816720a14b86098812f0e1d4b7e31e9177878e10c280dc4f709914006859901f02c2427a47ed1a922e20614862483d801e00440a9472f8c7a1154338404d806200bc47e804d064a1cbc182939b0f470b94159472f809a0ca447e80330d461e8c363880f04e22b6430d83290d6e20f4105872e8f971c6480d472f8e32237c3978879110e1f2c17c8f9182922ab241ec325065227a23d1c04d065223f401986a315b21c5c2cb83290d6e153430d871912da06f47c8404d91fa00cc351802f009a002c018805b22ee1e8c36382e5101e0acc138869d03aa0c1438691dd0b2e1c6430d900104160bcc3e587d1110e216c43c883d25be4c6448952dfa5be262c56192cf8a9e4b3a96fc71926314b3e31a86db2739400630d8719139e23cc4ba89d30a9a1adc0e786350db6160496f88368f4723f48bb939b0e3200cc351804d0016016c9cb81d523ba40044738953126625642a68613041a09dc17981cf0db618d43e8841b10b61e8c49e5001809a016c00588fd22ee4e6c9cb81d523ba1c6401986a30c36400448989cf15860824955854f039e1b6c31a87d10836216c51187a38f4620f431e823f271e1602800c8fd22ee4e6c9cb861b04e61aec38c900111e6082c967500191fa45dc9cd93970016186c35d804d00b6075438c92e1037a4774018900113a54e760e78580a2ff073c8bf539b861e0c5449947538ea61f2a9cbd177272d4e6634984bb0e1d4e5e496871900661a8c35d8975131623ac9558613203545de8bb86c704fe203a9cad30f047d45de01986a300b6002c02681d523ba45da9c9c54d10561eb42b1829b0b2e0b2c38652dd8d6e184c38c92dca7071adc30987298e321ca28bbc32700120164026810f000e015c04e805b00160754018892912da2b644d18aed062a06f40e79176a3bb155c9c15177a40245dc864833302fe47729c8d05922051eee084886f0f760b1a9c7c597271b09743365179a41645e41619200a7171ecc3cbc85b0f2d4e2690a913d052a49529c3c02d0066119420653858c7a116c219472b8e321caa955c20d255545fe084837722fd4e0e2d986e115a94dfe12e823ea6fb445c9bcd06302c246b29b6c1bd24294d8e31e845b0ce14d7e2d9935b8c7219b282cd31120b205848d2531182b6059c82652e1841a09d4967c2f320374b7c3e5500b89721aaa407c02f0062203a802c71d041a0bca47ec8fd06522c2a7f0c29b106320c442d87b291fb3f8402d804d11fa16cc00581d712462b9c018899d2003073c9014fed905e21bc3ca4fe78f5a0a6a7f0c8fd0b662b9c49186350b2e00cc3518ad30a9a00bc0188fe712ce1b1c17282b305722674182831b04e21b6c0e789e30b02082438e8fe09fcf00cc35181bd15a53f869b782f29fb317ec3384fcda60a1f427e1d2cf0d153e2e31a86db039e4c44121479d910e1e727b6c1bd1f813d9e019928295bb18f422d866a91fb23f434680cb26622c2a56ac6390b2123f658586df0c761c3419a866c91df1b8c278870a8e2f18fc134866c8d47155436285bd0ae1032e065901b0e2e1a8a407c2e505711c5e334802d00621c5a3acc85b10611c5e7f08fc704463d9a351c0cb005a00cc3908601080e283c0168033201640041ed8f668d3f219c3ac804a8d2f113c276d35f0095032e7b6868f0d2e2b7480d85c90bee23bc3388ad51f8623f406585b30b2e157438b86a30d3e180c32686eb20163ee405c84ed0e1209b403584f7026204dc7c180271f1640141c98fcd04d2072440792e103653f3635b86130a9a0ae415b81b5060a3e462b187291f1b20bc437887e9f173e0c01380b9071200841a59001073209a4407cf95006e3fb409281d71faa0b0c0f2930289db402c347869701963ee405c86eb0e1e40441cf81270a6a113c3fc8867101e13b427584a91f160e2400f834b200212647c1813501fd3e2e25690049ee304bc0354f6d881e406c47788fd0bee19c456e86970d1e09b49ab92d50e1e13dc27d936281974da4065870e8ee721d43b9490989f601aa065c139019523f62fb8601007a010c21788fd0e1224247b88f6c90bf21f442f868a9ee3402c80284131ee93db6350803f00861a5c2668a19202212c48024909807e3e5247ec03f0e42269c7ca88fd05863fb247ec0411fa923be80d8add11fa1a5c34788ef0e1e19a496a90111fc21a8434b86030bee00fc01e804100863e547ba8fd504b640142668239096224227b4c80d0ed321dc3b447878f0e065a477c8ef11fb11b4234935a91df1c2433485c90c0617dc9b684fb08b613c49bc92e9007e00f4020825b1eda23bc7c68f691f2208e420e88fc91df00f44778f8b1ee123be7b688ef1f17)) (q (ReplayFast.packedGroup 6 0x1d442f4549189e25202a47c453291b0f1ca1ec6432879522e31394898d9a4aeaa17c6c5285d521e30d8726a90b025c42d54838dc251e2a40c6e328f1506635d9418a8ff1b5c7aa547d8dbe51e2a37c27728dd51ee26b849ca8f31b1c172870ea8ef1b6c0e792cf269b4d3416254758a9e1b6c43052a38c6e4a8aa39c0970c6e0902769c6af0d723b4aa38c78910f151be1398caea56f1b1c95b546d890a11fc750546b84ee0bd2a34c1310225519ea338d190612381aa33c317062232baa32c1f703b5518e03080650339518602f8478a8bf050417a545d84fe0adaa2dc2ff02a95166096810ea8af1da43aa545580be141aa29c5d90e4d514613a82f8a89f082c17b544d8c96181aa25c47d09391136276844ca8931d2439354478c261adc393544580ea0232a21c13900d550be370942ea883220ca1fc78102e550f61c1842aa8771aaca1cc34f06d550de37294358c821d0aa19c6c110c150c6172870ca85f16c4a12c58f0b2617ac3229329284a0752a16c59709a61bd2a15c1ad038150a60788317094a1ca4a13c805110550960d48572a8471ca49a382f4a8430d7c24e83dd0fde200aa0fc14127a5507604b90d8a7db142c9f6541b83f207526a9cd7b283a506c6a9541d8a5235eaa0dc5271ade4f2c6cc5419862e1ca2a0bc6b927ad1f5e1b087d70095505631286c90e71504e3f08868a82347d425891748ae3170c2b843698c4e0da495d53ef8c4a4fbaa07c0790139503636193b5076e1c3aa05c74910d550260709407825e043aa02c45d0a91500e00f8386a803066c96a53ff840a173a9fec6b10b361bda9fdc1bd10f94fe603c80a48f4f47fc8fd86f323d5099e3ab87a704cd4fde2cd930d8c2a4c329fad3070e514fce1af9280a7e3042c3b98746a7df1b2495d53118dc6019427b871326221c3a9f6c6290e714fae03c809ea7d314ec38953e788a60f1c21553e58dbe1d0a9f1c4d30e254f8613a82fa8b9b06442e653df8ac24f7624e93db900a20ca9ecc50f0e714f5e30c8726a7a708349e953d5863a4b5a9e9c3110e524f469a382f6a79f030c05153cd8c524aa29e5c64710f54f26066819ca23f137c07881bd223d0a3e14784a0a78f025c87853bb83da4c0a9dbc1fb03914ed6361870ca733080c2e75393870e4dee00f810ea6ab038408753458d66137c37a53138992131c247810ea6231b142e7530d86be158297ac4d90de94b6e10682faa5a31b7c959c6470e854aae06080a2a5470824417442d8bf210b27c5c34b0711221e26b86f490fb1afc9c9441b8c6e106a43bc03b277521d601d93b690df1c64968486d807a4ed2433c00f26f521961de92da90c70984989485d80624bd22b8c5550ae1216e2a78f8a90b31b649a2474b8c3a1d2a428c71d2565213e34d9398909705a498848498e3a4aaa421c71d26a920de318930c8b07153c2c142f78e3a0bda2b0c54d0ac103ce01380f28aff153c2bf436180560d821b1c02b06c5022e012808a821700dc08540f7804e03da0e8c03903a103e601380f886cb00ac1b240f5804e03d2416c71d25450de601d837886f700ec1bd45818a9e16023c9c87d0f2520a643e882c8f13221c3c447e1910e20da002c85100091f7e42887e08f1f21443c7476590a21d923ecc8670fbd1dde43387768ed7219c3b541a78fb2069a3dfc7d90f7d1ede3ec87b68f371f643cd47838fb21e0a402c82910091fc641487f08f0320a43c0482f90b6212a411c85b10b12056437886c8f6321bc3d8480190de20023f1c86f105d1f5e3eb87e28ffb1f5c40a47fb8fae1fea3f4c7d70fd11f7641188428f4f208c3d3475d90ee1d723d5c8770fb9122e43a848a8e8b21d43a2478b90ea1e2a345c8650d151ea6431868a8f13217434545e9909e17a23afc8490bd1122e3fe848a84fb1eac13e475d8f5209f20d3c789034d012e3af804a8eaf1d7402547558eae012a3a3c755009500163a38004a64318b42a7932085e71c7417942fb8e3a0bea17ac71d05e90be638e82f88e4f1c64393472d8e321cb2284c71b0a11158e2a685628acb15342b245678a9a159a96cc61d25b10d4602183508843010c2105381807e4e02407c6c7101d2b562ab8ad4a5bf115496f472f8c461cba9c3c623270d032e38f80ca8e771c7c39d53318e424cc243dc72110f54f16063808ca653155499452ff80864bfa27ec03f09f94c7638f931ca5e707cc97952eb83f24baa07ec02f01f94f0e039808c83ab01040ea41d78082075a0ecc04103b1077602081dc8713010c1c4438d80860e321c3c043070d0e1602183848717010c1c547438e421d0a0edc04103b5070e01881c2812300b404841b38ab606ca1aac55906a9040e017810281ff00bc07f40a1807a0282052c03d014916562ab8594a59b00bc9664111807e044208ac03f0229044e01f8112814700f4051409d807a027204fc03d013d023e016808e812700b40494101805e0402087c03f021d041601781048ae715542b945778aaa15da2c9c5570b2516462ab85908b1f155c2c741c1806207020e4c0310391071601881c4838f00c40e3436d80660db21b5c03306d50dc6019837086df00cc1b7437380660dca181c72306054ac638c92b08aeb15542ba45798aaa15e23a0c71f0e811cfe38f873e8e731c7c39c53a3807a4e8a351c61f0d454a8601992a0a78308941109068a77f) (ReplayFast.packedGroup 6 0x16341c444c3898613143554a798072434401d90e71eea3dcc53c84c3098a1aaca9b81b1160a0764032810e960b00ec8738f731eea1314a9b90ef007243442c495bd286e43cc58286f3280e436253cc03921a200ec8738a790b1a3dcc7ba95c3aa6e045253cd0ef0072434401d90e71f16438cae192e525d6433c2bb90f30abe294c53c84d7159d570e97595c3025e1c4aae1c11125d6007438995c183ee0762adfc0d902560442adec5890b1a1c2aaddc1a9038156e60e282bd03fe1642a0dc5952836163aadbc57903fe4aea832d1af20ca058488c55598d625562adac0c7019e101aad9c0bf281d56c633386610c0d56beac88728ab5b19cc1a08712ab574b5403585c90e2556a608784c8a87b0f1c22a943cab4f18e42d9866aa947188418fc31f2945569643486f88ceb4d5c339c6750bd619caad1c62308ca19aa42cc54f10b15686361873aab3f04b4088559d8e4e502c37a559b8afe1bd41ba84d3098d56661c194b32aee13442ca938103f2565e00e81d4ab2b0dd421b842aab2704bc08955918fc221e2ac7c88110461952abbc3830dd2131a3c3c69f0f0d55c62d186f4aadf0c9c59652f18aae4bc29adc3570ac12c5eaab85628f5f555c37a47338f5e21aa110c2210d922c8c58d8733263a2c5c1af86150d862ca4abb854d0d962c44ab28b1f0e3611fc0de8567105655c43c4473384421b24591854d0d862ca43658b111636559418287332aee0c74ab78b150c2e082c0de958f10561e442b1822b0b2e168c2cd825d164e4d6c592558f8e3a55943c4847f163d56363d8881510c20a7424a86f8ab17205442b55898b5e18e4335422184422c9c58f8b2d2afa561e2938b1cab0b13cc2a4557d8c7621ea110c22116524fb458b95650c1e55f496b8b230b462c6c58f835f08fe0ef42b088330fe220141ee849d087a135c58c8b1d27962cb2abbc6d32aed560e4228790aafb08849f68b170c1e2c7c38d8b1b08fe0ef4abb956f16521b4cab2957d04160c7458a557d8a9e18b441787a8aadf0c8418e8b1104ea2c52110c22125522c7cab78b1d09e21b8cabdc32f0e1d55be292956eaaef55ec592556faade2c62110d577044155ce3ac881c84432c6c9f68b170c4a2c8c1af95730e6e182458f83bd08fe559495a82212afa2c440de856710661fc440283dd093a10dc269854906821c3a110d261248e088411285672afe0f92ac0c56107ba55fe3f88832aafb189431082e5276a50349cc957ba86e2cb295ac37307624ad2ab9d3ed0e721cf4304862506422c6c58b8b2306be559458881bd0ace20cc40295772ae6134c278944b163955e60ff81c8aae71c2cab983b106e555de36f8b2caaeb09cc3c455738e161c3c10281c9243155c61398b12aacb559459186bd16355596ab88b2b0c4a559458d55718d722c6aab7d2d1165955b616584d30e1d55ae190873caad3082c17955678c52527aab2c6c1293e2c4299ec4532679558e34e82b4aac31834396555f84fe4afc15a813501fd55764148854aab7168c2b195570ded55662d18560981b1abc35d8c0caaaf20a4435555586221cb2aa9c5990ac155463068726aa9f1aec1858728aa9b183435d8726aa9715f494e55498d721c9aaa3d2cf039e20fc3df82c8aa8b54fc9c055438b920134035554188de11e40618434aa7f038c07293a8aa7b033429f819ca7531c0c38086aa821b007400b810d275154ee06f9526aa730444a9bc0e501c61aaaa9ac071017a0232a99c01d28b154c624c952f81a603da206c5eb0bf2101a202c40d0be21012a96c40107de181aa95c285042a0c0aa94c0f305b21dbe3e4876eaa4f04cc07f5525825e07dc17752ef86de0dac31392ee8ad31e2c0e8823501390fce2b483f306d9548e2f9860508111eae3d583650aba0722a90c61f0ba1547e29c867088671b342bc442d885a10caa8ec5d300ca1412a8dc0cf08f1546602f8504aa2f032423b51778c8e45daa8ac5eb0bf21022a89c7090ba554460709380a62f183498b550f8d961d021fdc3eb07f6181aa86c12301a612c4085550b802a01aaa84d34b0f51541e2b6836eaa0b07cc0ea55038ada1752a80c0db01fd53fe039808ea9fb01c405e809ea62f4c5c39354fb83fa070a99dc033267553e61cf853501721a5aa7bc56d06e553d624886aaa4cf499c29991eca9e71e2443454f184ee21ba3eecf8d0ac116b63ab87dd0b5953be242847d1d6953b6a768d1d0d823b6aa76c6b30d6a3392a75d40b0e554ea69d484caa8531aeca1454e98d3a1aa42654241841a0902a73c61327a53e2e1d28f8aa9cb04dc08254e3827613fc031819ca9c302240bb4287850e0c0aa6fc4d501e2537623e84a0a9b7031404954d9825a044a865c1bd2195535e05f80a2a9ab01cc0a954d3817a024aa68c7b10539533e365831f04fe4aa42f98302a99b09cca65c0f10539532618c94c78d721caaa4bc615292d53161de83e4a98703c425254c1902e1deaa5fc6c30e1552f60708110858f09cc16354bb841251caa5cc1b506ae15e2a5bc05f01fd52d613a820b293552ce32186e90706163aa58c3b70ba952be0788bf6a95b06f435f8562a95709cc43054a98c261c9aa53c30b109152963628578a9471b2c95454a18da62182a4fc6cb06424aa2a4ec20d10a1526e0a782f8a93306f414d549786be159aa4ad32d0c0d524e04b83bb048a))) (q (q (ReplayFast.packedGroup 6 0x69ab43c3af0a050fce1da83f2884b0eac21255ed827657b2a81c1ff2a0557661d895d8ac1b07e4b0655e18a7e5782aacc60b2ab121663198858ab13187cac4568583f6070a984c71d26112c56ab78b1480e302f4038568382665402001c03500050df61d2837c88430e9c21040cb8bde032a97fc3a525fd4bce01892f2ac970a0cb2556818fa6207c2844f6982463da2b3fd34f110a1caab3ec6df266159ee2df8368acf358042c756778bb218242ed86171d6e186c3088ebf1d761b2439d949f060a0c747548cdd1b962ea413a814905f21f4c40f8509090a3a74abe8ec0aceb0c445d456738faa0be2b38c3f90ce159be1db850682af08040ab566d83f60702b35c3b50cd259a610185d48f73217c3dc82c4ac330dacb0c836eaccf0e7c05d8746accb032404956638766140a3a0c6290e8159869ab85d280e301c4a7e965f8c960272b2ec037023a1a7aa44c1c12912070ab2dc6c50ae559662f88430acaf13c426454f7876253daa85c46508da542c1b55655ac1e03fab29c0c72785594606483f929fd4b4e10192d2ac9f033c101866904dd59360668478884b161c2128386ac970a04011550583525412b24c63d078e591e3118606ac8b2adc14e56438c320ef41ee5367825a4d9a9b2c27705924d9417956418c460f1c96f824984920304436563f87760f72b1ec6c327d958eea0c827328e158e6349869b0e1d213e26486e3109e131ab1bc3a7070d58d6b1a8e6f0a523baab1ac52b0a4e39eab19c7210c921d0c34c8606aa33018ca8c56318c8e19243208c4eac5f153c3168844ac5b09fc18d92b6ac5716cc3895629861e2dbab13c8810eb2159ab12c5590aaa0dbaaa9c60b2aa54fae05f93eaac431104b105623818a4f0ab10c09721d54ce6046840490234ce440884eaac3f0dacb00834d0855587605c8786ac3701b4054808aac33189c2b9561780560e6499c561586f61fa402556138a76584609d8506abaf04ecaeb560f802e0232b06c58903b1582e1d8836eac130eac1c45607827a1c241db8502ac0b03140475603818a0232b00c34b074a0daaaffc3af09fd57f605a83db011557ee037808aabf30e4c1bc55f7840a01aaafac7c90ef157ce2f88434abe316f430f866c8f0b1e140cb55ef83fe4ba2af6c3b30a7e1412af5c0db2b9d57a6004801100d5579e0d68288abcb001c007806aabbb577407f55e381be03fa3b7c76f01f157861d980cd08e1577e42f88390b09577697d80deabb701d403b8606abb315b41b655078762541aaddc1f32b75571e01395c6a97b04c4a5e55d7805a03140354423884610a430355d58d5e1ca2128c61f15b9092612482510c0d0fae06483eb00ee023a119c0d5052a03ca114c2290bb608caa81c3b12a05574e01c95d18eae1f2416c4f6981ea3da427355cf826e03fa962c0632589573610281fd0ae54b4e06792d2a04b0eb41f8836a9097212c812815f2059572e41488389f7f3de47df8fe5052e3df2ae4c293024203ca728c5991ca1571e99c876d01e9571605e807101393d8e7f2816b1ec556f699c86f30f8e0b7aadcc12b1f03036407f4f79ab723e041488f78ab730a4c14a8fc0aa4b030c03883f9011d4f7e3aa876901f14cde34892a8a63f19a49ff52ed905e1f4417c52eb826604127b9c2f517e705c4582c7810fa52b3e06d81029577167c2d18be08adf15542ad856e956f11d43d64a89802e023a53cc0170201299634c86a50995294e17c89638bce14224aac5550ab607fc0e249438c2a0d7c9ef4889912a226403547df911e2244035475ba01e402429a8fb68e0b0eb41b644c5805e13122c6cbe517e616645f64135826a04122c5c5550aae015402985ce8adf07f40e2456b8d7e157c14d44c581b601cc98f43638aaa155c158c06700ca173a156c3b50cd20aae0678476800700dc00190b083631d6c273412f852a0404852404783620a22022c3a90a05000e262803b21ce04bc25f90ef06c60ab4852800321c64a841a5837d0d9a15ac2b790f280070ab485283630076439c09784bf21de12a4262803921a21264444800312860114155855d057a433c2af829521e643643829524808b00fc298852f218e43ac09680cd00d64bb40f990d9052a433a001c4990952000c0008045008e0a2c36580f70eda1dc43ef87fd06c2139c1e9852d0a2e43c2156c3630076439c09784bf21de131401c90d1259a0ac415686c70d9a433c86c837d21c6162c87981f9266d162e379855f159d0df61a5836e86c700ec873812f097e43bc25484c500724344034837d07560e9c1d292e503b243cc87590e3219e0074297855f0556126485292cd2a4e1b342a48ab68557000c022804709ce0d8c3ef8810825f04bc0338112825f1634877803b21ce00e486892eb21e60aac088812d025604bc85290d90e261bcc5328a890932135487190f115760d2c1b583f10a910aae262803b21ce007c00e80d9071242942c5856f0d9a0dbc871849914ca294c379855f21b20aac867456f898a00e4868952521b21bcc532896309320a5487190cf0ade0dba2c5c03b21ce00e4868858b0d1a1b1c95086c52b72438c86784990abe294a2c6c03b21ce00e486892eb21e6131409883a90222140c06c86c725421c1c36290a521c6436415e90cf052a157c4aa44c58072434401d90e71eea3dcc53c8131097e0ea4088801f2a6e) (ReplayFast.packedGroup 6 0x5f3e23f854d1f855c5e1af9716af9b454c94c849925015bfe22a978f2dfd5f2e78685291d0959feb3f8848af93436c0c191f0af8f49b4930849922795f161d78506af870eac26457c1899613242468386ac83590439757bf81e244f2bded1fd22a6059c84c54ab995652ac69557bb956e5a2abdcd0db03164632bdbcde52f6b14a46dc57b3812e436ab7fc62308aa5bfabd8c6e515a95ebe22a83c7080d5eb60a796f2af5705b482243818702506aabac6d72ae95ea6320858eaf4f1b54a798886af4b4f6c250563f875e0dca426c84d2c7d5e8e36497a18c4a15e2bcfc14f2dc95e7601980310af15e6e359835f27ba5cc2bccc5972965577e1bb95deae1f11f4b87579790021272bcac54f0c660efc41754a18a9e5282bc9c4d72f23221cbbed77d09391bb640086b90e321534986835f10c21bb424e578faa6a10babc6d5db01215c5e43c88172de611fc43f880111021fbcb8b94c490df09dc35c886eaf170e8c40856fdadfa0be2bc4c6b90e3211f4b8a486f88fa21babc3c14f02822f4abc2c06708e55ae636296b8af070e8434f51918b324642bc0c35f2c7d5dfe078896caefb165c1ab92baaef7149c6f157798742112abbbc3750b321b6c2bf577582421282bb9c4d309415dc631b882e90df1b74437576f82925c1abb6c6f509265562bb5c15b09415da602080430b295bde31696f6a9e31b5ca78576790fe1caaac6c6d72b195d961de83e2ab1b09ccac65763839e20dabb0c1a903ad5d7e316859f0da61602baec5df07c55d6e06a80f2aeb3009c01584a4aeaf167c36986f6aeab189c2ba57158a9e5c52544c05f15115d4e06f8102aea320143da574fa7b6159a327c35f0d7a15341de860f0eb21fbc417930d0c9e0f72ba6d34b10b15d2e30b8560ae9308bc5fe5747aafe5312ba2c49d2e87201434557418a9e18cc417485d90ba0acab9fc1492e565cf63ea82f6ae7718cc4225739902e5bca1b3c02106ce5ae2443c6b3110d5cde28485e705ed5b5e35996d6a8f711f4a3d57138d665c4ab9ac62f2e455cce3f887b4ae630d7caac572f82ba212ab96c36f08095cae0a496f294a7205c23a8a52ae53005c07f57278c9610aa443c6d5110d5c9603380650ba9556e30881bd0b46556c2b186831fc144a689496e920595306b7994c102e95c8e21e8654aabb18bc2d1860b06be10f4aac955d0ca95c86b3996f2ae3f1e043cc571d902e1422b8dd70b2e331f3c28485e310c15c5e0b084a4ae2b1b6443057138a9e1b4cb5d57118c821b942c8570f89ae1282b86cfcd28e55c2e38e881b104221849a785e505f55636359958cae130ebc1b5570788fe0efc284570590a61e74120530b877a4c2a7a9c3c71ea55c0e0a0814f17a15c0623f814f077a5a0494f56ff878e1022b7ec687105d52ae36b94aa845f022430e822ea6174c2cb795139a27242140b391eeadf7187441750c3a186062c8b6517182da47ba43bc41110ed45ae862818b22e143060c08183215542a6854916b03164302854c181030642a287ad1a3030e45aa80fd01f02da43d40c5909ea03f407c0c5903cadf32fd45fc859f17dd4cbe317932ead7f073cb5f56f78b3e195a7a9c45308613d362cf885a9e933d4c79fcf3f0b363d221ffc5a31e990fb61f683ff0c0d1ee62a786db039e1ee2b7ac073080d55ce35e835f2ae65bce23f96f0aab7182caad56f1877a1422b77d5db011d5bb6aae8656add71e244155573aae6159ab74c0c701250dc62f585f908050d361a68370adcf0ebc1b7533d8c524cf2b72c6bd0c16168c23f835f077a1584ab98508adc718c432b56c1ad725b041b5532380364c8ab70c34d06d55b7e02587fb08955b7636285b1285e5b6e2b98577074a0d2c313836aadb32fec5e296d78daa135c37c56d5a26a46ec0b0907cada704dc080438180860e04011529789ae4a5ab68d30b0a115b3e2cc8f50ad9b1f8442956cb82620442b64c59f1e795b1e5fd92d91cb15b1623f8508a95f52bc68d52f9a5f25b0e9c084d0ab6f56dc2e992baad835ae403483b1038215cab5fc6d30c5a167c2c094130ded5af6308822ead771c6c23f885ead7315e4adb81c0a5bf188c31e83c725be10aca9a837d080d5ade1de85e9105e4d3c40e8864ad6b1b2ca67969929f55ace84491c72abf01cc04847418a161d02a7dc27f2abe036c95f94fb056d557e13f955f038601940fe80ff056d1ef61068277039e0b1411f93050f79558e3469562ad63165c32b40a5a7f20294b57c07b06055ab60bd90daad57564c089812b056d5aa613b814f090a3f0ca354e299762022471456a784ba19cab52c6130d6e158ab51c729268e4d22b50d6992a554e560e793952d194bb638e92ecad3f08249ce534d839e4d34b4ec59b259d5a6e35f85a32d115a6600c801d02a55a5e3188ed6ad2b1a34998558384c20824ac1822ead270c54104826125625a469ce968f8f3622129bbc46b26ed553eaa79347294d5a362cc92cead1709d4184945eaad309d41839568ad130b4436b86f6a92718dca49566184065982aefc54f2bbd550e2e39542aa1700cca855529824254a2a7cc12729f10d4e0218352a8971ae4a25410d80b20432a8ec3b72a39551e36d9546a623019c98848638c62218a42ec1f310b94d9e01f936684670484119553d826654f2a98c11d2a61544e1029512a7fb1b4c9fe41a78aa6)) (q (ReplayFast.packedGroup 6 0x5f3a1b6c34b06d961de26c8ea4a6b719bc201859726b5525631e9494b0eb0c445d358738bf2102ac38c6b104ee0b440de9569060e61443e7586f8d6a5a22c36d4b9255961ae38e820b0c2220bab85c1492e1555c63589570b0d30c3459f586588b6151ab85c71d0d6611fcb85585f84ee082c17d58598d6218542b15853860e0c345a1571b88ca5c6ac20c62126c560760a496f0af9f0e0c26853358c7a4cd2bc9c6210e2d5db6359827730b15d16b8c813d0a8950fea1f87d2ae37188c99957198a8a598c2a356ff82ca418ab6cc6570caa599c37a56bd88ca19caa84c54f2a124b3ab4dc2cb0685591623285468aa715341af974484f3154c13c8788a9770984a5d55578d661bac5a482d12db153c6b9895572d354f46359884929e20c149e8831d064234ac5ab8c992ad203c413a87cf10021ec415081b5037a360c36486250af20d5c252847f1aed53c64248d7727a22d5c9608c9901e236241938d2b02920c24c0e54cd8d665e4aa55c3130412098411753d1909252ac1938d2b065230741068d870d662d5c18897f902824f42a55c8491b110b1e16882c6a7a7050cb794f9d8d661534c204f2b902a1acc2a6976c9d0b0834186808904c20bcc3a996bc90931b5c4248327064a2f7c7868c7b0e363cac18e96a125ae4b047938d090a9a0b4413980f115724d347788f2d0a525f5474248638b3e073c4314f2b90920c9c7868bdf02861444795831b065e0bfc68482d123753cae42483271e6e14445ef831924e136e61e396fe90931b5c3599719065205546dc8f2b0d921894954949f065e61944248de5299a32ac0a1871b08fe1eb41688f9d2ae93cae35986d72e320ca4c3294ab1e5631ac78581410c364f4a795c6b308fe3caca73c31129e152ae35986d730a65c626dcc6b30dae5c6419494e72f9e4b044248df31bca36e4655854d0e364f2c13980f115723762960c3212581212613b871d0dae1accc2f971b05a203c41849645109136e635986d72e320ca4be794e71be637946dc854d02861c6c23f970710361ec4a5594cd25831b2ca4f92c10e795f3e5b78bc717aa2c8438e82772f9e5272a73c6b30dae5c640aa83290a226194a73986782864762a73cde518d63c2c782814129cd61965b78bc7305f11fc4b157199bf62f7c786871d04ee11fc0a4970bae165c64c17586381ce0acac23c6b3308d618610687cab0bf1acc61a8c0704ee0b4407883092c8a5a2abb6d76d10c161760a09422b0b70824130822cb08b1ba4c2254cd96de1acc1828321299a32aab8dc27719ea301c23f81492e364c22c0bcb6f302e37cac2cc2d1309b03c4184829cab97083413b86d70d6611f443087cf26120bcc0b18ab8a7ef5a74ae593f6ac8318f4b2057d38dd25f4aa0ec2d12839608e008984c9e5709dc23f871b0d6631e4a4e87cf294250dc795496384ee1c6c0a798232e32258ac2bc0e302291f2e3e582f2b0ab0c3cbf158098c726022c29cde52f6e4f2c2938dd8a8e34034a3847af8d660d7c3d758518f620a6ac27c6cd2f215c3e359970ea99b0b44a66584d80a20402c25c05f04dd61262a69471288d611e1688273062e532a1bfc37f06a95ece18a97b2a9a3534443f579189ae1accbc85845a5765804a12584389ae5e6ac20d6eb2e6160fe0788830b07b166c30b8830b077073c3e7937505893b7e23f847d1dbd60ae0788789305557e63f295f8acf318843649678b06f153cc1b576baed620b2c1cc1b504614cd622a9334b06f167cbd358358b3e60ce9849831a6de4b3a437c31110dd5696aba95a4a893512443558098c3e6022c17c14912c7258c17d576d8d66168cbb657f784160c3cbfb982da68e0bca3d7c5a30f5e5562c15c7ad05395bee1dd96faa7ef1acc9fb5829a61e0912c13c1f903b560960e7975eb04709dc0a7970ab043167c2bf468b829211fc38d80f10d154b7e22a92deadfb0c3410586112df95e9e359847d2f4d607e2ab85cb2031607689e8acf238d3fb63058261295a3fb49ce579388fa5e4a039c0732c09606e13a82a0af231e243ff88692f2160660e392b8906306f4a5688310541605e96c8da8adff18f422a96ff06fa100a55bc275041606f417c8ab705416056044835f0c2e1d643f78797261a0f9c11785972d4f10dcb535119837a0c4c88c533384d24cca582cb0502e9604e36a8ab98d6611f426b8789157160461308656851b158c14686f6b01f5cc4c03882ab01b188439f580b88ea20aac04c5af0cd9601e31b83bb10895f8618797e1298d600e0a7929f0fa64d3c40f888530055dc61df9770b00b5d4414e58038e521764b62580188fe03c4359827502920c2434585090bce178c7e182f8afff187c95d57fd90fe2004250542da96650b4abb573b8a9e5ceaa29c59b2959206640c874928a65b12bfdd3d10e551a2e13a86b31036208440f88010f624d3c250829d05f21bc42f2868aaff30c4439557f7861e531ab3fc30b2cfd526e23a949aafeb02fc04f57f38d22155497982b4afe349b493986f324a95fbe3648572afdb20143cc57eb811241dabf4d6652dd219c2bf3c6e70d555f963108738afc7082cb5157e1a68e210abefc2a50d555f761d6842aafb700c401782baafb311d4ab457d78d120bcabeac3830dd2190ca0d57d38706506abe8d2d91e0959e631c9678908f153c31a81cf108d59e62d796792575) (q (ReplayFast.packedGroup 6 0xb4437c886b201a217a2eec6410dca164419495048b571acc79f983729e63cea2b9c59f0b3634322a8cd0b29e6344a0a3cced29e633a2074c41b315a177432686b30dae09dc38e887328e215ccc2494eb0d1621fc43c8801102a2184a3a847504f25d64250849d0df21bd42f2855106ae0e7416985970b5621040a3861f25761b345a4896f01d1051e5f48adb01d30c4407482f9028e1d12345d3d72ff22e3a2b9d47110e6177435986d704ee1c74bc8868b17fa396ca6687330aa617942a78d1f1e8e3d44366861f0b5e15cc95d81b506ae0c3495697ed09391a2ea3888730bba106c36b86eb0c42527caab854d0a9e403480984cf0a72562c96b9589060a3c6468b8e5517e21a2cb95558bb13e3c52aabc5dd0c42527ca38887308361acc36b82770e3a217c3c497a710d61eb42cb95572eda562cbf79880af23106c5e28f030e661884c57547188361acc26b8bc528e2177420d84d7178a1b5c38e8621293e33ccc008eeaa99b177435986d70e3a135c13b88731cb6154c7a3861f10be5e4443586cd311121ce439926784ee5fda439c873299a499c42485191e4960e62ab86390cde53c6aed93c4a4cf1774c518f2490e7533493385dd0c46106c35986d70dd609dc38e949f29e22124267900d10be21acaab851910e553c62ee8623293e106c35986d704ee1c74b8d931d0a160c14809886110be1e243e7886b0f5a621caab976d1821533693385dd08361acc5e2873319e6188ca4f9471a9ce3c0a933c41b0dae09dc26b8bc52e163baa2eec41b315a1772412c62929e1177635986d704ee1c742ee8861104a21fcc5245dd8bba212426f86eb0836133c8064825a8e2177442484df0d661b5c13b871d10c2217c3c497a70f2a21ac3ff85970df212741688357104a3d5c68f94f31e8e60e431386cd310520962ee884909be1acc36b871d04ee217c43586f905a22184412947115725e9c375841b099e5334c3f92670d921894c4152679c9e61f45f48f4108860c8429b818d02b6059c0b492672382420cb28926aa99b09dc359871d0dae1e243ff885f10d651c42ee88490c52623c36494ccb11f137c35986d704ee1c74c4794f30a323c52c47c5191e3d51c62ee884909be1bac20d84cf0d661b5c13b871d1dfa2f14c478f0328e26292c47c71d0d66137ca798ef5311e3baac41c4df0d66217cc41588f8c4a1c740a4988eb1531b243129790aed70c44bb558399eae2ff472d8f471a3e183c3668577041602241869838aad71b2cab558a58e4e5fe43068bf6b12300ec01b84b6b10b09dc0bc82fa8bbb106c35986d704ee1c74c5685dd0e4a6244c42851510fe404c43058918d661b5c20d98ad0e3a09dcc2498911dd62f4c78a84d72ff21ccc313887f19fe1b3440088152999177620d98ad0d661b5c13b871d314a62a42ee8f24b153106c36b98a91dd63c7c71f8bd309ae1ebc3998f15314233fac54c41b315a62a2c57d49f19e5629636b8277315e629479258af883662b435986d704ee1c742858629282a53c4809885f0f1221ac3d695572eda33cc26b987cb15b11fc23e8eeaa817502ca2358958c4a5e72c2ec5af0ae95fbe310949f04164b5c18287172fde30440da98872f771d4c956558b8c42527c663540b8b36502aaadc31130b9543e3a296d8a8ab018ca2a54f18642543a426c3bb1099332e30585a32ae2562caad441ba9e255f417898950836332c28881550282476278bd347310d332ec4a841b1092137c399989129e24b049e585231995106ec4a989129e21acc178832910f650dc9e585eb0c560554c228f170dae1c74a4f98ad0282476428597bb180a33e46658cbb041a4c240e7860f083562b667d97bbaf765db2c4ad891179a6244c4a94f0b157148c5ca589586524f2c43d9437163e2e543159895179562a635998a78dae258ab44c529174153c6c488bd329e21accc5388738d661884a4f8cff06125db43d687b708ea21ccc43968918ea165cbc954f1b1222f4c35994f1314f3c94c22c3112ff221e423a945f84ee517aa78d4f131222f4c42484df0e6655769608cfe8e671acc36b82d12eda1ccc37c555b8c5e110432a54f1b1223c7c5e986b30dae1bac13b871d2ab638fcc2286251e2a3e74a7887af0b465574186847b19fe134c73d832124e655dc2e55845b1221accaad8e3f17a6527c67f976d29e21edc78a88730d926114b44555b8c52142c98e949f282a0c1467f8f1505a2556ac51c6d704ee5c6c31198a3314b5c2c5fe58a388fe1acc36b82770e3a142c98e949f20260c1443087cf310e2cb4c008c10b1231b5c359982eb11f11fcc48881b0a121b242f1988e8bbb3d5c5fe8e5b02920ef4b95881d10362084430934f0bba5bf2c50c625293d627e38e8be930023442c4ec20b2e41626e3e782f8b053073cc14969ca817502c9a25899a88e5644b4e58978dae167cc12941326893c5e78e8f171cf231ccc4ac097304a08340e79828b12754dc08758918c4a1b2426f86b310022054bbe588f89be11fc35996bb310553ae36b82d1061653ac37c588d8a363a62c45c4370a91622637c82d11a3d621e13b9004b10b1c9c9eb860d1cad620e3c4886b0ffe5df6bbe9344b10334442a98cc6b08b165c2cf98451e3161fe35985a30aa6395ac3ecd1b1a2253ce2a694f32ae14cbe307932eb0f70e9cbe0587996fe3e745dd57cf8dd2) (ReplayFast.packedGroup 6 0x523c77a85271e294c1e2948f14a3671b346c891b3027e393c7648f14a3671b34ac6831b064a106434a83030bf65634a958f150a4e14a477a97d31d113b26b799307282d362e3328606839b18d4369854f08fe1c64306859f1c023d0c3939317289200e40e684e3110221fc11b934b10465dc44178801102a15fc32a83c32eb257e4b6c441988321b3478a86cd08321ab46c88f3d2b3a362c6c981cf17d238047a086350a9e0c6c11a87190d221a3c0a196a103ba186c104831929924c2c8d988811c9e0c04bb896491d11362e366958d08331a343a186cd0c7618ac34692b32b3a364435683271d92362c306872711024d2c38c854f0da6167c7009317039e08dc6a7882f083215faacec6cd2b3a32043668c1f01d20c9c61b559d8d9a0c94194958c9b17362c0748dbcab2303a46fe4f438da618342cf959c9d9337f40748d8c9c031834baf95910e4d364636686cb1e8e1b2c3668d91064e38026c8c6cb0d9a3b243638f4301d23642ac6cd9301d2380aac5c62f0c62315aac4c0e916a9555e2cf85991e85544e03380650b9e1c4aa01c3ab280538163628e04a9e716f433954eb843a0f92702c63b0dbe3812a73c64708555336215935387520e22702c61f0b7a57c49cf85710cd64d4c3864de9844a42626decdbd1c0937761da95f69b7b37746de85291bd137769e58ddd0a4e37a2a5ec511080552b66f485291b7a4f2c70254978e921cb2a24c6b30c1a512444354718226043c3719536a8a71b0c39c544da49644c424c9246a6df47cc8fd8499222d4c361de861d01120f8c1cc94c4a597097411452bb99d60d7cba3517181121874965501388fe37c2806c0912abe085c1814fe9a5620c540de985110fd3f86109944c9fa35d7432a4fb5ad4a3e34a234fa982925d9429981729f2706d42cb87a49e7f5ccc14e45738c4615ca771c3bd105d394e3d295bb0b21346630b94529a2b1554c0f4d138d4e5fca687c16722e10d9e3138366821b01440864d0b8d7a525a678c6232f5d33ae35e930c99d3185ca564ce7876e544a662c621293d31fe974806b007a10b2607c6bb2c75302601495d288370b8420d4bef8b2e166c2c78f5097cf165c2cd858f1e952eee03085d495b7185ca5681bd1fc12ae6311866c90bf166c7a04849b10e4dbcc12484184ee60ecc4347f38bd621ea399c20d2e1a529a345c6230c761796232931d0bbb0cc433845ab8dca5ea21e4c46508121014a8a83c92c16568a2b9c4650ce1154e40d882110c24d3c2f282f88aa30834b869886883f1154215441b83fe0aca0a3c61b30a903a60a380e908fa11fc20d86b3308a2eda15ed5052db5051e0a3884909be0af4074847d08fe106c6738733176d0af60a3884909be1bac20d84cf01d211f423f86d71dd211f43658321293e4b5c39d926d0c520c345dd8bbf0f5e2dfa0a3c14701d211f423f841b176e03a423e847f0d0a106c38e8ce705a20c24ac687cf28bd051e20d80e908fa11fc5db8ee90d960c849f68e2d061a02240a096b281d3106c36b86eb04ee051c0748849099e137c80682bc81d3051c35986d704ee14b415e85e50a9e175c393887f10f22004404881508ea5d6480980e909ae6244b6b8887201a127416a82d30a7614e41ce8fb5200e5dacb0e40e98d66051c074841b29ce50dc5de42bd8d661c74430887f290d051e15e81470a9e03a420d86d7083e154426b94371a2a1ccc5f745518e3a33c45e198011dd1107e0a380e9057a153c2a6841b0dae1bac20f84d7201a0ca4a1b85510aa6019409e813103b63fa47c982c31fa1154eb438503076e4fba2a8c71d1a162f84c008f0e883f051c07482bd0a9e106c36b94370e3a3b8c675980117790af60a3841b0dd60af442484cf09be403215ec1470a9e03a420d86d704ee404c15e84d7201a50dc20f8bef028204247d494bd1f25107e2a7854d06424b5c7fa830d17c10af615e8bc32e163ba215ec71d0d960c8428592d71fea1cec1868d12828f03a420d86b30dae1bac13b871d10be1e2443587ff083e212426784df268a1be424e82d10aa214841ab85970dae09dc38e868b27de33a40a3859b0abe33ac15e921c8aa3106c20f884909be1bac26792c10a224a6220fc2770d661c7436b885f10d621843f980e91e7e5e9cb6b859705a216ac2a885531a1e50dc68a859f1a3218ec30f82512b461c5c3358cd5198a303c21b83bb012e0ddc319841e8aa71c7413b86d701d21acc42f97a710d65b5c16885510b2e62a459f85532f26572c60445538ae650dc68545518b2e135c359855d0aa6166ca1b855115b633022d5c2770d661c7436b8f3f10be21acb6b82cb1572039cbd380e9257616ac2ee88410e3a2f9cae5832918fd177638e82770dae03a4359885f1e7e5e9c3c487ff09ae127455c80e710d65b5c1658357257616ac43087cf0dd617740a0985e8bbb165c5f396f90d9a17742bb45ab8b2e135c359855d0aa6166ca1b8e5315b616aa95dc6cb0642527c15b85eb0d3a1d0a7cec1fb06853cfe359841b1f3a106c38e82770d661b5c430881b1e7e1e243d687cf25765db44b18ce6a57755a459c4f9d8dae258c7744f3f8d661b5c13b871d0d960c849f692d70e76344c79f972b1dca3e747704f3f92c638b2689d879177d33b612e822e857b0af4bd84adb8c76568a439c6cb27d9210630f984e8d171b5c13b871d19e2))))) (q (q (q (ReplayFast.packedGroup 6 0x12040d384191032165ca23853791061d3c29b44b789022174a3d84b68a6f188cad1866b27a2572c21b8536896f106440c859b1b29120eada97a88903106440c85a31e3e5ebc40c84190b461a342cd8f4b0c862f9c1ba859729663bf436a8ed709ae2fbc78f847f0e321ab4a23984910fe202440a84b72dae0b046cc41a7883220642cd85a30b2e52f40d38f4b1e3e3cc428d8e932966146477e41a790325d2436b94bd08322fbc30987190b4e166c2d285970a9a1ab4346885d155e3ad45558f192b9603a456a95491be2072c440887f110a0c6c19293051002205463a95050df2164c16581251dd60acca5980e71cf6128425386370d121204241855f254608241e081a70e8a1d1c055824490bb106440c859b0b2e21747688ec10a323a9ca59851b1cd1217640c86d708322fbc309859b0b2e1ab434a868d27a2572c23f80e92a92220443f87971002205424e84a10df2146c1ab855f01ce0b2cbc88e8d1b8a2b5418d885caf23188c348868f0c7a1154b248cf10cde081c041825d04595d2620c88190b363654a5e8d8128f71b3434685970c72163c1be88190d1e359c9e8851b28f63562a5ec5972f2252f440c84190b465e4476b97b1190a082440c84190b46165c76b97b1190a3c7c5f786130b263644ba48efcaf630c94bc057af8a523a4abd4c6910d1e101cbd3d5db01195e4620c88190b363c64bc885291d195e4620c88190b36168cb1d8f4aaf0336640748e08ae9352cc74955f99bc603a46ba547b8c461154c1c8cf097df20643658edd17de4f4420c859b1ea2165c792988d1fff52cc28c8f0297df1a3436588190832168c7ab85971dba5e04339825d0d9a2fbc1be86ad04d2322c2d18f570b363d4431c85972b46396c30a8fff10661fc4ba497909fff08242d18f570b363d4431c85972b46396c1af86151a163ffc40187ef0f2e51ecba495f907c95d261de8f24a8f70c14ba44fff86be3ffcbd38e99296651ec78157a7841218542a683bb300e1facbc8d34117f95e0620c86cb1032168c7ab84651cb6185422d8e99086e1b343468bef06fa3b742a697810fd63ffcbc88c8b0412601abc8c6cb1dba20646cf80e9064a383a7ffc35f1ffd2fbe2cd85a31eae3d4431c8beeaedb148c73d45938e3208d423e88190daa135c20c86ad0d1a5db4a23984910fe200440488152e1e221cb6b957101ce165c165979106360acca82859315aa0dd46cc82c1096d5e4640c84190daa135ca23887f102a221cab885971c1252f429093d0aedb106440c80e91b021b5426b944710fe205444395710b2e366428c94bd27a13bcea1b8e2b10323bcc6d880e91a895dae0748d3caebb03a469d4ef3864e38fc1938e2b10321a4c34685291c3e147429393d11c663bcc98345ab896e165c1ba85aaa897135ca13c35f282e509ca2557478c2a5cce04492baae475b0c16c570d9f1a505ab85c5a32e453bce32586cd0d8e1a4c34697692aee0e0ca5984ef09e6165477981f9001257a42ea9377013210b2b7cc63d08555b6e11880b3045506560ca8170ad87169c0f496a4ad670afc43055cb89be4f42acec617254552f631c95a29ac30c94ab74819ab3a1b1cae58edb0832184caa488192b961b1cb598e590c46358429686cb2d860d5c791851b1d2e11541e394bca9bb1354a6e56c38d8e572c3568d612b3a22043ac84190c2615842cb88192d66396499a8e970a363c8ab59c6c72b963b6c20c8d612b3a1ab4ae98f22a58f601c3f54d618d8e572c5fd959d0d8e572c6b08e5906324b1a6b0c6c72b963cd440c971b19120824b1d8e971db61064ace86130e3215346b088812ee23c8ab1dc6cd25bd587628a8540abf3089c93054eb8bce53aaafbc20925494b1e20c959d0c261b1cae58edb0d5a1ca444087ef10320d7cc0a8089258d574ea23887f100222043f7847f06be590c297849cab975a5440c4f3986be185479c559d8d8e1b2c40c96951eb1566623f835f09493ce621d884c9e430d7cba38d0a9de71a4c34696c3098d314e26a8efe90331b1c79c8ef31e42206420c86130d5a0ca462983272b323702779cef310315666a0f8b9e9e733ce436395990a5237b2accc327103156362cc885a9e7314a479c88190d8e50b61948c709e7314a43638f210832184c356941f179d3c8640c86c70d963c8436386cb1de614a474a4ef38d1a4aca70ec0cf08e531f69598e1c90331b1c3658edb1eb23c8c40c8e591de63b2240cc6c718fa38341928c890d5a106476d86cb1eb23c8c28e8f351eaa36745fd8143288e206443c8839102e5a34b838f4f1d2e523c2938f009de7050c5fd4c7d8d8e1b2c7ac8c7d0d8e3d5436386ad08321b2c7ac860b0e5221e423a8d9d28be2fea743cceb1f1a1ca26c8c7190a9a5dc444094469ac353245fd4c7d86222fea20cc6c70d9a10646c786c70d9a10647a284190d9a1b1c6b0832918f9358636386cd08323c4c349868d046a358436d86dd1e8a3ce477986410a5256647434d618d8e10643668d611bfe3b1c78986ad305d358620c86cd0d8e0c9c7a2441988321b34765832708321b34a168c5f1b9a08346b096951d8a364430686ad2d460c445d5542d8d9a10641948ecaa3671ab4349942c88331064a1b91b2a8931834aa451b388321b34ac691b327a20c94349868d0a4614847448ef5260f190cacc51b38d9a10648d993071d12) (ReplayFast.packedGroup 6 0x18b42848f511036523c40a88871e0503b6411814308fe195c32a81e70176112c3fc869f031e03b4250880704461e0c0b7400580021b2c1e58f2480031064a2380751032000436b8d991032000436b8681000a078420c861301ae1ab444087590ac20d74b52802910fe2054443880100ea1b34363868d029618ac31781a3029a4f44ae586ff134a5b0c13e8451089235d2228c51d1e3111261c194b30b2a07e42ea8451076e4a4494584492c2909f63178d5882972064440882301ae1064309814b0cae1d64b5280010dae21e438c854d043621141df8d808297206400086d70d02035c43f881510022204411875908320a2c35681a3134a184c32b865501765a940f3856106ba00a42d3869f0ff2112c26f814b0dfd068e27197750dfd052e30986570caa02ecb5281e70b061582000c00503c2106430980d70d5a22043ac856106b20d74b528029103221fc40a8887104621e42d387190a9a0a2c37a86f7268a572c27184932d8661240d1814b04fa4c5c32a80bb000214dc22584ed0ff22a4434f40018c261954b61800104f6160eb0b87c72e4513b622584ed0ff2523c577869e8a6f1bd42718719078214a455743c180525b643a283c104362112276c44b147a13b213ec14b000a21fc40a853704f9052e40c887f102a035c002888700ea3bf47a591b3029514de40c80e901ae221c31885370b0646ccafc875d864a31a22c1cdbd064a320a29bc62f2b160c946e2427d80ea035c3568005103221fc40a86f52b9607844438d99029b18bc6ac8d75291e36520a5d7af1e3d00160f084190c26035c35688810eb215841ac96a50052206443f881510f2205c9a5871900ea0a2c369848327fa1bd49e884933092068c29b85df0c5618b43198afb1d260f1c2298f1f085614241ba814d029e052c2c18005057e09f229bc6ad0e32106440c887f102a035c44087590c261b4c2b086f50926612427184d327fa0d744438823269601d4349868d0b0215fc15f83750a6e19542638efc8a6f206436980d711024d2c2c0887f102a1ab420c875927fa5b0cb52828b181202ec98b8d9883c3106430980d70d5a22043ac856106ba5a9443f881510464d2c2d3871900ea20641458e571de63954369862d26424ff437a8f2b0cae195415f81e109c602ec60444838da6502a03ac4830e3201d406b881908320a2c35686930d1a511c440887f10f21d649a58815102e33acb5288871de638fc7198e5508fe1b4c9fe94a10dea5b0c0d184d3098e0dd42bf85830bbe18d415f81d10a121e340a7814b0eb9120e03a80d708321b2c72d8ceb1056205c79296f302862ff2053c14105f101d606b84190d961ab43ee8f250c2614dc36587dd1e4a029c30285fb0c46035c40c84190d5a0d5c03a8be708ca120c338407586ae3c9430285fb060a4e0c43f8815110e3bac03a93d1268a1b4c78c976d08aa33c41c1978e80eb1814311846500e91f7605386050c46035c40c84190d5a58ec42e84650fba1a3c1ab8075880601d420347dd8d961d3e2948e988d1f184c29bc7dd288d0f2e42e8818814f188c06b881908321ab434a86930d221a3c3469649014e1d3c29b8e7b288e220443f88792696205440b88871cde2fbcb6283b90bbe181c31c83cb0da6566a5f7c13f029e0c0c6e245378e9e029c34a8537060614a45e98df1062205048e3453788321d3c30986ad0d96206406b80a717de11943119447110221fc3ac88152d4a158429481b506ae2ab476480db05660b2c29b4ec9907a5a640a993252de914de06b88190d5a14dc37b474f8d961d3a5f7d3d117ce14747924be7ab964f443099549110221fc3ac8801102a5a949a286ff036a1a0416598630941217628e93d0814f1b2c053874f8d221a3cb2486ed9d3219be2948f24814f029cb8d831b06590f2e74685291e31029e06b88190d5a1064182938310fe2054ae586ff27a220049a286810942048436b86d30c2622043ac856106ba1a4434796490cde1a3c31186910c72181c1e5841910320c149c188810eb2035c356887f102a1bfcb6186130ac20d5cb5280290d8e1b2c14585110dda1d3c202953505b202343e480a728aa1d5c01a90ec8e9f1a3c34883fb2132088c92746eda78a1014334929c8cdf3a3428d8f1880eb17ec3118075278a59c22d3d70d19d5169623285148a6f1b5c6c041a7a88e106206bc8190832168c29b86ad05162fbc0d38e570b363d2c76b80d71e3d14de29b85290832069c356881917de14dc3378ef30516035c2cb8e69296608762938ea681af184c38c85a70b4a165c2a6847f06be505ca25888110fe1d643f788011a16590ca62975901ae2a44a598a3d082a0874b7d466f8b4e166c2d2828b1caa2bbc5758ed101af0d7c23f8613282e3b24440887f2e2e1d643f788010dda590ca629599093a035c05a8123276514de20c88190b363c6440c8eb50a6e37c42c9c0e91b0114de75a81a71de62fbc2cb8819083214dca59944b1dd514de5f781a71de61064346859715aa072c30987190a9a0c9463a8e7b0412524a25bc0e91ab1120618d8302834f10645f786131032166c2cb81a7090212dc75a8f190c7214dcaa444b78902188c20c88190b36165c366868d0b263b4431c858f06fa12dc232866f0a5239a41e384828b27120420c8bef1032166c2c9863d0c7218fc7468c830c2608246c8459397de)) (q (ReplayFast.packedGroup 6 0x3612224c54f286e3ca2222c3d5103e0af46fb867b088a10e47234445887e3cccab38d050d823af221fcbdb1b0a0af46fb81490c360c3c10583e7105910e6c0e8bda87cf4d3c442872c85ef083417b43df87ce17641ef441f8aae15542e844198c325d920cbc7c5032d0f565ed83d50fa60af46fb820b061a0bca1eac2bd1bee09dc6c243c18c1a1ca21b0d887039e3f3411f435daad24d3c44292b086b70004a8281d503ee0ad21acc1ff03850a8e35d8313299203c443f87b105450b06a2092b0857b0c9c79a42878d8203c4150427d82062b3c14341cd8c3250620d3c001006200bc15c40d7a6d6147a052c5af284a0af42c84001814a149c1ac857b0832206406b80a509ae0d6ca1381cd0e32000413e847d0daa153436686ad034e21fc404881510c255c41608d5325be352a0d3c1a706b50b0636a86f90dea0b042d5435b8d961a34000827d06b90d6613e80010d961a341ac835b06bb4acc73c435b9032029436a86ad01ae135c20c859b0dea21ac3a494a886b34acc73a427d8a5602920e6c001286e38e20b7c54d1e7105361e3841e814b02940b780d700022064365957d064e50dc0a6820f06b603a44318dbc829b000405294370d1a4acc193957d02de035c40c84190d5a184c0a6827d01d208341ac81cd1b2235421acc0d7103209f4074841902de184c356941f16a909f620c881901ae05bc05280012afa0c9ca1b814d0d5a52b40e698991a5105366a980e9313236f2052c14d01ae2064052835904fa35ba1acc81901ae10641ae816f00021ab434692b306b2375c0748d6886b318c42d1847f288e1a3c98b888110fe21e41ac82630eb2208c40088152d4a068c1b085291a910d862d193170c261c642a686d701d2612413c89bf1b6a09ec1e0435d8d96206406b80a503c10d6e9e583499aae14a46bf421b8a46355a0b7c14d02de035c00088190436319c6b7832b04fb03a46ef421b80024f2c1948c510a5231ba108c0e9186507860f08d72841f365c0748e0682df05bc06b800110321b2c1948c2701d20c9c61e41e181d237820b7c16f01ae000440c8329183603a41938c3282df1ab420c860b1032168ca2388810eb2158c38c854d02de18bc1df821b262d05be000868d1032035c9598419288e21fc23f86ad0e86205438c86492c623054a508e01057e4ff20a6d695000105162918e5e81af1a3400092b30652035c626852918b5035e34680012566051472f868d00024acc0528db30832035c0a7830f10864d1c9c14145814a05142948dc8828b025c31b80010832206410694370a523ab4c148d5c81af1b2c6b286cb014a374c06b8c631032083400084190d1a4acc7338637012e60a4a1b8ece81af0ca400040a5864e00060008d6708321b2c0008edd0c26035c3568819014a38ac5da814d06324e0c44087590ac221e423a887f102a1c642a686d70dea0e6c0b78c65064a5c6c6ea8ec104ee09f4430834906c21f6c105882d028a0524245416f8412106436580011dba02947158bb5029a0c649c188810c261c642a68eb52ee258ec734414d80022ed43658edd063200046b380011d6a106406b86cb1dba4e0c44087590c261ab42b0887908ea21fc40a88231dae2ed438c8a6d14d220642a686d70dee5b0c0b78dd5064a0534632416f902a1b5c37b82d5029209dc17c88610bc2084410784890692543a0a6ced72d2e6042052c6cb00023b7435680a502de21aa052c6cb0002035c3568819014a3a9c36a86f509a60d740f083d31d6a14542928e690297116c2a040a586ba14b420c86cb00023b7430980d710320a2c35684a9014a3b4436993fd0dea04a4a2388810eb215841ad84e710261f24b91814b313231920a5c4190d96000476e86130d5a0f52052c1e106ba00040a584190d963b7430980d710321ab40a68d670dae1bdc16580a518ca0f561928dd5176a0f2e13b955a814b00047348a6f14d6035c36686c70d2a08d404b832d0636029487590f308d611b4b3585b706860664035414b86ba0f4c00080d710321b2c3568437029639a40a68ed10da61bd4269961c82970004254835d0a5a29b453480d710321ab421c843f079600040a5881887971bd437b812903620b4c6b3435d80023b0428e8eb484fb1b5497a41e18d96000476e8ed70832184c06b944711021fbc41181e1088a19740598fd083c3106436580011dba184c06b86ad10323b5ca2388810eb215841ad8a6d10fe205441181e11cd20d743168ed1029a3a9c36a86f72d8629a413e87570f925a5c632841910321b2c0008edd288e22043ac887f102a035c35686d50dee5b0c13e871905160c9416c8dd504ee53bcc24435d8002106440c86cb1dba184c41180d70d5a1d642b098590e32153432b865507aa086e10d882e84fb1b5426d86f483c318bcb85416f8e924f5a0a6c001103246cc0a5c6d71acd03b631c941a80eb0eac1c340058a9a5672000c6cb000219bc3658001103203b426b8f0309c6138426980050a5a106403a8f570c162c2458680d70d5a1a4c3468e992aee131c7a883750da618b42bf883910764d2c414885710e25cc42b186570caa4ff40f480bb2dbd03b6002852d00021b2c792847f16122c3403a8f5701ae206420c86ad17fa050cbcd8e5b0cde3a640a580ed10e2221cab88f030da6523c7a840ed8c161d642b0856306ba03b20a5c47f0bbe) (q (ReplayFast.packedGroup 6 0x1d434882c305a2345ca2e95b9098a3e3c7c3816b1eb51d6e2ab855b0eb515be6c885570ab608d40ee856f1fa53cce7c782c31f9136461788235065936161888bf08eb707747e9456f9b7a073c61f407580ea40646c880750bea15542f685570eb6361419a866d10be3d2c6cc82e5039e15bc6da8fba8f7b1b6c31a87bc9b0b0cd43ad86910bda0cbc95480750bea15542ad866d10be3ccc64282eb05ca0c940e28d1b1c120c2c6da8fc08eb70cbc3268d8505ca3cd477783250d2217b49548f390eb53cd66c282e51ba61a442f6832f25521d6c19a8f349e733b3c7fb4f3584c20c547eb4f338eb63d5a777c5550aae320c642859919013b267a78d9d039e322242fcd850aaa155c121885f1e9537de30986b72c4e511a6c8c5570ab657026b7c4b11021162e2ff86a70aaa156c348858a95e3269c57881cf12551d6e2aa85571c8d162ea7d830285530aa409a442f8d7a3b221b1d3ed012501d62ab83631e661c242aa807527fe0ed43ad833d0a910d8e79982e512aa15542ab807527fe0ed42c58d91040a0d8c99d875b0e1217b434892a9085e35bc7fb4db59e8206f468d4d6f8aaa37da217c6910bda4aa42fe85ff0d4e0c0c19b854b278636d203acf330e1217b434880751e7210bc176826d1dde3cd2217c6990bea17f43528557007e00f40218af1085e133451f90031525299676881cf1acd01d6799875b0e12155c2ad820503b217b49b180751ade3d542ab803f134e2bc44958a65039e2a4c7e78f8909623f2a7aacf3305ca35bc2e3875b0bea17b4338846d0aae156c10281d925ee4b544d18aed125229ac0e78c631ef535be3ad85f50bda3ccc338846d0bfe1a449d082ed065e3cd23adc5550eb63c9c6b78f330b2e0b941928d091e873c246fd4f398aaa155c79c475b8eb635ba79cc3b5263d1d6e79987090aae156c10281d90bea17fc2aa85ed0d220bb419a832f066e4e8412d92a90eb6030c1da954327fd3cd695495429adf3ccc17289551e723ccc17289550aae156c10281d90aaa35bc7e98fc5039e3cd46404d6f8aaa364c79982e512aa35bc64f4f398aaa155c79e8d6f1a2d37de6fb8fc49e6b06f46084f338aae15542e58205083e17d42f683350ce13cae6a28e2b1cb203a46d84f299e52383c18c8b789e530c3c1868bfc9e371e6c1184f0999d2602cab44ef9818e3bceaf2808c9ddf17d42f6833b0ce137de7678df71a3d3b3e18a830f19653b263098e869d7b3d7c7d882231f593a3e7cb8f9b04463d72740c7e506f139d62fa85ed0cd939be2ab8559097e0e22733c3151ed9397e768859b1db5391eb678f469c7309846454df7837a3d1a6e9c5550aae34442cc8d169b6b101c28a429b84ea0c2c14d4d918aaa155c03180610b9d01d62ab855900e936162ab8d850b4616647a74d858aaa155cb648f449adf06f47e24d6584ea1afc10581bd273a4e2c14d4d518b3634526a4c70f076e4e62682c3b308ed2a4654882bc98c75dfc46f4c51a95e3b5a626c2091fd9107e1da841e97df2fec68e80f11db52f9e27894be97b7347c5fe80f11db92c362f985fb0cd92bbe76b8edb0b463b2a557cbf117f6167c5fb4a91a7a23b02525c3b326ee141a51ec3b326b127669e882bc8f271e4c3cf49d1a3fa4a6429a9292939703c40de9122937f17acb2c49b980b2015c017803100ba237c4b6935d257229aa4d9d3d1149526b646c831312cd221e18a8319111121761d8961e8fbb534439447db8c321abc2cf958f27ad1f162e385c900d5192634686930c911d5e3ed87c51396010c01e875709e227043ee885d13651f76361842d0a721f723abc05100aa1d5c28147dd8e7217acaf9475793be26e43ab87dd13651d5e3ab87db0f8a272c021803d09a610b49c288130a7227644d694150f5e27423eec9eb13be010c01e805300aa1be4abe8dbd0ba627642cf90f3083a4a3a3edc7c51396134c4f287db09e2277c35789eb0df255f46de8f4313b11f6e01e80430f8a272c3ee88130fb626ca42ec5251389204e229842c8fbb27ac4f287dd13b226b40278055102626cc239843d008600f4414d0eb1033107494448138df236f43ee89d909a64b444ef88098d5e3d0a3eec7c5139627ac01e8043270a26ccabe87db8a5627023e2c9c5008600f43e289ad0a3627ac4d98647078e10d23e2c043007a1f14216851b13651f161e9852d00a2013c02a847913d659f4283478d8c7a010c01e83c7267d1d5e36989eb1b7a1be632086e52ed11b369d891fe8d970ea41d9842a8d8f0c5c1e046818c3657da337c0312bdd07de837907b03ee075232ec35f2101192601f804309a117865168a2b004516ae34e92f88b2b0d7c8a145838bce08c229bc30d011250fc28fc30d289d090e78d8f5504863a3c9e585271df1090e2948f1a847b090c2f0823c86c318d41b044ed8e3611fc360982a89c7186c18c872889b7025c85544c784ea03c4245cb0505f10af615e8f0888a304249b2444588ea621a21fc6db10810af615e8f34887311fca1940478aae1ba41c186432f9e1aac2ca9537008d0f56184814928a10af621f8f33057a37dc1ea881f088a18a4723845108723bba228c52927963a0221cc4850871112610694731f9a4a7a222c445087e3ccc15e8df70416527c6828275060e11242948e8108a212263e782f288a30af46fb871d27963bbc24288610dba) (ReplayFast.packedGroup 6 0xe944f14985930a252c1688aa49b23268c5358b0301d227a206cc61b01b1354627885449a931af44a14d1586be4a9a1d2c6c931290db61d2836c84cf194c1d0826694f301840328a790119344ea7280012bc527664ec8ba89947146c5b34c838d1a1d0a604c6db2a1125565b3852916d9217e5b6868d16f24acc2948b668f1f4cc45b94785883a105c93a475b82660672388c24d01390d1e1a3837881f303e43b4878483b303040ec46a781aa571a348c6bf10611a3e1cf844b26c2139a2ffc4b1036117f610292f68b3b14fc266458b8d3217d43a180748afb0c3c394456f88fa12922accca3061e33522abc6b70d1d133609d819c888f019c07f441f807e010c26642dd826e0ecc28241c582360b0c0e282dd0f1e1f1a1e0c0c907f2024a1b1c0bf0339096e30a958083b30934a0741c583ca0b0c0e840b78b36166412140ad8b2e1c32041c657262a0f0203ac5550106364c03a86990d220764056870d0b2e071405b8321063a327c7848d34816f020c0ec80ad038a0c1403a86990d221c3c38685571b2a15546c985f50bda367c30986b7016e19c41b18d452b5e096a1b1c6990d2201d438685551b26367c35b86130b2e3a1c6b3425b8b2e269c22a84691ab2550c42c84f71ae902de2aa80831b261adc30981d9015a071418286990d2201d4386870f076e165c37585571b2a26844d285f50bfa15646cc85cf03be096c1b180b71b1213c46ba96090e5210ac440974d1ab102de7ef8feb1f6e402405b8125088e4c0a1b1c5571b2a18b42aa8d930c26165c21b958f2705096e04181d9015a0ccc0e2c6990d2201d4386870f076e269c2aa8d930d4e17b42ab92a90686367c09d81c504b6173a0e2c5f50bda19c40669542815b07642aa80831b2601d42fa86a70bda1a440e292a91b3e02b43368671083e096e0ff82b51cce327a0e2c557010636542aa8d931b3a166c68a8333010636740ec85f50bda39d433881c5083e077c0ff8363060a15546c986b10aae36542cd80751fbe3fac7e28fd31f6e403c05b812504b6367c309938311021d642b0839b037a302212dc55504b6364a1b1c3050aae020c6ca86d30aaa364c358859b09a63f1437a886b0e924e0c6cf825b864206f464f41d981060cc44d189a700ea1a6435385550ab61a4412d870d0e1e076410185c704da01ac0e18137056a3efc64f425b8d2217b49548d9f0aaa01d4353855b1fee02b413581c3062a0ad464f40ad8aae36542aa8d931aa23672041c0ad0662020a0ecc6990aaa155c3488d490e1903f60a48f1e810717fc2fa80fd04b602b407e81d9064a0ccc2ff85f501fa4e8404180ad00ea1a9c34883232a6a0ae4adc83631a263af40bc815d1eb507660ec80750d3217d42aa85ed0ab61a441ac870d0cda345212dc25b038a076480c44c596f2050c6f8436386c6095c6414363805e156c2ac807901b6008a0ecc0750d3217b434885970e2e1c3442f40fd898a020c64585551902184c35b80ad060a076407e8c1083b313140418c8b0aaa320435b8b2d09c622043ac85f50bda33a42cb866d1ddd03f618d97e3187d036610587ca810702b4190808300ea3faa041c0ad063a02b4041827305a20c1419883330ab615540e385f50bfe0cb407e8597038a096ca9a85551d7a03647018b790d7e185c0de883102ce3d8206cc5551e122fa40a080d8838b155c2ad81f903b103f603a86990aaa17b4348870d0e2e38347a2885f1e11020e0568305098a17d42ff85570ab61a446598c1104ee082c19882f316921f4c0a0878101fa020ca9a817304b606440ec8d0900c20d8a07eccb3169205042ad8555038e03660aa8e8e815b13143ad858b0ade02b435385ff060601d47f280d905a21a642ab855b0d220c940ee8c890e1e3f24a888d9081b301d406c8325182103663538fe50aae1a4415a82b725ca3b22056c0750d4e1a440568f8f01b256e415b40d981b2347c2aa8d110c261adcbf18cb2815b036403a8fe50d4e15542ab855b0d2200dc161811b1f9207640ee825725c64b940ef81f91ede3f5c15a8ff3015a25ac6888dd30b3a099a06cc0750aae156c14580d91f9207640ee825725ca01947b78fbf1f023e3c0c280fd1f45036603a8fe505a20a2c2aa855b05863e3c06c810f00ca04ac0e28f7881b30a2c03a8fe50d3215542ad869101b203847bc8fa312aa07147f980690afa3fbc73787111e46053c706458b8b1613142b78ecf064a3612799cf33062e0c247074f3397fa0c2c5bc4ecf9916304418b8b2c9b0b3b3c70783071a3d162e2628d85061a3ccc2c58c3e9e671a442f6832525523ca26c2cd8516f20c945964d85861e1a442f692a917f9344e5bc814f17a5320e7cc8f8505863e7a3adc5570ade3d442628c8300ea1a9c348875b1fca361415b8d131d9356e47994d9185863e3a6c2c5570aaa3cf42ad81c71eda345a3adc557064a36146de456f8bda4cda262c5570ab608d40ee8fd3098a15bc2aa85570ab6073c79e875b05fe0c6c1998d1717e2071c0de8fbd1f5a3e5c11c815d1ed654d47b0475b8aae08d403a85ff0d4e17b434892a906860c0c7a895b317e20c647eb82391edd13162b7823500ea1a642ff86a70bda155c348875b15e2073c198833925520c0c7a88bf1098a0b0c6c88ec90e1e544418c8f8e898b3f947d981691ec613147be4d918aae2fc435385ff0606)))) (q (q (ReplayFast.packedGroup 6 0x24a45078fef155a185438d840b15ba28ec31b8785086e08244264785ab4e1e12205c3d1040e58f44538a0f0c2a2ab446f840b0b2e5cca3c2c9cb00ae001c006803300ba028451d83870f0a437c20890dc914f081cb3e823a8817081c11d967d14d508ee1e882072c7a0e9402b800d00b6017411d8a6b13e2297436f92b3286e28542398a57070e173c21e859917ce4a1c1bb8a4284770f44103963d1396015c02d840b1252283c57c88df04de098411d440b840e0e9402d805d286e173c36f93b50d861d0c2f5832f25510f4610383a500b2015c02d805d26ba1b7c54c92b30a52288a103c3a5040e2b3402d805900ae01741d2935d064e2942103c3a51396016402b802f00b60174103891d0fbe0f442ea840b11ee142c439890111ce09bc0788d912259102e4e583d11232242c48085a30c1600bc01996e525760d7c0b0914487a3272c494890b0d623f94abe88f71202241c998847f09ae1b944a1859b1229081e1d2805b00ba081c5818aa507a21884abe8a8726621b942e88add0a4a28c21e8c20711a6090c531805b00ba0e942ea89cb00ae00c4019826f04c208ec503850b249a490c2af9206847700b40198e86840f081c11d840b114e0f4453548a7a63a21cc52e8305128219762d18c4c8817081c45743d1840e27c430a83270476081c2a683d087af17ac3a143d18412297452389b70c620c347fb423b840e19347f28a6b115e27c419389b7041a1972103c20711be08ec6628fe512da4b64507423b91be0e94017802d0066016c02e85d515f2168c11d8fef228a4234631816d0642497a11dc02f2ace142c6319150840f0e944e58057005e00b402d805d040e21cc66285d504de08ec7f5835f0b46229c1308321225e41d40b6923c8477015c10389cb00b63314137805d074a1754439805900660f44281823b1e7a24e453943d19396015c003800b0066016c9e580a1286e075c4fc9233248a08e4870423b88fe08ec46688a7308622ca11dc05d00b2140c11d84d7150227cc30585a32e6508ee02d805d074a1754019927f286e27e2103c54d074a1c7c003800d00b6017420583d30c2a0d7c2c5823b0c4218ec1eb871b077a4cc437285d115ba19b4335894707a210dcad8859b07ba081c9638a2487af252c45c423b86be18541e989cb00ae00bc0168007001600cc02d805d0baa27b49e580a108e650dc0eb89f919d645147fe908d21c249ec919882b1f0a231c1eb823b2c5d27e62d1859b15bd27b602d805d0baa0d7c02c802f0066140c4a385a31f0a400c540494786be3d9a49cc4d724fd102e1d2805900b601744fc85d50816140c7378f611272251c28592968817016c02e83a50baa272c02b802f000e1b9c9e580a10e86102c5018f9b13da168c04b90a2881717e42f5802d0066142c2054e6f80b601741d289f90baa00bc7378a81116627cc2d180f10a164542737c05d00b2140c02d83a513f217544e5802d0016003401984d7201218a49f6850b267a102c34683850bf2506c98e830500ba016428186b10012001c19381591cde03a413a898f1f3e60f2804c02f14063e6c2d1914c93f33f94abe88a7127227e44f983270e361b54c0089aa9297291c02c802f00660174abe894b0a0629cc078900389ae45027fbc71b2d6d3fce310863b0cd93fbe507835f14d53fae52e835f140519761868089005a00cc7f68feb198a0c8432e8a5c9fdb0c340de97bb2ad13fae1868089005e00b4019894112b61af41af9815205e42043e883330a3e056c82d4fe58a164e1a742c2771d093e6e7cd89f09fbf09844ad4fd782c246da7e9c03100665e742bb86092d613f3e02c805b1f973f3c1778fca9fa300bc01680312246089c81c4fcf805e00c4148829322453f2e0178031241e0a5c89b4fc9806200ccbaa4fc58b2e4c5a7e0c0f12e1d3efe22192929f7b0c5430c854d037a3efc95392b111021e5c7de882e9f7f1f8c43f92b09f7b0f641184fbb8d5e1aec4b04fb38c3e3eca7dbc02f0062000418d92be9f6700c4019985c9f63272c0058a2b15025f5456f4fad80661a8c8ee8ac29f4709cc7774f9f913603c449648c7918e03c44ac4f9b914e03c449c4f9986be3df27cbc6c51f0d3e463608617307d3e3e00094309f13110c93e4f87806200cc31385789f0b256c07888cc9f031884a294f7da5623e349534f7b8c3a4d02764c02f005a3b2482c9111005e00b4b974f35805e00c479a4f79a92e21527b7c15d02b640e27b6c597297d2946528898b01d2273a7b5c08901e240d27b1c35f037a48627b0c9530b46256a7afc03727e13d76016803321364a0c1ed92949eb706f47da456b8ad64a9a7aac59f15853cf655085a315313ce61688fe89e6b0c843d14eef8a9a4dca767d11320ba05848d34ec9805e00b49c84ebd830e429a4e5c329139526e65358c6311be0e9456c896d0d82016c4dc8aad1d1e0c744f44e8f8626052455b49cb9396237a6c8c02f005a00c481a82232241272e7478a6b1b2225b4078805900ae00bc016800b006200cc02d805d139640e49ae80892d72189c5074e8f94d63644017803113460b9419282b313d20c1419088df16165324105887908ea3e444164e8786be02248384d91864a0ca46c84e75a05a44440ae91029cdf01640048111005e00b44ba89bd09ae042487c903f22c605844504e67933a03a44f14dd3939e) (ReplayFast.packedGroup 6 0xf6499341f79396081c0fb8919087a015c02e857507a611cc2af800d286e0e1c40c89cb000e015c2ba80a121d507de30e82090776157c0eb820702b207dc21e8af30e324ac44409741286e2b7a0fbc057040e272c02d826f00ba15d41e98473000e02840eb802d052e1eec11181f720410a5e30e820900ae081c4e5805b04de18dc1dd805d0aea0f4c23981d702b200bc0188fdd225648147ed8299052e4a94b7d88551102196c3948af283ef272c017802d001600c4818906720e60a5411c81f68f77081c02b805d0aea0f4c239800713960284018809721991b1e130969e8abf075c1038af90aea28ec363888114d6208c0ac8b0b0c1a016402b802f0062016c02e87bb111e2c0c3ef8a0f1f2e4d7455688df18c611fca14855f22451f7e4e587df1251223e4e589290b2e168c56c8fc9141e1f7e130932e8f77056458586bb139624a431887df262d1b1e1038af902b22c2c0eb86bb0d8e237a2bac2070aea2be40eb87df0f762afc0ac8b0b0c1a272c494863125625a4c4408ad91046196c32b84430b2e3f2450747df9396098449447bb82b215d458589cb1252075c02c8057005a00cc02d805d0f76283c22983c7080e189c18a820925625a449ae47bb840e15d44e58057005a016c13797eb11bd15d64e5857503ae056449186bb111d15d63ef87bb03ae05642ba92d115fd15d6968860d0ae91f7e19381590fbe4f2c546852715511f7e3dd860d03ae1ad44e5805900ae016c02e889b04e622543ef88f2912b183444d82d10d6a5afcaa7889513a5226e4e588eb2a9e25d2420c60d2a9d1eee10392d10486056457989cb1232103c0eb899304e60b4436b832713ae0c2ca5388410f9e1eec7d848958dca4aca447c9cb064e4f2c47588f3120e242c443c6dd090a258a3efc30b284605043ef4575aa9e0c9c4ee41d78aea272c473896d00ae001c005805b2566028449e943703ae256404b892d039e43422bac20712b6272c473896d0016016c02e86e50dbe075c4ac89610ba64ebc496433d8dbe4acc02e800d286e0e1c02c800909e256a211dd569037a11d443e42078aea0564026862300661a8c11d82071396016402b800b00b601740ea91dd06460c9c4948b0b26ba283c19e8aec8aeb08ec103830502b215d45858b031346237ca768a6b0c3609cc16880f10fb915d619385748f47272c49485970b365c4448a4575840e05641914497a86e174211dc96d047605644b38fbb125a272c4738207060a186c1048497064e24ca24bc1592d46259a11dc96d125a05644b380330d460c9c4a989330d6e051a103c1590066081c351823b12da259c4a983270d6e24b40a389328477056411d831516160c9c18389e284770564026862300661a8c4e5800b00b607548ee823b133a23ac4c58979131e0cf638c82090c6a3ef211dc05b1396002c0ea80330d46016402b802d0062017411d935d1f5a244c19381cf139e41b49008223081508ee018936c840f00c40ac89cb00b20024005805b040e258457f83151f760754177899704e608ec56681bd021e45e211dc15915fe1c644e5891d005e00c4019861f1f6615d45318ae10b2e1b6c0e795092456125c892420780b2016c10382ef125a05644b3805900ae016c02e888700b6272c00581d500b2002492a92310586043c8c6420780b6016410382ef0012001cabe811102a608ec19e82d1130a149c4c1433d800e272c02b809d230e435c0c291b88477056418a89ac840f05645858315139624a402c8057001600c402d805d03aa268c17782d12416489c0de81cf26ba3ecc576415982b200bc01882070f46015c0ac82072b42272c02d826f112a239c7ef888e840f081c7e8823a840f0cf410392c0867b08ec44a820700b2015c016805b00ba253c4b085071282137c84a816d111108ee44a8159047600bc018889b05662584193833d1265226e0ac802d211200c490a89cb00ae016c44d8cc504de088c91f489b80b2016c177489582b20164018805b0516225444d88a7242a0a541779254914f22541458fce91372254145815900b200bc02d8fcb227922560ac86c325521cf431482070a1d223e0ac802d0062213691f9077044e48220acc32102b11e160b3815b2091102e106836087a327e47aa43a58d7e52620acc3050476081c4e58057005e00b400480070016016c19381590d861b7c1e8832f06620ccc04e81510e1a07542cb83a511ce253c2058932874b0164004810f000e272c02b809d040e1c94017802d00620e946e989c9032206f480093ab030a46721d2c05b1396002c0ea800700ae027410383a500b200bc016805d1e12244c55a840b8322050480091a10472467a1e8c23b0dbe1b0c19383a51396223c4618895114209d430b81bd10fa11d4c43889a82b3081c1d280590062017428381591186234c45f88af112a137c0de921c82b3081c02c805d0a0e08ec1938725005e00c40ac8dd3139226dc4ee911f126505660ac8961067b2504074892c82b30564103805900ba141c5528207136600bc52380f109be453a0acc23b064e00bc0168009000e00c40a4815907a246c48859055052a059c8de833d23590f46103805900ba141c4b0894f1282137c8ea423b937208ec5818207074a2b6402b805b00ba3314ab385d508f22be450785a31eb908ee79a89b8840f272c103963d07a2153411d8621114e)) (q (ReplayFast.packedGroup 6 0xbe41188161176902b60568ecb1dba29b49588307041609d40de86bf0c2e220443f88790eb21e5c3d88475254e08acb6d823105360a8417c839d03da058409086a6815b165c183820b04ea3b2c0de86bf051601d438f80ad15de397c31086390cda0974135939d03921e543c887b108ea53c415082f9176a058483440ad8e3e165c183820b04ea1c7476581bd0c2e1b0c6b380ad02ae1b4437186e11d4e3b442cc8ed72f263194c438a650c6a1f443e7936526963bbc259858482af09d438e86bf0a9a01d443e870b0d5611d423d98870f12319436d86dd1da23a9c32284b90b1d02b66b3830704ea3b2c0de86170d3a02b443e844518c902b62cb83071d9606f430b869d04e21a54056979315de5f6443e40ad9d961afc1388edd015a3b6c79c8d66815b165c35f869d04e21a5438682cb1fd1028613982d10749017689e81672111016e36185970b321c2c3708dbc80af129c33d849e809b1f4c9a7881f110a14242ec872c8063001c035815704061c32017c61f0b7a596a016c007007e3dc2006c6b927ea5b12005c001066a0acc15b81fb035a070a003c00d000e09c40d38001065e5f6a003c007005a1adc30989cb0062002c475820d0f9600c41878006801700c4003830f006200b4003938310f211d4026887f102a00bc165805b1396002c0ea86b7310e1b5c3d186f6809b01344e5891d310e265a018c031000e511c0164031814225d402689dd0dae272c47989e9005e0b2c02d800b03aa001c01686b70c26153438c888110fe1d649a5881510c25a746de97110b2e158437d8493136d00be006804d000e00b435b86130142272c017803105660c1402b89e911e625d44ee872911024d2cb4e8059a86e36f202bc00d006200bc1598305000e00b41058056809b01341058031001a00bc17282b3060a203c138804d000e00b402bc6b70c261f2a026c05b1396002c00681d5000e00b435b861301420004017803113d223cc4ba86df05ca1c341598597060a01344eb91dd1b7a56bc967404d814227a4016855d00b601743268033a86e173a016c0a1001a00044e58057005a002c018803300b6013447989cf08663e1c2bb861f03aa25d44d5826f13ae098402c89dd0b6222846de8089039e41aa02cc0a1139601344798033001a273c01884330c3e275c1308631000215dc2cb80070d5e4c5a026c207000e0034018803303ae0164219830f1316621c3e8934f104622140ac8acd009a2b1c318826101590566aea800680b3075c1038007061e01640ac863104c23de4056c00d101e1a741728001015a195a0acc007061e081c14c83e7310d0166003830f040e272c005805b03aa0a5c42a80590532621c9a788850e521abc0ac8acc8533262c30f899280b30034000805900ae016c02e864d0c62098432b8fd30b2e4d74566971107a10a5e00392af0e92621c39486af132d081e00689cb006200cc48984330c12082c003830f139623ac13b982d000e0c3c39641d78c36001a0acc0310066003400085770b2e10cc30f80070cfa1abc80282430fa216c49a58993259e2b7a050cfb7001900263cb88810e59001e0068fb702b2278c02c8009021e001c4e58057013a0284504802d03ae0ccc46c81510112050482281f7a07605fc80e41d783ae0564006802f0012001c01882b3066e23640a88ec883af05644f1830d11b10286006802f006202841988335056501360ac804c8143056400680011f0e02845798623161618ec02d805d1572013424b40a182b2272c491826102b22b4c326805b00ba02842ea81591396248c3188b0b001a002c02d8fb713c607544ce820d2e224e5457340a18c9a272c02b805b04de056458586df15a6193402d805d014250d42e740a182b2267402d89cb001607544918b0b2e222b9c2cc81cf244500362af8159064e00340508aff1cce299a050c1f700b601642af800d05de0f64193800700ae272c2ba80a103ae081c4d8941d13b9081e14c860d03ee553c0eb41f780b601642af800d05de075c1ec82730012043c1938299000e015c4e5857501420564491891d181a23cc30682d10616508c86c8185231100360eb83d904e6157c02c8009021e0c9c14c800700ae272c2ba80a1040e056402e800d08ee07dc49188fb121e23cc35d860d08820c2c8ca9423030a43aa0fbc575001a075c1ec82730abe0c9c14c815903ee28d42918abc83ef15d40eb860d03ee26c429189c883ef1aec14b400d87b2157c02c8009021e0c9c14c9437067a17842ba805d001a0e1c0fb82071396016c47d88f7122a241c7cb83770212244c2e791908bc315d402e800d070e075c13981f702b217846de8a5713fe2b9c53d871d294e11f47cb86dd0f9e3bbc56145e1800e015c4e58575014205642f08a35151a025c1bb8109215917860e786db0c62075c13985750e321aec42089b1136e26f423e95de87b3157c193829903ae05644e5899d11d621044ba4299840e002c00380090aea00342f0852915410a5e185986083ef15d40fb820714560a5c2218a1f00ae01741e984730abe016ca1b8a25053228c42e9859f1eb90a660eb81590aea28d42af9437062a28942a786bb0e320cf450b83270db226c450d96a912f90a5e2ba89cb03ee23ec1038a2b0c62056451a861903ae1aec38c805700ba0f4c239802d0066016c104831504c209bc83992411fb6) (q (ReplayFast.packedGroup 6 0x44742b6913e91a3251442089ba911b037cb6947dd864e1b7c19492d128fa1c3c16587dd111a25ec412893a8fbb009c47488e511e21aec139830b0fb922362958981128a2096139947687c31b7c9688721111908b6462854f045a4b441f086450b7a2092446c4f12f824b84a384825a5a228a42948a9e8c8b28842948a9687c323141f08ac5149e55f41938a77152e27344c486d912290f8636f832925a22314362870b0e1a13ec27c84f128d20baca32838b07c21a8c30f863b0c8a19aa1f0ca29122e354c8bf8a7e845b1c64012802900562b5c4468af70b7a187c412871711a228e44938a0d0c3608241dd98070f221fac11696a707c1230636284f10dc61c2c38785c30b8a0bb448d80431182251a48dc6e309e24c4a468c6c50b7a5af4b3d895309f626aa460c961280920962de82508e971d2c542882516010a5e30f845b15ba4d8c2df82972b0a254a412d3cb145e14a4551474b8a4e2a8a1f2c8c5067a0f943a58aa716124b442948a328e9700a40158df68acf0c944f343e5918a0cf457e8613133a20d43cd833d15fa009401483e504620c6446843e5841608244ed832512350cf6012802900560cf41f28acb0ace28142858825263a257c182831d254e276c30b883504163c6a2b3c33d15460f945658025005223ec53043e58d9262849f6895f140a29841f28aa2867b00a401580270ace1d2c19e88b7152e4b5cc508305063a2524522917113861b043d8981a867b159c3a5854f0e3627244e58cc53142233456288c1149e2734316833c939700940138951112624fc96b8305063a53040a4893093930f94012802b115a293c30e831325ae531418e87eb136a205c23a820b10c90f961de802500561b044db88030fde18741f2474bac7a00a401389f713fa4b5cc508305063a24dc4f789a904ea27222b3c617139600a44e7830506420c744e9874b148a00a401591710fc626e42b389bd1261274e012802913a5273e4e58025005256844e789d3916e23ec45649cf8052273c522874b25b20c344a488cd1385273e01280290056531447d87ed14b61f8c2b249cbac7a22944fb89cb2b4228044f785650d7a4f6c4db49cb804e0c8418e8937125226a2465c0271196227c44988c10b3209d43484565805200ac2cc8564918b231454d495788860f7a462c9571189272623f86c12eb25d4415049b9805200ac35f856692af255c1868dbd064e2baa4d1c77d08fe2004bac495793462b944dc8a550d7a2b0431289bd1b7a1b0418f8956937b19f433d8025004e05240ba8a530ef526e60128027028605d43be880114aa26de23f975893670a849c58230936320043d897590d120a824d6c025004e050458282f693570bb438949a3953629544d186b908fe5d64400976693470c64462499d805200ac35b8566932f0094014985a801300241184993852654a2003c0071479263e0038a4a8f8b001c3e2498b800e381233ac0070ce926160038c7e9307001ca4a4381800e0e024bec00726ed25e6003936692eb001cb25496d800e59824b3c00725a5258e00395aa92c3001ca00495b800e4e3a484c00712112566003936892a7001c9ab494f800e4cb24a3c00725d1008e003802280d7001c03545ff8e46055208ec11d0bfd250e0008333066e251c06d8153066e0ccc4a1494b86b21c4a4a1c019129657ac4a1871292970ad413f8154928f4adc159869d05021c344a1c5bd06b125068448223242921a6c3786a710d124f639097e6927313c42a046a58d4a1a6c35086932b8524ce00383b326a10b0618b82c0814b18e4052492d8d7a574a469c63111a52336c5088cc8bab036c2ea44398e3610e21ecc13b07b124a635f8e8e9247082c7f641c583ca0712340c7190d0116ae35485aa81af14b406b491d8bb653aa48cc6bb1fd1245635c982e92271ae4a0f46918c2e1a42487c6a1034d242e3918fe0920f0c1c6b2429b8d760a6a2bec61b0af9240635e959891f7185479048f78d5e3802418c6c11061203e183880e888b1854ab9439181aa11121a3c391068d1c46060871086ff12341bf48f38a164cf2475c00128b90ad600082b48577000415d42b780020ada367c0010d9d239e311935a91bf1af4c0a48d98e3a5bf2469c6112b05233619096b4918f1c6460743c98c460f22461c6b5307922fe3118db891731ae4c0148b38e364c2a457c62d2729229e36d934c91430004b55489bac4a4bba44ac6e9260d223e35f8ada906309d4c2648198d82532a407c6bf156d1f7e35d967e8f771c6cc0047a38e365dc2353c6b52ae9193e38d864e8c8b11aca8545e1800e0edc10193688bab0c940a84577995a0c4c5b8457586320c545a4456186225fea2afc31128bd12ce36094de85ef050417b44a7a3320614878449f82f642ba24bc1792331124e1af927888f7004c02981c1005d11c622993e7085a01c4a8a444582c6572215cc001057110ce00392d4813f4e8c051809f08ee11c403d863f2c8d0f9e0038ddc87b34c0428243d1a0fe426c3799094852b048414a82d8837f03fc00f806100d206fcb2a972c867b18740a4820b26150a66003869b0e1658e41029442852f001c0cc9356840f18a4361871306764aa20ebc6af0d723ac20d3c1371a25056636a84d92ae1055e308820904c208aa056cecb037a1afc30b827504160c1c0568ce9106220ac41a84750f36) (ReplayFast.packedGroup 6 0x12ce23f81bd0d7e1534139871b05160c9c5fd8bef06260a8434887b30f5a165c3c4851b0dba1b6c74b84b329663d3a3d4c3270fba5b1c0de854d0d4e20ac3d68d0b01420c4c5c7428f864a01d41938edb0dae185c35f854d04e61c6c632820911ba1a9c3d4882b0f460a3c6748e691d4e165c577879308b6239628c8ec091bb0c9c632820900ea3b6c2a684851d4e0a3c3d980a106262ed203ac32700ea11fc6b3428f8c2e1d643d18ce91cd2165ca598e5e80eb01d41938d6680eb0c9c18e8d9300ea1f746a292d916c501d66c981bd1b3a1b0438d828b00ea1c7c6c495cb051e36543228d450c522d8c189851b1ab20f1c978890b042a5f540e384cf242519161af93dd1a150a3e30b81bd0a9a1b04369859b1a32191441588330f12201414748d7862603c404494c0888b06f422288d1a5722e3a465c71b2da11ede2d18ce9106a1edc0508d80874b38ac5da8c651dae0c4c76594ab189a1e542cb859915de1ec476886c30dc21c346b382cb04e60e92462c6292112599493448bd80ce518245bc1ff040a0ae2153c2a7038122c61d8834f06dd22b615a828103a922a62aa86c50d55099e0f78266914b07ec15a489f8dc216c4449c6c50e19147e0a4851e911b32bc6748dfc904b5684310882485eb1a2417a4837863a0c84657482786422d0a412c6e10b664d7c19d93b4900f1ffc3d686c101e220c4ab684a088e323cc1be84708fbb0c7498e4799ae7a5c1a2b0c1490ac11e4e31e87838c4219aa3bec4df2ef91d760f997608e97188433846458d622c5c37d45c381121fbc3cb986d07bd15963648cf304ea082c1838bc51d4e03c4775814908fe5c8417c8e330f9e1f4c9f688010f023bc4250853102e114d630e87970fde022496444b389663bdc3ac8ef50a6a3bf43108cc50c7233cc67492a71d4e165c1af866b1c66119499a80d71de1157e13096e28a6b157c29a86310eb9157e2598ef7063a1d642cb85a31e021b0c37092a9276a18a41728e3319e606f46858ea68a6b185c2a6875919d233cc192956718d238cc10484a31dd512ce18e88230eb212cc77e86110c5a4f5477a8599064a604463444b3998a1cecad08cf30d923c0468c8ef489471c6c771448b8122024c00b94b686ef0094014802b004e448481483fd223505de9d2926e801323141168377060a002418d8177064e2c220bbc61b091605dc4a686bb283221fc2b28a488917224c95886bb10fe1594456417782ee1e0c44294190e521ae449f4177804a009c0c881768013002446243e5804a009c245400986ee0c1400488d713c22c2419489ad12410026004820b041223c419489e68013186c012802900110dde18280250052009c190831d094612cc29a8f8128a6505430488cb06ee082c11887950f321f8c3c087f102ea05242af83e513ed157e015894d254e2aca1f2c64507c90dde4d489c713aa0ddc4e64535860a1cdc0128029005629244f788ad127e26d48b8861d04161f8c4dc92ad149e1e643f8864507be4b0c52d84370b86284a259c029005612cc4d4889f12621b042b2917089670094014802b004e12cc36082750aca0a843ca87b5100a015c29a88a50c3a082c1184535804e00943be8177005200ac8b8853113f512ce01280290056009c49b8893129a45c41058801255a015c3cc87810fe205dc29a83de894712cc4a4893f1126128c49844b3804a00a401384b30abe1d2c52d88ad136a1844105814904625c7c0ba455f804a00a44e18a45153e184410586c1046215943ca44b38fba153c3c98807116e270c522855f14e21c7413a86c10da212cc23e9742900f201c28c8a40900f0094014802b004e11fc36084a50aca201c3ca87b70a360a8413a89af25961cba3eec9c7117a29242518a948f271b8c3c9855f805200ac01389c3148a09d436082a10f661ed43ac8805254e015c2af8a968f270094013874b115a26d4105814904ea122a3a5c02b0052009c23f86c1094a201c3db82a104ea09cc4b9437786ee55fc322c0250056255a2e1c5bd104d159e1d684728acb00a401389b08abf134c9cf44a3804a009c0a489bd134605d21f2c0250056280454f83e18c3a53121bbc60b0ac90cf635e9552845b231419e83e50e9608b456886c516124b4419486df146624841bb947d0e161c3c4b28597059620944cd437789e214ac545429f818e09ba116c74b07ca08b446283e106ee2b5c362829f11de2a3a14fc60d1342128c36d854f14d211f414f44a38ace249c0e789970f2620da14fc6b90e3200ac01387890f5a1ffc14f93e309450dde462858b0e424b4419486df0abe1b14385870d09a613e427882e528ca0e2c4468377120a0c9c4684377804e170c50988ff12fe0ddc0e791268b871b6438c854f0056009c35c847d09461ffc3c485c312f609cc49d45c3804e0ddc8a4455fa5a2157c510852b14ed0f8611683e115ae4b44322455f86522444a488951064e21044e643e187c2165c462855f124e29a435c8aab136e200c9a585c28abf157c3ff8a690d7226dc555429f8052009c16582e512d61aec14f455f88ea268419289e70abe23722b3c2770acd170e96789a087c3170c36288c50b164b441f0838b0dbe0ca496887210d8a165c30683270fba22a4482852b11f122a630688e511620ddc4d78a13122622a2458c9bb1482244c45848e58b16069c014802b004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323a29ac20b09a656841828535166a332446f8d490fa25f5a29ac3bb0a6a33845a08ceb2afe3dea29ac3bb0c2e082c2a6871d0c665d04b9d92a50fa2207441587eb10720bcc67588590d122cdc66c981d258613c467a447b81ae165c0048f090949035e06b83312b41035ead08f81065e4ed4371892704be19cc29c936b01ad0b3e103850f1f01097e7c0825f0a72081c287425f8c42568431e85dc840f00242ae92df040d094600f80210511081e10385972c7a00242528cc52cfa5f2c28e8f0919fd081eb1e95a1124e081c19793b50dc64daa103c9270c421c5c361963d094a5684182882501ae1b8c9da82cb05d60cec3398469040e1c2c17683b300d5081e4868987087e2a7206bc0d71e19002625288251f02331431086c310fa16f49f78717124e002412f82512c7a59ec99a83f108f653cc4a9820709ee4daa128c4a5059e09dc0048825198a56847c0887d0c4216f438b892704be147c3e9881f0f9e1ec418293ef06ae00bc0da87d10a6a38acbb782870a1e094465a42cf894a00244128cc52b423e0443e86210b7a1c5c493825f0a3e1f4c40f830527de0d5c01781b50fa214d43cb814904160b3cbb7847f0a121764115825d29e657c41f8863d1a6d0b3e2528009104a3314ad0887d0c4216f438b892704be147c18293ef06ae00bc0da87d10a6a3514b1e93351abe146c6a3425f805e06d4ad0830504be325c13a95690f9e1ec41438d5c84bf082c2de93ef06ae00bc0da8f812b420c1413b82f30fa21f3c29a87b104be301467c8cbb08160fc4485425f84ee0a1c75a4009ab4212941058305198a0024179956904ee2cba004c87d0b7a249c3108717094a1bacad0882500120c14662864d0fa24d2c5b18bf111c22cb45a486db0c6a073c21f840b04be4b3c2c282cd059e0e5c2d6487d894a3314412893117d22f8459f8329124e55a45ac887d164524c6b3e84a51262147c3e987810fa21fbc10595a1060a1b0c49f8f2727da393cb9f8eca927f146c744893b25be393a49dc0890c3a3ea2498c4a5198a209478a8f0f19ee0ca449395691af231b443ec59730611f86105861d1fed129666284a50b7a568418e87e1195a21f45b880f10b9220946de83050d861c7c49d8df30322380c19486df03b624c41998faf2ea6443249dd3ed1b56379c49bc089028653023f0d5a1063a33143f0967d196524469f68ca12e8e32a23f0c87d2b420c7436187e116964b6469093ed120b34ac28e8d288fc309cc25285bd0b2e21f4ad0831d104a36f41828ce90d2220ac07887e116f24b3c1948904894b21f4ad0831d104a36f42a78305198a249c6f889111a6a32cc5bc84a50e3611fc36d86c101e2380c3c481bd0f5a0a82498cd2d039e30da485c25d29e521f643e85bd124e242a43ed5a1063a21f46ea8927ab420cc47f949219a4209cc650491b995209cc69449119a6a09cc659487d90fa568418e8cc5122209cc6524911ab420c74692487d8b2e568418e88251b7a0c1466286c310fa244448d870f05962484a3b8c8d111e34b2490cc01111e30da48dd5a1063a1b7c6ea491784aa4e8c303487d90fa2446194890bab420c746ea487dab420c743808597104a36f41828cc50d8632946928dcd185e4b3c30b81bd0fc221f2482cb151f2230da47fc0f1125123e62cb8690894b1b0407895a1060a00bc2de93ef036a0d5c15087b5100a404c25248f3829210e4c4d48f184ea5aea468c58b2c8123368a994e52531230e14081c28fbb134c40447b787a614523d4c19b03321ea43e284f90a7e19d23d4c19b0332258c3e2846b2b591d7e0e78635041a09dc9dc88508aff162c35544ab8042007424844459e4e165c03a8f42874b1664674428f8daa20ec40a94a10afe12ac37a4075919a0a3c03a8327193d0c7e0e182e11f390a3e14788cd0fba4f5403a832719fe331c6888ce5077a2d247bd81432e721faa147c28f088a0c9c18e92d70f520c9413f8cc5063e182480687b70dae0e943af8f0d1e3e3c5463a8bd30112110c2d182612122426cb359076874b393c72b8c4b0b460e9442b855e8ebf1c6c13f83bd0a3a3cc47938c7b0b4615343188209074a1d7a3dbcf230a3a0af23d4c32700ea1ea2222c075064e0c74b5084450f5333fc259c51d1a11111618e92d704fe533c17292b72bd6252c15a428f863a0a3c36193cc851f0a3c193851d15210e9635887e3102a158c37b81b505960ad2147c3272aba01d618e92d700e9087e548851d1b0101d61478075064e087c18e8eb50d864f3471f92d917a5087e10f832700ea0c7436193cd2b420c941d2421f851e0c7403a86c3255217cc30493cd2b420c9c192828b04fa5a840e38445027e0c0c34e92b511a206f438d854d077a0d7c96c8d0b11f648445fb956f1056087c3188844851f0c7403a86c3255217cc9e695a105160c9c78a8f411c9e1c6c1de8ecb17d209f418980f101123dfc46984b280eb0c9c03a8f151e4606f430b8bd306261edc78f8621064a3ad463a80f10412360413982d10142223c46187b30b2e3c643cb8639271a08aa03ac32700ea09cc1478f4505a21b5c193831d17d20c4c5f4828b1d9603c42768f7f026a3f8a259c32519010a3e35f854d00ea1c6c147847f0f5212ccae582d10dae5692259c28f064e1c6c03a847f0f5212cc54848dd88fe0ef41af8d0b0c8a20cc29787f107b9) (ReplayFast.packedGroup 6 0x2cec4138b3116920ca49e58b11166a112613084488adf0f9402d8321063a05542b785778a3a32a22b7c19102820ccc8d642a9a9ca0aa438743e587ca016c18e851d1be24f2c28fc5231b6d0f96078805b060a09d410580a7832205045f980a686e71b8c02d86c306db13c4abd436184e6302218fc27508fe0524529880684a30944b60836b06c109f6197805a84bf0db4bee8372826b1b849da405b8d864b5c9548005026a147c02d825f0aee3c14788844317920c4c04488c484bf016c28f81350c660c7c36192a90be617b496b93cd0e3e09f437184f12ea616441f2825f0add16465e48eab06265efa13ec6c300b6147c09a831f255217cc96b93cd000a15dc5e48ee11d563c44189808908fa1b04078827d1bce1c7413a95690f9e11d4b8a88070dc23c3a13ec32504fa31b413091288aef1b0c02d851f026a18cc18f92a90be64b5c9e681bd07ca2e9c685882b08ea55a42b7c07516d90f9649192d91b9254ac13e81c712c508ee23e97430add016e03a81350c660c7c96b800500b608ec7018dfd065230dc1de871b16e215dc04481431f42234a11dc05b026a0ef428f86330d864aa430485eb25ae001413a8307041655a43e887d30fde1e5c3c0823b0112052429b92ad261a176411783e31f420f949768175023e06dc05d84150ca22b2434b423ba7ca2fa202dc71b0a3e04d436192a90c12016c13a9569124608ec3e786d10dbe1b8c77784851789016e2c8851f026a18cc18f800500b62da22c8c51f026a1b0c95485eb25b24f945bc405b80b64b646e7405b862606f496b805b24e655e490a405b8d864aa42f592d7279a165c02d859929ca36f44b186e125e6164228fc075063e147c00286c3279a33fc19489271675147e03a8135063e001428f8ce3195e082c5a198532e7d147e09a831f25ae24343f0820b0a3e337c59f874d2e7d147e18f86c3255217ac96b851f27ca254228fc20b063e1b0c95485eb0c9e1f4428f93e516911f861de831f0d864b5c6558cad194a11fc35e835f166224447bd805b0fda134cbcb41358fc20c7c36192d7279a04d45998b8504be01d45b24135901e0c7c36193cd026a32dc4b28075194125961058149061a1e6466392d1196904d638f86c3000a4b5c95485ed063e1f8409a895f101e18cc9e68964826b5d4c09a81050dc2544a4b2c31312c6389407881432205258e18981bd223246bc832815b29b6477a4afc1c92af20bac389480f8fc218cc18f86c3255217cc96b93cd197638dc12f8da71c462e04a95827d30311f8618f86c3279a203c65d8e2329ca2e0407887e12279203e4af880e92c3149c65c495f80ea1b0c95485eb279a4f946d88149171d203e18f86c3255217ac96b93cd00ea4f946638e4f1b6202b45c780f1101d255e35e92bd2de5254603a80ac929b06b40e3494b84ea08ee183823a921b1b0c9e6852d121925267888f091bd52516318862f0c5a313a49fc0c3281e0c940aa493b88ba116403549318d7a1b046884927995232ec64b8c051d0a33ea486c50f0e79097e183825e9217110c21d8b9c90fb2f645c1843d172d065e0cb82de90a309dc1058850888f39842948ea8863f0b9436192a90bda4b5c39e80050e3e209443e82b7063e520c389835903fe173c00e844690fb1a74140835927690c7e41295cf034e04dc00e86e303860c7c034853b09fd209617295630566069ca3c47e1862632ea3d2c35f103a206c3f78801298a05b4480474d860e61a2385c06300d209ba319c07502a917768db91d10b5b194c8ed4585861a1f82056cce5015a37522b5c0751c1114d6290851d1dd5055e3718156859f14cc298929082af5f0c38540d781ae01d416786e102ae4acc6d841578516190c0ab86e10d8609d4183956908ea081c9598e4e859f14d413a82ce8a6b01d40028db11b5a36f41948c2b04c208242528d21115e36aa167c0d7000a0b3c9688e56859f0b3c06b92d10c2215ac71986e30a6915ae28c8e3e8a6b55a43e787b1100211d418386c327f6393c31292d7171e0cbc38784d31c5603c414394b900ad1296287941486c306b42bc42cf80ea035c0028e451b5239243088275060e55a41948475188e0b3c1308e43081634fa167c28b0d861b8432193fb02ae3902103c61727f5055e37082ce81af035c70a80051c8a01d47248da90652082cab48c470fa20984982947281af001436180d704ea0c1c10595690fa211d43cb82071c36184470f83290dbe31049fd826102ae385c0da87a50b6238641b08d36840f035c00282070a3638ea103c2070a3638fa23dc2cb036a1c3c2bc84d306ae015a103c4410c5e0ca4103851b18890b3e2d88e52840f1844ab487d110461d3206bc52300ea3682004c51919fd001616780d700121294ad08305198a188441282070e3a082c12f80050fa22074179827719262cbcb958c96800b1e5c002847b19922cdc676936288f71d6467588df0b2e2b7459a420781ae081c004854d094a1c74ad08305198a2094105825f198232dc6478cbb0b0a1af413b86db08fe3f0a12fc2751e1255a42cb87d10f9e1c4c3ac87b1059615aa06bc0d7001233142cb882504be129423d85350b5917663c0893a800b185c1dd9741000a345c1948c0a8b5b002430b84a50416097c103871d198a209465a8cc10b0a1f44ba083bf1975161666282072b42129418282f304ee)) (q (ReplayFast.packedGroup 6 0x14949688dba84a3377c6188c4d1bb508ee06b805b063a04d4b1e823b1bb214746eb423b8a42149c6f241358c4a155413e80090dbe503406b805b06420c74361871f04a21aaca1c84ab2d71002611d8537026a002424480f100b60c741828db1126e37c211dc23b026a016c18e963d06da37ea11dc13501ae016c18e8de2826b1b0c22293ed001209d424485370ad609f402d83050416159409a86330c4a227c11d8e3f1caa153c36c88f2847709d438e80f10d8216443d68f19050e153c36c823a8c671b0c9f68e4f0b223c5209ac47d04ea03c436092d90d2218cc2cb81351ca91596361844527da122429b80090d82035c02d83210aca3bd496c8e32888b002429b848901e21b0406b805b064211142b28ef512523baa222c489001214dc13e805b060a1f842228f2d0db21faa222c6e1113e11149da47eb841609d42a788f31e191f8629b8009091203c436094dd2fb21ffa11dc1b50af20d5c11d44898912016c18e80d70ad614dc0048b790d821b0c5e28be90c2211f43198bf10dc2252a319c54d04ea1c7436c96eb07491226004805b063a035c13e853716f209d438e86c1060a227c5e28bf1041611f4b8a8488801314dc2b580d700b60c8418e83050d8632cc679863300123422319cb4927da18cc663479b8aba254239bcce9074a165c09a8dbc8a6f2ed402d831d1baa15ac13e80d700b60c8418e80ad1d4e227c768854f0c5a3ad42c28536840f082c13a8617037a081c3488ce908ea20d417c879b02c208c22b5c0051b3200142b5805b0642001468d800501ae3bf4002805b060a09f418e832128de3b5c5fb8c5104161cdc7a586e1113e4ed447c8f408e6f1b742a788f31e3d14de715963d11c90f9662d83e518b114d607881bd2241129659b8b6912962eaa144c0190511124e08388fd02f205fc85d447ba3a214cc8d643e5890a0f92224c54f0c5a161221dc58b2a6d0f960a4967330390eee58a8b73189a2dc21b9c26108150db628c8df0867b030403542a9a22e442c0bc90fa82df14d477885271e1905162b6957881af001402d831d02de035c0a2833106661b8c361832f0e1e13c419e82a90282064429b42a9800a016c18e816f01ae051419883330dc61b0c197870f09e20cf419082a919b90cf61e98dcb1b9e3754221819106524f2c617846f04c24792154c14500b6035c49186e30d860cbc38784f107a605bc2528eb6828b05bc02d8321063a0c140028b3716d22ebc13a8bb506524f2c58d8b91200a3f34a5d40d78dc6016c361836d0552051406b4289802e0a220a2c16f028a4f2c75a963d0a3a3b020a2c33d2c7a05bc02d8305000a05147548e611d763b04194844918b905160b7851d02890cf6b1e816f00b60c746e58dc91baa4f2c28d8db2855305bc02d8321063a3294154816f00b60c8467242a982de0ca49e5805b06420c140028cdb19c6300c2248cc882df016c19082a906e60f940b7833d0a4632d219ec05b06420aa41f2816f2796331a0b7c3e506e60aa4371805b06420014361847b256a0eec0b793cb1a36001402d832105520dcc1f286e30d8611ec95a83bb02de4f2c1af86bd088610ec04483df0fda1f8cba5833d0b2e52cc68b443b86e6001402d832105520f9437186c308f64ad41dd816f27962d220b7c35f0a5a11bc7c4852d08de0d7c2c5871f168620dc66880890e3a082c21d816f2116124c31580910e6e576a1ddc37307ca0aa402d8321063a00146568b3f07764f2c68843bb84161c7468684430c3a14b42378ccf263618bc1dd87eb200e21121f2c3730a5a0aa4371805b060a001436187e1041609d423d92b5101e20c41f288c50886234c23788d91792053cb9048d9837a0d7c90b48d38dc64ad49e5852d0a1e3d8c5f448c587ca1b8c23d8831101e0dcc1548005170a06f446293cb171d2316296846f16f6110490d47adafb21eb2418c05b06420724abc82eb2769203e23d87e106e60aa4371805b060a0014361880f063e38ec96c8f10901f1b045c48be30c3a06f446e8bcc8fc30dcc29682a900b60c741f28b650fc212945b847e18c3a1b040de88dd16d90f961f2837288f70dcc29682a909490dce154805b06420c7423d837319561294c0b447b8dc6016c361836d08f518ce67f85918112184410583bd2e5605242b7c81d10421fbc3cb934f07c608bc32888d888f7082c154805b064211ec2b78cbd167a143c67a94152e563404327881c8adf0aa4371856f00b62e0c36083210d86143c5e3941508fe2f5495a81bd06be191490c84d312bd15be15486e300b60c14361850f282a0c7cbe88e3488f71b8c02d8321060a00143618d0317b20c7c78342a98dc6016c190831d060a0014361963d0ade16441548f071a060c7c6fa42a980b60c74361963d0ade11ec6f28591064232ac07886e3055205540a1910a88f718442c8856f0c521b0cb1e86e300b60c84182863319ea09d407886c12ad2252c3e78f0510021ec4418847b054118ce2c8856f2c7a1b8c02d8321060a1b0c18f8d0906524f2c6038449199916462b7963d00b60c74182800517b22f1c5b78bdf06524f2c5908449172d15be002856f0b2214745e645918ade016c18e859116da2de49e58ca28b2316442b7863306524f2c28e874d972a2c7ca5d8fcd2ad118ce2b786098a3a2f4a2f6c04103f201aa2c8c56f00b60c8418e8305000a) (q (ReplayFast.packedGroup 6 0x272e06380309393006c9a9484b935a17740bc884b093e194c8cd49c782be056c89d49c3a0ee426c3299090937b26f48984505917a14124ded1550ca6452a4dad51d11fb4a4c9278653253915562aa88fd136926ee002851693731bfc34894fd092526de8fb91a9222a417c0b086fe936b42f40bf916891fb05ec0bc90b091f303040184497892e47f246cd1310ca6455224fc8d9236d125e24b91d8892723e4249849f11f91a4634891fc9363454c8fe815b23b126be2ee89ad02b6452a2ddc5bb00d526b697391e6854b0a94a1549618c8e1c84486886d013a17c400d86cb26a625824d5c86d013a17c400d94cc9353473c0bc9192934754d4323843122ee0f3c04849a1a12e0594937496582d247124b1c96312ca42140ae91c292cb057c4b2499d806e463a461c2b711860aca4cdd173030e46aa4cbc1812325249e32386cb124d20c601b883093130ebcb70497f80d225fa4c3c06300be140a4c0c3b70ba625fe032850291f3124c8b247c1924623e40c087c092f734142034691a632441c0ae90348ad704f417745658d2215942b597ab21f925ce82581672201080e101833c92cb05ac8284963a3de417c0b291a892c3191caa094e68a0304942804951ae0a196a4a6d339011d252e4a6894b2229253689c816b02d240d24a5cd0f20bd242e2d1859f1c951636326858c90fb1c8409895388dff193443e890b08822dea2c6cabb0b191bf61d4838a8cef1bf433b86fe9293082c97649418c161ac458b95708d57361c2208d56838f071caf388a885130a2435543ffaaae0ffc79d4937a7de0edc4884831807620c2493c38929cd248e0be818122cd23e632988f8921b10b41d4890c91e723cc0f481f1243d23e60be88f89223174c2e581ff2f4124363238431085a0f341c448f9830245823e0c17d22b1156e0be915a838f25340e3855b0d551dbe149876e8ad315a43e048f3a41a07ac92c48e5a3ce43540bf918491b3479c0bc918491a7009c9ef47ed83e21fb2426c0b910990cf601e833c918b061484f4397918a4a541cb9288918b0e841c9928e911b43ac0bf9194817b00f405e806a909b02ac87540f9823e03e2041c60d0d5e020a2f7c5ef0c021022425d1d123f205e48ca476f82421dbc16f48378ba61be4035483587ea5762418c0352159209e069810a823b00dc08e480fa33605fc87943bb81860eea403c2572a091ffe1c795d08fdb0e8cade47eb875212fc09885048faf00ac3eb47e1827657fa3ccc51d2ed91e3e82e8165234d1e1691481e324751df60d492fc8e9b07c4bc1474383ea075239bd5f505b11a462b2816b109518ce04494c48ad7058c0b290268acb416473a45558aaa062475e4555a166062c8ab4537a52642641ed92808957105c20890e6894b21349e0894089133f5c83b447981d22e42140cb9b259e2c620eec27f16f209fc1408b6703ba148c5b742818d3a4aca0eec27f0d3a07749598b6683bb07741948b1483bb09fc34e878f286e1a743a185eb0c9a09fc5a58dbd039e08d414081dd081e0a0c34a852b16d616aca488b7507ce4eb2222c1cf11ed0f9e2e583ab25fe56da1f2cb19163a149458f43bb875a11e21b9c8a3061e236a1b3c6c129850c7e09c80cd07cd09f600097de800f00f40034251874607c43798810847715b49794207aa6e567a09ac13b09fd035e23f86b30ef9016e6a982d1048500ce032984a80132fac59294bb17350016019827d113e1894128800900b60ccc11d86c30dbe1c3c269940d0652035c190831d060a001438f8155026a58f41b392c5040e082c18f835707760f945e68bcb16aa0dcc58f43e588fe12743ff8475253d0eee18286c12aca209c5a08373165d0c7e2aa85792d7200740d694f4840f1b7c105820702920c7c3cc92d108ee11ec6664207840e33e464b8cfb06e63012103c20b04ea03c4ab48475100e029c76f4135826a00ce128800900b60ccc198823b04fa1b7c9da85970d861c3ca06832901ae0c8418e8305000a00cc1dd93ed2566082c1f282072ad20c7c3e88e73129231b498294ba87cb249cb9f896087771b0c00280d700121b7c13e870f276a503427f9437056100ce019815528d21b7c030806509fe4acc11080a307762efc2938bcc877709841f2814f07750f963a68b3a877742dc8d0817f22b10946004805b06660cc411d827d0dbe4ed42cb83210d861c3ca72940d0652035c18e8305000a0f94128806100ca171427f93ed012605541dd861109490eee1dd814121fe1e148d04251801209449f243e598c2354c5d78ea119c6042413b82072a8e3b1444f8ecc87770eec13a83e5040e38921f2c20b04c20f921ddc2611805094613e86c300121b7c06b805b04764ed42cb940d06520c1400286410c8e173c1b6825127da04d21b6cea11ab631641b98e9e84a309442908c5c84a30944c4387d126964b3c75c85231cc509462908d5e847709f400486df276a165c361870f0652035c02d8321063a0c14002871f0476373c6528dc7185e31341308dcd0aaa227c2e28dbd065230bc19895451a4a076c8be423b80b60c8406b831d0476329c2938ca8847709f400486df276a165c02d83210652035c18e8305000a08ec1dd825108fa03c436086df276a165c361870f09a60db4bd2888c86db11f407886c10dbe4ed42cb86c30e1e134c1b68c372f4a1cda1b6cc4d1bce) (ReplayFast.packedGroup 6 0x4f24a2d84068b9f478c8c0817f21a117160c08183215d16a63cc97ca806b00ec01a90e48b4300ec4ce45058bee180421a44d18e5a1ae4bfe441d8d8a17143864407a3b247f40bd90f087b350e4b0084d087af2f7c5d1851b17a50e5e1db87010a050206485808086ab594c4a5411f823e44d20e4c8c303910d3e822818720790aa61aa91ad030e45d2123d1fd213205748ec40819ca23932004c0090c9a02041a740098102002409b96630c9a50dc4c082472bd656fc425424781020aa20d6c73d0e7e1a341eb4111883a4a12062c2e50685020600493e50bea1b7c39081a6801351a400480c5035a044420083ef048e57140408255aca61552116d1ff138e259488541ad80125ba408840c5810208b40d68505018906b611680090222020432681ad018e274ca7f8554835b06b4b328546835b4acc34c9437035a0ca42034247848e58ca08bc183030242c2088c08100121934116811702221c841cb94fd00e2571495982550d3254b4a694397a86e19344c08652822f08b41ec85a90b4216a432383d9076600241168081022e50dca9a83968b530024a7e85a88a0b14142d0c453099d14162a384ce82230fe408843d9845a0204a1b864d0a8e26d21cbc867011d0bee4238dbc85d70fe44d4422da5a2031600494fd05f6020619c864d010250dc4c095ed13fe0f62040c2eb27ca17e42f5864d00124b442d080c50276067429d84f9080602040468ef300361714b73408185d604ec00480c5033a193496885a127ca17e429d86df066e17ac20194370dd608b41e986fd0652571404042eba9b60022040c83109f214b44de870d072e27bc04086c50a0a0dbc0ef82ea8b5343c40c59198895712ac41445a1876614fca8b450589565b7c15cc0af0176435208bd5190192151a004d46905720024a1b8329099e261c08b80a3013a191c4e493e6822f045c00484cf0a760bea08bc2b90652002426785cf0b5250dc2a384530dfa20c4b8c81172e8a14b432689812f7a168440790a9050214140f889f70f0d173e09d95ed11ca140a2d4c54708a64f3a2d0c027004a40e215cd469057114162d485a117d90d560be89fc857350dc004832905720d543268505022206b422e85cf281e125a2e7c009057250dc194835505f51416a1b800906520ae427fd2b30d32191c390890d130e26aa203d51912c10d5632395ed121a02fc04e801b079e533215cc009057219341a7c32912fe261c13742fba77e155215cd4370652002432684cf130e260405182b905f6044432942fbae325e142a342b980120aa6267864d286e2604af689fe850345d40c590c684fb245c43641dd9246266a0d6c3b30a0904fe05980b5249104d68c1818b21a5017602e91f082230ecc29c850481cb22344d640d1a6fa3dbc4f1910a801303441728008810346540c590ea80134f94068800101ca1b7c2fa887d0bf217ec968943706521bf432682b705661c3435481ad050607fc2cb83b70b9e15b408883550c2204d41a1825d0066080c4ea804f0046020409f89b904e2251432681dd04160bec3e893052696208c00482810cb2216421e8b7e826b4b4436f80d100021c3407282b3076e07fc47581350a76066c4848155137622ea072c6df27ca17d4068800110fa4b4419487210c9a03943f08111000a0b94193833104fa0ae40aa82710552077424f826116365fdc595427d84fa0d3c203428185022d3a0fbc1e903ca480a072c32702aa51a4199800525a20ca45008517132d034696880d113a60c9c32693e50d86044407287e102aa15520e3c16703ed034632692d127ca1b0c08883af0fc225ec1a1813d09fe1c2419380e506521b7c39081c708ce03444d693f90f81071e1d7813d038d25ee1938893800a0c8a203d6e72a0e224a088c5f90bd627742038539258a3412072c6df0e4204c4088801f01ca038c4fc47e18bf217ac4eb92c50fc225ea4ebc53b0a7e54524dcc9b9203e430a4dcd7b9136f05ac0b49038935314e423746c3a77e4b4432689b90d86276c4eb89a909f2387428a85469353276c4dc86c325a21934237850d0d2226dc37f94691351275e4ed89b90e061b0c968832913ae51a4500c5150a8e4f3c24949d78c9a11bc4eb49db93721c0c19c89da883b107487449dba5a257844ed89ff8a7623f24dcc005137127f60c0916892e725cc0ae815b205526e628a89b909f613e49f285f525a21b7c390864d13fe4f944dc84fb0bea0ca496886df0e42535c4fe49ff8a8e11cc0619539092527f6a9c84a6937747648a98161213126e69f285eb06524b4496289bb2552145c4dc49bb9376265e9689469132d26e6a3494e30146124a4cbc64d08de0ccc8fe89b9132d27ee86091f091cb0ebc202480f901e47fa446c9c302ce26f2329c9ad101e2394329888c93f322a4b7349f7815602c4811488d911a47e24f9cd4d012e3072248d1eb22ea0b0c8f142eb802a24220e3d6070e0e0bac21995e9002a12440e39618917722ac29488ba83ab06bc0ea49f182b605a48e349ef823204848c449af8a2223f246cc9ad0bba26bc0ad88d893cf14441b842a98552279c9bc49ed82c2058c84449e9a21205b482949e78552056c4f1c16720a927868cd91850ca646524eec5eb30e5276e09a8005076e275e28688fc93ab0ca413744a7894e47624e9c24d2555273e8fe927102be47624e6c0930ac9)))) (q (q (ReplayFast.packedGroup 6 0x41e489981612371242e78681491bf5100620097a6904f26f441389c291f346940c3916c91cb07940f69224916327dc05490c6906320c426f8c52906361dc76c46619062521a23bc1fd0381019e033805f08ed17066e884d91b8d0b3e2e082cf1161170616791fa8b7f17042df806a835706acb424249a746199c330824891bf14c48d648cda4e237a492748bb849a0cb2458c52f23f103ce09180f28f8319843e04829800a2a42153c2a712351cfe39f8319061a37e239fd62917b918a639f83150c511cfe683830f195518a61838df887f71cfc3148828819303241fd441d883a2ff21fdd665288a0fea3e0c6670f81224e5bb8307168d05a68fe816922a52236c298b7290fb614c1898cae8eff1dfc12148678aea2ff242ccf3319660c4468f484ba8ce2d0c5fa830b16e5211e0318bba8fe71d24aa487f28fdb04a43f648318d721adc35d8cde90531c2ca8d441d883a2ed23f9c30f062a32923f5c30f062a2cc21efc2e907bd118e234846300d51f860d581fb29111f6e8fe853125311f0606496ee8eff5e0476b46898d122fea38bc5f10bf219c2351c0891c911a265da8b7901d22d8a04fc0c3013d17661c9839924ed17361db83b30ce51656168843e885f188c2174057800a015c288901481fb4f2c07e4583807a010c2164535a51a552c91b40578662015a217c40d0ce10f7e173806a854f09dc13a8c9681b3025c3af405780ae1b8c99880572796039406c8ebb0a46399206cc0d900ae0c9c0728329060a076c6fa8f0718ee0a9610688b883b74f2c28e85231ced03f673f85291e0d036602b80050dc6039499893cb1e5e148c74840578dc6015c06581a7000a13d418284d301b20c6c07e81db0a2e0a9c33984372cca0a941ef8bb519ca38ac765861b256202240de88810fde1e5c2c183e287bf107435c94c9110221fc3f788010f6210bc6888cc706be02241ef442f9ed61764727441d96922e3c7cc8be8854b032c362861f054a573420e42a7800a145c2178ce525623e34153442f8b7a55e42cb877f085e1f04a6488830f0203c429a819129c2393a217c5cd171d076e002805701b20c6c07e86230e5e4d7c0ed8ce51da239a430d92b111021d64153871718ca08243618eb4854f165c2de8ce91d95076e02b872f000a036418d80fd0dc613d421781db0ce611a42ca802f0d8a1c342198013054d165618d830509a61ae4a64887f10021ec42ca85d91a12148c66b45d981e206f42508689050d165679385231d11076e27b8057000a036418d80fd0b7a076c2ca87c5064a24aa2cac623063611a4338933313ce304464083571ef9076e02b80d906361cbc27a84f70b7a55e42e4862326be08d40ed85950f8a028c9ae8971147e2bc404b81bd2191165602b80d9000a16f431180cb08d219c44f388b105fa4ea2217c72f07ad03f637180cb034e3b745fe8d1f17b603f428b8e5b0b2a3dacb3294f281fb1a8c79b40d98dc6015c27b830501fa224c00082e50e1a16f43ed80d9085e37547608e2b1d964e0c44088830fde176475a442f8dc60004172870d0b7a165c18287e11b6210bc70140d9860a13dc02b86e301fa224c00082e50e1a16f42d985970c4603645378ed11d961f149c1846911024ccc9a58c65259e359a06cc30509ee015c07e88930dc60004172870d01b21f6a3f0c1412fc10366371800105ca1c343f086b92fc205246c0827701b11f8631185b30b2e27ac6de8d350f8a5324234888126664d2c9678c3e8fb716cc2cb8bb511c62fc42e687c5298e2e3c23488810c464ccc9a58b2d259e2d8a3e0ccc7085e34423bfce49085e3c9a2e6c5970b7a10bc5f440fd80ae001437183051dba3cdc5fe8e0f01fa0004172870d0b7a082c7a381410d46396c46f877f0b991a8e39785231d3103f600284d317b603f22cace5b1dba58fc2ca8f4680af015c3514739a9b64262351c00501ca0c142698f571dae395c5fb86b90c321ca443f88791002205c78f972b08fe3824250831b18a103f628888cc80af0014072830509a63d5c76b86b901fa0c6c6288d1b256221fc40087b100ae12841ab8689054206d46da8627294903f600280e51eae3b5c5fb83051c1203f410594c710f211d44168d98854b00bc36286a3054a50ea2fac7f30e71171600d96e706e1163e01e88f8891317148b540e58662162c19980e48513122489840e5a8b603943e087da8503253cb9341c782b6071a072d45b01ca0ecc2fa87c12c260a0428340e581ca143c2fa40e58fc217d407284c109761f04a2a851106420c7438f873505120232072c7e109821f043f581312f8a10342c7887b2b725154266864d135a03944ec8533155e4a52413c1610bb91f863e089e128aa13340c089ac8f8317d400285108beb40542fa87c10fc20edcb0847e1a8b617d43e087dbacde0a0609882a8822f045c14047c191fa17d41d98507027604c4a2d82a88f330384a6a473da3fa06048cc45f5866600142fa84f70dc626bc38190173126516c24b46fd8dfa2e5c2948bc68dfb1474c5546098c122f7a005c33100151b0e38d97948abf18442af429583d20a52354c1192a5d1a6e08c8826829b18f40a642a783fa0a9a1e6c69b121d0dfe1e6837e83471acc0d142678176099a32cc62d0fb50e0637483808beb13dc32c85f48d333ee40be8faa8cb34f2449f8653a3fa05f48ec45f589ee) (ReplayFast.packedGroup 6 0x168c538421797a6119c23083df13de114c068821702a929262a4851508a658d249fca4909fa24fc08b4a4994920aa23a7c2ff068500b601685490a2a114c2c5c529174500b62a4851508a600b43a744018b16100251cc58b147128162c58a0480ef162c03b42498b1609223e0c58b0f8103262c580c884fb162c13e4a958b165e3248bc58b122d081e2c58206904b162c4124a8f8b165bba04fc58b013d24f62c5893c879b162c1e641a78b16069a546c58b28e1260e2c589829517162caee4a818b1656c2261c58b098529ce2c5953a949f162ca9f49b78b164ea2436c58b10d9037e2c580de8c0f162c303402d8a9214541fc846508c2119c229802d02aa16e60688587ab720aa2016c3f907ee0fa401643df8dc60f7a016d635042e00b42c38a2f159e26da2c3ca8110fe1ec45398529149e3a5a016c325005a4f3c08b402dab722994170802c842f162c39184330dc61c4c9cb884f1512161c2dc8607021a084c10a821695134c449c94a878a523a5a542d2b116912a0639595611da529fe0e785ce94f7188cad34a7790fe1ec4c238d8094e714a47344a71a9163c52535d5512a9a1ae466d46198c1a18645c44585829216121f0c08907c1083e107824294cf3c7c2938efc94cb0c6c475488797262d3c4438b6694c7050cb818dee94c33ba42958e7894bb135cb8780e702cd296e19a82b4935326a452d428f8d5e554443f88150e3218b42cf828f11ed296e3698a52949356fc5244a57978a149c5e94a55865655ba529c62d3041274e4e985548123024446c48f991f205f40c0915c94a3162c2e597250dca578a527cd59308e335a525cd5719aa0b4474a4a49948e03424cbc695132d291ea69855502262a2408a4a1588a628522b7c30d0add0a062c182809143615c4504a01825228020dfc065037d11c6285847091bb1af446e411d872a04721aac355139d24de36489368f4b18543d246458d7a1912522c73b0b95290e1d985392a35015e2788056948307fc15a49ad861a26b22e0c01100a203fa200c0c70802024a0b5d5cb0b81057e0af816b20a527f631d89fc947b007407f4a3bab7e0342226c4130899057681f916f02ba458a51cc65f1b1528d608d812522e928ce30f9684945309b42fd85f312a616fc33583ad2ffd239600b81148f0b23943c24945984a306426c8c1c80ff01fc0a94163928a058c5149116943f041406849fd8ce65484338490fa8aa1332072c0e500111e3e4fe878f02d6057c827468786720cc42b244cb945e1a1a14cca1f121d055e37184c91426132c02181570531164e2c98df093af33f44eb8eb094371b5c50d4a31804e00ac8a34a2f945e5bfc8d64a2f82be05ac82a43ab8ce619c41d58639070d27c6b288a2a82c727c40b191ac945726dc02e49f7936e0cc402e49b7936e418c0b691168a6747c42999268916327dc45890629453057c8854a25a2a647640b1927082cf059c7674a238a165912510c5f31fb1056e87b815b22bd287e50f816502da440250fd02b02c6412a4f4c9e902c6059481b4103820a040c02f960e823f287c092811e943f47a4090911493df1b8c4f74381a4a646ec0b2907c842f085c1c04a1b8da6365250bc66f0991285620283712a6a3d4a509c68d0d26132a507d253226a058c8dd4a0985a23572502c4bd201504465028110940f278467e4a058822105c8724a038de65e2a0b3c16720660574882416782ce056c82749b9863226e24fed1ed13fa470225bc4b71b8928060908125222527fe1cf844b26c227aa2ddc4f709ea01aa2dcc5b90b7527f60ae9082841f083c76a49f9987231840748c2293df041408194e5021927ae1cf84ea8803031c20049e7837a185c11846ab8d56365a4f1cce11b7a03a464d49e199b632a40748c96889b0e4c22649dd99ca03a464f49b986260c3465845758aea26e24edc15b2141275e78992d91c790246b7480d080c7024404996652dd25fa400d801900c6018433986392d8217424a5cacf129527560448e3e9393153c31a84a2938f1b747d149c38c364a8a204c4650c4610224ded64f0e2526e61898d1e936b0c3413089ac935f35a474d80e91dcd26b6105822f0f22219640b847510c915be308820b029225c41de80890add16161de8585061a154a4d5c0050b263ad24a0c5a31281164e2c98f228b230c342c849a9a8265d5a33cd76b1c79154e33c85528d0f47c4844815d238d078677f81e11d490f7e00083de8d0b56e4068467fa13249c40b6915287ff0ffc7a4434daeba388212fc34d04bd0f7e1ef870e82c30b440b045538d0a19fc34385530a111f2e13b86b70f950bd613a82f4896f3a5c25b8e68857f205c23a82be933b36fc2928dea851b205435a860b0b460a3477742f581e2604a0a6ccf11f16053215fc2f52e6d0a3ebab82bf051d020e18c82610105266eb668654932f1a7438746bb8d760c5c39488c710f2178cb8e49818b4633a24bdd26d095e46324b9c2750d6a154e38e855292e31214c0e43ed8c7e09a4af8416192e6058203bc093011a0324a9683ed0c4601dc20144238b16108a4b2c08920a9258636e827710c1251689e91f102b6471a495c1372e511cc6188860d0e61248e9a788852ac10586887905702c2468a0b4c16924e11b2e31e85830bf21b2c33a45f98be217e433545f78bee1804218491b80020adc34e870c921f)) (q (ReplayFast.packedGroup 6 0x27847d282f485f700b40b383f902aa041c285862105f6018c120957d1bae33140028ca9054e34a46f680f10d820b44189980514b90906abe8dc91d3633140028cdb1aba3ac418486d728be04243e79375058d018e1fc802d0a16018c1f0802d02ce0fe408380632afa08b412097ad10424d3c0028cc506cd09065d28cc5000a121459b8b5117621ad4c53422d8a4e2daa031c02d02ce0fe408380630a1655f4110822d000a142c6628240845b142c1b642218a4e3692031c02d02ce0fe40838063020e08840aa822c85f718ecbf4422dae5620849a7881b10020524310863b2afa142c38f8cc5000a2a54428822d14ba0bec64a422d85f63272110c1550292188431d957d0a161c7c6628005152a08841168cd91ab60c24168808920960cbc826422d829212144b886d510424d3c1168c93062625ca116ca2f28bd08862938ea280c708840a196f3103a1fbc28588d700c50886abe85271b8d041e110810716da2e9c002815fab122f3a083c2210a16041c0aecda71c46001433c41078a1608840ae8155020e05040aa815f045a278417dc3090112082c263422d800a05040baccfd061a35f4078945f0fa61e04044817482bf00140a0871f00020c84c50847902be03a46bd856f1af1057e00282431afa3a14a164107828235740028eb10dae057c4f0968b0f9e4dd4163810702123a6c37393cb09921524a1b987a82bf00147588eaf0e3e000419098a11d5611e42b7415d82aa37ac6e4815f195203c40028ded0d6634a415382d102ba36dc1898f3f2635057669481552796291c6eb8a3b0212135c0ae415f800a37b46f5871f00020c84c508de708f202242d1822d0916421c0af90608443142c17d822107c32d945be8005171603a45a6422185f60f8411097ad10424d3c1f1800506cf11640748b2f04ea52741b343e3800a0f8c121846181d22d721f1d7ad10424d3c002845901d20f8cc508b5888b321445af422188fe1c6c5b9800516ea1acc1f18b7131422cc45a5827305a250dc1948dbd0f7208821f1c6b3077a0d7c2d1988b04b50f861de8baf16d2183c0a783e1166e09d41838553129218b4a1b8bac87c362845a88bab10a215343e8986b0c620d9e194822085f7055428582fb07c20db400284610483119c105830d08fe050c0788275098e0f5449487d10f9e1f4c98288010f62207c3c08367050e14240b88357036a088c0c185df2f460ca41208c4886db149c2948e212796384217dc50b02aa0f840a182fb061a082c1b685912e4251bc6a9436d935a082c1868585011218741b683e310a20f5464943e3877a1f443f783e30a521944732436da86e4f2c194852706d90bee0a180890c3a0ef417d96f3103a1fbc22c42fb865234946e7861d077a1c6c61794370412098417d4467991e03a4661445d8a5239721f0c3e108ba000438f8005293e0c84c5085eb08f2050c2338d211aa635046a1856f861a168c8e2447994a2211c4e6446788c203a4293887b1c5d118629385291b4a4f2c6d0445d9b4605241868321238d0f860a183e12de620743f783bd0c3a022422cd88b07c50f8619483e11a4a358c4da8c1687c3527c2f5887b07c2149c6e38e851d410f866178c610ade31620b3c02d02ce0fe41f08bd3005a059c1fc83e10a1633145bc814f171e2ed45a48275060e62721f0c50b08b218846f88eb52f0e2754186820b098e527c67f4063877a001466280891ef60f840318cac88b31164285845d1b62082c23f871b198a0014a768cc71cb203c41ea82750f7624a43e794a10da2393cb3c8e5488bb11640a1850b11ae001466296f3103a1fbc1de80890c3a3dec31980631a2111662858dd51c5618846628585061a082c4d680ad19ca18ac1ea825d0d921f4433884370b850fe603a802c80c7188496b86c907f20c14031904f09325302229c597111d0fe699196992d810ac613a80f11ee5059e016850b0a9201d40b382b107cb001479542b1800a0ac42c98eb4856305540a1966512c90a3e4f8816282cf00145c78bfb17a62fdc5da8b79029e5eb4b72882117d24d3c96b98a1060a52d45a4402d805a15240eb8167051e116cb3e957d286e0ca41c382b12d122982158c6af07ca0ac404b852b176e2ef45a9875f16d50ac64438b94851f059c1fc81d7005a152415482b106520aa41479437070e114c2d28529169e11e45b3445396362c540748b12870f2ca45cf80970d090a3ea1b843708b2191c229845d2796045400f80170712027414783b908690a3e1c3828f0b4a149c5e18bbf16fe19645de438797f2090c5f68b7516522f045e786190c62153c0a7820d090a232a158d4370e421b7c96882b10a2a119c2308433070e213a147cb2b164e2c74592828f16251a165f68b5f16ea2ca43af8bce8b4b2f2c5e68b55088a2f421c3c3871512007ca0343f982ce05521fbcbc116a62e940748b6a82cf0c9c016415b82ce12bc256815b28210ac635295930226615c38988a90561075e0eb8549005a0ca49e7851508c20fe4a1b832702aa0fdc37386852f810fde51d855483af00b42a493cb08a624fa016c1d7005a3c921efd40f022d075e2a485a503ad096622d9634842f4f3c12c891683af00b45e98549005a292428a83e907ee0fe410b83f103ae3c7c67f8f231d6a29dc53541d788a610dc0eb8f1f1cf63c8c306862f2aa2220441186550b2e) (q (ReplayFast.packedGroup 6 0x4b5c2e581dd016e16946fe41dd83ba0cf4407409584ba382c61e8e0714fe167c04a885a8b030ffc37383290066044a1ffc33106520c9c12e9331256650dc6de83ff25ae382c61e8e071b86025c7a643ff864e50dc6de92b306720ca419881850b024cc4adc825d07fe06b42f493550226186426986590c6618bc2c8465986624c7405296e90d0d18ce61d8dff0486370404b958c8c5f1b6c3178523185a625c6df462f9b9a373c6658db28c3300b40b385e48bd304c401680670bcb0b3c2c8c59105790ffe6de8c3d1b860ffca4245a58b3e16646ff4581864e160402c4591a7a2138a2c0c33106520c9c19c857b0b2230f461d92d7186e166c99885cb0b02203a2c8c57b25c60ca419c8a7f0b034acc95542df82f246d20c2c329064e0ce401f803d00821be40c28dbd11ea29fc4bb4185866a0cc419483390b22061416f8005061e267a16fc6f9030a264401e803f00a601544cc830f133e4b5c2e8898d0b36203a0c2c6f904ba0b7c2c08185123e03a4481458195c603a452c4185841a09dc36d81cf0c6a14943d0879f26ea4abc16492db008200f40c242df84ee1be4020803d000a0b7c57489250db6073c31a820d0a4a1e843cf9375255e0b2496d8185b10a061485f42df8622122c188830b0dbe1bac13b803d041a169436d87bd039e18d429287a10f3e4dd441d92af0592160496d811b0b2e07c416f870d0f8600043b498232eb605e446245a58df223222c8c03f06720cc401e89fa8adf1c644e1422b8c361cacb47822a8a4b4dfc1a14509807e4e6a1ddc435077610aa271c3cb1b960c9c76043cb9d82138c2928447057a357c1e58ebb0b3e60cc0a78ea8888f1b7c6af8277088e3374000832905ca3174386820d0b2e142417987d126964b3c292d4371d71142600296751d7d0f2e7608d5f0a121494b3b83cb1751149652686af0d6e0af44c58eb68a133afc2238cc519b9111e76085092796111a284ce9d286e3ae46af830708a2138e1948c5c898b38cc1a6c4c51c6200141938e2f069a3692262c4c51b4a138c1888b7e89c713146d28d3b04ee138c71786af0c362dfca1181431c59138e71992d11c2614a471644c5864e38ca229c02d0a850ec69f6850b08ca15cc36483c906e219cc31c960b0762006c2e880610119091631085e4814b50dc0528bcb048a02949e58529173509160528bbd0a4e2f2a052c0a5048a02945a9840b8a4e2d52122d3cb169e14a45aa40a58db6153c229871d014a00141058329091618d40e784e3098a18742058863048a17a41de8bcc848b09dc3a887bf269e091416481852611102e105824304c2102c457830525ae2f92271c0a5000a559c2718243168a0984183840a89c703a45d78b37060e2122262c1cf17122e2cbaf930f2ec5114e1938dbd064e2d2c19380a516e600145ba886307ef0ca424540a587ee0014052943709ad02961fb8cc50c4218ec193800510be2dd45a58b311b7a1cec13982d10dca0c1419480a506622dc4229866c87ef0c9cabe832907ee08b61168b6c87ef001419384c513b255f41fb868b0c42122c27183052d2a4aa2271c20d08a22d445aa97011699114610686d9039e1142262c52d198a0c9c00284c510be2dd45a58b3116d25f9436982730d6a0b44ae58b6d0a1e5c4c43586fb0a36165c99a8b66898b331400284c516be2d145d886db179e1b04c1744c5864e00142628b550a36138c5a744c581d22e9c0748327000a13145c884e3a79614641fb44c5800a18ec43d84c489af2fb45ad80e917591316178852507ed122e58f9587163e2cb437392b30a522c62242d505115911e6317884488cf149c6ef445d80021b8c17294790e1a13dc3e2445990f60cb21fcc7eb11250f8e1f1909f031243f21f1c18302fa42721b0c4ef09e6254a083c02d0a720bd427984ef0cea165c4a984d3043a1c6439285152e361cbc2b98639065a0d84357810707c50d865438f22820f286c29481071ab239a474692cf08fe4d2c1b0887119ae1bec18d969a87c71abc6c08bd31e3231d496788390e92138a1f0d78709890db631e843086cf204cb2f93e685eb087401682f5130e51a419282fc867b07641a142f585ea00b2120c241064e1c8c392851511a258d2189c6732c0e1d3a120c21d005a09044c3946905f901f6051809d003601f4493424186520c4c12042fd87be0aa2140c5cd13f9087601684f128d20a0417d84fb09f20bf4004833d043a3ad219ec60d0012134c19e94e514ae62b435c836719e603c4bfe941886cf1b74084852719fe03c47bb88c6867b1c8c18d80c5104a58b40fd9501067a155217ec281005a13c400482fd1b010a06140802d05f60c9c2788a6686a726746ef431385fa5dec933821c85fb149c6ba42fb805a13c417ad46902aa0aa2140c2810b6600b429c84f909f619d2140c02d2cfa13ec27c84f10a72032c4a986750e2e1c0c384870106860a0417e83532df258d2140d67d05025c6c19642818e4a14520e9c48f03a60a02120ceb51b02499c6f842119b92316caa78cda82eb306c1088c7082cf4c4c1d3963726f65f020afc52708b905760a786b904ea0c2c394800d10f2179ca4d41078a52315a031c9bd068500b61fc8063020e2db45d3815f000a00b2083c063005a0fe4285815d00c600b40b383f9020e090417d81072afa055400289af02821c74662817509ae) (ReplayFast.packedGroup 6 0x834a4e87d1260a51cc0e581cf286e3a2a0e5c27704ba0784a4e87cf26ea08343e8930528e6072c74a86d7029e0b2411e817f02aa467a0e5ce950dae072c05b8a4b0589078613b8c731cf208340acd4730f3e4abcb8192da80fb01f41208109030a0ca4193833903c2056410785210b21083ea1b802d0a7213fa0acc07d048204240c28327067209c4c328159041d09c603e81090b22133c418929880fb09040c2833106520ce403e84cf0b2209c44e8980d07f509c619c832906620614120807d064e002c32384cf035b16443908155014a10040a088df0f1d01f698e84db286e12140d68987148601f2120c24128d20c9c19c815513a5090619492ab0672045c27e95b9030a121419881630df9064e4dc83f88213002c187833106520c9c19c819327964aac8f890db02f604220c9c33106520ce48f8819303b2471c0bc918d0182239404e4193a3e25ab40c9422b890a51a42444193a38e13f44fd410982aa471a031c9f904850166005833506620ca412e805900c6042428e8c1b1afa0834357830f0c36553c395822b192e21e40da8475056a09c4802410980c601640058185066a0cc41948327067204240c9957d048261941a441939aee0af40a786af10864d3c442857c8213018c02c800b065204246bb82bd183a1abc106856116ad042602c8d5300c6002c0c2832906721c840ac92ab0212002427986e709de50dc4b681930002045c10dc43b2701064e3068193022e5444366859f1842553c64d410986720614242406380b2002c0c2833506620ca419c80630212354c2928d77183a0c3c10688b91abd0426136826b02120ffc30d8c992a9e3072031c6df00b2002c19a833106520ce4031821b2662354a10dc52d0dbe002496882ac80c714b402c800b030a0cd41988329064e0ce49e592ab00c6354c220830f21b647c40bd91c680c74f2c955826d04d6262c22e85bb00c6086a220c32927964aac19a852d0dbe0164005833106720ab4a8882de86934aac3928349090a0bd400494690a8e354c235933112a61a7409b82b706aa0fe44fd43499ad614ac6a6406780ce059a16fc30f13f50ab612e947d0e1e1c4c3568597055a0b7c60e8d4d0e66326216fd3a706164c5c3188bfe84371c944af821b061e4e9a10dc9f31b06326431490ca80b30164198957d09b635fc2938d7280fb01f44864059830a0ce46a98059000a35fc10d81590a52355a10dc0050a3a361a02ccd53001606141988329067201640ac834925ae4c7410d85291aaa353c69b979f1a8d086e38e8c1b1afa35e469e8d5d1a9608342a6860b301d05669e582de80b3016415e93d11abd01666a9800b066a0cc4194833900b2182c0ac93cb04364b5c6a7851b1af105666a9833906520cc419a800b00b2182c004815925ae11046c78d4f183e35b49558097277905662908d7280b3354c12e805902b24f2c00484411b3635cc26c91fb1afe053c8ea833d09fa43bc0bf919688834f2c00492d71b1e35b426c91fb032202920accd5302b24b5c6a78c1f0c6e025c220895082b3354c6138d570d56083431894730f9a196a02cc05902b24f2c0c9cd550a5235f20acc0590a4235c202cc55d1aa6168c02c88e911da056460c894500121b54936929b23f6495c4a09669024a064c14881e90ffd05669e58c150a36306a02cc5a30d620974318865710ae215442987e3102a4abc3ce8563036a09740ac820d28e601646b4814f293a4f8413882b5192901669e58d4b041a053ca4e93e104e20ad4648400b830a0cc419483270672002c02c44dbad2a1cea02cc059120904264c586df0b01025638787130d5a3f1202cc0951a5e01642928d3080b334bc0848d33182618c412e86af262e167c02c42df80121212084c00525ae4c746988d2d1a52349469096e502862d2a04ac63b012a34cc641873a812b55f4693824130ca14ac691400b830a0cd41988329064e0ce404a800505be002c01985a50a664b4417d92ab0ab213c416381131bbe30e46578dbf02120c5426d455980c6152a299c70b25a24aac15585cf2f6e183429983150ab21fcc600879f2975173e61c8caf2f6636fa2d2c2df012a00140c283270672381c2928df90b4a4f2c2908de08b4b0254002832706720ca40c282df1c0e30f42928df90e164aac15596211b85149624282c789e20022005c095066a1b7c000870d05be0ca4019859706620c9c19c825d0b4a002c44f8dbd000a14949678c3d187230bc35c82c68a4b20e441f87490ea2149461e8c39289230ba292c1cf0a49169636f87211515149631a82090a491606000947d11861c3409b87c487ff2424016806312b50b7eb3e8095864e01641ff826d030a0ca419c80952afa0bf4a348484812b15ec971809506620ca419382df18762dd40e7831924610b7e2c0857b25c60cd41988329064e0ce42d281cf0c6a478c91482090a4a1e8441d92cf0de648d4a3485cf2302076416f45a5986a14846184581aafa0ffe04a833506620ca4193833904ba50dc97183ff1b791216016854487ff07740e78c3b18721abc2cf82c78c5a4c5a0eed1e302fa060c8da833d21a102de0fa8484812b0c9c1ff86e51b7a1b9c368868d066a0cc41948339012a09b439d8e0b187a378410481cf0c6a042429287a126ea0b1c65888a105f9025619383ff0dca36f4971833506620ca419c8581012a))))) (q (q (q (ReplayFast.packedGroup 6 0xf8a107c21b098251a20ddd7730e2505b6096813fab72043c14182b680b30164028805500a6013c779405980b24364197805921b2408c86d8335025f08940154059825e1704852803f216204fc02080590d36046c86881e50e6d04be0098053051604bc0e090ce825f0a2c097413f8086439c01f84b5216104be0288011025d026e0f282c31ebd01e62c58bd2805701e48f3802b230a06ec03c91e7005646140c590d52a6a026c83b913102da01e48f3802b230a062c86a809b2262034c19b923b2b66095c91282c30f0a0ccc09f952882db05b410741a983525832107c333247d0786371870f2542213a09fc293247d00ae09680e1236e00ac0c4836321a900ae927802b249614ec0f0402b8056461401f84d3005a04fc254802b29b2461209fc02b230a00fc269802d025a4d54115802b230a00fc269802d0a7a08f410891b720ee01bc09f924909a614b4898812306660cdc91f923b07221db43b887650ffa022c4f584a5041e494211ed1b72a6a062486a422b80564614115953521aa1e640c491b6845700ac8c2803f09a600b4108828901c30384a2c4211805656e48c2402b8056078603c91e6805700ac0ddc187236d01ce00d894c8057493c0159247042214b429d924b00e6062c86a4073ad0644c492495352b664fac83b864b081e04fc03983d304be05549ea851480e70e7c25780d30232009c01b844b2dbe27fc3fc877702160b4c19b923a80570d5cb41802b289a14ec927402bad0644c408c8211249201cc296822b005654d483b813f249e14ec0f0924a805708449249683226204641158073073200ac01b852d0572112cb6f87f90fee077c3b587d90d520d9414581bb0f564822115c40f27d6105c86a407387a60f6c03942118a7a493a039c07320ed036e06d93428137062c0c390d5236e56cc9f5809b0ba901e603c81812309083e1e983db29ee491a03cc18302fa43548db80e1280e01e40c6874f02a1080e46984df0a010786257868e83ab08144a341cb825209420acc6310b3e266cc12414d8c864cac303932903a9052e334854a821313c4371814b11de1a4c20f8713021219cc235846d086504260a684f102961c4c10086e311de1a4c20f82ed005a25f4084414d89e207820a5c005002a1454278814b0b8e17242d989390a8a25e438a40bd89e2142200ac01508ca02f438085490f52056405e86e3039502f605e84650a92053405e81e18a121ea20a6c46503c205640a683ef2a6a0db4b1a41e188ca150405ec14d002a17242e384fb017a1c0c065821b09e211940f095d713961554189815483c3056427881cb8f1a58d20c2c03f0aa905360a681850f5205340ac878d0a1258d20c2c4650a91056631d800b0ae5053600a846514f613c43809331029a58d2017ca9d0a52289a00ac02f0f525af423285f9002a1024028805300aa3be2017d6bd08ca17e400a84090a9613ec27c802f00a63be2017d6bd08ca00542a584f90bf210243118403018e24240fd965b06de006c9e24015802a11940ac401588ca188c33596bd09f613e433a826b030a005400985c11df210341b7802f03820cc448d418589f213ecb5e86230cd608043838ef9081a19d41728015002611dcb0c4159ad7a15241a093e882131c4c1a0854a812b12ec25c848d091e1a8427a86e309ee163c02b84f10952103c21585f10c0a0f1c954889b0a1a4a4c927928d250246642d085d901760d1c01587e9012a077c02581190236454c92d82e72da5025627b805709ea02f44664059a1a20b0c858400b80ce0014005805904ee061419a833106520c9c19c825d012a04240ac820d293a1f4498294730396078496882fb2556354411541e1888e245436d943725a239f20e5c1cb25a23a0a0e5d2d103c213c40e541e1a5a200b46a881cb8a4e39b20acc1090652019c002815925a2083a0acc00b06720c9c1948331066a0164033809504ee072c0848067030a0ca4193833905f635442a2800909f613e44a9852718cd042619c832706520cc419a8185001601640338095021231ac17d8d510ab2002427d84f912a631ba084c339064e0ca41988335030a002c02c8067012a001413b810902b208740e5d7f7088d056678592d1005a13c453041098016083402c8067000a09dc12e810925a2056473c410986720c9c1948331066a0614005805900ce025412e81cb03c20024968820309f613e44a981091ced080eb3e8f0683c30ce4005805900ce0c9c1948331066a0254968806728fa0164005833904ba07820e5c25d2796072ca3e81e18a8a39c467a830b0aa1072e12e84f11ce204261878550812b147404a8005021214847744109800a4f2c2918e78812b59f428e81090dbe1c8412e92671d5e18343188211012a000400484f509ee1c3410d820305bd06b62908ee48213001413b8c732fee316a03ecea127963992033c00b06620c9c19c807d0212078411e859100ce06b403e83390212078411e832706520cc4005859100ce4f2c0e5870b0555019e9e586e70c8218ec033423d80fa04240f0800b06624f2c3738327067216443908155014a069c0a089cf0aca11ec99882ea83c31b9c0c2832706721c842428155034e1962033c067059d06b60d6980c839706b44e8410982120ce4193832906620cd4005805900fa072c12e93cb03c2083e2948c54839709749e581e104ee) (ReplayFast.packedGroup 6 0x2f4a0e3c0750027004ca1b81c68027004cabe81c789e21a22009c4f10026071c2788bfa838f4f2c1948386836f02945fd4013836e004c2308b72802706dc27881c70026135c0db84f1038e004c07486b309a6153c369859f03a21bd44358b61014a559c5e988f1169107462cf862d0da606dc27881c7002603a435984d30dea21c441181d10c1e1ebcb9a8655086e2d8405281d7091608344e48bd283af13bc27880a517d22e8c49b864b2c3d07465c680a5171d004e35984d310be2ddc6de86d30b3e4fb45b286f50c221ebc4388b712696208c49b97350abe26245b3848b0c96004a0e3c4d3038e20246de41c789e21f7426b41b789e2134c5d88bb52afa2ebc0528bb3286e20245d640078706001a0d3c5fb0be6030c436400f801e086a0d2c00f08a506160078484820f003c0834177801e11720b4c00f06c1056e00782f482a7003c0eb402d801e00b20a8c00f043905360078a28826b003c18f4129801e16ea08dc00f0b7d03b6007846281d7003c49d40e5801e1ea205ec00f052d023e0078932811b003c2f04031801e00c2042c00f0bf901ae007898e80b3003c3e24055801e25f2029c00f12cd0146007933a809f003c4844047801e2562021c00f12a50106007894e807f003c035403da88a548a017c6af0c1a1c9c43f88151102208c9a5854f0c5a167c47b88090da65bdcbab8013047a195409483b92cce20bc3c58237034a0742009c62d0b3e294caca865480230a3c0b4400f80a2160c021803d007e00bc264804f0022003c046836700a61be40a985550a7a0c9c02080eb0026011c54189f514fa29d422489c080a7010c01f802f09922a4c2938ab080a3010c01f802f09920144293852b1439014650c852914e90106023814302822712017c02f0026011c028804f00860044007803d007e014c02a81530aaa067429f853b06ce01041938757026a050405e85ab106e170400583370666177450782b701c90106021800f005e013c028803f007a00440a98555033a0d9c51f8529156100be028804f00b2067429f853b01da003c023801102a600f4021805900a2013c0ce853f085a14ec08d808f0026010402980550e421be441b8327005e04d437386490b56170400585f5066e0ccc0428827109605da09ac013001204d208dc03d007e046c41e8554826b2a0c2958a2c8237011c027801300a2010c01f819d0a7e14ecb2b800501da0b1c1938a8315ea297c4ca886f0ead03b601e8043085a044451f40eb808600fc8e991cb09624592009c059008e0ccc009803d007e0c64bdc408d80a2013c0ce8058810b069c15b4013808e014402780430022003c009805300aa021419280eb000a0c7466293d50e760404046868d0d2a03b42e8815306061a1c58640eb810a0c9c587408581d6001404240eb829a0216326811b124a0214023804f001e02344f2830d041a004401e803f02a2050417b87d10f2e4c140758a0b0f1a28dc04b9473217240741118333216a42cc15781c7213903ae023804f001e0234020803d011208bc80e8239208d0216023804f001e02344f2830d111601440218011002600f401f805302020c8c4b481c104ea05442b29065028206340ce91c31ee606dc82690b9237e14b429e80eb010a088c04b88750d0e04d20a6c11b198a003c027808d029a0614497827502b50616662804f001e02340a6827702b73314023804f001e02340a6820b061a004c02981c1043200440a880510202188438f8043007e0154343832d05e61be431d8ff30fa217444fe8607282a4b5c36497a3086e0fa422c83332d0e170c0ad84c4829b014c02882ef008e00440078151020225dc4ef893505a2034419982988237011c028804f0022003c02982690c7e02340a8811b13ca25dc3a58005198a277c08082ef126a0b4406896d50a7a067208dc329161e269c0028b0701d229ba072c05b12b9026e30a825e8133046c04d409584c200aa023c04711b602944714047808e238a02cc83d007a0612023c0470e4a2274194848b064e228c37c88c9119e55f445a837308a1011e02383291121011e02388d50df223242cf80530c9a01542e98041113a073c91c4047808e0c9c45140478652122c0238051009e210444c800b28fa067407280c4808f011c45182c70dbe0144027805300aa0ca4a3c848b10822222023d2d1115600f452a809700b1008e87a81810ab5001e3748643265652ccbb481f9076e001c2798099127601ac9c2842b01821c5a003c0952f9e04c4a59966f0dd2190cbb494b3076e4cac0fc80952f9e04c403585b30e060aac0a68457000e4ad4aa0850506fe0f3c52789b7055a008c1428046829b10ac3008a8c812b52cc1db932b03f21ba43219769029a59bc03585b30976025422b80072c9a045a0a6c4bb0d26190c09d814d085652342f88252829b406c34994b3029a50f43318253a7b2143439e414d8d421a4ca59932b0c865c9445e83c70c4e10d4303825302990256349809508590266a5983b7265607e437486432ed213c49f384f3296224ec035842b085a21742f88099112a5414349857885733e2c1dd42ad800225d42bf42ab870650ba144c3111e2e5552138c20b061e248c179425f88fe0ef4a10425199fa3474294852719a64f2c6774241a3d605f48de423d83da07c432b422b814a2f7a10dc71f0c42260a108c5552b72)) (q (ReplayFast.packedGroup 6 0xeac03bc4c92c6900f623287230a760f2401e96030b8a01da082c02f00de01d404d971b08ca1574045872308fe24c42a6854909a659140838c8b17b6234430b820909423a643d1880281df53949758548813700bc037855d0a2222fc2d4402f820a063c00280ef005e38e47ab402f8136063c0828005005e022c23f855d1262054c0b840ef805e06f40c7809b011603bc18a92b1110221fc3cb87b1273a08241118c2904e60a1cab740ef820a00140178617031e15740458f57191618c40778f3702ba3d4472396ed074905760028f570a363a640ae88570abe165c7ff415d800a11fc38d815d1b3d03be082806f2c7a063c017809b011603bc0b8cb792ade2fdc5fe8867044e2a12077c61708fe1574498854d0e3615d40a98f5719161b1c1048c4d1b3e1e543c880ef1c8e057474c415381e206f47ad92b10546165c43f82cb100206ea082c105005e022c23f855d126201bc0d18f5717ee31443099419062e50a443f888306ae20043c081430a3a14a4250817115223a4c269818d02a628520d1c08b005e063c08281a31eb25a4c64441a388fe153438d85a310d230a42d1871b0a9a11fc4348d9f0c62168c38d854d08fe21a4305855d1262511c98b8fb50aae220443f826504c61d6441188010f622054146865503462694b0b87c704520c5c43342298d0608a424c86f1053908a626882950ced089eb4786c6820b026c12f802f0136022c037855d01e201d47048e0d07c205542d1821b0a16441c8eb97250209086e28e8dfa831f063c03a809b1c12063c017808b08fe153438d80051c1a260441586a71a69063e017809b01160c9470483e11c1e182c23f871b1b0a4ac47ad800d10fe165c2cc83bf1b7a3714a598d35138e378a0aec7e3138e33a4bcc8f02805f12cc0ae8d1b011601bc017963d1692063c64f41cd8a52335a0c7c1431a3e182c2ba94c90a520034293888119ae177c679934b0c96523c9f397771a2d00be68e815d1a3625ac4b7808b08fe1574498806f0a9a1c6c294852719ae33cc238864b291e347c9f38d170cc20dd401786d311ee21fcb5989a882bb026c6598d1b011601bc6088b490a3a342403a8d1f299214a4293888119ae33cc9a5948f1a2e5a3464f40ef8e360efc23c409b811601bc0a780ef16922fdc13a8617060e082c28e809b05f22f7c3e8963d0eb226045fd40ef811623fc07782f102aa053c03784b3024f142c8ec40ef861a0bc40aa814f0646471a056c0050d11026e0ae8bfc811715740568ce500de01d476e8f5b0b2e149c2948ea71cd252cc7688599266a3b5a043d81d0faa0f52037c22701361afc2ae8127015a021c5088a0d1b62185c0de8275060e082c0c7808b273a5b6c0f7806f01de1eb4150406f84160c1c0de86170d3e1d8c037823101175f643c8406f91fe01bc045418f88fe0e8c1ce821a80df0c1c03783c504a5021e2ae8127015a089c04d818f0a5a4b640e688e1010d07360f781f1120e2de2043cd151066201435f823d0c2a0ef41af87f107ba11fc0de8645074623ec043802500961fec294844f0b46149cbc5418f8c2a06f40c788dd1051063e0de86151f32237479b41278aba049c03a841c824f089c04d86bf00ea15d40c78e2b1422283472d847f01e2185c0de81430a3a5064151800d110221fc441852703e2179c3cb88010f025b6c2508171024e280a0c7d2d914da29a476e8089037a050c0e682c11102063c3f787970832279c114820904cd097e03a8b7884b7001cabb42278136089c12d8f5b1db9096e3cd82278136089c7ad8e5b171e03c403a89291b61089e6758833100a240441588172de6089c03a83e0844f169c5ed409b998e339404d8ceb1056205c12d409b998e026c6728227103a096eb7981431691089e2cb8ce50c2a0d7c1de87590fde342c1ee81eb07422474672835f0c2a1fbca6283bd07ba02d421b87591a1614b42ae893112d625bc2a684a30c9e18ac20a8d1b0d2e1e0c68f823d100221fc1138728847b11fc1af89010246127204dcce504b6331c684851b19ae11fc2ae89310136352421b823d0b2e24b468d87931a3d096e6638ce51a121574498835f077a134cae584d504a233cc371852f125a096c7b68d1e84a711fc10582752d020be211ecd090886331a11cc8d10b5108dea7292eb005908be28e851e8447088c61885271865088e61f8c330dce4acc2948c2c843b08341848275014d086e35e974f09390866061827c83a307446218e2b03f20d349e58e11012e0c9c6d18d39286e389c3af814683f3149c0a341d1865238aa0a3cd5d038e3acc30d8ba703a2372475a8289028d075e163947c838f071c05ecba700ce02f41908cda817b019c0e88dc902aa05041978a092379019e0e881d71d663724c3a92711d6a02f40028eb103a2372496b8eab1aba019c662987119b5019e05e8eaf000a0ca4033809518b5051e1948c5a817b14440eb8eb51d6607440a38eb102a21b7c29d94790179051e0e88dc90d5e051c6ae41d7800a3ac496b8eab1d6a136c75785a3174e07446e4814103a23724194943718b63574c198eac83a30c9c75a41c7800a3ac205ecdc919b60d74759401389e2134c00981c7017a0c9c5fd8bf717fa20245f8800700f102f60e380130e4613cc27784f12afa010c0e88ba308b602f431e872f0e2e10ac367841d04fe28120e8d57d0a52) (q (ReplayFast.packedGroup 6 0xa48c693eb024501de1d681df034604e401f4011817200a44bd801080bb0cdc02e4011802201dc014833700ba27ea008c077002202e49368029231a054489e80d30232009c01b9255013248c406a81b11022572c938802d2f72061c05f8257281e471a06ad255017249b4014918d02a244f408c81a324c25f1c273880b101a1dcc3b4869b059a54c2008c0b924da00a48c68151227a034c08c8049073e0e6c1d1839502ba49a4930927324ca004409a925501aa042c3bc87750f921da406c93890d52138416d40d9abb220d41f8867e81ab00a48c68ffb0586047c9184077817249b4014918d02a244f40698119004e3fe47fa81a903c2126c24a80d524ca0e5403b876b0eee4dc4b2e80f32a1a13ac13988690d4e0b4c0f58fe680ef02e493680d524ca054489e81a903c249c4014918d0ff201dc8f88179238e27ec0ec802b02b2036401695ca80ef49c403b92690a7a022a03bc1bb238e10dc05c926d01aa49941ca81a90052063c225844f00ee132421680352b660cac52b40d5817249b40a881a903c249c4be38029231a58041e983f107fa49a4844839f035e061c8e380d50ec61fe4b0d844b21b6103c9f540d5817249b4014918d02a244f408c80270eee4dc4b2e869b01aa13aa0d7c0b9035d078605c926d005246340a8913d01a604647fd8f6901ea0e7c1cd83a3072a05743b3926924c249cc93283f30ee6109434d811f24620b0c92a8219026a27ea0d4c0b9005225ea06ac2d324aa0d0401581e303de079c91892730352485205cc0b901a905660f181e72462201c90a40b982b202e202ec1512a6a017205cc029231a02e448780050a2249c20ebcffb27d656cc2148916837700a40c3918c82af14f49e44151805203548c696830247061c8e340e187a6143a06ac029231a02e60c091f0816b054c01f40b1875205449a9404b816202e48444029805247c4be4817d238e502419e4029ab7200a201dc3d329b500a601490db031206ea014c029227a54d44f681ba805303848e38029211254d40c490da8053012ca6c84a924da055c934839f0a5e44f407091c701aa3da4be38123004e02d40f495fb07a65804932803b0822075c3fc844f066e193492a81e10052068c50192152a0649ca0f4c76303af012c936815724d20e7ca6c84a90a5e44f4091937109d603848e3876b2eb603547b497c7004e04b40c490db066e02fc92a93892fe20b44028925524da07cc0fd81ff246200ac93997f1007202cc1d193ba839b109c932415782ae04b49e4404b8096056629d9270809704b49e49469097e49949348411072600ec25d84c1095204b47fd93812b72007c071913d004e0ce401580bb039a49841a387e9066e49540ac8121009507361d796e71152141a0acd25503ca07b40f49231247e056490a41bb81c2471a0d1d25503d2068c90a41afa4e200b404540b9817202ac93892692a4a436a0d1d25503ca07c4918823b24e500a689e8029036a49549c482b303d208cc44b9456831f103c20993eb21b505c614182b482bb0e541cd9265069649820acc1fb0496565a0abc53d24e1054e1708f9d0569054637086e90a05047e1a5842507e658342c481af0842181a07ec53b0999011e0fa804681b304640138037072a35ba04dc5912cfa001404d8f0b279614a4741409b81fa183404d808b09c6244c06c93cb064e5ed206cc60d0136022c2718913064e379204dc32901361b9c9988c768137026c19483270445026e04d8591000a0ca463c409b81160ca41888141183a51ac1e5934f110a1cc2045c09b0116122a04dc32917bd022e5ef808b286e2f5a045c08b16de2f7c5ab822b01362ee49e58b9701b22f1a04dc73f08a1022e1938bde80ef01e404d83d30a2a022c03b92930652122c9e793c68137029403c408b9746022c0528ba081172e8c0458b9f00ee183c194943709162e6c0ac8b4e81172e8c1e9864d011611bc5cb8fbf0e4a144a045c08b0c9a0b1c04d87250f6d026e1e985410a8a03340ab85672b725f345c8408b8dbe01dc1e9864d17260024045943727ca17ac04d85410a8a03342b384730ae22e649f98b908137054429e9291095e12b48ca92892b3e007c1c6408b972614845cb4077887a2e8c03b832716cd01de21e8ba30652122c5a79437173601dc1e986ff10822cd422281d7173d01de21e8ba1087a02945d1407197d200f600d8bd2806b00f45df803517862f145b580772cfa01c45e04077806a2f0c1878b6a80e31abc5a982770652122c30d9860807b00f4245807117822f145b58bb7286e053c5a99835177901c601a8bc30c1a2f140048b6b007a122ca3e954f167100f61948bc4806b02945e2402f8a7a00b200dc01b013601bc017801b0e3e08e200dc55d00de00bc00d80770286022c0aa864d07a6119496f803d0a16091498e83b10792473c1b88071276e0cec32f833f02060df485d8377023e23cc8d48035239602ac226403d80de00bc23280ef00ee006c42c814302aa00f4191910281170054065823880ef006c5bc8b4904ea00bc045847f0aba24c4037871b25be0c1c1eb801517f601dc5fe8105a63a0ec419f8a2280ef153496e8f5b12321bbc3c4403d811603c40e6401b80ea00bc037855d0136041419c8465033600f439188d1003619cc217837d2c16007ca2c807680371c8c46886232c06006c00b94590672) (ReplayFast.packedGroup 6 0x146d780051bda0ef46e880d92de620743f7810931423dec6ff4109800a37440818ded01b25bcc40d880108fe094436080f1120212846ff84d325ae03ee199802c818b021c00280750a1e2dd40818dae816b001403a8dec810f021c0028bcf016a021c0028089018a62840a38251061a082c17880d9098d0316043800513ae0c3407640b5810e001471e4087800a021c96b98a1060a094413a820b016a2e2c0e8814907aa04343e784390a521b4463e8e58816b0014c50825125ae0c140db820b0d92189400283d50b0a26b43e8862b04ba170c21b86510e96090a043c005036e082c062847f000a02d412888ff010e393205ac0b501d9031605a800517623b1c71480c501db0c8400840c5826a094205ac005061a06da04ac1430282379a042c0951ada0214abe8d8c812b149c6bc40859b260ca40058095183d01fe278818480d70c3400840078706001cbea84c92a66069202cc05500b203140d285e480d301a403088b7007e0214520405980b209fc02a8a21060619cc38b80010e4657ac15b9607140a5be4a04832527f2045a02cc06b00aa003c02c8137034a0b3c0454059866a01acadc827f056a09b4192800100b20f7c181406b84fe0cd415b4059829a06aa02ac05900aa05ba02cc055064e096202ac06b00b20154066846d08d2528c2c8850d0fb5015613f8055060601fc17081532d0623aa03fc07f04fe0154181935500d600fc1d384c880ab01fc13f8001042a0154085814d0386296a02ac27f0bf617cc03f80fb00aa033419b803f14822c3202ac27f00fe02d40a98054816b17ec03f85f301f603b403080b481db0004109873b060204240768517080d03ee1da866c816b09fc05a807f80fe084c084830105c6299409581330aa901fe13f83030e460b8c53281330e9e2a041718a6501f601fa02cc05905d223ac09980c480b30b94091806b00b21c4a091c0cd018901ae13f8123256e09fc09182b7027a0aec0fe806a82470ecc09b812302ae00fc02a845f05ba55f42d4415784fe54f40a94123aa7a0312085c201114903561c594372c6902e678f801b1e8101f60a385270a5201f2040c339031a03542e5882713d2055c0918080811f4974008829322a901ee066859c80cf164c0334043826e010c1db83af04d653940008331066a5ffc05c400f866201ec007826b06720d5409b8043011e0ebc1db85f902d2042cb74416980f60ce400783552bd6258a03dc041001e0ce42a287db0b21003e19c826904da003cadc82fc801f003c19c965313ed003e19c800f0aaa56e419c833102c5003e0b4826904da02749558019002e01ec007851082d30ce4134826d005a05a419881a3034e1554ae2809d125615920d3c26d2b725b2cb0786868347002c19c802d02d258d42ff88d102aa01d428a419391d6063e149814a82df0c9c0b7415dae120dac1d68540802b001400a851482b32f440528bd2814302845b1414b82962d220a8c0130a89052e59d814b0a4e2ce20a5d3cb166a14a459d411b8332066c19c811b0ce504e603a814702aa619a081c3d32ad6048c0c681030246063412383d302460634094956b0272252c4b14139aabe273a081d55f020626c209ac20b2d161d4c4f341238112048a094c31d02a9048e1e9873923f9038e19180e28147028c31e886c823f0b94020811f0686250c072967d046a0cb4532827f02660c0c9e48a20823f08d418d967d06590316020831b01890106005804081a7034c4c940f3800a03ca08cc71d12c102c625e80b0821b178c2a941098c06069a017c539005d010619c826d04d60cd4084804102dd0426027802d02961c4a020c33504da09ac094871300b258ac13498270b8e1994334865f132e1b8c9cf817712be0424065884f021a21b40208605086216a2020ca39036601041a8410b8c46100a07bcce301d232ba029c08d00a6150207ac01d2cd903ce96b8a4481d7055451240e38326004206cc143028237b2037c30d1c0601bc6f840d590fa2232061c57510cd02e646180ff003a5a140b8409f821e044c24780e3127901ce1a58072805354d48ec8029048d02662148917034e108a02ec1372d0d00a64dd802900b901de29f94cc80bb5fd400b9526805326ec03b809f017e26ec099833300ba56e4014833707021d6c2a080eb084e132404c84b1017207fc15a92ea8173017438989a10de6050c773409f80ee02fc099833906661d6c19b853f25d6549c15a8017013a0c9404f86cb11fa02a60a181411bd5027e1db81ff130901de19980770d2a1a745394099a4c6059484740779eca05947f8405780ae520202ed09302ca49aa014c0292081012e1db85ec805305948c54011802200a402591f08053004401490db015242240579269078249c2014d535002242240598339247d004600880292f710046008852d017249b47fd852f24d201741c78395039a027a02ec0b924da00442979269018649c429891f1005225ec296918d02a244f408c8027006e3fec02e97c7075a0fc48128077013e58041a28747081e3a04932405d817249b4008852f24d24e8c938853123e200a44bd852d231a0264207842708524994264805d06f60de41a3857b068a49841f882b90e0a061c30f81d7238d017605c802912f649b48c68151227a034c08c8027006e1f9c3f28769101603d407b84e900ba495416b87468133)))) (q (q (ReplayFast.packedGroup 6 0x59cb0e840d0336583ca2c4095800a0554425831714c61772049d3970e26500ca2c4091866614ec29f86e70e420c9c009808101d502268ec818921e1012e09d804a810f094404386e7011255f49598a07065250dc4f1809101d214a46484091800a32c46468223088a32ba044c251010e022437392b3140e14a4664408983f23362043c9dd196502168628493217656e44ed405986360162040c0ef2a4e000406f407d84b64cac1c181d280eb56ecabc8ad480df026410b40538a8e150438b85f90276014a035cdeb01d2051a033c2050502339a026c72b0e5a19ec33e85db009a0be2032c1c3147a0722031c3b5019a00fa01ec1fb07d60a7c3e08a810cce0fd43f0403b8a220016002803d00ea02b200dc18120750016002801b007a0f4c03a815507c216e48d6818329a642f2002c18d00ea00ec0aa80048077006c031803d07a601d46fd8f0d12161a8c105830d02e621943bd4005803600f41e98075000a3314032400580ea00f400d810307c214ec0cc819b005e00ec19c8087000a01ac19098a1293e17ac2f8806f0efe019c2ee852903aa10ac25b406f80de03fc00e817106b202241e8406f9186106c2ee877e80d701d401e801b07a6019619992d700de004201dc03b0035018e00d852d014d00f601e801b014e029201ec03d003601d4002806500020c8466298a1293e55ac01785eb014a21eca1b832900160554079806302861772031c3bd1aa651b405480632de2207441087ef269e4c246fe8f7b1b9d019600d8075010e0014035800b065205540528103286e0204017806500360f4c0528103010201f443d862b0dce00bca1b8075007a0554005806b000a1c7c39a8333005a13bc10783d9126e244404a85dd0b0a37f2040c00b0c4218ec26d951f01f5019696b8085012a172c03285dd2b2101f600d83d3014a040ca1b823700ea0554043800500fa00b4004898712fe354c07b80930ad6058203ec01b02060f4c03a8087000a066429d83370666536c96b80810b965fc2035c55d003600f403a8087000a002c0528155020608dca1b809100d6610401785cb1346209c03e84668123006c1e980a5020650dc11b8075007a05542ae8087000a55f443d802f0b9602d4016809109a602a403e89571b9d02d62f580050b96006c08183d300ea021c0cc853b066e0cccbf892a91426516400b9605010101ae00d80a5020650dc03a803d000a002c2ae808700d600b419b833309b6172cbf8815f0f4a4f4a035d4370a7200244bf828100fa0d4a01ec0a5007a006c03a806b1a52022418680ed026a325a053c0e1020501ae01e801b00ea021c05e80e9286e0ca411193f71b7900f603a803d014a0c84c50806b1bcd01966e68cdf1d86036462f403d8036021c01e814701d202941948c9718360504184820d0112131a01ec01b00ea021c1948de71952088c96b86b5028e029418280f11a520a9ca1b80890c3a08241688dbd13663e4ca3b401b80ea006c01e8065014e03140828d29000a02d405281550a16505404a8126820b031405280870dae041498e850b060a505409c81551bce025465682d104e63e9c2764105818a02940028591286e0ca46de85770446021c168827328ee165c082859f0a3a37aa082c00f1fe503160528087000a031407481390a16164428e80bc81b30c242ca40c5814a021c00280c5060a021436493ed028203642c881910a3a0ac40a340d98b2214744f040c5a5ae0212053c0a500ca021c0538dab19424b5c18289211a420b440e888190f661ed498288051f821314abe93cb065236b46d094bb0445029e03280c5060a021c0e880e901b25054647827501e2050410580a727a208dc094910a81b3021c0748084818b4b5c65f83090021019619098a12ace36ac03580a4807b01d40028f2b003600f40328075018a142ca0a8be90292055409340c5803600f40328005016b14742c8406580ea001434480650d923c52032c1c7000a4fb42c89567061a082c67f8275021500f600d80751c0636c46f886c927da01d410d401b80ea00f40328db11be202d4439801a816b37ec28e8df080cb019405a949f0bd621ec1108da6816b0194650808712423484a1b832905a236f4453822280cb1574043800500ca02d42c894371b7a172c2cd822f279605ac267929a816b0294ab3855d00ca021c98e850b060a0554194822330ce37ac32e8ca8807b01d401e80b5014a15740438005286e172c0aa807d0b4605048ed407d9aa603a403e40b58aba0196052800f0c761d2c310866d076a3314002871f286e136c2e8945b066601940648a1e807b02d406280d9007a003c39785a8807b331401e40d9800a0412062c0b5198a006c71f40b5816a01d41f240b580ea00143bf80051356006c00083210e82164403a80870d1202d4074821e816b052400d860b0b461c74358854d14da359c105830d04ee1b5c41687d10f9e1f4c3ac881510c21e04aac85630dee55c4243839b036a06e416582d505661f5c0738194810f0014043956704a201d406c931d057a031428e80b5028e3c8c0788329043a05d206cc005036e0c140438075000a559c12880d90a160af40848275041614740a3810b81e2029a06cc08700ea559c0aa800501b2094409c80f1220e00a496692eb0925042628e8dec818b00140db4087800a021c062807516e9031603a80c5010e) (ReplayFast.packedGroup 6 0x3dd4868812503ca007419295b903924294149803d21de010c4588033109900f6098820f28d204fc3628086803b023400b80210efa43440f28339218e04947ba81fb001e0cc4008800b066a00f4adc832d0392429447582932cda010c00e938121dd00f6458803d1099010e01380030fda43cc2b690e3073612644694021802e07ec05680211f2a010c19c811680870304137809d014600645194021830202b40478339011a28d400b81fb066a3ee40448021018209bc021806d0c3e028a036c0c106724edc97996850516478c00c819f0ad20b62021c1e501524bcc8f140218672005c046802103ca54148f140218672418c01288b1016247e4863806d006e005c007808d066200440699117004247fc0218393073247d48f9834b2a0d010e01287552ba21d8414595fd028a47ca010c33923f2418c863806d1162009400b800f011a0cd42cb83a10e9a4c0cae887630f4e0a2cb0d95fd008659b41e991f30e1600841b540b1806e005c0fd800f011a0cc400883350672033cb27826f23fe07c40699117008647ec3d383a3260502b619c824d022d00f6b27803c811f0ce40478254815307c40f291ff23c616bc3ae40898efa124200bc089011a0ce400b91e106620044148800f0295005e007808d0662004400b829102960226198801100160cd415a827f01b100e613f82b480673dd4196824f0191005e05880ad240602340fb800b065a00cc1368017219e022419c8059011a003c19880112b7202a200bc64d00723f1c0ec92ab011e092404e91b1081e41a490d801702f200948bd94f927024872019c033016e433c06081d9013a46c400b8179021e45ea05bc17f22f64d540bd91b0815b0cc41258743016e54ac0ec80ac816f0cc41258335016e004400580cc81630934056c183219d02a60c79122811305fc8bd400f86620ce404484cb02c60044063800b0662511406c83250606003c13f8a788113022419c81d92b72045a047c24d2b89023619a833923d609040c181d921b1022619c83311456594c0b1407780ee04b40ce80bf0076022203bc03b00ed02061998011009f54d4182804f01b6132a027c04f2a6a020406d818720a9020619c812e80a75abc04e404fab7254d406d904302ca45a2025c4bf28d1011600b809c805347ac8fd87ed23fd007e00f8f1e8013066c022804f03be1bac029853b0052405c29f8339066e04ec015925b001223f402583970e0607fc91b8207244206848cc82610389002619b853b24b600248a98121004e14fc94984f90a5a21dc94680d525a2299a022c029001214ec29f852d06720cdc09d8503008a0edc1d788fd00564a4c92d9153251a28c40f6808c80a700a419c813b01ca173428140298026014c29d815500520222029c19b0a76014ca9395b92bd60c9400b809d094d014e04080130a760ccc029408d824221da040c3330a7600241938a5700a7014c512407d80b20c6c02a811a80ef46640c391d8806b015c01a400f801e09ba032c07b16c609dc05a827100f5018606c820b0e5621e423a805da6922d8a02bc05716c6015c05a80d900ca2fdc06f805d17f61abc395887908ea018202ec07b0416015c05a861b00ba2d8c3e58be880cb015c06c80b52ac2015c06c887908ea2d8c030c07b04164d2202ec11f07da122a02bc07707ee102c03d8527286e2f2c1878450808313c402e400788b6001a018c07d00f600c4245811f0fbe052a018c031006a032c1f680df05ca51e402b817709ee01840328824806359f40208be900f6511cb3e803110fd0106b3e8b63008201ec36283ed0b7a6024245870d1f1e2fc416580cd087d01f6b3e80b480f725545bc93cb045901de293815880cf019c5fd806700ee0984644407780ee019c0088319015101de198802a80e70004107406780160c9c0158261015a3094111827704e10176047818480a7588c33f4047823e3582018cb6304ee2ed423e80b50d721ec401881192f1215345f88be90b625b7436281b50e1a0b2c14d8f8f029500c605a86e117e22d8c13b9788800f01f4003401f8a3a3cc2004c00903364b12004c1332caa1d6c00480e50eb6002429d9527003e14fc27c804f02664bec97580dd00a605741e6807b00ba023402380310dc202c429a8537170d017604088fd202e26da029c3cd080a17bc0df89b72c3100263ad853b0a7e01ec02e8073080a14dc0298b8900122e3a029c07b14ae04cc19c875b0a7e19cc29d805300f650dc9988327050218ec03381ff066600d4ab18101003e01dc293852b172901ce03d875b00ba14ec29f807301c253f42558b930a4e2e52039c3a900e60e241c28a152a6a17dc4df8643151d0386a9a842c810314dc5c4407b8672133407e807b02665404a93801f202e00a40408397016219cc47e8111085a39dc2938e6a814f025429380a680930124149876f09ca03e2002c0050dd9037e00280e281b3001479440c3800a030a066c0051b0903160028bf8817b00145b040b5800a2ff2056c005190d02a60028f58814f001477d40a5800a3a4204cc0051ead02560028f1c8127001468f401b869e05f400d4091800a1452047c005012221ec2f59437279655f4373872106720c9c0cc8333066e4c4c0b380812c3a024c04c8a1329d25f041f382b706d2021c008884b012a16340474099800a4f2ca1b80910dce066498992ff10f6)) (q (ReplayFast.packedGroup 6 0x702000c01b0032000402a83270003007c003801900022fc45fd86af0006016c5f48613288e21e423a800d00f60364105805c801b22043ac80190006016c5f4808b00822f4c01d800d0636007402c88cd00d2017ca6d400d8032000c02d8be9029606f428c9221178a1ba40364007803200045f8801f17f6000c02d8be9000e00340a580c3002e21fc3d880a0801b000c00e8059005206640cd800e800f00640008bf1006a001c03c4001803e2fec0008be9001a022c2418bb4801b00045f4801f0a9e2fec5e980190042122c31a8025174600345c783bd0045009631a800117d2007c2a78bfb17a60efc011c68110725a745b14021864a004a000c54f17a60064001803d0002037c00b88810c12015c5d183bf0ade3582000c019007a186c00f8bfb0da61abc5e98001004201d4045872710fe200440a80d71769008600f8bfb0d5e018403d401f803200c4023814b00422fc400f8597009a3d6c5f44021803200c4023800300b601c200fc0190062358400c8003005200c40238bd30032005c30d820911021b0c4e48ba300662e3a00cc019064a122c13080030055006600c80648037006405a400582aa001200cc32700270554004400f8092011401f4009800a002406f8085000a0ccc19c8013030e0624858802b002254d4112904280130c9c002833706660024532800e8013004c0c381892b7242c4adc8005066601dc193819b0012008404094e914ad004e0028333066e0ce403b819b03320024296801b0d3a47548de802b0026150400f95b922d200dc0c584af217a54d4010905501be009405980190396476a00fc011237a0adc8858a25031d004e0028339066e01dc199801b0d3a1a340cc802f0046004c34e800506660cdc03b819b0332002401080df056e007c040803480430c94029401f86660cdcab18085142d004e8e891bd0022004c00290bd0316105c8b495b929b2027c26182b7221610b41498cd68037476400283330022006c002833900ee00bc011802b23a202ec00491d5033606642968021003d008e8e8806300550086000801314e6001200fc337237a0ce401581ed06660acc885841b0cde02140138051239a45a48e484990239006e06f8015864e030a009cfab0e461c841f040058d3201dc0c28015080e01dc01780150aaa01cc06f832701220054001821101ce155403b832528d2012c03f80730026204c03588d90b2e019c002801f00f900562c3953500ee006c0178691002a01dc017815080370054a9a8077034a03440094015aa6a00b4010806f0036005447c8003044a127a00ac0df00ee000c192832f0a8e056c24f802301a2052c05e804305a20054062406f804201dca3481a4804300b406f802100ee00bc24b402d80ee00b404385432a6a1a4401a827f00de17cc2404021864a0082043c02d0002083c24b402d855201dc039802c80ef01dc01d8652810b0cdc199816c8107000c3a7406b81be0c9c035807d98ae14a463a406b81be0c9c061801101be0c9c17f8333042201ac66b80f11cd101ae10880970a4614a4042806b01e2051a035c09300d63422027d535009e28aa031c5ad0051015602a8034806300d4371803080870984245400d8006010c0314007800e003203ac07d0019011e023800c806300c4006405980b20032036c0750019007600e800c802b0054006406b820e0032034c7170019018e2b9800c80bf239c006405bb012003202bd36300190156abe800c809b16f400640498b6e0032022c5b50019010e31e800c808318e4006403d8c3e0032019c455001900a6339800c8043044c08a805f0089007e3188082803b0c6c02a4017950a02d2006c00d1dae008400e814f003e005c02682bf10f1007e00b801f062200345d7401f803e2fdc010c00d064e373a00fc319002d00760a3800d801a14b400f800d003a14740d6401d83b6003600e800d005200847724029864e015c01080171aa621bc6f540218a4e003400b8bbf064e0ca46ef8c6706220a9200eca67001b008478f8529003a0084019800d00521dfa019c0211d25003623f8d530042005c019947f17ee050c0068d1b062e09cc02d86bb0bae13b2006c021003a2fdc0a18af715f611fc00b8d530d721c64192831b04fe3214b50835b2faa3d2c2a78635039e186ca648319041222cc440887f10f200349179305269651d413c83c3078a00bc11f92cf04f61d1491680bb0fea5de2019c01d004200a646094910171008600e80410486354c0748d530082090c9e5832700d614a46df401d9e0e149c798809b1dd900660348062802f0254053852901324f2c052400f81860042005ca650659000e010801700160cc419a80030e22006445d95b911d659b2001c33906620044046800f0042000c0058335003a56e41968193222d00760c1801c80070074001801700421df4007808d0662004419a83392b7200cc50080291f723f547c190110156079401e403382624e0409f80f480530084adc801d067200a40c1911680530ce401095b9011a0cc400e824f0066005c0fd833503921df40078029030647ea014c011052656e45008003005200f40f281dc807b0a4c01e804909c213740cb403d804e080c3c34029804e28048f1802903ca15b48f9936f0736234a019c0ab015e22c406491f8803b005c010877d03f6003c04683310022002c19a8339218e) (q (ReplayFast.packedGroup 1 0x4c1998337000600e400a801080070c94001800903320ccc19b83270022540400580c28007000c09995010011000e1928337064e002c00494632d32) (ReplayFast.packedGroup 0 0x8003000a002417f80110106502402781168007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34842 : (runProg 6 (evenMask 217) (s34842,get4 s34842 0) p34842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h46 h47 h63 h64 h78 h86 h91 h95 h96 h106 h109 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34842 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R (R Z6628 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z4497,Z7491,(R u68 Z1013 68)⟩,⟨Z1970,Z5194,Z1970,Z1970⟩,⟨(R u117 Z2749 117),Z5575,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z225,Z3877,Z6840,Z225⟩,⟨(R u121 Z1270 121),Z4606,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z1270 121)⟩,⟨(R u57 Z2091 57),(R Z5302 u63 63),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2921 57),Z5735,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4214 u106 106),Z7057,(R Z490 u106 106)⟩,⟨(R u95 Z1487 95),(R Z4725 u63 63),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2291 u106 106),Z5397,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3086,(R Z5815 u63 63),Z3086,Z3086⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z4333 u91 91),(R (R Z7226 u64 64) u128 128),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1805,(R (R Z4841 u78 78) u109 109),Z1805,Z1805⟩,⟨Z2635,(R (R (R Z5487 u63 63) u91 91) u109 109),Z2635,Z2635⟩,⟨Z3456,Z6130,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z6725,(R u65 Z33 65)⟩,⟨(R u22 Z1087 22),Z4529,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u22 Z1087 22)⟩,⟨Z2004,(R Z5217 u91 91),Z2004,Z2004⟩,⟨(R u117 Z2781 117),(R Z5663 u106 106),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z330,(R Z3994 u78 78),(R Z6897 u46 46),Z330⟩,⟨Z1313,(R Z4634 u109 109),Z1313,Z1313⟩,⟨(R Z2159 u46 46),Z5328,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2940 121),(R Z5757 u106 106),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4245,(R Z7091 u46 46),(R u4 Z560 4)⟩,⟨(R u96 Z1539 96),(R Z4777 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z5419 u91 91),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z5835 u109 109),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4365 u63 63) u91 91),Z7295,(R u1 Z814 1)⟩,⟨(R u4 Z1837 4),(R Z4857 u78 78),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2672,Z5521,Z2672,Z2672⟩,⟨Z3539,Z6253,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3793,(R Z6760 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1153 u31 31),(R Z4553 u106 106),Z7661,(R Z1153 u31 31)⟩,⟨Z2038,Z5247,Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z5687,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4025 u78 78),Z6935,(R u68 Z366 68)⟩,⟨Z1344,Z4673,Z1344,Z1344⟩,⟨Z2225,Z5358,Z2225,Z2225⟩,⟨(R u57 Z2956 57),(R (R Z5773 u63 63) u106 106),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u15 Z602 15),(R Z4274 u106 106),Z7147,(R u15 Z602 15)⟩,⟨(R u96 Z1649 96),(R Z4794 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5448 u91 91),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3209,(R Z5859 u63 63),Z3209,Z3209⟩⟩,⟨⟨(R Z911 u86 86),Z4388,Z7357,(R Z911 u86 86)⟩,⟨(R u53 Z1887 53),(R Z4873 u78 78),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2705,Z5539,Z2705,Z2705⟩,⟨Z3581,Z6362,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3837,Z6791,(R u68 Z169 68)⟩,⟨(R u22 Z1186 22),(R Z4577 u106 106),(R (R Z7747 u64 64) u128 128),(R u22 Z1186 22)⟩,⟨Z2067,(R Z5273 u106 106),Z2067,Z2067⟩,⟨Z2895,(R Z5710 u106 106),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4047 u63 63) u78 78),Z7014,(R u65 Z424 65)⟩,⟨(R u96 Z1431 96),Z4698,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2256,(R Z5377 u106 106),Z2256,Z2256⟩,⟨(R u121 Z3027 121),(R Z5790 u109 109),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z657,Z4302,Z7182,Z657⟩,⟨Z1734,(R (R Z4811 u78 78) u91 91),Z1734,Z1734⟩,⟨Z2581,(R (R Z5467 u91 91) u106 106),Z2581,Z2581⟩,⟨Z3373,Z5974,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),Z4413,(R (R Z7410 u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1947,(R Z4889 u78 78),Z1947,Z1947⟩,⟨(R u53 Z2729 53),Z5557,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3637,(R (R Z6492 u64 64) u128 128),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z6670 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z4506,(R (R Z7511 u64 64) u128 128),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1974,Z5202,Z1974,Z1974⟩,⟨Z2753,(R Z5583 u63 63),Z2753,Z2753⟩⟩,⟨⟨(R u22 Z248 22),(R Z3935 u106 106),(R (R Z6847 u64 64) u128 128),(R u22 Z248 22)⟩,⟨(R Z1282 u91 91),Z4611,(R (R Z7822 u64 64) u128 128),(R Z1282 u91 91)⟩,⟨(R u57 Z2102 57),(R Z5311 u63 63),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),(R Z5742 u63 63),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z512 15),Z4220,Z7066,(R u15 Z512 15)⟩,⟨Z1506,(R Z4729 u63 63),Z1506,Z1506⟩,⟨(R Z2320 u46 46),(R Z5402 u63 63),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3098,(R Z5820 u109 109),Z3098,Z3098⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R Z4345 u91 91),(R (R Z7247 u64 64) u128 128),(R u47 (R u15 Z720 15) 47)⟩,⟨Z1815,(R Z4845 u78 78),Z1815,Z1815⟩,⟨Z2649,(R (R Z5493 u63 63) u91 91),Z2649,Z2649⟩,⟨Z3486,Z6182,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,Z6734,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1097 22),Z4537,(R (R Z7587 u64 64) u128 128),(R u22 Z1097 22)⟩,⟨Z2013,(R (R Z5221 u63 63) u91 91),Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R Z5669 u106 106),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4005 u78 78),Z6906,(R u4 Z335 4)⟩,⟨Z1326,(R Z4642 u109 109),Z1326,Z1326⟩,⟨Z2189,(R Z5332 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R (R Z5761 u106 106) u109 109),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4250 u63 63),Z7108,(R u4 Z566 4)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z4781 u78 78),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨(R u47 (R u15 Z2416 15) 47),(R (R Z5423 u91 91) u109 109),(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3180 u64 64),Z5844,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4373,(R Z7303 u46 46),(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R Z4861 u78 78) u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2683,Z5525,Z2683,Z2683⟩,⟨Z3555,(R (R Z6289 u64 64) u128 128),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3805,Z6767,(R u4 Z157 4)⟩,⟨Z1158,(R Z4561 u106 106),(R (R Z7677 u64 64) u128 128),Z1158⟩,⟨Z2050,Z5252,Z2050,Z2050⟩,⟨(R u117 Z2847 117),(R Z5692 u63 63),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4032 u78 78),Z6946,(R u68 Z373 68)⟩,⟨(R Z1367 u31 31),Z4679,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2237 u111 111),(R Z5363 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2977 121),(R Z5777 u106 106),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z609,(R Z4281 u109 109),(R (R Z7157 u64 64) u128 128),Z609⟩,⟨(R u1 Z1668 1),(R (R Z4798 u63 63) u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5455 u91 91),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3331,Z5864,Z3331,Z3331⟩⟩,⟨⟨(R Z916 u86 86),Z4394,(R (R Z7376 u64 64) u128 128),(R Z916 u86 86)⟩,⟨(R u117 Z1903 117),(R (R Z4877 u78 78) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2710,(R (R Z5543 u106 106) u109 109),Z2710,Z2710⟩,⟨Z3586,Z6410,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3858,(R (R Z6805 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u96 Z1217 96),(R (R Z4585 u63 63) u106 106),(R (R Z7758 u64 64) u128 128),(R u96 Z1217 96)⟩,⟨Z2072,(R Z5284 u63 63),Z2072,Z2072⟩,⟨Z2904,(R (R Z5716 u63 63) u106 106),Z2904,Z2904⟩⟩,⟨⟨Z447,(R Z4193 u91 91),(R Z7023 u46 46),Z447⟩,⟨Z1436,Z4704,Z1436,Z1436⟩,⟨Z2266,Z5384,Z2266,Z2266⟩,⟨(R u121 Z3039 121),(R Z5794 u109 109),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z664,Z4308,(R (R Z7187 u64 64) u128 128),Z664⟩,⟨Z1750,(R (R Z4816 u78 78) u106 106),Z1750,Z1750⟩,⟨Z2598,(R (R Z5473 u91 91) u109 109),Z2598,Z2598⟩,⟨Z3413,Z6036,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z984 4),(R Z4418 u63 63),(R Z7440 u46 46),(R u4 Z984 4)⟩,⟨Z1952,(R (R Z4893 u63 63) u78 78),Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z5561 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3651,(R (R Z6529 u64 64) u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R (R Z6688 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z4511 u63 63),Z7523,(R u53 Z1043 53)⟩,⟨(R u47 Z1982 47),(R Z5207 u63 63),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z5653 u106 106),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z3984 u78 78),(R (R Z6873 u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨Z1299,(R Z4619 u63 63),(R (R Z7836 u64 64) u128 128),Z1299⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z5316 u91 91),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2932 121),Z5748,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4229,Z7072,(R Z543 u91 91)⟩,⟨Z1510,(R Z4768 u78 78),Z1510,Z1510⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R Z5407 u63 63),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3102,(R Z5824 u109 109),Z3102,Z3102⟩⟩,⟨⟨(R u15 Z762 15),(R Z4352 u91 91),Z7276,(R u15 Z762 15)⟩,⟨(R u4 Z1822 4),(R (R Z4849 u78 78) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R Z5497 u91 91),Z2661,Z2661⟩,⟨Z3527,Z6208,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,Z6742,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1101 22),Z4542,(R (R Z7596 u64 64) u128 128),(R u22 Z1101 22)⟩,⟨(R Z2027 u111 111),Z5226,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2810 53),Z5678,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4013 u78 78),(R (R Z6916 u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1334,(R (R Z4648 u63 63) u109 109),Z1334,Z1334⟩,⟨Z2198,Z5338,Z2198,Z2198⟩,⟨(R u57 Z2948 57),(R (R Z5765 u106 106) u109 109),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4257,(R (R Z7117 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4785 u78 78),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R u47 Z2461 47),(R Z5428 u91 91),(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z5849 u63 63),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4378,(R (R Z7319 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R (R Z4865 u78 78) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2694,(R Z5531 u63 63),Z2694,Z2694⟩,⟨Z3566,Z6302,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3823,(R Z6775 u46 46),(R u68 Z161 68)⟩,⟨Z1165,(R Z4566 u106 106),(R (R Z7687 u64 64) u128 128),Z1165⟩,⟨Z2057,Z5264,Z2057,Z2057⟩,⟨Z2869,Z5699,Z2869,Z2869⟩⟩,⟨⟨Z384,(R Z4037 u78 78),(R (R Z6970 u64 64) u128 128),Z384⟩,⟨Z1398,Z4685,Z1398,Z1398⟩,⟨(R Z2241 u111 111),Z5369,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2999,(R (R Z5782 u63 63) u106 106),Z2999,Z2999⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4289,(R Z7168 u46 46),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5459 u91 91),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,(R Z5868 u63 63),Z3339,Z3339⟩⟩,⟨⟨Z938,Z4400,(R (R Z7387 u64 64) u128 128),Z938⟩,⟨(R Z1919 u109 109),(R (R Z4881 u78 78) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2716,(R Z5548 u106 106),Z2716,Z2716⟩,⟨Z3594,(R (R Z6445 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3862,Z6821,(R u65 Z202 65)⟩,⟨Z1235,(R Z4589 u109 109),(R (R (R Z7765 u46 46) u64 64) u128 128),Z1235⟩,⟨Z2078,(R Z5289 u109 109),Z2078,Z2078⟩,⟨(R Z2909 u128 128),(R Z5725 u109 109),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z459,Z4197,(R (R (R Z7033 u46 46) u64 64) u128 128),Z459⟩,⟨Z1447,(R Z4708 u63 63),Z1447,Z1447⟩,⟨Z2274,Z5388,Z2274,Z2274⟩,⟨Z3062,(R Z5801 u63 63),Z3062,Z3062⟩⟩,⟨⟨(R Z675 u46 46),(R Z4312 u63 63),(R Z7198 u46 46),(R Z675 u46 46)⟩,⟨(R Z1763 u106 106),(R Z4820 u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,(R Z5478 u91 91),Z2607,Z2607⟩,⟨Z3420,Z6076,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z990 4),(R Z4474 u106 106),(R (R Z7452 u64 64) u128 128),(R u4 Z990 4)⟩,⟨Z1961,(R (R Z4897 u63 63) u78 78),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R (R Z5565 u63 63) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3677,(R Z6556 u46 46),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R (R Z6710 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),Z4520,(R Z7542 u46 46),(R Z1070 u86 86)⟩,⟨(R u47 Z1988 47),(R Z5213 u91 91),(R u47 Z1988 47),(R u47 Z1988 47)⟩,⟨(R u53 Z2761 53),Z5658,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z317,(R Z3988 u78 78),(R (R (R Z6880 u46 46) u64 64) u128 128),Z317⟩,⟨Z1308,(R Z4626 u109 109),(R (R (R Z7845 u46 46) u64 64) u128 128),Z1308⟩,⟨Z2151,(R Z5320 u91 91),Z2151,Z2151⟩,⟨(R u121 Z2936 121),(R Z5752 u63 63),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4238,Z7085,(R u4 Z548 4)⟩,⟨(R u22 Z1520 22),(R Z4773 u78 78),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u47 Z2402 47),Z5413,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z5831 u63 63) u109 109),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4360 u91 91),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u4 Z1831 4),(R Z4853 u78 78),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2667,(R (R Z5505 u63 63) u91 91),Z2667,Z2667⟩,⟨Z3533,Z6242,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R (R Z6747 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R Z4549 u63 63),(R (R Z7632 u64 64) u128 128),Z1135⟩,⟨Z2031,Z5231,Z2031,Z2031⟩,⟨(R u117 Z2833 117),(R Z5682 u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4018 u78 78) u109 109),Z6922,(R u4 Z352 4)⟩,⟨Z1338,Z4652,Z1338,Z1338⟩,⟨Z2217,Z5354,Z2217,Z2217⟩,⟨(R u57 Z2952 57),(R Z5769 u106 106),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4266,(R Z7133 u46 46),(R u68 Z589 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R Z4790 u78 78),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2491,(R (R Z5444 u91 91) u106 106),Z2491,Z2491⟩,⟨(R Z3205 u128 128),Z5854,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u22 Z877 22),(R Z4384 u106 106),Z7343,(R u22 Z877 22)⟩,⟨Z1871,(R Z4869 u78 78),Z1871,Z1871⟩,⟨Z2700,Z5535,Z2700,Z2700⟩,⟨Z3574,(R (R Z6348 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3829,Z6783,(R u68 Z165 68)⟩,⟨(R u95 Z1175 95),(R Z4572 u106 106),(R Z7728 u46 46),(R u95 Z1175 95)⟩,⟨Z2061,(R Z5268 u106 106),Z2061,Z2061⟩,⟨Z2882,(R Z5706 u63 63),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z415 65),(R Z4042 u78 78),(R (R Z6991 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1415 u32 32),(R Z4690 u63 63),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,(R Z5373 u106 106),Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R Z5786 u106 106),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4294,Z7176,(R (R Z650 u78 78) u109 109)⟩,⟨Z1720,(R (R Z4807 u78 78) u91 91),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5463 u63 63) u91 91),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3353,(R Z5872 u63 63),Z3353,Z3353⟩⟩,⟨⟨(R Z967 u91 91),Z4408,(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1931,(R Z4885 u78 78),Z1931,Z1931⟩,⟨(R u53 Z2724 53),Z5552,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,Z6468,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3873,Z6829,(R u65 Z212 65)⟩,⟨(R u57 Z1250 57),Z4599,(R Z7804 u46 46),(R u57 Z1250 57)⟩,⟨Z2082,Z5296,Z2082,Z2082⟩,⟨(R u57 Z2916 57),(R Z5730 u109 109),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z466,Z4209,Z7048,Z466⟩,⟨Z1472,(R Z4718 u63 63),Z1472,Z1472⟩,⟨Z2285,(R Z5392 u109 109),Z2285,Z2285⟩,⟨(R Z3075 u64 64),Z5811,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4322 u91 91),Z7205,(R u15 Z706 15)⟩,⟨Z1787,(R (R Z4825 u63 63) u78 78),Z1787,Z1787⟩,⟨Z2611,(R (R Z5482 u91 91) u109 109),Z2611,Z2611⟩,⟨Z3428,Z6114,Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4482 u109 109),(R (R Z7478 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z1965,(R Z4901 u78 78),Z1965,Z1965⟩,⟨(R u117 Z2744 117),Z5570,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3691,(R (R Z6567 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R (R Z6650 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u68 Z1015 68),Z4498,(R (R Z7500 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1971,(R Z5198 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2750 117),(R Z5576 u63 63),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z228,Z3878,Z6843,Z228⟩,⟨(R u121 Z1271 121),Z4608,(R (R Z7817 u64 64) u128 128),(R u121 Z1271 121)⟩,⟨(R u57 Z2093 57),(R Z5306 u63 63),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2922 57),Z5736,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4216 u106 106),Z7058,(R (R Z491 u78 78) u106 106)⟩,⟨Z1498,(R Z4726 u63 63),Z1498,Z1498⟩,⟨(R Z2292 u106 106),Z5399,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3092,(R Z5816 u63 63),Z3092,Z3092⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4334 u91 91),Z7232,(R u47 (R u15 Z714 15) 47)⟩,⟨Z1808,(R Z4842 u78 78),Z1808,Z1808⟩,⟨Z2637,(R Z5488 u91 91),Z2637,Z2637⟩,⟨Z3458,(R (R Z6168 u64 64) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R (R Z6730 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u22 Z1088 22),Z4530,Z7576,(R u22 Z1088 22)⟩,⟨Z2007,(R Z5218 u91 91),Z2007,Z2007⟩,⟨(R u117 Z2782 117),(R (R Z5664 u106 106) u109 109),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z3996 u78 78),Z6899,(R Z332 u79 79)⟩,⟨Z1314,(R Z4637 u109 109),Z1314,Z1314⟩,⟨Z2160,Z5329,Z2160,Z2160⟩,⟨(R u121 Z2941 121),(R Z5758 u106 106),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4246,(R (R Z7094 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z4778 u78 78),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z5420 u91 91),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z5836 u63 63) u109 109),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4366 u63 63) u91 91),Z7296,(R u1 Z819 1)⟩,⟨(R u4 Z1838 4),(R (R Z4858 u63 63) u78 78),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2677,(R Z5522 u106 106),Z2677,Z2677⟩,⟨Z3540,Z6254,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3799,(R (R Z6763 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1154 u31 31),(R Z4554 u106 106),(R Z7663 u46 46),(R Z1154 u31 31)⟩,⟨Z2044,(R Z5248 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2844 117),Z5688,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4026 u78 78),Z6936,(R u68 Z367 68)⟩,⟨Z1349,Z4674,Z1349,Z1349⟩,⟨Z2230,Z5360,Z2230,Z2230⟩,⟨(R u121 Z2973 121),(R Z5774 u106 106),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u15 Z603 15),(R Z4275 u106 106),(R Z7148 u46 46),(R u15 Z603 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4795 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2502 u111 111),(R Z5451 u91 91),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨(R (R Z3258 u111 111) u128 128),Z5860,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4389 u109 109),(R Z7358 u46 46),(R Z913 u86 86)⟩,⟨(R u53 Z1888 53),(R Z4874 u78 78),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2706,Z5540,Z2706,Z2706⟩,⟨Z3582,Z6364,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3839,(R (R Z6792 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1189,(R Z4578 u106 106),(R Z7750 u46 46),Z1189⟩,⟨Z2068,(R Z5275 u106 106),Z2068,Z2068⟩,⟨Z2897,(R Z5712 u106 106),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4048 u63 63) u78 78),(R (R Z7015 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),Z4700,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2258,(R Z5378 u106 106),Z2258,Z2258⟩,⟨(R u121 Z3028 121),(R Z5791 u109 109),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z658,Z4303,Z7183,Z658⟩,⟨Z1736,(R (R (R Z4812 u63 63) u78 78) u91 91),Z1736,Z1736⟩,⟨Z2582,(R (R Z5469 u91 91) u106 106),Z2582,Z2582⟩,⟨Z3375,Z5986,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z976 4),Z4414,(R (R Z7422 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),(R Z4890 u78 78),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),(R Z5558 u63 63),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3641,Z6493,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R (R Z6672 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z4508,Z7512,(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1975,Z5203,Z1975,Z1975⟩,⟨(R u53 Z2754 53),Z5584,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,Z3966,Z6857,Z250⟩,⟨Z1288,Z4613,(R (R Z7826 u64 64) u128 128),Z1288⟩,⟨Z2105,(R Z5312 u63 63),Z2105,Z2105⟩,⟨(R u57 Z2929 57),Z5745,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R Z4222 u109 109),(R (R Z7067 u64 64) u128 128),Z517⟩,⟨Z1507,(R Z4730 u63 63),Z1507,Z1507⟩,⟨Z2388,Z5403,Z2388,Z2388⟩,⟨(R Z3099 u128 128),(R Z5821 u109 109),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z4346 u91 91),(R Z7253 u46 46),(R u47 (R u15 Z723 15) 47)⟩,⟨Z1816,(R Z4846 u78 78),Z1816,Z1816⟩,⟨Z2658,(R Z5494 u91 91),Z2658,Z2658⟩,⟨Z3498,Z6184,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,Z6737,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1098 22),Z4538,Z7589,(R u22 Z1098 22)⟩,⟨(R Z2024 u111 111),Z5223,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2806,(R (R Z5671 u63 63) u106 106),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z339 4),(R Z4008 u78 78),Z6907,(R u4 Z339 4)⟩,⟨Z1329,(R (R Z4645 u63 63) u109 109),Z1329,Z1329⟩,⟨Z2191,Z5333,Z2191,Z2191⟩,⟨(R u121 Z2945 121),(R (R Z5762 u106 106) u109 109),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4252 u63 63),Z7112,(R u68 Z574 68)⟩,⟨(R u95 Z1594 95),(R Z4782 u78 78),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z5424 u91 91),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z5845,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4374,Z7305,(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R (R Z4862 u78 78) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2689,Z5526,Z2689,Z2689⟩,⟨Z3559,(R (R Z6292 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3806,Z6768,(R u4 Z158 4)⟩,⟨(R u95 Z1160 95),(R Z4562 u106 106),(R (R Z7681 u64 64) u128 128),(R u95 Z1160 95)⟩,⟨Z2052,(R Z5257 u63 63),Z2052,Z2052⟩,⟨(R u117 Z2848 117),Z5693,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4033 u78 78),Z6949,(R u68 Z377 68)⟩,⟨Z1394,Z4681,Z1394,Z1394⟩,⟨(R Z2238 u111 111),(R Z5365 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2979 121),(R (R Z5778 u63 63) u106 106),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4282 u109 109),(R (R Z7162 u64 64) u128 128),(R u15 Z612 15)⟩,⟨(R u65 Z1689 65),(R (R Z4799 u78 78) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),(R (R Z5456 u91 91) u109 109),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3333,(R Z5865 u63 63),Z3333,Z3333⟩⟩,⟨⟨Z917,Z4396,(R Z7379 u46 46),Z917⟩,⟨(R u117 Z1907 117),(R (R Z4878 u78 78) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2713,(R Z5544 u106 106),Z2713,Z2713⟩,⟨Z3589,Z6422,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3859,Z6806,(R u68 Z174 68)⟩,⟨(R u96 Z1226 96),(R (R Z4586 u63 63) u106 106),(R Z7759 u46 46),(R u96 Z1226 96)⟩,⟨Z2073,(R Z5285 u109 109),Z2073,Z2073⟩,⟨(R Z2906 u128 128),Z5721,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z452,(R Z4194 u91 91),(R (R Z7026 u64 64) u128 128),Z452⟩,⟨(R u96 Z1438 96),(R Z4705 u63 63),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2267,Z5385,Z2267,Z2267⟩,⟨Z3052,(R (R Z5795 u63 63) u109 109),Z3052,Z3052⟩⟩,⟨⟨Z666,(R Z4309 u63 63),Z7191,Z666⟩,⟨(R Z1760 u106 106),(R Z4817 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2600,(R Z5474 u91 91),Z2600,Z2600⟩,⟨Z3415,Z6046,Z3415,Z3415⟩⟩,⟨⟨(R u4 Z986 4),(R Z4420 u63 63),(R (R Z7443 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1954,(R Z4894 u78 78),Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z5562 u109 109),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3671,(R (R Z6530 u64 64) u128 128),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3730,(R (R (R Z6697 u46 46) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R Z4513 u106 106),Z7526,(R u117 Z1064 117)⟩,⟨Z1984,(R Z5208 u91 91),Z1984,Z1984⟩,⟨(R u53 Z2758 53),Z5654,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z3985 u78 78),(R Z6874 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨Z1300,(R Z4620 u63 63),(R (R (R Z7839 u46 46) u64 64) u128 128),Z1300⟩,⟨Z2138,(R (R Z5317 u91 91) u106 106),Z2138,Z2138⟩,⟨(R u121 Z2933 121),(R Z5749 u63 63),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4230,Z7077,(R (R Z544 u79 79) u91 91)⟩,⟨(R u22 Z1517 22),(R (R Z4769 u78 78) u91 91),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R (R Z2398 u78 78) u109 109),Z5408,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R Z3103 u128 128),(R Z5825 u109 109),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4354 u91 91),(R Z7279 u46 46),(R u15 Z767 15)⟩,⟨(R u4 Z1825 4),(R Z4850 u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,(R (R Z5498 u63 63) u91 91),Z2663,Z2663⟩,⟨Z3528,(R (R Z6229 u64 64) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,Z6743,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1102 22),Z4545,Z7610,(R u22 Z1102 22)⟩,⟨(R Z2028 u111 111),(R Z5227 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2818 53),(R Z5679 u63 63),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4014 u78 78),Z6917,(R u4 Z346 4)⟩,⟨Z1335,Z4649,Z1335,Z1335⟩,⟨Z2204,(R Z5339 u63 63),Z2204,Z2204⟩,⟨(R u57 Z2949 57),(R (R Z5766 u106 106) u109 109),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4258,Z7118,(R u68 Z583 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4787 u78 78),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u47 Z2463 47),(R Z5429 u91 91),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3202,Z5850,Z3202,Z3202⟩⟩,⟨⟨Z859,Z4380,Z7322,Z859⟩,⟨(R u68 Z1862 68),(R (R Z4866 u78 78) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2697,(R Z5532 u106 106),Z2697,Z2697⟩,⟨Z3568,Z6306,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3826,Z6777,(R u68 Z162 68)⟩,⟨Z1167,(R Z4567 u106 106),(R Z7693 u46 46),Z1167⟩,⟨Z2058,Z5265,Z2058,Z2058⟩,⟨Z2878,Z5700,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R Z4038 u78 78),Z6976,(R u1 Z389 1)⟩,⟨Z1403,Z4686,Z1403,Z1403⟩,⟨Z2242,Z5370,Z2242,Z2242⟩,⟨(R u57 Z3001 57),(R Z5783 u106 106),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z4290,(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z4804 u78 78) u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5460 u91 91),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3341,Z5869,Z3341,Z3341⟩⟩,⟨⟨Z956,Z4402,(R Z7388 u46 46),Z956⟩,⟨Z1924,(R (R (R Z4882 u63 63) u78 78) u109 109),Z1924,Z1924⟩,⟨Z2717,(R Z5549 u106 106),Z2717,Z2717⟩,⟨Z3595,(R (R Z6446 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3864,Z6823,(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z4590 u109 109),(R (R Z7768 u64 64) u128 128),(R u57 Z1239 57)⟩,⟨Z2079,(R Z5290 u109 109),Z2079,Z2079⟩,⟨(R Z2910 u128 128),(R Z5726 u109 109),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z461,Z4198,(R (R Z7036 u64 64) u128 128),Z461⟩,⟨(R Z1469 u31 31),Z4714,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2275,(R Z5389 u63 63),Z2275,Z2275⟩,⟨Z3072,Z5804,Z3072,Z3072⟩⟩,⟨⟨(R Z676 u46 46),(R Z4313 u91 91),Z7200,(R Z676 u46 46)⟩,⟨(R Z1764 u106 106),(R Z4822 u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,(R Z5479 u91 91),Z2608,Z2608⟩,⟨Z3422,(R (R Z6098 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z999 68),Z4478,(R (R Z7467 u64 64) u128 128),(R u68 Z999 68)⟩,⟨Z1962,(R Z4898 u78 78),Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z5566,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3683,Z6562,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R (R Z6712 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u22 Z1077 22),(R Z4522 u109 109),(R (R Z7556 u64 64) u128 128),(R u22 Z1077 22)⟩,⟨Z1990,(R (R Z5214 u91 91) u109 109),Z1990,Z1990⟩,⟨(R u53 (R u22 Z2762 22) 53),Z5659,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨Z323,(R (R Z3990 u78 78) u91 91),(R (R Z6883 u64 64) u128 128),Z323⟩,⟨Z1310,(R Z4629 u109 109),(R (R Z7848 u64 64) u128 128),Z1310⟩,⟨Z2152,(R Z5322 u91 91),Z2152,Z2152⟩,⟨(R u121 Z2937 121),(R (R Z5753 u106 106) u109 109),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4241,Z7087,(R u4 Z554 4)⟩,⟨(R u96 Z1527 96),(R (R Z4774 u78 78) u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u47 Z2403 47),(R Z5414 u63 63),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z5832 u109 109),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4361 u91 91),(R (R Z7292 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1833 4),(R Z4854 u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2668,(R Z5506 u91 91),Z2668,Z2668⟩,⟨Z3534,Z6246,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,Z6748,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1141,(R Z4550 u63 63),(R (R Z7642 u64 64) u128 128),Z1141⟩,⟨Z2032,Z5232,Z2032,Z2032⟩,⟨(R u117 Z2834 117),(R Z5683 u109 109),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4020 u78 78) u109 109),(R Z6928 u46 46),(R u4 Z353 4)⟩,⟨Z1339,Z4663,Z1339,Z1339⟩,⟨Z2219,(R Z5355 u109 109),Z2219,Z2219⟩,⟨(R u57 Z2953 57),(R Z5770 u106 106),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4269,Z7135,(R u68 Z590 68)⟩,⟨(R u96 Z1643 96),(R (R Z4791 u78 78) u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2493,(R Z5445 u91 91),Z2493,Z2493⟩,⟨(R Z3206 u128 128),Z5855,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z879,Z4385,(R Z7349 u46 46),Z879⟩,⟨(R u53 Z1874 53),(R Z4870 u78 78),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2701,Z5536,Z2701,Z2701⟩,⟨Z3575,Z6350,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3830,Z6785,(R u68 Z166 68)⟩,⟨Z1178,(R Z4573 u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z1178⟩,⟨Z2064,(R (R Z5269 u106 106) u109 109),Z2064,Z2064⟩,⟨(R Z2883 u64 64),(R Z5707 u63 63),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),(R (R Z7000 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1418,(R Z4691 u63 63),Z1418,Z1418⟩,⟨Z2252,(R (R Z5374 u106 106) u109 109),Z2252,Z2252⟩,⟨(R u57 Z3014 57),(R (R Z5787 u63 63) u106 106),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z653,Z4298,Z7177,Z653⟩,⟨Z1724,(R (R Z4808 u78 78) u91 91),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5464 u91 91) u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3355,Z5962,Z3355,Z3355⟩⟩,⟨⟨(R Z968 u91 91),Z4409,(R (R Z7397 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1937,(R Z4886 u78 78),Z1937,Z1937⟩,⟨(R u53 Z2725 53),Z5553,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3632,Z6469,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3874,Z6833,(R u65 Z213 65)⟩,⟨(R u57 Z1251 57),Z4602,Z7806,(R u57 Z1251 57)⟩,⟨Z2083,(R Z5297 u63 63),Z2083,Z2083⟩,⟨(R u57 Z2917 57),(R (R Z5731 u63 63) u109 109),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z469,Z4210,(R (R Z7052 u64 64) u128 128),Z469⟩,⟨(R Z1473 u31 31),(R Z4719 u63 63),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2287,(R Z5393 u109 109),Z2287,Z2287⟩,⟨Z3076,Z5812,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z707 15),(R Z4325 u91 91),(R (R Z7214 u64 64) u128 128),(R u15 Z707 15)⟩,⟨Z1790,(R Z4838 u78 78),Z1790,Z1790⟩,⟨Z2613,(R (R Z5484 u91 91) u109 109),Z2613,Z2613⟩,⟨Z3451,Z6118,Z3451,Z3451⟩⟩,⟨⟨(R u68 Z1008 68),Z4485,(R (R Z7482 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨Z1966,(R (R Z4902 u63 63) u78 78),Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R Z5571 u63 63),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3696,(R (R Z6568 u64 64) u128 128),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R (R Z6652 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),Z4501,Z7506,(R u68 Z1016 68)⟩,⟨Z1972,(R Z5200 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2751 117),(R Z5580 u63 63),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u22 Z242 22),Z3879,(R Z6844 u46 46),(R u22 Z242 22)⟩,⟨(R u121 Z1279 121),Z4609,(R Z7819 u46 46),(R u121 Z1279 121)⟩,⟨(R u57 Z2095 57),(R Z5309 u63 63),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R Z5737 u63 63),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4217,Z7063,(R (R Z492 u78 78) u106 106)⟩,⟨Z1500,(R Z4727 u63 63),Z1500,Z1500⟩,⟨Z2293,Z5400,Z2293,Z2293⟩,⟨Z3093,(R Z5817 u109 109),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4338 u91 91) u109 109),(R (R Z7237 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1813,(R Z4843 u78 78),Z1813,Z1813⟩,⟨Z2639,(R Z5491 u91 91),Z2639,Z2639⟩,⟨Z3470,Z6170,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3760,Z6732,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1090 22),Z4534,(R (R Z7577 u64 64) u128 128),(R u22 Z1090 22)⟩,⟨Z2009,(R Z5219 u91 91),Z2009,Z2009⟩,⟨(R u117 Z2784 117),(R Z5666 u106 106),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4001 u78 78),(R (R Z6900 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1319,(R Z4638 u109 109),Z1319,Z1319⟩,⟨(R Z2161 u46 46),(R Z5330 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R Z5759 u106 106),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4248,Z7097,(R u4 Z563 4)⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z4779 u78 78),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u47 Z2412 47),(R (R Z5421 u91 91) u106 106),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3158,(R (R Z5837 u63 63) u109 109),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4367 u63 63) u91 91),Z7297,(R u1 Z823 1)⟩,⟨(R u68 Z1848 68),(R (R Z4859 u78 78) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2680,Z5523,Z2680,Z2680⟩,⟨Z3543,Z6273,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3801,Z6764,(R u4 Z145 4)⟩,⟨(R Z1155 u31 31),(R (R Z4557 u106 106) u109 109),Z7665,(R Z1155 u31 31)⟩,⟨Z2046,(R Z5250 u109 109),Z2046,Z2046⟩,⟨(R u117 Z2845 117),Z5689,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4029 u78 78),(R Z6942 u46 46),(R u68 Z371 68)⟩,⟨(R Z1363 u31 31),Z4677,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2235,Z5361,Z2235,Z2235⟩,⟨(R u121 Z2974 121),(R Z5775 u106 106),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z605,Z4277,Z7150,Z605⟩,⟨Z1659,(R Z4796 u78 78),Z1659,Z1659⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z5453 u63 63) u91 91),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3317,(R Z5861 u63 63),Z3317,Z3317⟩⟩,⟨⟨Z914,(R Z4392 u109 109),Z7360,Z914⟩,⟨(R u53 Z1891 53),(R (R Z4875 u63 63) u78 78),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2707,(R Z5541 u63 63),Z2707,Z2707⟩,⟨Z3583,(R (R Z6398 u64 64) u128 128),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3840,Z6796,(R u68 Z171 68)⟩,⟨Z1192,(R Z4579 u106 106),(R (R Z7753 u64 64) u128 128),Z1192⟩,⟨Z2070,(R (R Z5276 u63 63) u106 106),Z2070,Z2070⟩,⟨Z2898,(R Z5713 u106 106),Z2898,Z2898⟩⟩,⟨⟨(R u65 Z428 65),Z4189,(R Z7018 u46 46),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),Z4701,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2259,(R (R Z5381 u63 63) u106 106),Z2259,Z2259⟩,⟨(R u121 Z3036 121),(R Z5792 u109 109),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z660,Z4305,(R Z7184 u46 46),Z660⟩,⟨Z1738,(R Z4814 u78 78),Z1738,Z1738⟩,⟨Z2583,(R (R Z5471 u91 91) u106 106),Z2583,Z2583⟩,⟨Z3376,(R Z6016 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z978 4),Z4416,Z7428,(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z4891 u78 78),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),(R Z5559 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3642,Z6494,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R (R Z6685 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z4509 u63 63),(R Z7518 u46 46),(R u53 Z1038 53)⟩,⟨Z1976,Z5205,Z1976,Z1976⟩,⟨(R u53 Z2755 53),(R Z5585 u63 63),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z3970 u63 63),Z6861,(R (R Z275 u78 78) u86 86)⟩,⟨Z1290,Z4614,(R (R (R Z7829 u46 46) u64 64) u128 128),Z1290⟩,⟨(R u121 Z2123 121),(R Z5313 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z5746 u63 63),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z523,(R Z4224 u109 109),Z7069,Z523⟩,⟨(R u22 Z1508 22),(R Z4731 u63 63),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2395 u106 106) u109 109),Z5404,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3100 u128 128),(R (R Z5822 u63 63) u109 109),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z758,(R Z4348 u91 91),(R (R Z7256 u64 64) u128 128),Z758⟩,⟨Z1817,(R Z4847 u78 78),Z1817,Z1817⟩,⟨Z2659,(R Z5495 u91 91),Z2659,Z2659⟩,⟨Z3500,Z6188,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,Z6738,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1099 22),Z4540,Z7591,(R u22 Z1099 22)⟩,⟨(R Z2025 u111 111),Z5224,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2807 53),(R Z5672 u109 109),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4009 u78 78) u106 106),Z6910,(R u4 Z340 4)⟩,⟨Z1330,(R (R Z4646 u63 63) u109 109),Z1330,Z1330⟩,⟨(R u47 Z2194 47),Z5334,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2946,(R (R Z5763 u106 106) u109 109),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),(R Z4254 u91 91),(R Z7114 u46 46),(R u68 Z577 68)⟩,⟨(R u95 (R (R Z1605 u79 79) u91 91) 95),(R (R Z4783 u63 63) u78 78),(R u95 (R (R Z1605 u79 79) u91 91) 95),(R u95 (R (R Z1605 u79 79) u91 91) 95)⟩,⟨Z2454,(R Z5425 u91 91),Z2454,Z2454⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z5846 u63 63),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4376,(R (R Z7306 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R Z4863 u78 78) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2692,Z5528,Z2692,Z2692⟩,⟨Z3563,Z6294,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3808,Z6769,(R u68 Z159 68)⟩,⟨(R u95 Z1163 95),(R Z4564 u106 106),(R Z7683 u46 46),(R u95 Z1163 95)⟩,⟨Z2053,(R Z5258 u106 106),Z2053,Z2053⟩,⟨Z2859,Z5695,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z378 68),(R Z4034 u78 78),Z6953,(R u68 Z378 68)⟩,⟨Z1396,Z4682,Z1396,Z1396⟩,⟨Z2239,Z5366,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R Z5779 u106 106),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4285,Z7165,(R u15 Z614 15)⟩,⟨(R u65 Z1692 65),(R (R Z4801 u78 78) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5457 u91 91),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,Z5866,Z3335,Z3335⟩⟩,⟨⟨Z924,Z4397,(R (R Z7382 u64 64) u128 128),Z924⟩,⟨(R u117 Z1909 117),(R (R Z4879 u78 78) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2714,(R Z5545 u106 106),Z2714,Z2714⟩,⟨Z3591,Z6424,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3860,Z6808,(R u1 Z176 1)⟩,⟨(R u96 Z1228 96),(R (R Z4587 u63 63) u106 106),(R (R Z7762 u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2076,(R Z5286 u109 109),Z2076,Z2076⟩,⟨(R Z2907 u128 128),Z5723,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z453,(R Z4195 u91 91),(R Z7027 u46 46),Z453⟩,⟨(R u96 Z1439 96),(R Z4706 u63 63),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2268,Z5386,Z2268,Z2268⟩,⟨Z3060,Z5798,Z3060,Z3060⟩⟩,⟨⟨Z669,(R Z4310 u63 63),Z7192,Z669⟩,⟨Z1761,(R (R Z4818 u78 78) u109 109),Z1761,Z1761⟩,⟨Z2602,(R Z5475 u91 91),Z2602,Z2602⟩,⟨Z3417,Z6052,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z987 4),Z4470,Z7448,(R u4 Z987 4)⟩,⟨Z1957,(R Z4895 u78 78),Z1957,Z1957⟩,⟨(R u117 Z2738 117),(R Z5563 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3674,(R (R Z6532 u64 64) u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u117 Z1067 117),(R Z4514 u106 106),(R (R Z7530 u64 64) u128 128),(R u117 Z1067 117)⟩,⟨(R u47 Z1985 47),(R Z5211 u91 91),(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u53 Z2759 53),Z5656,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,(R Z3986 u78 78),(R (R Z6877 u64 64) u128 128),Z281⟩,⟨Z1302,(R Z4621 u109 109),(R (R Z7842 u64 64) u128 128),Z1302⟩,⟨Z2140,(R Z5318 u91 91),Z2140,Z2140⟩,⟨(R u121 Z2934 121),Z5750,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4234,(R Z7078 u46 46),(R (R Z545 u79 79) u91 91)⟩,⟨(R u22 Z1518 22),(R Z4770 u78 78),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z5410,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R Z3104 u128 128),(R (R Z5827 u63 63) u109 109),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z773,(R Z4356 u91 91),(R (R Z7282 u64 64) u128 128),Z773⟩,⟨(R u4 Z1827 4),(R (R Z4851 u78 78) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R (R Z5502 u63 63) u91 91),Z2665,Z2665⟩,⟨Z3530,(R (R Z6232 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3783,(R Z6744 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1129,Z4546,(R (R Z7626 u64 64) u128 128),Z1129⟩,⟨(R Z2029 u111 111),Z5228,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2819 53),(R Z5680 u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4016 u78 78),Z6918,(R u4 Z347 4)⟩,⟨Z1336,Z4650,Z1336,Z1336⟩,⟨(R u47 Z2207 47),Z5352,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2950 57),(R (R (R Z5767 u63 63) u106 106) u109 109),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4260,(R Z7124 u46 46),(R u68 Z586 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4788 u78 78),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2472,(R (R Z5430 u63 63) u91 91),Z2472,Z2472⟩,⟨Z3203,(R Z5851 u63 63),Z3203,Z3203⟩⟩,⟨⟨Z864,(R Z4381 u106 106),(R (R Z7331 u64 64) u128 128),Z864⟩,⟨(R u68 Z1863 68),(R (R (R Z4867 u63 63) u78 78) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2698,Z5533,Z2698,Z2698⟩,⟨Z3569,(R (R Z6345 u64 64) u128 128),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3827,(R (R Z6778 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u95 Z1169 95),(R Z4569 u106 106),(R (R Z7696 u64 64) u128 128),(R u95 Z1169 95)⟩,⟨Z2059,Z5266,Z2059,Z2059⟩,⟨(R Z2880 u64 64),(R Z5701 u63 63),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4040 u78 78),(R (R Z6981 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1404,Z4688,Z1404,Z1404⟩,⟨Z2243,Z5371,Z2243,Z2243⟩,⟨(R u57 Z3002 57),(R Z5784 u106 106),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z4291,(R (R Z7172 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1706,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5461 u91 91),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3351,(R Z5870 u63 63),Z3351,Z3351⟩⟩,⟨⟨(R Z964 u91 91),Z4405,(R (R Z7391 u64 64) u128 128),(R Z964 u91 91)⟩,⟨Z1925,(R Z4883 u78 78),Z1925,Z1925⟩,⟨Z2718,(R (R Z5550 u63 63) u106 106),Z2718,Z2718⟩,⟨Z3596,(R (R Z6448 u64 64) u128 128),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3866,Z6827,(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z4592 u109 109),Z7797,(R u57 Z1242 57)⟩,⟨Z2080,(R (R Z5291 u63 63) u109 109),Z2080,Z2080⟩,⟨(R Z2911 u128 128),(R Z5727 u109 109),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z462,Z4200,Z7038,Z462⟩,⟨(R Z1470 u31 31),Z4716,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2276,(R Z5390 u109 109),Z2276,Z2276⟩,⟨(R Z3073 u64 64),(R Z5806 u63 63),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4314 u91 91),(R (R Z7201 u64 64) u128 128),(R Z677 u46 46)⟩,⟨Z1765,(R Z4823 u78 78),Z1765,Z1765⟩,⟨Z2609,(R (R Z5480 u63 63) u91 91),Z2609,Z2609⟩,⟨Z3424,(R (R Z6100 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1002 68),Z4480,(R (R Z7473 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1963,(R Z4899 u78 78),Z1963,Z1963⟩,⟨(R u117 Z2742 117),Z5568,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3689,(R (R Z6565 u64 64) u128 128),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3738,Z6715,(R u65 Z31 65)⟩,⟨(R u22 Z1082 22),(R Z4524 u109 109),(R (R Z7560 u64 64) u128 128),(R u22 Z1082 22)⟩,⟨(R u47 Z1995 47),(R Z5215 u91 91),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z5660,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z3992 u78 78) u91 91),Z6885,(R Z328 u79 79)⟩,⟨Z1311,(R Z4632 u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),Z1311⟩,⟨(R Z2157 u46 46),(R Z5324 u91 91),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),(R Z5754 u106 106),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4242,Z7088,(R u4 Z555 4)⟩,⟨(R u96 Z1530 96),(R Z4775 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u47 (R u15 Z2405 15) 47),(R Z5416 u63 63),(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z5833 u109 109),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4362 u91 91),Z7293,(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1834 4),(R Z4855 u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2669,(R (R Z5507 u63 63) u91 91),Z2669,Z2669⟩,⟨Z3536,Z6249,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,Z6749,(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1150 u31 31),(R Z4551 u63 63),Z7650,(R Z1150 u31 31)⟩,⟨Z2033,Z5233,Z2033,Z2033⟩,⟨(R u117 Z2835 117),(R Z5684 u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4021 u78 78),(R (R Z6931 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1340,Z4666,Z1340,Z1340⟩,⟨Z2223,Z5356,Z2223,Z2223⟩,⟨(R u57 Z2954 57),(R Z5771 u106 106),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4270,(R (R Z7136 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1644 96),(R Z4792 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2495,(R (R Z5446 u91 91) u109 109),Z2495,Z2495⟩,⟨(R Z3207 u128 128),(R Z5856 u63 63),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u22 Z882 22),Z4386,(R (R Z7352 u64 64) u128 128),(R u22 Z882 22)⟩,⟨(R u53 Z1879 53),(R Z4871 u78 78),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2703,Z5537,Z2703,Z2703⟩,⟨Z3577,Z6354,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3833,Z6788,(R u68 Z167 68)⟩,⟨Z1182,(R Z4574 u106 106),(R (R Z7732 u64 64) u128 128),Z1182⟩,⟨Z2065,(R Z5270 u106 106),Z2065,Z2065⟩,⟨(R Z2885 u64 64),(R Z5708 u106 106),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4045 u63 63) u78 78),Z7009,(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R Z4692 u63 63),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2253,(R Z5375 u106 106),Z2253,Z2253⟩,⟨(R u57 Z3015 57),(R (R Z5788 u63 63) u106 106),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z654,Z4300,Z7178,Z654⟩,⟨Z1726,(R (R Z4809 u78 78) u91 91),Z1726,Z1726⟩,⟨Z2560,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2560,Z2560⟩,⟨Z3357,Z5966,Z3357,Z3357⟩⟩,⟨⟨(R Z969 u91 91),Z4410,Z7398,(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),(R Z4887 u78 78),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2726 53),Z5554,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3633,Z6471,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3875,(R Z6835 u46 46),(R u65 Z214 65)⟩,⟨Z1256,Z4604,(R (R Z7807 u64 64) u128 128),Z1256⟩,⟨(R u57 Z2086 57),Z5300,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2918 57),Z5733,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4212,Z7053,(R Z487 u78 78)⟩,⟨(R u95 Z1474 95),Z4721,(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R Z2289 u106 106),(R Z5394 u109 109),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3077 u64 64),(R Z5813 u63 63),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4326 u91 91),Z7215,(R u47 (R u15 Z709 15) 47)⟩,⟨Z1799,(R (R Z4839 u78 78) u106 106),Z1799,Z1799⟩,⟨Z2623,(R (R Z5485 u91 91) u109 109),Z2623,Z2623⟩,⟨Z3454,Z6126,Z3454,Z3454⟩⟩,⟨⟨(R u68 Z1010 68),Z4489,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1968,(R (R Z4903 u63 63) u78 78),Z1968,Z1968⟩,⟨(R u117 Z2747 117),Z5573,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3697,Z6623,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R (R Z6669 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1023,Z4502,(R Z7508 u46 46),Z1023⟩,⟨Z1973,Z5201,Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z5582,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u22 Z244 22),Z3881,Z6846,(R u22 Z244 22)⟩,⟨(R u121 Z1280 121),Z4610,Z7821,(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5310,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z5740,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z493,Z4218,(R Z7064 u46 46),Z493⟩,⟨(R u22 Z1505 22),(R Z4728 u63 63),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2294 u106 106),Z5401,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3094,(R Z5819 u109 109),Z3094,Z3094⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z4340 u91 91) u109 109),Z7238,(R u47 (R u15 Z718 15) 47)⟩,⟨Z1814,(R Z4844 u78 78),Z1814,Z1814⟩,⟨Z2645,(R Z5492 u91 91),Z2645,Z2645⟩,⟨Z3471,Z6174,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3762,Z6733,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1093 22),Z4536,Z7578,(R u22 Z1093 22)⟩,⟨Z2010,(R Z5220 u91 91),Z2010,Z2010⟩,⟨(R u117 Z2785 117),(R Z5667 u106 106),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z334,(R Z4002 u78 78),Z6902,Z334⟩,⟨Z1325,(R Z4641 u109 109),Z1325,Z1325⟩,⟨(R Z2162 u46 46),Z5331,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),(R (R Z5760 u63 63) u106 106),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4249 u63 63),Z7100,(R u4 Z564 4)⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z4780 u78 78),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z5422 u91 91),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z5842 u63 63),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z833,(R (R Z4368 u63 63) u91 91),Z7302,Z833⟩,⟨(R u68 Z1851 68),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2681,(R Z5524 u109 109),Z2681,Z2681⟩,⟨Z3550,(R Z6277 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3803,Z6766,(R u4 Z147 4)⟩,⟨(R u95 Z1157 95),(R (R Z4558 u106 106) u109 109),(R (R Z7666 u64 64) u128 128),(R u95 Z1157 95)⟩,⟨Z2047,Z5251,Z2047,Z2047⟩,⟨(R u117 Z2846 117),Z5690,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4030 u78 78),(R (R Z6945 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R Z1364 u31 31),Z4678,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2236 u111 111),(R Z5362 u63 63),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2976 121),(R Z5776 u106 106),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z607,Z4278,(R (R Z7151 u64 64) u128 128),Z607⟩,⟨(R u1 Z1663 1),(R Z4797 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z5454 u91 91) u106 106),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3323,(R Z5862 u63 63),Z3323,Z3323⟩⟩,⟨⟨(R Z915 u86 86),Z4393,(R (R Z7361 u64 64) u128 128),(R Z915 u86 86)⟩,⟨(R u117 Z1900 117),(R (R Z4876 u78 78) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2709,(R Z5542 u106 106),Z2709,Z2709⟩,⟨Z3585,(R (R Z6400 u64 64) u128 128),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3854,Z6800,(R u68 Z172 68)⟩,⟨(R Z1207 u32 32),(R Z4582 u106 106),Z7754,(R Z1207 u32 32)⟩,⟨Z2071,Z5281,Z2071,Z2071⟩,⟨Z2901,(R Z5715 u106 106),Z2901,Z2901⟩⟩,⟨⟨Z440,Z4190,(R (R Z7021 u64 64) u128 128),Z440⟩,⟨Z1435,Z4702,Z1435,Z1435⟩,⟨Z2264,(R Z5382 u109 109),Z2264,Z2264⟩,⟨(R u121 Z3037 121),(R Z5793 u109 109),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z663,Z4306,Z7186,Z663⟩,⟨Z1744,(R Z4815 u78 78),Z1744,Z1744⟩,⟨Z2585,(R (R (R Z5472 u63 63) u91 91) u106 106),Z2585,Z2585⟩,⟨Z3412,(R (R Z6028 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z982 4),(R Z4417 u63 63),(R (R Z7433 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),(R Z4892 u78 78),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),(R Z5560 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3644,Z6508,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R (R Z6686 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),(R Z4510 u63 63),(R (R Z7521 u64 64) u128 128),(R u53 Z1041 53)⟩,⟨Z1977,Z5206,Z1977,Z1977⟩,⟨(R u53 Z2756 53),(R Z5586 u63 63),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),(R Z3982 u78 78),(R Z6865 u46 46),(R Z277 u86 86)⟩,⟨Z1291,(R Z4617 u63 63),(R (R Z7832 u64 64) u128 128),Z1291⟩,⟨(R u121 Z2125 121),(R Z5315 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),Z5747,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4226,Z7071,(R (R Z540 u79 79) u91 91)⟩,⟨(R u22 Z1509 22),(R Z4732 u63 63),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z5406,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨(R Z3101 u128 128),(R Z5823 u109 109),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4350 u91 91),(R Z7274 u46 46),(R u15 Z759 15)⟩,⟨Z1818,(R (R Z4848 u63 63) u78 78),Z1818,Z1818⟩,⟨Z2660,(R Z5496 u91 91),Z2660,Z2660⟩,⟨Z3503,Z6194,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,Z6740,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1100 22),Z4541,(R Z7593 u46 46),(R u22 Z1100 22)⟩,⟨Z2026,(R Z5225 u106 106),Z2026,Z2026⟩,⟨(R u53 Z2809 53),Z5677,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4010 u78 78) u106 106),(R Z6913 u46 46),(R u4 Z341 4)⟩,⟨Z1331,(R (R Z4647 u63 63) u109 109),Z1331,Z1331⟩,⟨(R u47 Z2196 47),Z5336,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2947 57),(R (R Z5764 u106 106) u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4256 u91 91),Z7116,(R u68 Z580 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z4784 u78 78) u91 91),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R u47 Z2459 47),(R Z5427 u91 91),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R Z3183 u46 46),Z5848,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u65 Z849 65),Z4377,Z7310,(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R (R Z4864 u78 78) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2693,Z5529,Z2693,Z2693⟩,⟨Z3564,Z6298,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3809,Z6774,(R u68 Z160 68)⟩,⟨(R u95 Z1164 95),(R Z4565 u106 106),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u95 Z1164 95)⟩,⟨Z2055,Z5263,Z2055,Z2055⟩,⟨Z2865,(R Z5697 u63 63),Z2865,Z2865⟩⟩,⟨⟨(R u68 Z379 68),(R Z4036 u78 78),(R (R Z6958 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1397,Z4683,Z1397,Z1397⟩,⟨(R Z2240 u111 111),Z5367,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z2998 u106 106),(R Z5781 u106 106),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z615 15),Z4286,(R (R Z7166 u64 64) u128 128),(R u15 Z615 15)⟩,⟨(R u65 Z1694 65),(R (R Z4802 u78 78) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5458 u91 91),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R Z5867 u63 63),Z3337,Z3337⟩⟩,⟨⟨Z935,Z4398,(R Z7384 u46 46),Z935⟩,⟨(R u117 Z1913 117),(R (R Z4880 u78 78) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2715,(R Z5547 u106 106),Z2715,Z2715⟩,⟨Z3593,Z6430,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3861,Z6812,(R u1 Z180 1)⟩,⟨(R Z1231 u86 86),(R (R Z4588 u63 63) u106 106),(R Z7764 u46 46),(R Z1231 u86 86)⟩,⟨Z2077,(R Z5288 u109 109),Z2077,Z2077⟩,⟨Z2908,(R Z5724 u63 63),Z2908,Z2908⟩⟩,⟨⟨Z456,(R Z4196 u91 91),(R (R Z7030 u64 64) u128 128),Z456⟩,⟨(R Z1444 u91 91),(R Z4707 u63 63),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2273,Z5387,Z2273,Z2273⟩,⟨Z3061,Z5799,Z3061,Z3061⟩⟩,⟨⟨(R Z674 u46 46),(R Z4311 u63 63),Z7197,(R Z674 u46 46)⟩,⟨(R Z1762 u106 106),(R Z4819 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,(R Z5477 u91 91),Z2606,Z2606⟩,⟨Z3418,Z6062,Z3418,Z3418⟩⟩,⟨⟨(R u4 Z989 4),(R Z4473 u106 106),(R Z7449 u46 46),(R u4 Z989 4)⟩,⟨Z1959,(R Z4896 u78 78),Z1959,Z1959⟩,⟨(R u117 Z2739 117),(R Z5564 u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3675,Z6542,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z4518,Z7540,(R u117 Z1069 117)⟩,⟨(R u47 Z1986 47),(R (R Z5212 u91 91) u106 106),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z5657,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R u15 Z301 15),(R Z3987 u78 78),(R Z6879 u46 46),(R u15 Z301 15)⟩,⟨Z1305,(R Z4625 u109 109),(R Z7844 u46 46),Z1305⟩,⟨Z2145,(R (R Z5319 u91 91) u109 109),Z2145,Z2145⟩,⟨(R u121 Z2935 121),(R Z5751 u63 63),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z546,Z4237,(R (R Z7081 u64 64) u128 128),Z546⟩,⟨Z1519,(R Z4772 u78 78),Z1519,Z1519⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5411 u63 63),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3105,(R Z5830 u109 109),Z3105,Z3105⟩⟩,⟨⟨(R Z784 u32 32),(R Z4358 u91 91),(R (R Z7286 u64 64) u128 128),(R Z784 u32 32)⟩,⟨(R u4 Z1828 4),(R Z4852 u78 78),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R Z5504 u91 91),Z2666,Z2666⟩,⟨Z3531,Z6238,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,Z6746,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1130,Z4548,(R (R (R Z7629 u46 46) u64 64) u128 128),Z1130⟩,⟨Z2030,Z5229,Z2030,Z2030⟩,⟨(R u53 Z2822 53),(R Z5681 u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4017 u78 78) u109 109),Z6920,(R u4 Z351 4)⟩,⟨Z1337,Z4651,Z1337,Z1337⟩,⟨Z2213,(R Z5353 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2951 57),(R Z5768 u106 106),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4265,(R (R Z7127 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z4789 u78 78) u106 106),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5443 u91 91),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3204,(R Z5852 u63 63),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z875 22),(R Z4382 u106 106),(R (R Z7342 u64 64) u128 128),(R u22 Z875 22)⟩,⟨(R u68 Z1864 68),(R (R Z4868 u78 78) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2699,(R Z5534 u109 109),Z2699,Z2699⟩,⟨Z3570,(R (R Z6346 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3828,Z6782,(R u68 Z164 68)⟩,⟨(R u95 Z1172 95),(R Z4570 u106 106),(R (R Z7726 u64 64) u128 128),(R u95 Z1172 95)⟩,⟨Z2060,(R Z5267 u63 63),Z2060,Z2060⟩,⟨(R Z2881 u64 64),(R Z5704 u63 63),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4041 u78 78),Z6982,(R u1 Z404 1)⟩,⟨Z1409,(R Z4689 u63 63),Z1409,Z1409⟩,⟨Z2245,(R Z5372 u63 63),Z2245,Z2245⟩,⟨(R u57 Z3003 57),(R (R Z5785 u63 63) u106 106),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z4293,Z7173,(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1712,(R (R Z4806 u78 78) u91 91),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5462 u91 91),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3352,(R Z5871 u63 63),Z3352,Z3352⟩⟩,⟨⟨Z966,Z4406,(R Z7393 u46 46),Z966⟩,⟨Z1928,(R Z4884 u78 78),Z1928,Z1928⟩,⟨(R u53 Z2722 53),(R Z5551 u109 109),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,Z6454,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3868,(R (R Z6828 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),Z4597,(R Z7799 u46 46),(R u57 Z1248 57)⟩,⟨Z2081,Z5294,Z2081,Z2081⟩,⟨(R u57 Z2914 57),(R Z5728 u109 109),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z464,Z4206,Z7046,Z464⟩,⟨(R Z1471 u31 31),(R Z4717 u63 63),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2278,(R Z5391 u109 109),Z2278,Z2278⟩,⟨(R Z3074 u64 64),(R Z5810 u63 63),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4316 u91 91),Z7202,(R Z678 u46 46)⟩,⟨Z1782,(R Z4824 u78 78),Z1782,Z1782⟩,⟨Z2610,(R (R Z5481 u91 91) u109 109),Z2610,Z2610⟩,⟨Z3425,Z6101,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1004 68),(R Z4481 u109 109),(R Z7475 u46 46),(R u68 Z1004 68)⟩,⟨Z1964,(R (R Z4900 u63 63) u78 78),Z1964,Z1964⟩,⟨(R u117 Z2743 117),Z5569,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3690,(R (R Z6566 u64 64) u128 128),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3739,Z6716,(R u65 Z32 65)⟩,⟨(R u22 Z1084 22),Z4526,(R Z7562 u46 46),(R u22 Z1084 22)⟩,⟨Z2000,(R Z5216 u91 91),Z2000,Z2000⟩,⟨(R u117 Z2780 117),(R Z5662 u63 63),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z3993 u78 78),Z6886,(R Z329 u79 79)⟩,⟨Z1312,(R Z4633 u109 109),Z1312,Z1312⟩,⟨(R Z2158 u46 46),(R (R Z5326 u63 63) u91 91),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2939 121),(R Z5756 u106 106),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4244,Z7090,(R u4 Z557 4)⟩,⟨Z1533,(R (R Z4776 u78 78) u109 109),Z1533,Z1533⟩,⟨(R u47 Z2406 47),(R Z5417 u63 63),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z5834 u63 63) u109 109),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z811,(R Z4364 u91 91),Z7294,Z811⟩,⟨(R u4 Z1836 4),(R Z4856 u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2671,(R (R Z5508 u63 63) u91 91),Z2671,Z2671⟩,⟨Z3538,Z6250,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3792,Z6759,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1151 u31 31),(R Z4552 u63 63),(R (R Z7651 u64 64) u128 128),(R Z1151 u31 31)⟩,⟨Z2034,(R Z5234 u63 63),Z2034,Z2034⟩,⟨(R u117 Z2836 117),(R (R Z5686 u63 63) u109 109),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4022 u78 78),Z6933,(R u68 Z365 68)⟩,⟨Z1343,(R Z4670 u63 63),Z1343,Z1343⟩,⟨Z2224,Z5357,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z5772 u106 106),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z599,(R Z4273 u106 106),Z7145,Z599⟩,⟨(R u96 Z1646 96),(R Z4793 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2498,(R Z5447 u91 91),Z2498,Z2498⟩,⟨(R Z3208 u128 128),Z5858,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z905,Z4387,Z7355,Z905⟩,⟨(R u53 Z1885 53),(R Z4872 u78 78),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2704,Z5538,Z2704,Z2704⟩,⟨Z3579,Z6358,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3835,(R Z6789 u46 46),(R u68 Z168 68)⟩,⟨(R u22 Z1185 22),(R Z4576 u106 106),Z7746,(R u22 Z1185 22)⟩,⟨Z2066,(R Z5271 u106 106),Z2066,Z2066⟩,⟨Z2892,(R (R Z5709 u106 106) u109 109),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4046 u63 63) u78 78),Z7010,(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),Z4694,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,(R Z5376 u106 106),Z2254,Z2254⟩,⟨(R u121 Z3026 121),(R Z5789 u109 109),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z655,Z4301,Z7181,Z655⟩,⟨Z1729,(R (R Z4810 u78 78) u91 91),Z1729,Z1729⟩,⟨Z2576,(R (R Z5466 u91 91) u106 106),Z2576,Z2576⟩,⟨Z3359,Z5970,Z3359,Z3359⟩⟩,⟨⟨Z970,Z4412,Z7401,Z970⟩,⟨(R Z1946 u46 46),(R (R Z4888 u63 63) u78 78),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2728 53),Z5555,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3635,(R (R Z6490 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3876,(R (R Z6838 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z4605,Z7810,(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z5301,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),Z5734,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4213 u106 106),Z7056,(R (R Z488 u78 78) u106 106)⟩,⟨(R u95 Z1476 95),Z4722,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2290 u106 106),(R (R Z5396 u63 63) u109 109),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3078 u64 64),Z5814,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4329 u91 91) u106 106),Z7220,(R u15 Z710 15)⟩,⟨Z1802,(R Z4840 u78 78),Z1802,Z1802⟩,⟨Z2634,(R (R Z5486 u91 91) u109 109),Z2634,Z2634⟩,⟨Z3455,Z6129,Z3455,Z3455⟩⟩,⟨⟨(R u68 Z1012 68),Z4494,(R (R Z7488 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1969,(R Z5193 u91 91),Z1969,Z1969⟩,⟨(R u117 Z2748 117),Z5574,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,(R (R Z6627 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34842 ok34842)
