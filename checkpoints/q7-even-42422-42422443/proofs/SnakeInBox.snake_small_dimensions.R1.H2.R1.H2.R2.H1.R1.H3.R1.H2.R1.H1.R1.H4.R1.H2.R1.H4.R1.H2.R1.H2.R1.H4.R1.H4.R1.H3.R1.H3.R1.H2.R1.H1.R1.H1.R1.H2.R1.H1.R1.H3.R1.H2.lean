import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37303 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473723) (lf 1153018271696814102) (lf 90117)) (node (lf 6715398561535624495238) (lf 139647037456462) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 598085) (lf 8412724206189379584058) (lf 598085) (lf 598085)) (node (lf 2056431) (lf 8191075021639542636556) (lf 2056431) (lf 2056431))) (node (node (lf 1384601) (lf 3539307) (lf 8560145018799807512602) (lf 1384601)) (node (lf 34637904994319) (lf 102262098051102) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 1035940071326990412) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 6493947546356924235790) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 94566926172204) (lf 1153049058693939232) (lf 1812127763)) (node (lf 31339772796951) (lf 139649520484396) (lf 31339772796951) (lf 31339772796951)) (node (lf 69825498701911) (lf 124804099375118) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445854497302812229816) (lf 1153043559927758862) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 34636831121431) (lf 13691314252) (lf 8560289146082511536176) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 12080300084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229124) (lf 140749300523056) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244301) (lf 1044939574134423572) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3211601) (lf 8191237156723686408214) (lf 1204359)) (node (lf 11342766245) (lf 119855693824090) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 139651667968076) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 8560081960708442816524) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 3424633) (lf 7305649331493499338784) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 1026932871938015262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 1026940568519524430) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040053) (lf 7969714093854136991758) (lf 2040053) (lf 2040053))) (node (node (lf 84023517438318590189256710) (lf 981880385338818606) (lf 8560172045895129923620) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 9297996778346138517550) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 15234465812) (lf 140202833862875) (lf 140202833862875)) (node (lf 1711436586065690716) (lf 738675003700232212) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 86441664369572614550798350) (lf 15301640197) (lf 140749837140024) (lf 86441664369572614550798350)) (node (lf 69823216672815) (lf 1144013269855027252) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394278) (lf 17181728860) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211543) (lf 140752387293204) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3440987) (lf 6789122479731647971354) (lf 1613957)) (node (lf 11611234467) (lf 126452897808486) (lf 11611234467) (lf 11611234467)) (node (lf 129756131049668) (lf 16912449622) (lf 129756131049668) (lf 129756131049668)) (node (lf 7449927759) (lf 140746884349964) (lf 7449927759) (lf 7449927759))) (node (node (lf 1171471) (lf 3473791) (lf 1153018272367902752) (lf 1171471)) (node (lf 97318457409704) (lf 1008926169741606942) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711885001) (lf 1135026961187029078) (lf 16711885001) (lf 16711885001)) (node (lf 7986798679) (lf 7231916388498450808846) (lf 7986798679) (lf 7986798679))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 1153025969352065062) (lf 5973155865)) (node (lf 31339772813337) (lf 918829989012013102) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321697) (lf 1022408385213284378) (lf 6510321697) (lf 6510321697)) (node (lf 140204310388959) (lf 999887084514967572) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013854883) (lf 16912449543) (lf 1153040265016705092) (lf 12013854883)) (node (lf 13624713411) (lf 123157516910646) (lf 13624713411) (lf 13624713411)) (node (lf 108807751456828358694338600) (lf 720652908340871180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 6493974572352735019030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598033) (lf 3539301) (lf 8560036932408750424090) (lf 598033)) (node (lf 11068532859376786243596) (lf 918829986595848222) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7584096335) (lf 15301738596) (lf 7584096335) (lf 7584096335)) (node (lf 958547) (lf 1044913185855012878) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 119855827861534) (lf 882793494069411872) (lf 2214731789)) (node (lf 12282388627) (lf 9150368781461153497132) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331868826) (lf 1035953266137808996) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 113643491687329514818043960) (lf 855762000700489742) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698111123) (lf 100064484524086) (lf 855780692398161968) (lf 14698111123)) (node (lf 9150418326558640242840) (lf 9298194936729743179822) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1892579) (lf 1044959918857977888) (lf 1892579) (lf 1892579)) (node (lf 141304291852512) (lf 855780690384781332) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 6641602578041397330052) (lf 1135019265209892940) (lf 1153049062452035672) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 123157785346106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 7010438364923710062604) (lf 893003) (lf 893003)) (node (lf 3424565) (lf 6494001593950499291158) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 7969822184643240591382) (lf 548871)) (node (lf 8486322024707295297670) (lf 126452763508822) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860233) (lf 1135009369001164858) (lf 860233) (lf 860233)) (node (lf 1859755) (lf 7010501415318493364236) (lf 1859755) (lf 1859755))) (node (node (lf 1138699) (lf 3441009) (lf 8191246166121964421146) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 14630469662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564352197) (lf 8486484170782192386124) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 7305604285601620901902) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 94566926385196) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 65424767508503) (lf 981879282807193644) (lf 65424767508503) (lf 65424767508503)) (node (lf 52232909938767) (lf 1022405085873045518) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 738672804676943892) (lf 1024123) (lf 1024123))) (node (node (lf 52231030448159) (lf 704517) (lf 7305766438277950718008) (lf 52231030448159)) (node (lf 1482925) (lf 126455917625396) (lf 1482925) (lf 1482925)) (node (lf 9003074083391570215076) (lf 124806918537272) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162383) (lf 140750642249748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3342673) (lf 8560181045397803286550) (lf 1335435)) (node (lf 11879653541) (lf 1026943869269082208) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 15301640270) (lf 14698504331) (lf 14698504331)) (node (lf 15906676941) (lf 8191183108030599725068) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 3219847) (lf 6494001599448057430048) (lf 1155085)) (node (lf 8781505959783715618958) (lf 1135019264605519902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038939215151126) (lf 1144034160575987790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1153009475066789902) (lf 16980549813) (lf 16980549813))) (node (node (lf 100065759912070) (lf 95666572230702) (lf 140748494962724) (lf 100065759912070)) (node (lf 100617327796375) (lf 119858445107246) (lf 100617327796375) (lf 100617327796375)) (node (lf 139653010940122) (lf 17181728788) (lf 139653010940122) (lf 139653010940122)) (node (lf 2089087) (lf 999883785980035092) (lf 2089087) (lf 2089087))) (node (node (lf 1297089471455674392) (lf 15436128358) (lf 1153030369009254462) (lf 1297089471455674392)) (node (lf 105015911309487) (lf 9298167918430513791028) (lf 105015911309487) (lf 105015911309487)) (node (lf 1908841) (lf 639588114242846732) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 6493947550754970746902) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3195229) (lf 7969714100451206758426) (lf 319495)) (node (lf 12550791339) (lf 139646433361927) (lf 12550791339) (lf 12550791339)) (node (lf 129756131000460) (lf 126458467762266) (lf 129756131000460) (lf 129756131000460)) (node (lf 7449731119) (lf 693632409685622798) (lf 7449731119) (lf 7449731119))) (node (node (lf 81605370723237347941498886) (lf 100064618266629) (lf 7969822190140798730272) (lf 81605370723237347941498886)) (node (lf 97318323159184) (lf 1144034160575987742) (lf 97318323159184) (lf 97318323159184)) (node (lf 1117015867454455960) (lf 1144037459110920278) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130791) (lf 8191147080333092323342) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458905) (lf 1135006071070359604) (lf 1044926379995136038) (lf 12416458905)) (node (lf 94300641405253634983526424) (lf 1116988373153202222) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 141302345490593) (lf 124804905271322) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106302) (lf 828752495148040212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528894341157) (lf 17046683655) (lf 1153049061109858372) (lf 55528894341157)) (node (lf 1613893) (lf 136351656640566) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 828739301008375820) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 792718202986954778) (lf 79791760605869320014184452)) (node (lf 11879686309) (lf 12080021534) (lf 11879686309) (lf 11879686309)) (node (lf 7584096333) (lf 15435956326) (lf 7584096333) (lf 7584096333)) (node (lf 974931) (lf 6051207674188580175886) (lf 974931) (lf 974931))) (node (node (lf 270353) (lf 9060614174) (lf 8191246169420499304480) (lf 270353)) (node (lf 1482805) (lf 7527109346167288709164) (lf 1482805) (lf 1482805)) (node (lf 53332555817037) (lf 9298276031209849946212) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775456441) (lf 1153029266276384782) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120409073868939) (lf 12483338298) (lf 882802290162434096) (lf 120409073868939)) (node (lf 32439015923739) (lf 8264961099116549947444) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731139018789) (lf 1022435873675477028) (lf 57731139018789) (lf 57731139018789)) (node (lf 3416479) (lf 96763197653012) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113757855876) (lf 119855827861582) (lf 1153049062854688862) (lf 8412526040113757855876)) (node (lf 56630687883331) (lf 136351925076026) (lf 56630687883331) (lf 56630687883331)) (node (lf 909355) (lf 1153003977374351372) (lf 909355) (lf 909355)) (node (lf 3424567) (lf 747680007689912342) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 1153022669743390742) (lf 286739)) (node (lf 3825541159) (lf 136348502523990) (lf 3825541159) (lf 3825541159)) (node (lf 15638012103) (lf 13690912844) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 1153011673955860492) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5033271307) (lf 3359091) (lf 140747823874074) (lf 5033271307)) (node (lf 97318524477583) (lf 917534) (lf 97318524477583) (lf 97318524477583)) (node (lf 16376332498) (lf 9298185946023162839116) (lf 16376332498) (lf 16376332498)) (node (lf 8389599349) (lf 8559982882616152113166) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243006692703223812) (lf 1135001673023848492) (lf 8560081973902582349860) (lf 1243006692703223812)) (node (lf 93696104703966975552176150) (lf 98967723868206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909873183) (lf 124804099964942) (lf 52232909873183) (lf 52232909873183)) (node (lf 2072827) (lf 855766396733407252) (lf 2072827) (lf 2072827))) (node (node (lf 34636696870927) (lf 14630469637) (lf 1153025970560024632) (lf 34636696870927)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 140754334187576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326223) (lf 1044943972181000212) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3490135) (lf 1153040261929697302) (lf 1597603)) (node (lf 15637815465) (lf 1144037459715145824) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 16912449614) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 1153025967607234572) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731940491) (lf 3441021) (lf 6789194540624220913696) (lf 9731940491)) (node (lf 62125695688721) (lf 136347495546910) (lf 62125695688721) (lf 62125695688721)) (node (lf 66526963769431) (lf 1035953265466703950) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023543) (lf 8560027918612425900046) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 12080701492) (lf 6789194543922755797030) (lf 2214797335)) (node (lf 7010591510958326464662) (lf 11677859886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051161) (lf 1022413882503069718) (lf 53332690051161) (lf 53332690051161)) (node (lf 14093884496544365527102) (lf 747685501624123412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15100813465) (lf 917511) (lf 999903577189875774) (lf 15100813465)) (node (lf 105015844192430) (lf 1135006070466281524) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454243913) (lf 6493893502061884063756) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178785) (lf 7305604289999667413014) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3162463) (lf 1153009475872096282) (lf 1368199)) (node (lf 6862972516324592599178) (lf 1144052852877934716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989263) (lf 139652607492186) (lf 6375989263) (lf 6375989263)) (node (lf 62129856913457) (lf 792711602964168718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 79174434898054) (lf 95666571690014) (lf 1153022670414479392) (lf 79174434898054)) (node (lf 3557187619) (lf 1117018059967332382) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961290) (lf 1008926170815397978) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781943) (lf 7305739393590442262542) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 100064484245558) (lf 7010591507102250238000) (lf 1269787)) (node (lf 101717107974297) (lf 9150566940944269787182) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214564909216) (lf 1022413883174158368) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 141304359002361) (lf 792724797103849492) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044227608580) (lf 112159112216652) (lf 999907975236386886) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 1035927976699150390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425576) (lf 76971988123660) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457325) (lf 8560009908611962896406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646727) (lf 3260777) (lf 7010591495007622332442) (lf 1646727)) (node (lf 11611185293) (lf 98963563118622) (lf 11611185293) (lf 11611185293)) (node (lf 12396644405983100600336) (lf 16643981424) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 679987) (lf 7010438366023221690382) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 139646903238686) (lf 8191327234213792120864) (lf 11879456911)) (node (lf 11363716797751741530148) (lf 11543429164) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1567305453124927564) (lf 1022399588180606988) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 136905641238745) (lf 8560181040999756775438) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 102263507501114) (lf 8560181059691454447664) (lf 1269901)) (node (lf 11585104749883086422042) (lf 9371765743541136310324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 1022425978204897318) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178761) (lf 855785088431357972) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 125353386082382) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 8265060181606887161914) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 6051252709085342334988) (lf 614443) (lf 614443)) (node (lf 3211577) (lf 6789194535126662774806) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 8191210135125922136086) (lf 1204357)) (node (lf 7046766629) (lf 1008926172224684122) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 7584194637) (lf 7231916387398939181068) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3539315) (lf 6125057710773940551712) (lf 11476770955)) (node (lf 96218744414351) (lf 112155421147166) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 7516897358) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389566517) (lf 6789122473134578204686) (lf 8389566517) (lf 8389566517))) (node (node (lf 1237015) (lf 11677319175) (lf 855774095328395300) (lf 1237015)) (node (lf 101717107957911) (lf 8486313017503677579310) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825364418591) (lf 124804904730644) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 999881586956746772) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 15033171973) (lf 8560181064089500958776) (lf 52228882882575)) (node (lf 34638576082975) (lf 1035926877187457076) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108608413863) (lf 1044959921408114758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277077) (lf 122052099670036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 303109) (lf 3277145) (lf 8560289131788860375062) (lf 303109)) (node (lf 3154485291) (lf 1117018059967332359) (lf 3154485291) (lf 3154485291)) (node (lf 51132458639373) (lf 15301640278) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 1153030365653811212) (lf 8523751535) (lf 8523751535))) (node (node (lf 11611021453) (lf 3359103) (lf 7969786161343779700768) (lf 11611021453)) (node (lf 11216124826914795094032) (lf 123151745466398) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12691900407449987383320) (lf 139646433361998) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121147447) (lf 8191102044336818536462) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 981883683739484212) (lf 8560118003799113007142) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 918829986730311726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 1130525562327777302) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304358953151) (lf 882793492458504212) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 16643981319) (lf 1153043563148984382) (lf 11208532131)) (node (lf 139650796011694) (lf 112162400469046) (lf 139650796011694) (lf 139650796011694)) (node (lf 62129454227497) (lf 8190993956846249820172) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326241) (lf 8559982887014198624278) (lf 3326241) (lf 3326241)))) (node (node (node (lf 335879) (lf 3375461) (lf 8560027925209495666714) (lf 335879)) (node (lf 11068262641749675245580) (lf 1008900880973791262) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510207053) (lf 136354475212896) (lf 6510207053) (lf 6510207053)) (node (lf 7584161841) (lf 891790796242714638) (lf 7584161841) (lf 7584161841))) (node (node (lf 1140973581) (lf 245767) (lf 855771896305139744) (lf 1140973581)) (node (lf 12148170915) (lf 138546787516446) (lf 12148170915) (lf 12148170915)) (node (lf 104576584825607806998102042) (lf 1144034160576168026) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 66527500640313) (lf 1153022669206519822) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 50031738707987) (lf 981884783251111990) (lf 828759094633889840) (lf 50031738707987)) (node (lf 136901614280857) (lf 9150611976940543574062) (lf 136901614280857) (lf 136901614280857)) (node (lf 843875) (lf 1022435873407041568) (lf 843875) (lf 843875)) (node (lf 1157564759124410592) (lf 999890383049900052) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229436579) (lf 1026932874152804428) (lf 1153049061244076102) (lf 125906229436579)) (node (lf 15369543875) (lf 112162668904506) (lf 15369543875) (lf 15369543875)) (node (lf 1117020815994978472) (lf 5903633720499123699724) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211569) (lf 738672808435154966) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646725) (lf 3391851) (lf 1153022670011826202) (lf 1646725)) (node (lf 1433647) (lf 918836583665713182) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 139654620758136) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 8191029986742780477454) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079378060) (lf 11543830572) (lf 1044923081460252704) (lf 792721505079378060)) (node (lf 12148170917) (lf 126455380754476) (lf 12148170917) (lf 12148170917)) (node (lf 53332690034767) (lf 1022439170599796748) (lf 53332690034767) (lf 53332690034767)) (node (lf 141303956054201) (lf 1153040261392826382) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18144022454287) (lf 102263641997370) (lf 1153040263674527792) (lf 18144022454287)) (node (lf 12550824091) (lf 837768494254080052) (lf 12550824091) (lf 12550824091)) (node (lf 134705812644005) (lf 1022425978875985968) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293449) (lf 999900278654697492) (lf 3293449) (lf 3293449))) (node (node (lf 100617059360931) (lf 9060614222) (lf 100617059360931) (lf 100617059360931)) (node (lf 4899528773) (lf 102262098214970) (lf 4899528773) (lf 4899528773)) (node (lf 2056429) (lf 7231844329804901122060) (lf 2056429) (lf 2056429)) (node (lf 3326265) (lf 7969786155846221561878) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 7010591492808599076886) (lf 90119)) (node (lf 8486285992611741450374) (lf 123154228576342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973286981) (lf 1008908578629353530) (lf 5973286981) (lf 5973286981)) (node (lf 1958091) (lf 8560009903114404757516) (lf 1958091) (lf 1958091))) (node (node (lf 1646745) (lf 3285391) (lf 1153025968546758682) (lf 1646745)) (node (lf 34637770711055) (lf 13690830878) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 112157702864972) (lf 1728659) (lf 1728659)) (node (lf 2056403) (lf 6789095451536813932558) (lf 2056403) (lf 2056403))) (node (node (lf 10403111059) (lf 981879285692973100) (lf 6494001601647080685604) (lf 10403111059)) (node (lf 34638441930791) (lf 8043699245025388494892) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001951) (lf 1022399588314824718) (lf 53332690001951) (lf 53332690001951)) (node (lf 9187586568371679461560) (lf 1153049057485979662) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 52229017165847) (lf 638981) (lf 1153043562209460272) (lf 52229017165847)) (node (lf 1532085) (lf 119858847760436) (lf 1532085) (lf 1532085)) (node (lf 9003074085041039229092) (lf 140754334122032) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260685) (lf 140750239547412) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3244369) (lf 8560172038198548529174) (lf 1335431)) (node (lf 11879653543) (lf 119855828041818) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 704590) (lf 14698520779) (lf 14698520779)) (node (lf 8389500973) (lf 1153018271025725452) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 3449251) (lf 8191093047033168429088) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 1035940071326973982) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 1035947767908483150) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 720654011879129102) (lf 16712114357) (lf 16712114357))) (node (node (lf 84023517546404981246148614) (lf 1008901983103090734) (lf 8560181053094384680996) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 112161863598126) (lf 135802102669463) (lf 135802102669463)) (node (lf 139653010940122) (lf 122052435230740) (lf 139653010940122) (lf 139653010940122)) (node (lf 14020088513050675347548) (lf 747682203089190932) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1318945) (lf 15301910628) (lf 8560289150480558047288) (lf 1318945)) (node (lf 69823216672799) (lf 8265123228703135580212) (lf 69823216672799) (lf 69823216672799)) (node (lf 8781695141208057757862) (lf 17181925468) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227927) (lf 140753058463764) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3473755) (lf 7010483408616565243930) (lf 1105927)) (node (lf 12550774955) (lf 1135033558995271782) (lf 12550774955) (lf 12550774955)) (node (lf 112713499443340) (lf 17046683734) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449927727) (lf 1153043559793541132) (lf 7449927727) (lf 7449927727))) (node (node (lf 43433863667727) (lf 3506559) (lf 7010591498306157215776) (lf 43433863667727)) (node (lf 797232803100295312) (lf 1026940568519524382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16711884953) (lf 1144034160575987798) (lf 16711884953) (lf 16711884953)) (node (lf 7986798647) (lf 7305703364793423233038) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1026919677798285319) (lf 8191246172719034187814) (lf 10805780631)) (node (lf 66524279136309) (lf 1008901980485697582) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288929) (lf 1022413882771505178) (lf 6510288929) (lf 6510288929)) (node (lf 140204310257855) (lf 1044923081459761172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013887651) (lf 16912539772) (lf 1044942872669552708) (lf 12013887651)) (node (lf 14161584323) (lf 125356540198966) (lf 14161584323) (lf 14161584323)) (node (lf 108807751488355205487591464) (lf 738667307118788620) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 6789122477532624715798) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3359079) (lf 6789194537325686030362) (lf 335897)) (node (lf 11879686315) (lf 1008901980485435422) (lf 11879686315) (lf 11879686315)) (node (lf 6510206993) (lf 136354743648356) (lf 6510206993) (lf 6510206993)) (node (lf 958515) (lf 140747017977870) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 123154362794014) (lf 8191237162221244547104) (lf 3288473613)) (node (lf 12550824099) (lf 98967589650476) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331803290) (lf 9150621013826612281444) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 13872496542763149099064) (lf 8191210130727875624974) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627467) (lf 1135007170581987382) (lf 8191210149419573297200) (lf 12550627467)) (node (lf 1116994424628641944) (lf 1135002771931398190) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1859779) (lf 140754333990944) (lf 1859779) (lf 1859779)) (node (lf 141304157634784) (lf 882802288551657492) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8412490009117514285188) (lf 1144026464598868044) (lf 1044957166320730204) (lf 8412490009117514285188)) (node (lf 1630279) (lf 125356808634426) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 7231799293808627335180) (lf 892971) (lf 892971)) (node (lf 3473717) (lf 6789149499130388987926) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 828744800982728726) (lf 155659)) (node (lf 1384489) (lf 126452897726550) (lf 1384489) (lf 1384489)) (node (lf 7047159881) (lf 1144016568390123578) (lf 7047159881) (lf 7047159881)) (node (lf 2056395) (lf 7231862344203410636812) (lf 2056395) (lf 2056395))) (node (node (lf 1006739467) (lf 3457393) (lf 1153030366593335322) (lf 1006739467)) (node (lf 105015240155307) (lf 15033171998) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449541) (lf 981896876469731404) (lf 16443449541) (lf 16443449541)) (node (lf 1728691) (lf 7969687072256372719630) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 94565516541959) (lf 7305703376888051138596) (lf 14161240211)) (node (lf 34638307581975) (lf 94565516886060) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 1022407284896333838) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 747680004065902612) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 1089622) (lf 7969849224932702535736) (lf 17044242358287)) (node (lf 2072757) (lf 12080513076) (lf 2072757) (lf 2072757)) (node (lf 1892455) (lf 1044959920468590648) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 972886377069330452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3408215) (lf 1153030366324899862) (lf 1597579)) (node (lf 12416524453) (lf 1035951068658057312) (lf 12416524453) (lf 12416524453)) (node (lf 981896882577490058) (lf 15435874382) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 8560117989505461846028) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 6789149504627947126816) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 119852807864350) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215052822) (lf 123152819290190) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007269) (lf 6493992582353198022670) (lf 2007269) (lf 2007269))) (node (node (lf 100065692762246) (lf 1116988374160179246) (lf 8560289139485441769508) (lf 100065692762246)) (node (lf 105015642742935) (lf 123156980039726) (lf 105015642742935) (lf 105015642742935)) (node (lf 17047486687) (lf 17181925396) (lf 17047486687) (lf 17047486687)) (node (lf 14093884496544902529118) (lf 1044919782924828692) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297089471455674384) (lf 15436144742) (lf 8191327250706466537534) (lf 1297089471455674384)) (node (lf 140200551866551) (lf 9371954894725486215220) (lf 140200551866551) (lf 140200551866551)) (node (lf 62129454243941) (lf 5534662810227242549260) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244315) (lf 6789095455934860443670) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3244381) (lf 720660608948895770) (lf 581639)) (node (lf 11745452171) (lf 139647037456496) (lf 11745452171) (lf 11745452171)) (node (lf 5302214671) (lf 14630649946) (lf 5302214671) (lf 5302214671)) (node (lf 17114718439) (lf 720654007852498958) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370723245044590043142) (lf 1105925) (lf 828750298540867616) (lf 81605370723245044590043142)) (node (lf 1466419) (lf 1026943867054456862) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1035953265466703958) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 8560081961807954444302) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942553) (lf 12214902838) (lf 8560289140584953397286) (lf 14563942553)) (node (lf 11511308765289750265880) (lf 1144009971320078382) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 141302345441441) (lf 1044959918455324698) (lf 141302345441441) (lf 141302345441441)) (node (lf 9445881521099733975230) (lf 882795691481792532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88253503491431971867082756) (lf 17046757502) (lf 8191327255104513048646) (lf 88253503491431971867082756)) (node (lf 55530505183301) (lf 138550679928886) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835899593) (lf 882782497342128140) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309863) (lf 7969714098252183502870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3506535) (lf 8191147086930162090010) (lf 1187975)) (node (lf 97318390243469) (lf 918833285130780702) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583932433) (lf 136354877866086) (lf 7583932433) (lf 7583932433)) (node (lf 974899) (lf 6124994650483552600078) (lf 974899) (lf 974899))) (node (node (lf 401425) (lf 136348502523934) (lf 8560181050895361425440) (lf 401425)) (node (lf 31339638579237) (lf 9297996777246626889772) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057755) (lf 1135033558256975974) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775325369) (lf 7969885230639977381902) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 981886983751221386) (lf 12482723847) (lf 8560172052492199690288) (lf 981886983751221386)) (node (lf 11585104751532957909034) (lf 8412535051706494795828) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076773038304280644) (lf 1044959919126413348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 999895880608120852) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 123154228576334) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 138550948364346) (lf 56630687948871) (lf 56630687948871)) (node (lf 811083) (lf 6493947545257412608012) (lf 811083) (lf 811083)) (node (lf 3473719) (lf 8191102048734865047574) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 7305766419586253045782) (lf 548883)) (node (lf 7046766631) (lf 138547391594582) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 119860458373196) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1153012773467504652) (lf 1941613) (lf 1941613))) (node (node (lf 1812062219) (lf 3391859) (lf 8560289133987883630618) (lf 1812062219)) (node (lf 105015240155279) (lf 16643981342) (lf 105015240155279) (lf 105015240155279)) (node (lf 134154915823812) (lf 1035940071998275660) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121131109) (lf 1153006176531857422) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182836929063844724740) (lf 1144008871808172039) (lf 1153018272636338212) (lf 10182836929063844724740)) (node (lf 93696104730988573316399126) (lf 810743595673223214) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 69825364451359) (lf 140752723230734) (lf 69825364451359) (lf 69825364451359)) (node (lf 2089211) (lf 891795194289242132) (lf 2089211) (lf 2089211))) (node (node (lf 52228882915343) (lf 14630821978) (lf 8560172056890246201400) (lf 52228882915343)) (node (lf 34638576148527) (lf 918833285265195060) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563297027211302) (lf 140754334236734) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 140750776483860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 999881586957320214) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 125353251962980) (lf 15637881001) (lf 15637881001)) (node (lf 6241755205) (lf 17046683726) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413527748780) (lf 1153029266142167052) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11610988683) (lf 3473789) (lf 7010555469509138186272) (lf 11610988683)) (node (lf 62125695672361) (lf 138546787237918) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 125351842578510) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523817079) (lf 1153011674090078222) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 918833288956182580) (lf 8191147093527231856678) (lf 3825410071)) (node (lf 9076653869361651925158) (lf 136351119769646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338141) (lf 1022425977131155478) (lf 6510338141) (lf 6510338141)) (node (lf 115457101795695841518534718) (lf 792721498568917012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15100813457) (lf 1106032) (lf 1044939574134669374) (lf 15100813457)) (node (lf 1144019321196298414) (lf 1144013269855240244) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 62129454243881) (lf 6789041407241773760524) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211553) (lf 7969687076654419230742) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3277151) (lf 6493992588950267789338) (lf 1630343)) (node (lf 1417261) (lf 11543085086) (lf 1417261) (lf 1417261)) (node (lf 52232104501263) (lf 125359358771296) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584210993) (lf 828740400520003598) (lf 7584210993) (lf 7584210993))) (node (node (lf 95667176464518) (lf 100064618266654) (lf 7231979448788838760480) (lf 95667176464518)) (node (lf 3959873587) (lf 126451354222622) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961242) (lf 9371954915616207143002) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2039929) (lf 828740402936217614) (lf 2039929) (lf 2039929))) (node (node (lf 50029859659795) (lf 100064618463286) (lf 7231952435987167510576) (lf 50029859659795)) (node (lf 136901614297269) (lf 1008901981559586862) (lf 136901614297269) (lf 136901614297269)) (node (lf 140752589668512) (lf 1022418281220735008) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002337) (lf 828753594659684372) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 95119098552483) (lf 981896877879017548) (lf 1044943972181180486) (lf 95119098552483)) (node (lf 11953940561512800755716) (lf 8412724203990356328502) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 999876089398591500) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522861) (lf 1153009475603660822) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187973) (lf 3309929) (lf 828747000005984282) (lf 1187973)) (node (lf 15906218149) (lf 12214255646) (lf 15906218149) (lf 15906218149)) (node (lf 12396716463577138528272) (lf 16912449648) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 111830139851395718072385586) (lf 7231799294908138962958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805715085) (lf 139647037456414) (lf 8560262115688654241824) (lf 10805715085)) (node (lf 11363716797751741530132) (lf 119858310889516) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1567320846489067596) (lf 1022401787203895308) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 136905641107641) (lf 1153030365788028942) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319053) (lf 102263641718842) (lf 1153030368069730352) (lf 1319053)) (node (lf 94905178124557991190806554) (lf 102266661453876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211529) (lf 891813885987192852) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 126452763508814) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126457260597382) (lf 918836586081779770) (lf 126457260597382) (lf 126457260597382)) (node (lf 109412288176133264657432618) (lf 6125039685380314759180) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3227961) (lf 7010555464011580047382) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 8560145016600784257046) (lf 1335429)) (node (lf 3825606697) (lf 1008926172358901850) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 13691125836) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 7969786150348663422988) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3252619) (lf 6493992592248802672672) (lf 13624254603)) (node (lf 105015105904783) (lf 112155958018078) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587159) (lf 138546787303502) (lf 48934106587159) (lf 48934106587159)) (node (lf 7852564533) (lf 7010483402019495477262) (lf 7852564533) (lf 7852564533))) (node (node (lf 47830836371475) (lf 11678048302) (lf 8560145024297365651492) (lf 47830836371475)) (node (lf 105015777091751) (lf 9297969756748374245422) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364353055) (lf 124805307432980) (lf 69825364353055) (lf 69825364353055)) (node (lf 14020088513050675347548) (lf 1044917583901540372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 52231030431767) (lf 15033475168) (lf 8191327247407931654200) (lf 52231030431767)) (node (lf 69823216705583) (lf 981883680853770292) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 999917871176597592) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293461) (lf 127550328897556) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3342681) (lf 1153043560464629782) (lf 565253)) (node (lf 3959791659) (lf 1135032459349426276) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939107644646129676) (lf 15435874390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 972854491500707852) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758505101) (lf 3383707) (lf 792721501521838112) (lf 13758505101)) (node (lf 97318524526761) (lf 7516897310) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101272265) (lf 1008926169741606998) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 1153012773601722382) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 1008905281503756340) (lf 1153022670817132582) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 8043699246124900122670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338081) (lf 1044959918186889238) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887647) (lf 891800691847462932) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 16644104312) (lf 1153049060707205182) (lf 11476967587)) (node (lf 4765294659) (lf 12214452278) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738601) (lf 8559928838321111941132) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178789) (lf 1153006177068728342) (lf 3178789) (lf 3178789)))) (node (node (node (lf 598023) (lf 3391845) (lf 1153011674895384602) (lf 598023)) (node (lf 11068532859376786292772) (lf 94565516541982) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7583948877) (lf 138553498501216) (lf 7583948877) (lf 7583948877)) (node (lf 13577312605488510992432) (lf 972855590743343118) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214731791) (lf 1105950) (lf 8191210140623480274976) (lf 2214731791)) (node (lf 12148170899) (lf 139646433361950) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 9372081016405773746266) (lf 122610245066907) (lf 122610245066907)) (node (lf 13872496543863466164312) (lf 7231979438893234110478) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10404368998033136959498) (lf 1008906381015384118) (lf 8191183127821809025072) (lf 10404368998033136959498)) (node (lf 833265998702641304) (lf 9298185929530488422446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 811075) (lf 124805307924512) (lf 811075) (lf 811075)) (node (lf 141304291885304) (lf 1044926379994693652) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692598437) (lf 112159112429644) (lf 1044953867785830488) (lf 125905692598437)) (node (lf 13758963909) (lf 12482887738) (lf 13758963909) (lf 13758963909)) (node (lf 909421) (lf 6051207673089068548108) (lf 909421) (lf 909421)) (node (lf 3260721) (lf 8191093041535610290198) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253521) (lf 3441003) (lf 7969849208440028119066) (lf 1253521)) (node (lf 34637904994347) (lf 102259816349726) (lf 34637904994347) (lf 34637904994347)) (node (lf 5839151171) (lf 139654889193596) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 8559964868217642598414) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 918828890909671468) (lf 140748226527264) (lf 1204243)) (node (lf 12416622757) (lf 11543642156) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701915) (lf 1044912086344032268) (lf 69825498701915) (lf 69825498701915)) (node (lf 136904835801273) (lf 999877188910809102) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121435) (lf 1135009369739460666) (lf 999895880608481328) (lf 34636831121435)) (node (lf 12550758555) (lf 9297996781644673400884) (lf 12550758555) (lf 12550758555)) (node (lf 128108474179749) (lf 124806381666352) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326217) (lf 1044936275599491092) (lf 3326217) (lf 3326217))) (node (node (lf 127005338427555) (lf 136348368306254) (lf 127005338427555) (lf 127005338427555)) (node (lf 598087) (lf 102262098280506) (lf 598087) (lf 598087)) (node (lf 1941707) (lf 7305631306099873546252) (lf 1941707) (lf 1941707)) (node (lf 3359035) (lf 792716003963699222) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 7231952421693516349462) (lf 155655)) (node (lf 8486322021408760414342) (lf 123154362794070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028805) (lf 1026922977138868282) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 1153009474932572172) (lf 1958059) (lf 1958059))) (node (node (lf 1646761) (lf 3375473) (lf 8560172040397571784730) (lf 1646761)) (node (lf 91277957943850287122169894) (lf 639006) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1117004865827618892) (lf 14698569923) (lf 14698569923)) (node (lf 2056371) (lf 7010456380421731205134) (lf 2056371) (lf 2056371))) (node (node (lf 12013723795) (lf 1026915281966759980) (lf 8560036937906308562980) (lf 12013723795)) (node (lf 34638441930775) (lf 8265060173910305767468) (lf 34638441930775) (lf 34638441930775)) (node (lf 69825498701903) (lf 1022401787338113038) (lf 69825498701903) (lf 69825498701903)) (node (lf 9445854497302006923448) (lf 693636807732150292) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 34636831121423) (lf 1089614) (lf 1153049059767681072) (lf 34636831121423)) (node (lf 1532077) (lf 123157382692916) (lf 1532077) (lf 1532077)) (node (lf 8707908163813707907236) (lf 855785090914435128) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3293453) (lf 107758314094612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3260753) (lf 1153029266813255702) (lf 1597575)) (node (lf 12416524455) (lf 1135026961791287386) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 14630469710) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 7010591487311040937996) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 3473785) (lf 8560027928508030550048) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 112157702848542) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 119854284357710) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549861) (lf 8191075022739054264334) (lf 16980549861) (lf 16980549861))) (node (node (lf 819738705199775878) (lf 1026916381612605486) (lf 1153030367264423972) (lf 819738705199775878)) (node (lf 105015642841255) (lf 11677581358) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034212570) (lf 127558583386132) (lf 15034212570) (lf 15034212570)) (node (lf 17249050861) (lf 792718200033984532) (lf 17249050861) (lf 17249050861))) (node (node (lf 1297054836638023696) (lf 15301927012) (lf 1153043562746331192) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 9371927873127721943092) (lf 69823216607263) (lf 69823216607263)) (node (lf 9076843046387410583718) (lf 140752387334238) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293463) (lf 5903651740395191353366) (lf 3293463) (lf 3293463)))) (node (node (node (lf 122887) (lf 3490139) (lf 7231844337501482516506) (lf 122887)) (node (lf 11611234443) (lf 138547391594608) (lf 11611234443) (lf 11611234443)) (node (lf 129756131049612) (lf 123159932829786) (lf 129756131049612) (lf 129756131049612)) (node (lf 8523735119) (lf 1153049057351761932) (lf 8523735119) (lf 8523735119))) (node (node (lf 81604190059559036492267526) (lf 3539327) (lf 7231952427191074488352) (lf 81604190059559036492267526)) (node (lf 97318457409680) (lf 119854284357662) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930377) (lf 1026943867054456918) (lf 136904298930377) (lf 136904298930377)) (node (lf 7986667575) (lf 7969786151448175050766) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 98964972896308) (lf 1153030367398641702) (lf 12416393367)) (node (lf 66524279119897) (lf 1035923578652573742) (lf 66524279119897) (lf 66524279119897)) (node (lf 141302345490649) (lf 1022418280818081818) (lf 141302345490649) (lf 141302345490649)) (node (lf 140203773386943) (lf 140748226035732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8338730055520019054755) (lf 17046683653) (lf 140750642446404) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 126456051843126) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 747674506507747340) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162407) (lf 7010483406417541988374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3408231) (lf 7010555466210603302938) (lf 598041)) (node (lf 11611234469) (lf 95665028186142) (lf 11611234469) (lf 11611234469)) (node (lf 7583948817) (lf 138553766936676) (lf 7583948817) (lf 7583948817)) (node (lf 1007735) (lf 5682272792713718054926) (lf 1007735) (lf 1007735))) (node (node (lf 139277) (lf 126452897726494) (lf 8560172043696106668064) (lf 139277)) (node (lf 12550824083) (lf 100067101294636) (lf 12550824083) (lf 12550824083)) (node (lf 1126020317460381850) (lf 9298194966416557129828) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956299993) (lf 8560145012202737745934) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14698111115) (lf 1135007170716205110) (lf 8560145030894435418160) (lf 14698111115)) (node (lf 1116994424494424216) (lf 9298276001523035996206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1859747) (lf 1022408385884373028) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 891809487940616212) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 8926183502) (lf 140752387293276) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 126456320278586) (lf 47834058006599) (lf 47834058006599)) (node (lf 909411) (lf 8191029985643268849676) (lf 909411) (lf 909411)) (node (lf 3522869) (lf 7010510428015306260502) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 8191183113528157863958) (lf 286731)) (node (lf 2751782949) (lf 8926396502) (lf 2751782949) (lf 2751782949)) (node (lf 13490512069) (lf 9372080998813587701818) (lf 13490512069) (lf 13490512069)) (node (lf 2056363) (lf 738667310877016076) (lf 2056363) (lf 2056363))) (node (node (lf 1812045835) (lf 3482023) (lf 8191327230915257237530) (lf 1812045835)) (node (lf 97318524510351) (lf 15301640222) (lf 97318524510351) (lf 97318524510351)) (node (lf 134154915823812) (lf 9298140910026889052236) (lf 134154915823812) (lf 134154915823812)) (node (lf 9224480056518695862450) (lf 693632414114856974) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 945853788618670227) (lf 94567060602924) (lf 792723700545093668) (lf 945853788618670227)) (node (lf 93696104730989123407855654) (lf 1026915280557473836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938719) (lf 1022418280012775438) (lf 52232909938719) (lf 52232909938719)) (node (lf 1007707) (lf 792716001010696212) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870935) (lf 704519) (lf 855785090444673080) (lf 34636696870935)) (node (lf 2072749) (lf 136351522422836) (lf 2072749) (lf 2072749)) (node (lf 57731273252903) (lf 1130531062167699512) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244303) (lf 108857825738772) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424599) (lf 8191327228716233981974) (lf 1335443)) (node (lf 15637749925) (lf 123154228707424) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 917582) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 1153022669072302092) (lf 16980484301) (lf 16980484301))) (node (node (lf 9887797105876965343236) (lf 3391869) (lf 7305658338692754096160) (lf 9887797105876965343236)) (node (lf 1450033) (lf 125351037091870) (lf 1450033) (lf 1450033)) (node (lf 103367511432038389123694614) (lf 1135030259721961550) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 6789140487533087719438) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 12080021509) (lf 1153043561404153892) (lf 1253401)) (node (lf 135802505322647) (lf 125356003328046) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047478490) (lf 1022401787874983958) (lf 17047478490) (lf 17047478490)) (node (lf 14093884496544902529086) (lf 140747823333396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164884619280) (lf 917509) (lf 8560262132181328658494) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 1026919678603984948) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 5903597691702104670220) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408159) (lf 7010456384819777716246) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3277149) (lf 8191075029336124031002) (lf 1171591)) (node (lf 12550758563) (lf 1135043454599921784) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 738668406630416398) (lf 16040911023) (lf 16040911023))) (node (node (lf 96216999387275) (lf 9060614149) (lf 8191183119025716002848) (lf 96216999387275)) (node (lf 3691421747) (lf 1135030259721961502) (lf 3691421747) (lf 3691421747)) (node (lf 52233044189211) (lf 138546787516502) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783975) (lf 1153018271159943182) (lf 17114783975) (lf 17114783975))) (node (node (lf 14564139161) (lf 12214919222) (lf 1153043561538371622) (lf 14564139161)) (node (lf 11511308765289616048152) (lf 1116988373153267758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140752589668568) (lf 1022407286104293408) (lf 140752589668568) (lf 140752589668568)) (node (lf 9445881521099197104318) (lf 90166127788052) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88255274378863047984037892) (lf 112159112151116) (lf 8560262136579375169606) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 139650191573046) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136904835899561) (lf 891789696731086860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 720658409925640214) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3539303) (lf 8560081968405024210970) (lf 1253511)) (node (lf 11879686285) (lf 98961281417246) (lf 11879686285) (lf 11879686285)) (node (lf 7584096329) (lf 138553901154406) (lf 7584096329) (lf 7584096329)) (node (lf 811091) (lf 6493929531958414721038) (lf 811091) (lf 811091))) (node (node (lf 9731956877) (lf 138547391594526) (lf 1153030366995988512) (lf 9731956877)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605901) (lf 9298276032309361573990) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283609) (lf 891790797719519246) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10805797005) (lf 12483354682) (lf 1153029268558086192) (lf 10805797005)) (node (lf 11585104751532957909018) (lf 8486322028001467220020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280612) (lf 140754334023716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 1044931877552914452) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 123154362794062) (lf 56628540203047) (lf 56628540203047)) (node (lf 109964519030918) (lf 139650460008506) (lf 109964519030918) (lf 109964519030918)) (node (lf 811051) (lf 8191048000041778364428) (lf 811051) (lf 811051)) (node (lf 3522871) (lf 8560036930209727168534) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 138547525812310) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 123158993305676) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 6789194529629104635916) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3424627) (lf 1153043560733065242) (lf 9597722763)) (node (lf 131403519221903) (lf 16912449566) (lf 131403519221903) (lf 131403519221903)) (node (lf 16376283332) (lf 119852807929934) (lf 16376283332) (lf 16376283332)) (node (lf 8121131061) (lf 6051252710184853962766) (lf 8121131061) (lf 8121131061))) (node (node (lf 1243022085866012676) (lf 11677319173) (lf 7010591500505180471332) (lf 1243022085866012676)) (node (lf 105015777091763) (lf 810743596210094126) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418639) (lf 140754333843470) (lf 69825364418639) (lf 69825364418639)) (node (lf 2056411) (lf 972859988789870612) (lf 2056411) (lf 2056411))) (node (node (lf 52231030431771) (lf 14630469639) (lf 7969885253729721565240) (lf 52231030431771)) (node (lf 34638576148511) (lf 918833287546896436) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777095) (lf 124807858061382) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195157) (lf 118753430536212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 106501) (lf 3211609) (lf 1044917583902113814) (lf 106501)) (node (lf 8560118009301034123428) (lf 125351842578439) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167947789) (lf 14630469718) (lf 5167947789) (lf 5167947789)) (node (lf 1957999) (lf 7969885229540465754124) (lf 1957999) (lf 1957999))) (node (node (lf 13758472331) (lf 3506557) (lf 7231916398394055458848) (lf 13758472331)) (node (lf 62125695672337) (lf 139646433083422) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691792317210438467608) (lf 126451354222670) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147495) (lf 7010510423617259749390) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 918833289090400308) (lf 8560081975002093977638) (lf 5972893719)) (node (lf 9076653869361651925142) (lf 138550143057966) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690051105) (lf 124804636835862) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358953199) (lf 828750296124751892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 123156108083344) (lf 16643981317) (lf 140750239793214) (lf 123156108083344)) (node (lf 139650796044470) (lf 102266795671606) (lf 139650796044470) (lf 139650796044470)) (node (lf 66528037642341) (lf 7010402336126691033100) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244321) (lf 693636812161368086) (lf 3244321) (lf 3244321)))) (node (node (node (lf 139271) (lf 3318163) (lf 7305649328194964455450) (lf 139271)) (node (lf 26941055131685) (lf 918828887084204062) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 126458870415456) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194665) (lf 855761998686879758) (lf 7584194665) (lf 7584194665))) (node (node (lf 95667109314694) (lf 245765) (lf 7305766425083811184672) (lf 95667109314694)) (node (lf 12282405043) (lf 1117019159478976542) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608357357895706) (lf 8486529214475047567450) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440295481) (lf 8191183109130111352846) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 50029859659787) (lf 100064484311094) (lf 7305739412282139934768) (lf 50029859659787)) (node (lf 136901614297257) (lf 8486529190285791756334) (lf 136901614297257) (lf 136901614297257)) (node (lf 140752589619360) (lf 1022421579755667488) (lf 140752589619360) (lf 140752589619360)) (node (lf 141304358969569) (lf 855775192826560532) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 99517145063587) (lf 1008918475643289676) (lf 8560289158177139441734) (lf 99517145063587)) (node (lf 13758931139) (lf 9298167919530025418806) (lf 13758931139) (lf 13758931139)) (node (lf 9150634525732254580904) (lf 1044912086343385100) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457327) (lf 6493992586751244533782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253509) (lf 3342697) (lf 8191183115727181119514) (lf 1253509)) (node (lf 15906218125) (lf 1008906378532012062) (lf 15906218125) (lf 15906218125)) (node (lf 12396716473472743178256) (lf 17046683760) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 2023669) (lf 7305586271203111387150) (lf 2023669) (lf 2023669))) (node (node (lf 11879456909) (lf 11543085061) (lf 1153040262600785952) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 123156845821996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 1022405085738827788) (lf 1826911) (lf 1826911)) (node (lf 141303956185305) (lf 972855591012335630) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10738679948) (lf 102263507566650) (lf 972874282710007856) (lf 10738679948)) (node (lf 12819325107) (lf 837768492509249588) (lf 12819325107) (lf 12819325107)) (node (lf 130307766132901) (lf 140754334040102) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227913) (lf 972878680487821332) (lf 3227913) (lf 3227913))) (node (node (lf 100616656707747) (lf 126452897726542) (lf 100616656707747) (lf 100616656707747)) (node (lf 126457193447558) (lf 9298077849736501100602) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958125) (lf 6493974566855176880140) (lf 1958125) (lf 1958125)) (node (lf 3277113) (lf 7231916392896497319958) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1153025968278323222) (lf 1597573)) (node (lf 7046832169) (lf 1026940570734198874) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 136353133035596) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 792710506405560332) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403045515) (lf 3375481) (lf 6789140497428692369440) (lf 10403045515)) (node (lf 105015105872015) (lf 981896874993221662) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 139646433149006) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980582645) (lf 7231844330904412749838) (lf 16980582645) (lf 16980582645))) (node (node (lf 47832447049751) (lf 95666571952174) (lf 1153025969217847332) (lf 47832447049751)) (node (lf 105015777091735) (lf 100067235512366) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658228184424664121374) (lf 124806381305876) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1711436586065756268) (lf 140747554865172) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 52231030431759) (lf 15033171975) (lf 999900278654992440) (lf 52231030431759)) (node (lf 69823216705567) (lf 1008905279020646452) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805189808295) (lf 1044959922616074328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326229) (lf 17180622868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3359067) (lf 1153049058022850582) (lf 1155205)) (node (lf 3959808043) (lf 126452763590758) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 917590) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 8560262104693537964044) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758734477) (lf 3408255) (lf 8191147090228696973344) (lf 13758734477)) (node (lf 97318524526737) (lf 138546787303454) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711950553) (lf 1026940568519524438) (lf 16711950553) (lf 16711950553)) (node (lf 8523800663) (lf 6789194530728616263694) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 1008905279020367879) (lf 7305766428382346068006) (lf 3825475609)) (node (lf 1515577) (lf 8265060175009817395246) (lf 1515577) (lf 1515577)) (node (lf 6510321753) (lf 1022405086678351898) (lf 6510321753) (lf 6510321753)) (node (lf 141304358887615) (lf 972865486348091412) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 16912449541) (lf 8560181070686570725444) (lf 12013838499)) (node (lf 5033730115) (lf 12214517814) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642313) (lf 1152999579327774732) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195173) (lf 6051252714582900473878) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204817) (lf 3424613) (lf 6494001596149522546714) (lf 204817)) (node (lf 11068532859376786292748) (lf 1116987273641295902) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5302231057) (lf 139653010145376) (lf 5302231057) (lf 5302231057)) (node (lf 974965) (lf 78071499751438) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 9060335646) (lf 8560145022098342395936) (lf 3288473615)) (node (lf 12550856883) (lf 1135043453861691422) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 8486529217773582450784) (lf 122610245001371) (lf 122610245001371)) (node (lf 13872496543863466164280) (lf 7305766415188206534670) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10404369013426299748362) (lf 1008906381149601846) (lf 8560118009296671146032) (lf 10404369013426299748362)) (node (lf 1116994424628740264) (lf 1035923579323858990) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 811043) (lf 1022439171941974048) (lf 811043) (lf 811043)) (node (lf 1157564759124410592) (lf 140748628738068) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125906229469349) (lf 112157702848519) (lf 140751984623704) (lf 125906229469349)) (node (lf 15369576645) (lf 12482953274) (lf 15369576645) (lf 15369576645)) (node (lf 893027) (lf 6493929530858903093260) (lf 893027) (lf 893027)) (node (lf 3309873) (lf 8560027923010472411158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384593) (lf 3457387) (lf 855768597770256410) (lf 1384593)) (node (lf 34637904994343) (lf 1008908577555300382) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839151123) (lf 981896874993238092) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 1153003977508569102) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 918828887084204039) (lf 8560289137286418513952) (lf 1543675923)) (node (lf 1098979476296319140) (lf 136350985551916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034719) (lf 140752723214348) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445854497302812360920) (lf 140747018567694) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 52229017165851) (lf 13690830853) (lf 1044931877553274928) (lf 52229017165851)) (node (lf 105015911276699) (lf 112162266251316) (lf 105015911276699) (lf 105015911276699)) (node (lf 130307497435301) (lf 1044959919931719728) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178765) (lf 140749836845076) (lf 3178765) (lf 3178765))) (node (node (lf 127005875298467) (lf 136348502523982) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286983) (lf 1135009369000951866) (lf 5973286983) (lf 5973286983)) (node (lf 1941675) (lf 7969714092754625363980) (lf 1941675) (lf 1941675)) (node (lf 3391803) (lf 8191147084731138834454) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286727) (lf 3162431) (lf 7305739397988488773654) (lf 286727)) (node (lf 8486322024707362447494) (lf 125353251864662) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 729161) (lf 9298185936127558189114) (lf 729161) (lf 729161)) (node (lf 1859787) (lf 6493992581253686394892) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3408241) (lf 1153029267081691162) (lf 7379454317793767374980)) (node (lf 91277957943850287122169870) (lf 704542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14698569875) (lf 1135019264605536332) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7231817309306648477710) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 1035922479140667399) (lf 6789194542823244169252) (lf 14161207443)) (node (lf 31339772698647) (lf 918828889500385324) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701855) (lf 720654012348891150) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445854496202495295672) (lf 720658405899026452) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 52229017165839) (lf 1105998) (lf 7231979461982978293816) (lf 52229017165839)) (node (lf 2072763) (lf 125356405981236) (lf 2072763) (lf 2072763)) (node (lf 9003056068993060733092) (lf 1022425979412856888) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326221) (lf 1044942872669356052) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3293521) (lf 8191246163922941165590) (lf 1204363)) (node (lf 15637749927) (lf 1135026961925505114) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 15033172046) (lf 14698504387) (lf 14698504387)) (node (lf 16980484325) (lf 828739303424589836) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1153011675298037792) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 1117004865827602462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 1135026961187029070) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 8560009904213916385294) (lf 2072821) (lf 2072821))) (node (node (lf 83573018345606) (lf 1035923580867362862) (lf 1044925280483508260) (lf 83573018345606)) (node (lf 105015642841239) (lf 11677646894) (lf 105015642841239) (lf 105015642841239)) (node (lf 139653010940122) (lf 138004279394324) (lf 139653010940122) (lf 139653010940122)) (node (lf 1153060609606975724) (lf 828746997589819412) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10625756950164884619280) (lf 15435874309) (lf 1153049060304551992) (lf 10625756950164884619280)) (node (lf 11732696719070832476190) (lf 8486511179185817124916) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 9076870067985174806694) (lf 140754334498910) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 6051225692985136201750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3539291) (lf 7305631313796454940698) (lf 188423)) (node (lf 11745452195) (lf 138547525812336) (lf 11745452195) (lf 11745452195)) (node (lf 1062962225558880396) (lf 125358956118106) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 675618010907705358) (lf 8523735087) (lf 8523735087))) (node (node (lf 81605370651179753903570950) (lf 98965106622469) (lf 7305739403486046912544) (lf 81605370651179753903570950)) (node (lf 97318457376912) (lf 1135026961187029022) (lf 97318457376912) (lf 97318457376912)) (node (lf 136904298930329) (lf 123152819290198) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114800375) (lf 792711605917188110) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 1116991671687872519) (lf 1153040263003439142) (lf 14563877015)) (node (lf 11511025036863824265240) (lf 95665028448302) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025179297) (lf 1022425977399590938) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099734106334) (lf 792723697592205332) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 17046741118) (lf 1153043563551637572) (lf 1351717)) (node (lf 14161600707) (lf 12214730806) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659625) (lf 792710503452540940) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211559) (lf 7231844335302459260950) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598057) (lf 3424615) (lf 7969786158045244817434) (lf 598057)) (node (lf 11611234445) (lf 1116988373152940062) (lf 11611234445) (lf 11611234445)) (node (lf 7583932489) (lf 139653278580836) (lf 7583932489) (lf 7583932489)) (node (lf 974947) (lf 5903633721598635327502) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 7516438535) (lf 7969885240535582031904) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 102266124582956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956382669815962) (lf 1135032458745348196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456473) (lf 1153025967741452302) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698373275) (lf 12482723845) (lf 1153025970023153712) (lf 14698373275)) (node (lf 1531963) (lf 100067638165556) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1022425978070679588) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 972874282441244692) (lf 3260675) (lf 3260675))) (node (node (lf 8412526040113556504708) (lf 9060401230) (lf 140753058463836) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 12483166266) (lf 56630151028807) (lf 56630151028807)) (node (lf 909387) (lf 8559964867118130970636) (lf 909387) (lf 909387)) (node (lf 3408183) (lf 7305658333195195957270) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 8560117995003019984918) (lf 548875)) (node (lf 3288670247) (lf 9060614230) (lf 3288670247) (lf 3288670247)) (node (lf 14564270279) (lf 13690847308) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 8560027917512914272268) (lf 1663147) (lf 1663147))) (node (node (lf 2885787659) (lf 3539313) (lf 8560262112390119358490) (lf 2885787659)) (node (lf 105015240155303) (lf 15435874334) (lf 105015240155303) (lf 105015240155303)) (node (lf 14497235140) (lf 1008918474234003532) (lf 14497235140) (lf 14497235140)) (node (lf 2007157) (lf 8191048001141289992206) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 1116987273641295879) (lf 8191147092427720228900) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 1035922479812231212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451407) (lf 1022425976594284558) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007675) (lf 828744798566531092) (lf 1007675) (lf 1007675))) (node (node (lf 52228882915351) (lf 1106006) (lf 8560145035292481929272) (lf 52228882915351)) (node (lf 138550948823212) (lf 138550545711156) (lf 138550948823212) (lf 138550948823212)) (node (lf 108203214782563847118798918) (lf 140749837197368) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260687) (lf 999907975236206612) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3473751) (lf 8560262110191096102934) (lf 1597587)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 5167996997) (lf 16643981390) (lf 5167996997) (lf 5167996997)) (node (lf 16980484269) (lf 8560145011103226118156) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 8560036935707285307424) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 7516831774) (lf 62125695688749) (lf 62125695688749)) (node (lf 1777753) (lf 1144037459110920270) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 8191093037137563779086) (lf 2007221) (lf 2007221))) (node (node (lf 1677910037) (lf 12080685108) (lf 1153049058962374692) (lf 1677910037)) (node (lf 135801968320663) (lf 126455514972206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 1022405086409916438) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902398014) (lf 738678302235164692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1297089471455625232) (lf 1089648) (lf 1153040264614051902) (lf 1297089471455625232)) (node (lf 140200551833775) (lf 9298185932829023305780) (lf 140200551833775) (lf 140200551833775)) (node (lf 66528037642343) (lf 6051171644292049518604) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 7231817313704694988822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1237127) (lf 3342685) (lf 8560009910810986151962) (lf 1237127)) (node (lf 12550758539) (lf 1144050653854679160) (lf 12550758539) (lf 12550758539)) (node (lf 5302181903) (lf 138553095848026) (lf 5302181903) (lf 5302181903)) (node (lf 17114718383) (lf 747675606019375118) (lf 17114718383) (lf 17114718383))) (node (node (lf 783705509597364358) (lf 139647037456389) (lf 8560118000500578123808) (lf 783705509597364358)) (node (lf 3959857203) (lf 1035953265466703902) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 139646433362006) (lf 50033349713947) (lf 50033349713947)) (node (lf 17114783927) (lf 7010591488410552565774) (lf 17114783927) (lf 17114783927))) (node (node (lf 972878685320454294) (lf 918834388467810358) (lf 1153049059096592422) (lf 972878685320454294)) (node (lf 101717107974313) (lf 981880383795314734) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709958062240) (lf 1022408385615937568) (lf 123709958062240) (lf 123709958062240)) (node (lf 9408965512754617893054) (lf 1044925280483049492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414891845003001860) (lf 112159246368844) (lf 1153040265150922822) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1135007169977630774) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 972854491231715340) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440941) (lf 8191075027137100775446) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384583) (lf 3228009) (lf 1153018271965249562) (lf 1384583)) (node (lf 15906250925) (lf 1008905279020367902) (lf 15906250925) (lf 15906250925)) (node (lf 7584096273) (lf 139653412798566) (lf 7584096273) (lf 7584096273)) (node (lf 811059) (lf 6789077437138304417806) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 138547525812254) (lf 972865486616985632) (lf 10805715087)) (node (lf 31339638464533) (lf 11543363628) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057741) (lf 1135043453861691504) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956283577) (lf 8191246159524894654478) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319067) (lf 918836587491065914) (lf 8191246178216592326704) (lf 1319067)) (node (lf 11585104751532957843482) (lf 9297978767246163886132) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598382910851810972958756) (lf 1022413883576811558) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3383707) (lf 140749299908628) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 125353251864654) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 918836583800078394) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1007659) (lf 1153006176397639692) (lf 1007659) (lf 1007659)) (node (lf 3178809) (lf 1153012774138593302) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 855766398747000854) (lf 1138821)) (node (lf 3825541157) (lf 139647037456470) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 125358016593996) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 7010555458514021908492) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3473779) (lf 1153049058291286042) (lf 10403029131)) (node (lf 105015105904807) (lf 17046683678) (lf 105015105904807) (lf 105015105904807)) (node (lf 16376332484) (lf 123151745466446) (lf 16376332484) (lf 16376332484)) (node (lf 8389566565) (lf 6493974567954688507918) (lf 8389566565) (lf 8389566565))) (node (node (lf 1243022086067363844) (lf 11678031918) (lf 8560118002699601379364) (lf 1243022086067363844)) (node (lf 101717107957927) (lf 8412526041208705155118) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641437727) (lf 124804636262420) (lf 52232641437727) (lf 52232641437727)) (node (lf 2056379) (lf 82469546278932) (lf 2056379) (lf 2056379))) (node (node (lf 34636696838159) (lf 14630838362) (lf 8191246182614638837816) (lf 34636696838159)) (node (lf 69823216705591) (lf 981883680853704756) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 1022439174492110918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227925) (lf 1044953867785797652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 172037) (lf 3227993) (lf 140747555438614) (lf 172037)) (node (lf 1400875) (lf 125353386180708) (lf 1400875) (lf 1400875)) (node (lf 6241755149) (lf 15033172054) (lf 6241755149) (lf 6241755149)) (node (lf 7584211047) (lf 8191246158425383026700) (lf 7584211047) (lf 7584211047))) (node (node (lf 112711552835723) (lf 3539325) (lf 7305703374689027883040) (lf 112711552835723)) (node (lf 11215841098488869093392) (lf 119852807929886) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 138546787516494) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 7305658328797149446158) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 98964972683316) (lf 1153018272770555942) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 139649654702126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338137) (lf 1022439171270885398) (lf 6510338137) (lf 6510338137)) (node (lf 141304358953183) (lf 855771894291628052) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 2617548835) (lf 16644087928) (lf 8560289153779092930622) (lf 2617548835)) (node (lf 139650796044462) (lf 9297996782744185028662) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 7305550241306580729868) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277089) (lf 8191048005539336503318) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204807) (lf 3514795) (lf 8191093043734633545754) (lf 204807)) (node (lf 26941055082509) (lf 94563234840606) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231113) (lf 15033303136) (lf 5302231113) (lf 5302231113)) (node (lf 7584194609) (lf 882783596853755918) (lf 7584194609) (lf 7584194609))) (node (node (lf 1187857) (lf 1089566) (lf 7969849211738563002400) (lf 1187857)) (node (lf 12550840499) (lf 1135033558256893982) (lf 12550840499) (lf 12550840499)) (node (lf 104576584816600607743361050) (lf 1035947768579670106) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528305946681) (lf 8560117990604973473806) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 50031738740763) (lf 100064618528822) (lf 7969822198936891752496) (lf 50031738740763)) (node (lf 136901614280873) (lf 1026916380069101614) (lf 136901614280873) (lf 136901614280873)) (node (lf 827491) (lf 1022425977802244128) (lf 827491) (lf 827491)) (node (lf 141304224751841) (lf 891803990382395412) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 125905692565667) (lf 1008918475777507404) (lf 1153043563685855302) (lf 125905692565667)) (node (lf 125907840311491) (lf 1144014369366868022) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117020816129196200) (lf 140746883760140) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522863) (lf 6789140491931134230550) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384581) (lf 3359083) (lf 8560117997202043240474) (lf 1384581)) (node (lf 8707655931444491223180) (lf 12482723870) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 138555109113976) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 675618015605342222) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 11543814188) (lf 999887084515459104) (lf 11879587985)) (node (lf 12416622771) (lf 125355869110316) (lf 12416622771) (lf 12416622771)) (node (lf 53332690034775) (lf 1022421578413490188) (lf 53332690034775) (lf 53332690034775)) (node (lf 141303956185273) (lf 8191327224318187470862) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022454295) (lf 1008908580038639674) (lf 8191327243009885143088) (lf 18144022454295)) (node (lf 12819325083) (lf 8412553066105004310580) (lf 12819325083) (lf 12819325083)) (node (lf 134705812644037) (lf 1022418282294476848) (lf 134705812644037) (lf 134705812644037)) (node (lf 3260681) (lf 101161244229652) (lf 3260681) (lf 3260681))) (node (node (lf 127005875314855) (lf 8926396494) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 1008908577555464250) (lf 1646665) (lf 1646665)) (node (lf 1941731) (lf 6789122472035066576908) (lf 1941731) (lf 1941731)) (node (lf 3309881) (lf 7305703369191469744150) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 882787996511272982) (lf 1138823)) (node (lf 7046897705) (lf 1026940570868416602) (lf 7046897705) (lf 7046897705)) (node (lf 6107553867) (lf 138552156323916) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 8191147079233580695564) (lf 7315693613) (lf 7315693613))) (node (node (lf 11476787339) (lf 3408249) (lf 7010501426313609642016) (lf 11476787339)) (node (lf 131403384938639) (lf 1008918473160097822) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 1008926169741606990) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712114405) (lf 7305631307199385174030) (lf 16712114405) (lf 16712114405))) (node (node (lf 84022336846697872777953286) (lf 95666572017710) (lf 882795693092667428) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 102266258800686) (lf 135802505339063) (lf 135802505339063)) (node (lf 105785658228184424395685918) (lf 124807857881108) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 1711436586065756252) (lf 720660604922314772) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86441664369572614550798358) (lf 15033491552) (lf 1044936275599786040) (lf 86441664369572614550798358)) (node (lf 34638307647519) (lf 98963563397172) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394310) (lf 127558583386204) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162391) (lf 1044957166320730132) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3391835) (lf 6493974574551758274586) (lf 1351813)) (node (lf 11745468587) (lf 126451354222599) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 16643981398) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1153040261258608652) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 8560081971703559094304) (lf 7527046280383705464964)) (node (lf 797232803100295312) (lf 139646433148958) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 15101272217) (lf 119854284357718) (lf 15101272217) (lf 15101272217)) (node (lf 8523800631) (lf 7010555459613533536270) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 1008905281637974068) (lf 8560145025396877279270) (lf 5972959257)) (node (lf 31339772813353) (lf 8486421103894734667822) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555800609) (lf 1022407285701640218) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358756543) (lf 87967104499732) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11476983971) (lf 16912523388) (lf 8560262135479863541828) (lf 11476983971)) (node (lf 13356277955) (lf 119858981978166) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 675616911396077580) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 6125039690877872898070) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335889) (lf 3457381) (lf 7305658335394219212826) (lf 335889)) (node (lf 11068532857727317475340) (lf 11677319198) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7583948873) (lf 126459138850916) (lf 7583948873) (lf 7583948873)) (node (lf 958563) (lf 999877188910219278) (lf 958563) (lf 958563))) (node (node (lf 139279) (lf 9060401182) (lf 1153025968949411872) (lf 139279)) (node (lf 12282388643) (lf 95669054717996) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868874) (lf 1026943867859796064) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543863466033208) (lf 7969849201842958352398) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12550627475) (lf 1026920779524898870) (lf 1153022671488221232) (lf 12550627475)) (node (lf 1116994424628740248) (lf 9150620984139798331438) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876195) (lf 1044923081460310048) (lf 1876195) (lf 1876195)) (node (lf 141304291885280) (lf 828759092217905172) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 125906229502117) (lf 1117004866700378188) (lf 1153043564893814872) (lf 125906229502117)) (node (lf 15369609413) (lf 119859250413626) (lf 15369609413) (lf 15369609413)) (node (lf 1007725) (lf 6789077436038792790028) (lf 1007725) (lf 1007725)) (node (lf 3375413) (lf 1153011674626949142) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646737) (lf 3506539) (lf 8191210137324945391642) (lf 1646737)) (node (lf 26941189316623) (lf 1026922976333217822) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794259) (lf 1026932871938031692) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 5903651735997144842254) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 94567060324396) (lf 1153043561135718432) (lf 1812111379)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 140754333827084) (lf 53332690001999) (lf 53332690001999)) (node (lf 9445854497302812360888) (lf 8560289127390813863950) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18144022421519) (lf 13691297868) (lf 140749300269104) (lf 18144022421519)) (node (lf 105015911211163) (lf 12080234548) (lf 105015911211163) (lf 105015911211163)) (node (lf 134705543946405) (lf 140749300326448) (lf 134705543946405) (lf 134705543946405)) (node (lf 3195149) (lf 104459779162132) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 138547525812302) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 981886980865081402) (lf 7047028807) (lf 7047028807)) (node (lf 1958115) (lf 720652912367501324) (lf 1958115) (lf 1958115)) (node (lf 3440955) (lf 8560081966206000955414) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p37303 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20a40d388090f714d0652f839b14ed4c5e034931703954cfe34b861d0aae0bf40e3856d0e3a4cf642e88a311614cee0a28086a6730a3c101483390661e7e453879e898f131c043531982924c62449c8af112619ca3bbc77700d14cde0d39325a64a1e8a99ac8350f2b22a43ca532f880612e26d3d31d0ee520de41b889b19931ed40d74c9f8e2a1c4c64f4cbb81fa048264fc5231b4e1c4c64f8caf995e13dc27c84fb193932be9978caf0a12332264fc7150e264cd46698c9f0a2a32ea99ac7150e263254999ccc309fe32a264ac5010a0a3252998cc45265f142c61b5257828e04923bfd2570efd1fa645187e8a65b1a6c995c8a3112b22543395329913620da993c7b10f13229c3c4532591361ed2991cbeb072e2f2a990c869100149e636084a724f2163a98fc821263b22a43bf4c9ba63a142c64d531d99821454653531b82964c6607b8086943f287c50e8086a62f1ef43b953158ffa1f9a3bbc7770222220c3cc53138972498e034926310714c46203813f0a8612e423a930f906e226c411530d808a00d404580d9018a073c3c687bf91361efa985c14d010d326e2878c9aa613188c57b530784760dba982c36f25fe1362981c3c707d9125e19d833302060514093448f891e19e424b5301878e0efc246529f8e26193c94f52ff900a202c42352fd8e261b343258748a5bf1b1496f52738e2a49ca97dc71124e54be607b81b4905b228c41652f788fe137a40ec85710394bd68e3856922594bce31c850b0d7a21e2978c80b100921a64468868a4ef1c3c1cb927691731c3c169839506d51cb645c87fb0e161cb4335836aa5df484c45552ed8cb60ab415152eb88f213dc26852e98e1e055c27e84d4a5cf0214164527b8ab249ea972c6bb0c7e1caa971c0f101a14b86303868709c94b7e08e8312a5bb0fac2c752db87aa00ca96ccae125af08bc1b252d5882a021a969c42308fe13923d3c8a70f4d4b463db92cfa4c601a28f8c7170c1e093412791f0a59b1ed43f9c89b0fe54b2e11685d68fef21543fb52c988f212a2963c717075a1d323b7c76f0f994b1631c872a90fb21f42f952c3823a40ea960c485006522b638b88ad09c14afe38b816709c6138430788ad8d160e023b4c76911594a16386841d0c424a1295ec76f11561c7295dc2490c214ae694a8610a56f1c5c12483ad0c9e1d3c3408380a56b0f7c22052b38cf61a2c24852b1895e124241ec8bb10791cc63858730a55f191439852ad8d7e1cba955c10302554aa631c86bf0e554a9e3538490858b1204241803285830b1403e82c0a54b191c38586bf07421cb2951c7d725431c2c35d863f0e59164e2ac8592a53f0eb43a4529d875e1d2294dc2270442160a905c5610aca080a43cc8790e5521de3b788770be521162f988ab117621da3b5c76b10891c6e31084ed0a1e1c2c94c871b11561dbc41e88b924154a66287841f0c8a1c2c32e86610e5648442685297915e20fa94ac425084200ca949c72b2423484441f52918b561642947c867117d4a362b1856500654a2e35e85150e55205e4468816a51322b44578886a50f10743859285917a1da441f88b90ede22ac276871b0cc21342941c63925031c2c396527f8abe1a943138582a4fb092415347d7a4da22e23b6c76d0fad219e451886686bf0d7c2f9527b87d6164a93cc869111a20ba93bc2d306d549d611e82d306e51cae385872aa4e71a9c3935271907a22ec40a526f907a49b645d88aa8fab22343ea526b81aa034c013807b024d49a6100864d0409499e02882010c9a4882932c34b00d21fd4931c8830eed4986170868d020e0cd292fc3bf07dd4976020809b087a02fa92dc03f044206e40f252598f2a495e45487b2a4ab03840d2525385aa0cd28f7c6d123dd439e20383fb21cd494692890b1043e42fa928c21b043a433a927c407081243ca926c599082248c2925c5610b361842924c1b903c549060299240a48f014411f824104054916204840121c9490e1fd8d56a4830f141f6437f852e0dfc0df8250a47f47b41f9840d088148be11f922ea1334264857820d214942661098219213148f6107821d215d48c60289230a477087410c909aa47301441128086a46f0ec432783b4a46b086c1a35233847e18c42118610a463081401883f0a45f1934152522d80a61044043522b8cb24402914c26d0591489e85e873f218148962b087130d9a1a323dec8a90f7948861109220a44705240da522180a206e4102521f81e603dc70a521d80a2088c103521b8e12486426a836d107a198c3b788ab0e45486638487fb10061dbc3b588ab108a134c26a86610bc21c8a0d0c3990186068290bc70b0d7e0e8c39945dd8bba178c339836b242b225445187fea42722ec3fd52118ed222f28fec5570d36187c8fe45818abe1602907c7a311361e32906c71508461392905c70b0c8a107c395866909a148260ab8372a40f157c1ef8588a40b1a64311871ca4071c2c39787310cba176c38e5201917a1ff645787fca3ff0b3c1b551fd839215c28fdc4150bad47e6385883d107e1dbc3b488ab117a1c6c2ed872a90f317cc45e835f915e21e21aec35f01020d728fbc6910c421c728fac70d02ae0dba8f9c8bb117147c62728485090e00ca8f7c5610c9a07fc2d351ed878a0fd28f5c6cf0e9d2b8603d80810591174611e823b15c1173e2e780850ba1) (ReplayFast.packedGroup 6 0x4f1604e92e2a787027406853c18c9e4efe3638746911713a420e888aa6ab13a49aa53bd8c9e1d329ddc4ef2773188439153b78c521aac9dac3df0b014ece31392faa7631a449d7c62109da4dcc9d5d26f0e454e9e40d8842a71b18b4393537388f213b49aac41d09a14cfe75481811cf94ce611481e8a63308c42e95311883e1342983c10302494c1625886daa5e708f41b952eb8462175a96ec82d094d4ab607880d2a53b08e443e5147a28e16348e75287827a499293cc69b26e549d601a9354a4d71c2499f523f8e1e4c12914c70b25e5482611d93aaa3ff01349d345df8ab249e224bd381092d17762ef85dc997703a498848bb8d824b72457c617250d22a6029923e914f1c3c90448a38e2a4e32450c7132539226e38791fe9133011c65d489780a24ce2448c22f26312236387930691171c349754883809e49aa440c39324e921ee38592ac90e303d4914436f8e1e0dba2b5c5570ad5163e2ac858e839b00e40e641cf8072073a0e5c03903950f3e01d83ce879b00ec1e643d180760f42055c035015502b601a80ac815f00d40574123808e048a090c0470241047e023811e822700dc08940c5808a0312064c0450191031e02280c68197011406541f1809207c20f9c04903e507be02481ee822f00dc08b43d380760f4a0e8c03903a1045601b8114822300dc088472f8e161cba2c8c5590b21216e457885a90df22ec43d48639176218a00ac8830029204644188108f83220c3e0478391061e0a42bc88310e11f6e44187da8f1f220c3c7482591062092407c89b10dd202e44d880e8f93226c3e447a391361e8a3cbc89b0f2d1fb640587ec8fcb202c3f247d390161f4a418c85710611ebe42b87ae90fb223443e4875911a222a42ec8a311411f8645187e0909f228c42e48099012213a409c809102521ce40488749077202441d4829901220a242ac85510e51f7642a87dc8f9721543e547c390aa1f0a424c8a910912036454880c8f5322a43d44765914e1d92428c8a710a1201e45388068f8b229c3e24673913219ca43fc8970ce521ee44886728be722042f9477b90fe17ca3bcc87b0be501a63bd80688ee71de403447718ee601a23b3c77100d100563b38014900b201440593ad918a1cca948c6370ab24a4241fc513073a055c1b686710e160dbc2f8866b0bd21ccc45e88af107e1362957c70b255d0dae387836a86e71c3c1b9436d8e1e0db21b8c70f06e11c8e38487228e431c2439051f78e1247da399c70b0e65135638684d489b31c3426c44d18e1a1342269c70d09a5135e38684d68adb155c2b6456f8aae15ba2b8c5570ae14e6e029939aa73301349cc5257809e495a971c04d25c54c0e0299302a58f193c96352678442499a934c05124d14a6e2af929aa4bf014c92f52ab809e4aaa945c64525154926110924886ff028c1bf524d844e4932100c0510401080e0288202840b0144102420980a208221fac05307e90fbe02983ee87db014c1f643f380a60fca8f6c05323d91d2e389874a8e931c4c3a4474d8e261d323a3c7130e8d1d3e389874ea3d71c4c8f5420780a2081a0f1c03f03c5138e38a84e289c31c5427043818e2e0e02273c71509cd137e38a84de89cb1c5427252f78e2a4bda0e2c5650389035602680d48b4f15842d34127809e049a095c04f025504a6027812881a7013406940cf809a033a068c04d01a102fe01e80be824b013c09245838abe160a2c3c55f0b0d16962b085a48b4715842d145a18ac216822cfc5610b3d078601f81e083d300fc0f441e5807e07920f3c03f03cd0f8602083e0a40b1c2490245858abe16122c4c55f0b111c9e388872699b71c2466d52d38e2a4b4a9c3c03f270d4b8638a92e0a417014490553ab82ae48648fa47658eca00529d4ca91023a30f29d3c0cf013e4e960508610821f01a408787950ee54e8e7818179212d4e868c291790db2457a9cfcc73166a0abc57f43f187e2158c1e3868ca73b1a3408686090c0e029c946539b878a0fba9ccc0a101a14e5e12483a9054d4e56026805105494e4e30f81c904b5336e386870b19b51c1e773827f22811c1638286750e0d131e26284c6a723051c0a28700a71f1bf437f814d06b54e36350847f0d194e2e63683eb1881428e8518f4105de43329c4ce4b089e3cea9c3c06f004607929c2ce5f089e3e3a9c1d0d5089e3a6a9c0c04f00a20cea9bfce9d1f8e062c822537da0963f340c58ea2a6f71a8426086fca57b1c2495e5379a3e621629bbc5590c861b0c0f685908e5b1c243965375827249923fdc04126d91dbe3b787faa6e7155c42c87df0ada0bc42d4833d0dfd4dc634b861d0e3b1c2438e536f8d8e4a7a3e8c88d0fa14db625e848ea6d701d4039854703691c7e384871ea3ff08f48ff536984c61842936c51b13091cb638e926d0e59206e446881aa6cf142c39552bda57a1fea951c70925461c729b2c2e70d194d6e351935a90bf1c3c11e839306d51f8e178885f111a1f8a9b1c85d11461f3a9b0c7d510014d7e74c82ef1c952256451847711294d762038da6a42b4854339535b807e4d6616a835305f94d5e1068d729b4f369c034535580d2369c057535380e601dc15f4a25944a4d4623f8494a69f0b74199534d911a217a67fcd831ada095c67f534b828e0cda9a4c7130e2e0a4c1db534794ee4d161d18bb48eeb226c3ba8068a687)) (q (ReplayFast.packedGroup 6 0x14843a35589859a21baac3c67f09021bf420a83e0ab0b1dac45a8720ab07198c32e86610d1e1fa4416830f09520cf42578700ab031c4c367957f85aa1a32abec23b06d555ee2d482ad0cb555e62d493b6aaef107491455758ea64beaab9c1b9040155c6211842707c155bea6a88beaadb16d42b6956b90b61b72ab4c5b50ad5216e42d889e911f1f4c44755678c521102ab2c47f2885494e365835324a5558e34c871caac3059c96941df8c56077aaafd37703da21b43f68312aabb0414083955b8de21b9c3465559831653920e5c2ef0395555e0a286fb0de61bac2d083212aab0494aa9c107020a1a32aa8d0d50ecd553e0a38126a8c303f408944498ba651842ec4443889217ec221534381d24d0c238554d85b20b7c1ad554b822655261a395478fee1e6aaa2c3f907760444a8f83ccaa8716340f85541805200c41f080bf0d56075ca9fc62b0b0554f60708035026e045c3cc8783259e54ee00180acaa730514112832106c143563e290d503dd54de0708035008e03f43bb55358bfa183c2225533829203bc96a55318d5a1622a97c04b008e409aa84c64b0e9d1eeea8487baaa5b0f344098786aa57175c8f0c0810991451e8a391e0a9570204a555529823e00440f75527858e08bc11887048a6f14dc29991dcaa4b108c97b55238cea19fc24855218bea180c222547b8c6251eaa8fc8130f3954760a584c8aa3719648f455198df6175aa8bc085058d545616a94d8aa271b4432681ff0b410ce610b8039008e04cc967433186721a0419855118466105c37d85d8aa1f1b641a4550d89921a84364868caa171224245868caa131f140f854d781da535aa83c1090d19541607e8110aa0706f40f255018af20792a7fc57b0bb11e16032806100ce072c3e1879b0f0a044c00580aaa9ef0194030800d002253daa7ec5990ba553ee19183190d1953e6194868ca9ef02aca7ad4ad022153ce0dd81e290a703fc088478f8f1e214a44cc8990f431e84a78c795022153be00580aca9db1f143dd54eb8f861e6aa74c307036e07caa72c08b29c952f608994bd0241435613c80cea1a70fdc1fd840121aa501486954e781160322a72c0c729ca1e2a3d5c10102b604843d187aaa9cb4c74056477d82b61e9c3be54e3812a03b406854e18cce19bca6fd28129bb48041b554db84520792a6cc6cb06654b5602092d4a9af025405f54d590ba1b72a69d33d0ad55346335836aa99f024c06354cd81d2037c74b4f4b806e00ec01c8f4aa69303c4149934923fd532e18e8128a993103492f54c790ba22faa62c26b03c552a616e94a8a987050c09454c181de034aa5fc113297b1e543d054bb8c8e1ccaa5cc18b1d3552de1778df6a96b0b7419a54b384324b3aa58c3ad04924a7c3408380a95f0b741d59497293152b63c18798a95701ec16354a98752529e1248380a94b1acc39748c3918621eaa51c6210e4152860818126a93f0b34187549d84720a1aa4dc11d061d2fce5fc845917e5526636783ab0e91525e3028380a92b08f48fa5493873a2f9aa48c2dd0d19523e0e4869b0ad921ee1d1887aa91b17c41b95489874a5222a45c66b0e655226323873091431b3c32788a0a90f1ad4995548585be080aa41c399047a229aa40c5e30e4551fe11f82a6a8fb1ab4346547b847e1842a3cc0e1015d51de0ab8370a8eb07241784b078c422c1aa39c6c7097a1bf2a38c64f075a1d3aa37c41f0c921152a36c7ed0ce551ae3f9834ca8131a7ca0454698bd61342a33c69928c5323e3108c8ea8cb1b1c3a554638c461c8aa30c6c90b4d517e166869928bd4eae31093aa83bf077c2c14b078c462c1aa2fc5590d864caaa2ec39518154a76324929ca8b7107c20e8c82a8b308ec45c428781861924143545782ee05ec80a545590de22aa968d2d10349514e16992dea59304749645451823a1b14964544f85a60db2a26d21906d9512e0a38128a893089410354478b52160aa22c07f0369510e3578490a8831244247943f8d560f82a1ec5f109b150ee0a48362a8730f54246543784e61842a1ac7950ee150ce0ef94318c561622a17c423282d50b60b3920ca8570b5c34654298c6202f4224542787be123aa12c61d0d2e1c8aa11c09f01a95086126824f0589507e0a48086a83b108c26f54098d9250229dac5c52769506e97b85fb24e55066366864b0e8d505e31880bd088947e68fc84d10bc2179c39187d70e55505614c8610a8131714a04541388464ad2a04c59f0b4a17d4326929b28120802a08c4af0db5503e3eb871ca81b06f40f0540b8c661842a04c1b90b05501e1679400a80b0efc1f6540387be125296dc2d925b61252a00c71d25de0db29ffc64b0d9a169c2cf93fd844e17629fdc17720394fe6876844f1d510f3e40683cea7ef089c10053f5a52e13429f9c3cd102601a29f8c6930ad54fbe45d93ed8db64fae431889ca7d3224c45e53c98c4e4f229f3c09d019d4f9635084c10e014f8e0a28124a7c3053426453df8d3a4e329eec2330ba54f6e34985ad0db94f6611985d690d708bc1ad481d883e11e4432886b252e207441884d908aa062c25653d7854e0aa41238204a7ab20b442053d38fba1dca9e8d3ab09a920161ce8805107d46b6879902f030246b29e7c09d01a94ed631493b4a79b1dcc3ee82b8a797048c3cf8766a7931a942c053c78d56123295ac6292569) (q (ReplayFast.packedGroup 6 0x1e3e06f84510a661334063878f0a39596e21b80acacb30394b2bc4372cab02340565337826e060cb1d4121826205dc99b8120aca711fc272565182964d5e07781b48f4b1fdc3d247a1825e1e849ab564f81e606d2b26c0ef01a1592e04580d9018d2036406963cac93554c093564781fa0444b22c7950f660692b21c09501a159062658524ac7f103c1f6563d8f6606bab1dc0fd2bc158ce18f83150d19203698e880d2c6558e6367874a91e711fc27048f191e623c40435637894a5792b1ac23306c958ce21c83cd001e02b2b18c0190042021ab17c1bd05cd58b600b801f010d551e1fd844d08e154b6aa381168027004c00584392a5a02b2b15c439015958a603d807f0991589e03d807d062a0bdc1ad5625aaa6553ab11c3c107c1588644988650b25587e41188210f2e4c74a778112ac3b012c1dd93f2ac372b8411f94aaaaaf060caab5619826e214a04dc09901361842b0bc037035e1ecc3da87952c2b1dd40028110ac2715ec1f0561181d2037c74c55bb844256eab07c7b50349583622780c684ff062c13f80c4ac17062ca674777806e1ddab04c0370276101c3bb560784de0b02b02c1472941580e01e80f3010d580614682950c2157fe07f9544abfb128409055fb81fe0bbc0894d6b8102020c2cc85d684c308446b5425984b2178c13055f9882216649cd54ff882a53fa2bcc57924b51dce3b987f7068d57de02483ff0b1a1dcc3e581f2abeb00e409a8047081652caaf9c131020205dc99b811eabe303fc99ac13b02224cd425a55ef820e049aaf6c217060a0d1aaf5c14b288b5114a8e55e9841a06dc0e755e7846608ac2c155e5825e03f40c78898abc7039c4a355e1834e496408855df881a5012aeec0930189576e04e928ca68f4d1c5f68bcd072a2a5a9a3d347072e0e745394b998b1a2e62aecc12f26af03f408f4d6b86060d1a62fc5af18bd35966b293571ad5574e07695d2abaf023405554db8abe1594a6d4d658432084c6b25317836e4c5aaeac7710f2a045aae9c095019d35ce6b78d7d041e35ca6b7c21d042635baae8c40f24c5573e43e880106e1573603e807b06c9572e041808506c920ce09088330969571e2d58c6aab8b036496755c3907612e2adfc77f034d35163d8879f023d34fe6a28d3f05de3462aabc13102414f962f884d6a7a7157c2b2822d03c9215642a8772a4c715842b183eea46313946264a39917a1ff41b649478eea56fa4a1d3d3056d215e0a68087045e215a439d25b0545215e115827690731a6c2b482f08ff3354c6a682ef1a351706119835a8b3b211c978836c8b3705940b08032892718e4359928083bf1ab40ef4057808e015c73e4329a4c612d20fbc5f50bfa0a9a02bcd151a26012c0248ef31d7628e42cc859b0b3a48c402b86fd2aae1bfa02bcd131a2a012475d804b1de628e42ce92312aa61664249894300ae3be492b832903ee542c2c085870c5656ea02bc9430ace124c0248ebb2a723b646898d1500963bcc51c859d2462554c2cc8f030b16015c02d80590db2170443988570ff220e4ae1812505fe0d2a4a1c49300923aeca9c8ed900963bcc51c85991e06496c7598943128e3be24a1c0491d76124c92d8eb31a2634540258ef31472167491895530b323c0c92b8329128548c60258ef300923aec51c85991e0616742498d151a2619ec35086ab2a72496c76c8eb32b8a3be44a1d50b12863ba251cc49300923aec0279231065e0ca41908ed900923aec0258ef329923ba451c86a10d56496c75993e51e06250e2b4930312854f9611395c69473012c77994c91db2012475d8d1507e20214207841127ca3be451c95c9a4b656eca87c62b0b0128e67818ee91d66161c51c523180923aec0258ef31a2a344ca878205005a57249188124ab93012c77980491d76543c102802d24ae3be49108eb309261a8435595391db2571478195c788221752ae2c6a1128f1b644a3550f80963bcc042808107de00bc0924947928e4c0e1778e6289271abc0248ebb00963bcc68a8d132a1e124c0a2814724623b6477c85990db23c0a249c4930d5e012475d804b1de6345468995c5065e0ca4981868caa1f543c4dc55c380ae016c0a181471d523be42a184b8aa1f124c35780491d76012c7798d151a26570c92695c5028a051c382449380963bcc2088f03081e3be420680830d5e0ba40248ebb000a015c02c8e630926044c241879b024a1fdc17f83212a1e3b6251cc6d90ad228e2ae2c125005e554c2ce83eeab87013c197832906421bfc2cc83f0ab8306b43d98795022556fe3da81acab7b554c09554f9878e0fd2918c08301020fbc91883c7065e53e2addc1b903c156e6353938ca7ef169c9fb859eab6f16241168580ab6b11a42308b38aad31a4cab455b381e61112ad8c42309c556be23c84d8ab5b0eac8f555ab8d7e4a02ad4c22b03d147e635e847923f1569ea07872aa3f313ac8fc48bb8ab222eaad2c143024d568e34584db23e20e02937d26f09ad5686391926f2621567e16686c510dd56763679490a7df18ec2ac85af27dd566e03d8124a6cf1af49b34cc98eea3322accc6cb2921565e2da86daa9231c5ca485595a3e64b92ac9d2f1118a4a02903c6ab240d216e42d856c8fb3038c15b80ab263a1f62ac8c85b0db5563e36d93eb0b1d563694085e906d50da62f68369112521fe43e887eab17) (ReplayFast.packedGroup 6 0x525cad6519ba336196a418c63b0cb51dee3608559083e14241f588310ef55d3e2ac974ea6cb00bc0189364aec710ac30843d780620f5cb7a576185c200cabafd5bb0da2577c2d2575d8da21692badc5f106dd5bbea8996ef23dd5d6618d82a684b3223c12c5757810602042ec519581ea46523f1c61b039216d4ab6856d0cd61f8abaac22505415d4e3ff84d72ea317ac995574f8d824caaba6c84f0ef15d2e32586cd0b415d263878841108e4cac97885ed06e55d1e8ce81931da520761f5881d11755d162908486ae87091c0fd81c4ae83193c1d791eaae7f07ac2d0573d830e3afa648c6190c2a3242b9dc02f02d55ce6085816aae6f030c2888ed4ae6b03d405f5733a17a40fc0c78fc0ae6308bc15f572f9d463f340cc90f6ae5b5af48668fc303323a62b5ed6bd201a061c737572ba08243340c78fc2ae5338046d681991bb15c9e0bb9002ae4b107c26c57238306061c7365721a2f6060c7fd571f80fa01ec1b1571d8b5e196ab8dd06322b613348ac4cefa2b63b24b41817f1ff9339e6778ce70b5a33aa676c5b519d910f621e843f0c21529e1d694a6aadb1854ab6571990de2162b8bc22f06c55c561e49568ae2718f432d57118b8a1b242d0570f8b52071c2c1570d844a080ab85d24905460aac11496f6a337218c442519584620b2266cd19b201212948ca48ad915a183c2714cb9997233642848ccea5831a2c1bc84e482d31c5c1c0868d021605a4960570985464b8c15557078bae160aadbd5b70bae1602b82d6f5010a1054b82529ba536080ab82c1e10b055c0e35a86370b5e16449f586dcae0319041f5881d0b255bfe94d96fd8b0647ec2c456fb8c5609a42c18589082a4baab7cc36305f95bde07882c8906320c425656f58b1256dc0f056f390d2164a9fad36708f2142c9fa88bcade321dc44256ef846610442ec56ed8faa1faab75c145024d5ba60ff86d12a260ccc2d4833d0db955ee32682a32af61682b73c5a90cb55b96169815708f24854a274487adbe166c27084e3090e5b8e2148032adc307f40e256df890a109c26f56dd8066014c9fb56db80620f1c9fb56d9a69a10ccab456d78e3a4bbc45c56d5847a190cae7c70f2b9d5b4e11985d8ada31d543638748a5db1934a8981ff0b524bb2b67c51302ae1cc439785e90bce19a491f56cda3de5974a8956cb8d3616d4b4453d1883a13b49e856c9a98e124ab63c239055e48149c996bf8fa622daa07d40f25015aeeab192ef113555f6167957cad130d0c35c86dcac431564b105617826e585aa86c5612a1959c630596beacdb185cb5d563b826258ea25bc13b096d58761fc961cabef084cafb55e1826e5782ac3c4892b0d552e09c954aa7df1b049f7481d8a2220721f8c05307e1564e35f9592a41f038490742a983160aa2090c101024157b609895ecaabf037cb36478f81261e3aaacc6b32d1154de06f9670a66f14d499b427f812609faa95c0d92ab117be098953686d317bc1b446ad8d5a500aa70c4172a551b0e361955e8bcb1794a7048058a262012b61c2d32d854fde32593f6ab5718e4ad543cd88160f32b52c1392d4957ee09c95faac1b037cb06547d8abe51f22cbc2270b2d57f609a95fcad8b04dc08854e581b25392a99c2332a65550e10995428397085c0e55519846654629edc6b527b551ce3aa947284d703d413541e5845a0792a80c22d2a0153fe11694feac271054b0955698c2a55a2a8ac3532a2922ee32088baa9cf0364a7354c584525312a66c0eb2999532e0a294ca960f185c58353b58d3e4ed244bc223112d2206387888090e308bc43853df8eae4f7aab9c2212ae5015e0228056aa131b34a8454338d5a50ca933c1b924cd492601f9248ab270e5cac99276ad8708ec1cb836aa7ef1b349fb56c18b8a1d82b5fc10b014a05aab5ec17f03063b52a15c2db28555aeea0795aaad734bc445b871e8bb7176c2f194dead6f1b442d3530b845e4c2ab5ac3e1005602fa135c22904d60b22b59c2310bb15ac644987e706191d9e20380eb0ecd5abe3558586ad5b06dc0e656ab8d3e160ab54c24b053e4e920f2c57b03c95a9e07f813b02210f360a086d90971002601d880b0eea00241e654f781e24f9a3c2d4f70f095a961778116ad474ffc2e756a182f25772b4fc7db0f6d5a7605280a30c215a6e17795e8a8570b64019520f88a2061ca724ca98062078a64ec71728552ad633c867f0e0119963328abf156a142456446658cca32742888cc28ccb145c2868ca88553582c080920e85430aa430282a08be7199c33285f2ad331714a895697918a1cc2b4ac8bd0ffa513ab49c52b09c55a4677b84a11ddd5a3e459934d0ae15a3607793c2ad17185cab156898d22569a8e5cef7089e472ab43c5f50e9d1e8607e87a0ad0b04bca825683828a0c740925507a63a5952085c10b2a0d5a0621b9679811659e2b3fc5cf240f18a4903567d810259ee03e81b4acf303640565677836e07bab3ac03b08024b3aadfd5bf015959ce2078086ac1b024cb065671886e5562b37c42d2ca959b60c8960cacd70a5c30856698f6e069ab33c73f0a5153c637686e52aa520d620b8834a41f483c08f48358296580a2cbc5970bad12de25b94f1106959960a68362acc70534b1a566188220fbab2fc1e12a1e0792b2ec41107d935166a281a48af31abc2bc5645ac8a044aa3ec2d528f9)))) (q (q (ReplayFast.packedGroup 6 0xe0cc0156d7a8ce0724be188b0aadb14349d7541181ca5822958c4790a124c426c7c509275d0bce92c8116839b07c40e682f30d222cdc6c783891602188cbfb871c9b1f0e4c0f8869105a61ae45c8885f2d761ffc30e85dd0c422174633847728223082339c48f09020f8223ec0fd0eed0bce0f88c7b071a2c040e68b3707260bfc1b383b30da631d416082af07160d74c019150839b09e40f882d30e1e0d9c35c86d305fe19cc38c86910eb64ac41ae98031b1e0e3c1298b91188631d4b4588b10fc21fa442e932b05e20bccb4486df08fa126c09d81110b7e0c440e6879aa56319cc34881f118ea185c1c48b0104765b5c54b467383e20b4c38786b93026600cc08956d16022e4463d8c6704761a543538627256211dc33f86730ab231bc326970f0b52603ab87d27f2b761682339c6950ce6224c3f2889f2e1d4ac611d81f1301a1a9c34a86b9256155b60f898030d721a4cc05956d160207245c8581383e20e2c63d581183e20e3463d570f85e25c3c36e483f873a20fa0e7c20d039d48ce38a923287af18a41eb555f8126557a3c7c1930f1d09fe06e827ea3f313ec8fc57cb8d7a5f2a2c9c6bb0b25324630b8c90adc30b7cb70548f8c3e523aa99c04d2a65546620b9518a8e71a84a3955918ea65642aa8c0492aa14b6e33d92dab01f1b74c06c89f0ffa22e454b580b83e231d2c04c07d0bb15b06b6093b6ae2b4d34b8a5447826e1dda370c7e110ba0bc4a2386e0ab231484c0487272b2219d4301958ab01314842fa85fb2b16601e33f84deb00b180c26f580386862e42bc8c6cd2f2160062da8c5e8bdb2104423932b25e217b41b8541d8a425072bffc747246e1d2abfec75318e55fee3a993b2aff3189cbc557f7a5de217a3b6c76d05115fd656b85af15b15fce5c58b11055e2b8a9f2c39527c9217e169885eafe3319c2da8c74a97b03f4a5e57ef847a0daabf6c47f09215fae1df83e0a91b1ff494b948caa1f1aaca8757e9a342150486857e78e2a15843269232afcb13ac2778b02a8231aac9db83df0b5250442464833826a20cabf1c491092a12ec1f0548da91a1362bf0c10b05cd5f7e1f08494afbb054496957d98c06111ab67c69305a60d0c0e4957d2f861ffab44c6952d11565e387823b0c3621f2ac9c6932b2d5636230846918fd4f6e20984948bb70f2424a41f183e2176c9ed958d0f871f0c5c7558d872e0b4c35c958d10ba1fa43f094df06861a54b4482f305e20c3c1868213039a1e6cb4241cd836e073241fc83f24025b3a9edc5db03e25f623e5d2f1118a200c3b584790a161ccc2f384d88f870e2457f45db8d721a442ed47bb8b5e22ea0e7c1b70f76073a0f8c38b0f961f0c34a81f08f870e5c16986b92b1a21742f284770d4e1f0c1a192b08f871f0c3e5c23b2b26191431c8c2c8f870e2c0f8c38d15c507363e587c303e24f6c0e652b1a5621b7abedd3b318c15f6611d95930c8a30c2bebc51518695f4e11d97d2af97191428a8732af9303ac3b845db85a60e5c2ed871d2f925f2abeac23f05495f4e31c95928edf01f403d836084bb1dbc12e549d855e5272be8c0b5084a1112be7c60d054d5f36061946ea93f0d0ca4f57cb8bb6503abe4c8ab0bd2484c93b57c7a426226aac8d5910e4d5d4e1698372a7cb0b4c38681572f825d4c9f257c5820a04aab36c6392cd95cfe32586cd2e7d5f0e3f082f0af5b010401e8446ade75eb424955918cf2137aa34c23b2b2506ae11382a0835322c4455932b107a51a202ec1a900ba06aaabdd6f3105d5206123957a8ecf1ff43b4948106d51d963b28766a64322049909376a7cb4f941b952158b6a5644ab448a78be217ac90a88a6af830e5416981572e915efe2d7858eaf7b1acc9625211a4224d9abddc63926cd5ee630a82af291e4d8e9b19392af6f0b3c17a57b5873a55f2a6fc39b0c8e08f4a6f42eb8ada0bac36e4b058c36186458257b381820aaabd8d21310b15ebe0ab870f29065d243ff975109b15eb645e87fd2af95dce20f9772af5714943a557a983f20ccab71d6df2dc6137a273c1650852139abd3c1f92e11164e31f8592af4b08f41b84cdd8b6a3372a2ac2cf28aa558ab83c61510f95c160f097052e0d5e8e1cc96baadab1564b6a549587325252bb0c2df2ec15e8617c868caf3f42cc7f9817f1d7d179638585e4ab1b1ffcac645e58bca19cc99592f12b1b22fcac645e58bda1792b5cd6b911355e76a3d838eaf3708fc1c7579984460afa95dc7130c9e4aeaa8bc07f2a2d5e5e389864f24651aa6354938caf2b1b3c3a454bf9dc2405c0bf90d8a88f071c3529446961f03f409794be961b2c342d68b0eaf27052c0da55898d725622bc8c64b0b3d5e3e352978d8c4e1622bc5c041007e1622bc4c0ef23fd5e1e2118444af0b1564320841f10f9521e2ac9486a5231b049485359a8561a32351c6a326b15e0e2f6866f06d55e0608c81eb067555ee0fd957aaeff1b2c35183530e055df6124838105c60b9496086030852109cb84805100655dee01e8174aef310243ba577795c25282bbac6c90b3d5dce324887caee3014402985a6aedf183c13b571d8c6e5c72bb6c08504054c7e98f8470aed706e410157698c6e16bc35a8590818f031c993d327034d56fe04680e12b7d52fea5f811eab8303fc09b95c0aecf49640d357658b5e1ad436e45858c521612a4bc2dd0756) (ReplayFast.packedGroup 6 0x63ce10f92ce991b12840904bf5991a2fd40ab8aa89967636c65958f18a6a04c40d358618aca158c01e9860a417088c148920ab1df023407180aab1db0a941d858eb913e1b6ac74c7b30f2a5a92c73c29327cd639621b80aeb1c7035c06858e181d2069abe4c4072f91637e02482130ee1043e07e810eb1bb084418381eeb1b716b42d58c70b1b305fc68258d3b1a6635e0bb81791a056356026805105554a2632d928930e9634e697818b1a1163460ab84fd289b13aca2658cf810602141ad58cdb14a31d2b47cd571a9e16346b054258c3a1a5cb479424b197053437c8362b1931be41ae43b9877231e2c63cbed07262f32c62c6870cee1242bd8d48f2f6255f26cecd9f0d0e19dc2a0853d1ac236740b984953187104c303855f0bee158c22283e08bab157c2b08233082a1752c60ccf51aa2095c6a658bf844e080ac5ed48f109e22c490258bb87f61ddac5cc381071d62de37a8490b16b5ec42b544d5883e1352c59c6870cee12526cac5411b2962c6177954ab15f105c22452e18aca158c97058ad81ce6112c55c0ed010d62a616782f0b14f01fc03e85d2a5c3166c97058a5966e0abc58058a38abe1594134822903c51dee23c877ab143358432c8d50b13f0e2c3ad56c58d0e19dcaedc4130921002e00596c4a7db040caed45918d6a1a4c2d693ed0b215ee611c97b8b13b04dc0d2589b883a107c607573181ee5cc2a6ad8750b6a53544584593a5ca4a3c2c9589996520abc57951dda1f6150c8ee589781ae02b2c4ac03103fa0fba8e8cefb089e4742c49d1d7089e3c02c48c64b0d9a5dc21afc62306bd623e5e583931669497e74494c91d0d396672c925f1cad27e64fc89f70065623663a988bb116146428a8aaeb1172aec28d8c989f1b12747c65889952230b428b8c3cb10f1b2c45140c78116031ac42c43708a25392bd6c1350f5559ce0299672addb183c2fe97ac85134b7cb768288af6707acbd9575b828a528293bc8bd0ffa22fc3f088c10fa24d3430f823b059e1a6c0e4948f24ee096c178984905ea15c4202821d26e9486ebad921a850b190c14258838c46503a9dcc4ed2771620628b811d204d514e1ca9452a75f107c95893a708a91f2e34c93ae8e6705e477143738a1611e43e5948d06e622f42f48732ae4b11e4b92587f8d7a1464399527b8d8249ea9acc6af0e2a181c2149358b0fb4b8438a84e109ca109c214852b2ec21b3c346570783fa5ada26ac51109a94d862ab9706850f08f4143936123e961ee07882c6b0f3155c30e884526e14af695e8370b0ef22dc9b858418ae2213c4589370a9bb08f4c2052cd8ac2157c2ea5281a59a06ba396c72d2502198ca6e5281a502197439655ab872e56aac3ac6170e3961ce2d385a1078a5972c38c6270ec561be1c68762b0db1aac2af86cf0e2617f411f824b058a560434696f507b25d82142c39310be07b49b08284b0d708b40f1586985c609341c0586787b2125293dc64124f5619635e95a6b0c7089c19848c38ed6230ac30c0970065617e1ce851b0e656176357803f05f94cce657933287730ee45e656f98d5e01dc01f80752df1616e2928746b0b316d42d68c68b0af3b64808817f21a14c5e02493168f5b1c3c3d6585582ae51dc33884d2b0a711e40ab84d8b0a32234c1dd2ef26e1520ea0c983a8f5b14440ab841f2ee6200442194830ce213620d0c157083e06843d692970ffa136433892f2ab1f1adc1f586412b1d4c1635b9304b09f183c22056c98d665b221d0c39b07422ed2c26c3a3177d5b26b649592ab1f16b4ac7584b8a1e2f6a952d1f32549612612f80e304b55b66b6c93f4b08f12bc2aa5845827a06bc9668346a98f1accbde94c72b2546c68d881851df5610e28394888e631f5c398584187320dbac1fc39d2f950d7e11c835ea9a31cc439785e929a15e06bc084acaee708f4bb95749ae921362c1ec7f70691522e3858645083621f440088c129160daaabdd57b09592b562d58ad4b077173c8f458398c721cc240ec6c1103960de2869372b06b04dcb225833845a1762c02c6790cea1484c02958ab0631914287872ab02b107cc0a556f8d6655bcbde4b4b8c7618f45a5582f989a16d46234ce98b5e16ac674582d897a1a84380485590aa170ac15c1851df960a631c85190d7a1caac13c40f07dd60963538494ae735a74b9c582381ee0b22c10d4ad2d09607e04e816ab03b146c957581b843e3322c0cc3df0885605e780817f2075605632293f4b0271404c08c6bd258960363558582a71b1d4c9c65803a98e4d9abfbc6c70e9d54a640d8454a62f083498b47a38f461f24a9457c381160312bbec69d0e4d5c3e2098041009a03c4985549b8792123a960c0f505910ee61dc8c7b039a0e1c5f643b9839a2fb436982ff07060d74c01970f18a230cc0e68bed25820ee459b52c1952e07345f6970f18a2059c4e386b907062e44166949b11621fa4960977ca93707345f6838317220e149028b00a583310c1c8949a87732a5c0b382ff04f2030c1cf97c307723b3c12780a125820e02b87d80d30060bfc369835d2e1e308427687190da65fdac06c1cd07062fb2be1ca9705fe2cdc1dc80d501860e7c767570faf862c0434881cd17da5c3cc0683831721603e296854eb01b0b3490288b10fc20bc40e381c9240e319ac05c52923c95fde3ad91a0af8707341c28becae1f)) (q (ReplayFast.packedGroup 6 0x5d64101482782260ae409b8d1308fa352cc308d3a8f73209c1fd804b318a05342fb80650baa3544c598b090c0e111408982b9026e10b42098041017648e469e8d1308fa1ee46a198611a61209ec62814d0bee01942ea8d5131662c24303844502260ae409b842d082601042b087dd017648e46b787b9299235e23eed8b3318a104c9318d988f7300dc204865908ea208c3cb96148bab6314c5987b90df617523dccd5131666314209855f0ac2174c105822d2992044c15c8137035e585c3d983fb0f2a0ae46b396a51b0d1e4607381ae857362cc2b094c931662c24216811300ca34740738d1f07f634842a0879108ea20a43dc88270fba17dc303844500ba06bc03181310572345c13c98611a3205e4ae98d008f230194c628d1d0abe158432c8d2931ea3492032d8b31612181c2fb806508891e1e0bf94e48cef52b4b2a40658226019433b85411a4119de0328171318a044c33b85411a223524b0c95d10f2636543c48ce08cef044c09b806502e203d4c5998c5082601043438689009a0254905928d01f604340a39263010e2c346ca820b1aa262ea032c11301d205c4c598b09085a044c33b8d1929c634040bc87870f221e2441487b1034e019423898fb089e347a3c3c1133166158467094c91a3d19de07a964302e203d42b2855f298a62ccc628413022601043c3930b1a0634146858d2d0aca157ca6298b3318a03d40208413261605c469f86890cee0bf42b0814724c6021c11882231a82351c6a5844f1731342e07f81792bc134160898137316663142098d0d1a0a342c10b92631a1e012c1fd8d129a07044c08c8d028f0f044c09b804f00a61e1c681c0fd2bc2635cc6c4787b1662c2421681131a66340c69683fb0f0d35366a696849aab0fec9674d5387fe4b3a6a8c0e90225353e08b8d4d8f2a58f269ec55f0aca35cca628d649a5f03c4c734d1baa0e1dc2689c0ff0eed342611992d48f0f05e43c34cfd894212d267ac40708e24c3c25a4ce182f25832650c1af2d3e0ada63fc4a106512c3602580491ae128fe0bc93272d411e1e22793428b8710dc60a411382261e1c2e198b290ab0c143d045c38d0e19dc2e1854b0921170e2e186870cee32822e1c1b50abe158c03f8cfc88e7052c2a581b482271e1c23998b31a12170c20a8c7f02261fe637b85d4822762cc3c384731a12170c20a86870cee044cc5b92cc8227354c6a8821b01d6346c09c80370ac6157c20a83e1009a010430385f70aca089c1168d4f0ff201242228095006603ec0898799259e498c92145c39ac2102468d85c319ea039451f8855027204ec6a9970f1ab1215642a8d4d2416353c0db80491ac2086401c80410ee21e5458688531a792c369058d4f01e2013404e93ed1a5e554418598e71aa928fe2e18cf501ca346c6b0840910aa353410c804d008218242fb98a1318209dc485817527da11f469745c39a360134020855f0aca158c0768095006603ec51f812d027204ec6a98d5908265c3c37c83e11aa262842e1852f099128fe02685630aca010404a803301f6346c6b088551a9a2c340758d512416353c0db95d304f2338408987930f8a550c51f4ce190e21fe2586cd6110aa353410c8409161a01342b185650082025401980fb0eee346a586c04b147f63ec6ab48559ac2013402086070abe17dc2b085650ac610245868d53043e346cc518b09006e04e46a898a1088a03ac0768095006603ec6898d5910aa1b4c3bb8a3f31b628d242ac4131aa203acc508d61081201042b08ce1098653240438d570442012cb4788549a27354c6b0867d0cee12bc36c870319c362846384b0d8abe159411581e30c0e505c584480f809a0104303855f0bee158c209814d07c262ac222478788e61e1a2e1c42d1ac21024303855f0ac203ac10e847510461e5c4078115022204b409c80871aa6498c112822b2d1e353467085c30392505c5864cfd87c2181c2fb95b28f0f62cc30385f716121114a718d1288e762cc239878731661a1c33b84910ac253242288d970bee157c2b1841307c2181c222854701e65e4a67cc12f297933de28293308f0f1584a64844f1aad11cec59856108e61e1ca648d5688fb04bc23e47ab899a12943d54ca7828606d2650c14b092131fe2af8561263111ce2398d5b0f0f31fcc59447387f662cc239878718ff05cc40f4b9784321dda584c6870abe158c33b95da903f181c2af85f70ac61114b6283e08f0f34f40b880df0c0e157c2fb8563088a33d41f0808b086e02b420987871ab220a429e847088e7181c34385f702a21394c69852f0a6611cc27784eb18fa33dc2224473b1a614f4343860702a213942af856508e63284653838d07162c245cb81e7039235346b48173318511cec6985330a5e1a1c303815109ca0fec06f85f709d2207c2398c7f088a1a1c303815109ca33de0b98d5c98ff157c2b0856307c2320463f84150b56367240fc09301be207c4108789263a557c0568d5d02e633dc67c966719f935762928d5cb1a71a1c2af85630cee634c21695dbabb60f82c69c3fb01be11c440f87892c1a557c06f847110422124411879701826314303855f0bee158c20983e1088a13c40a9817331a6355468d8111299604e46a952a38c3a1a5c95158fb8ac25322c7cc4a11065325664a93309b2f113c6cb58f782865282c30c04f02066182c7ac6f50b9d) (q (ReplayFast.packedGroup 6 0x27844e681a90e5201dc03c875b0bb226143598d37143a291469c8a070b6a2832522ca3b0b6a291269cc5151a1a1a3c32286212b4d27ee020848f095e1a9c24a868b08ee244c69689e11326268c4d786930aae06a4359870b00ea01cc03b8079298e564c483850b113a5be449b958912a927864e68c7108b627ea4efc41d09da4fd24e6c03d0082273422189de939b06a401f8041139a34a44ec89132d5e1aac4f085a913b61a4431c86b30082123c24a84af13a211fc36d980313a5273601e80410886273269ad2f523d127360d486b31a6a12bc4e6889d2b26276a4e6c9d1035247cc94589cc9a6f00f40208e45086a472269ac041091d252635786a7129120e641c91fc943b28842da8a1c9a4301d402080791a4134ce21b8435223d34c601e803f008238342198e0a9a5b11fc02098249a5300f40208442938f155c99641a9938e06a446b4d218992123a686c04126a11bb630b8720835301d4039803d0032005c02081a90dda14bc4df81b50d4e05d424a83871a0711fc0b546ed8352340c020848f0032005c4cd89bf0ff65644686816b0dda5dea0d4cd030082123c03a8073007a006400b80770352266c3fd81271a1a26dc376817502d611fc29084952e820344357894b06b65cb41a1892e8ddb4dac2a597412ffd06a62978041091e01d4039803d0032005c03c81b502ea06a40b5847f092a1a8426441a9807a14bc03a8073036a05d43848d030082123c00c83ad07064a7ca388d0d02ce0e141bc892f0dda13d4aa786f9132623dc34c8495066a262c275946708ee252c36282cd0351347e97485f130a9347631093d09a33064c0c58fce9a2f3a940c78e669a231a2c24a4d0f82d65dea686c075008201e42478d03253e51c42a284c89a0b1a9c3b14d038082340633a867f092933de82194b91f8933ce0ab859d09a533c63188276946b04f47ba49eb9226268a4b1c95f1226258a482c61d0c4624124f4c55710ee1f349c949e593d2279428089ea93d3141428a8a0293bb4d8ca47490f847e0b22483c907010e235c483808724da243a489c6a52ff1243e27a9741138d241e27a974111c2280427a974111c20a7e14f88f091fb0144027868b0cfe0cea473c051009a183c30182aa91c3238446f851511b9238628c851b13cd0b0e16185130a3627a2161c8dd0a1e238214fc517142d016eb3c844f263d015602480452a5e3fac73c829f00b601546f288e7058618a492485931fb640e447e8d031ff923f6078979885870b0c81c8cf1121d0b0e48388e700aa379402d829f008a39e40248feb044e15cc2ba90211fb610d447e82571ffa03c4161490f80aa37944ee84372065241e47380551bca01247f5952f2492164c7ed903919e228d44ee8569120e5fac81048e780aa379414f80491fd654bc318862b0b2640e4473890719e22772473c29f0c5618c4a9797eb204254bc0248feb053e18ac2c990390c6201546f28cf1086a27722c9c227082253f202dc05b00aa379202dc8e704a6164c17f80451cf201247f582911ffa001402c82571fb656ec17482fb201a552c78c405580aa016c02c817320663f3c78c890b8a82585a483c40d086a4082473c0451cf201247f582911ffa09e400180590fb2538c6f245938b260a7c13a8de504a6011473c80491fd60a447fe8279000601643ec459380923fac47392211fb6011473c829d20320a447fe800500aa164c12b8de502e205cc7db90331f9e3c640bd85412bc1164e47380451cf201247f5829d053e17d4a9789071216164c48997f7121e49342d790388b270124025859294931034bf548e7aa5e01247f585992072011473c82911a010a7e0228e7900923faca978d391a6e33cc03f8cf705320a7414f90190c2257e49cd90392a2654246788bc714920e8c4734cf7808a39e467980ed1bca03c47fe807d00923faca978cf70402081cab981bf0b323f6c13b90391a07095c678890a99ef011473c8cf301e201f403f80491fd654bcc4a82030b32340481c4cf3808a39e40248feb2a5e34e46798cf699e333c432c8ffc9a033ff432c89b099ef033c0158029013e0284925976d07dd33ce0228e7900923fac69c8d372d520342678c0491fd6011473c8291044661ea5ccc035008a5712586c1cb29d657ea584cb3710670e7458f482981be59d2413c17702623512086c2e10219207e10d98ac901f18e430e95588ff35d34a4747dd99ee27923dcc49f0202063c41945d581ae4f0a15cc6bf05a60dca089c293019d01763ca87b300b901966a88065103e62ca032c5d502261504c5998c50572044c03298610fba58643cc87b90f16175420992631b2a012c0a3804f026e00dc02083fb19c24b3c688820b31550196c5985d502260ae409b803700ca63144078799104e35ec69a80471b4257446ca83fb259e087410d8d9f0ff23622413c5d50a82044a407c5d50226150415c96851a691ee6c5982b902261e54b0c85d5161210b400596850f721f74c3085411a691f762ea81130a8235223dcd8c519e658146784609ac7a002e98e8795001602b22eac06531662c2430385f7088a35442ea86090f7235f43ee821b1b151ee6304806508121ee410f821d1aed1ee66a882b92c2e044a304c5f70baa3544c598b090c0e111430487b90fbb1f7402583fb104d182603298c5316617fc30485610aca082c6b9880f040a) (ReplayFast.packedGroup 6 0x17342e585df095e116c3808a830aaa0524b01981893270734549498b8206566c9f3498586062c724bfc1b716191e8e13e820f0f450bf635782fc92ef57340da497581de488a4b8c1452bde53ec094496f87f6101c71a4969802e498495c4121894a04824b1c3ff09ad258601a8d1a92bf036c685495b81b628fa1fcc0fd2bf90f461dd83f907a125660c381a692ab0d54a6c494b80fe01f42eb4941802e19fc37e8ab50466507a497c331290a0cd248bc1b102e9241635084909203100420491bc91ef051c26448ed806e00d46e048d7952222de22d8a82912f1adc2589592861b21743f486b906865a2418685a92e7d217e30d8239055e096a335c23b059e072434d861f116622c4455934d0fa21f8490991fd04b66124c5482f506e2101410d81391a2516163188245016e09da26bc03929650f16234845b17ed0b1e40192f10ed622dc26b85e10e41097600b8087261608c437f4079878a598203bc335112e0cda039c017009e4cea020c0df089e032a01ec3052bb1006e11d825d10bd006601d843508024fca00bc03d002e006c48b89690032617416582d500e60e4c4a54019807a25a400c866b11ae01ca00cc33d008226dc03c80190d2e53544d74073807a25a400d8917047a01e400c983b06d50106020801b122e005c9ad894b00f20064c1d885e808300f44b44019802e010400c94331345006600c88f6807f4bbc8fb401980e600644768079002e1abc4d189b70d2226bc38e863d055e24044594019802e4d6c01e86af007e01044d185870b8a00644d7407380f2005c01f80410c2654c4482403d8706005e00b89bf128225fc01e88f70036245c49780730b5216144d796c7134501ce4d788ed128224bc00b863d137e25fc34c8617007a23dc1579288807b006c0398077058e00f401f86312dda09da4a7cf0323760a0c8a7494581860e647724941930a116c4d7493b8c2e5e8a49cc61707265aea49bc185032e3f02499d5830ffd244e177909a91af006c48b839911ad244636783ab269d01e600b89be80eb55f40e4921324f1006600d891711ee0abc00d8917135225a44a5823d0509005e1c38d2d00ea01cc03c81b50032005c68749098e9217d439349078d3651d23fdc1ed24f501e63fd801b122e244c4d1838b125e006c1c69353122623dc0e489b7007e01dc03c89af0bb20abc2da91109207187c4f4490190ea00fc020978b0b0e184cb7348fb9ed214fc7b34585807e01042c248ed8036245a3eec2cd138d1c6e34f8586835318e432d401da8ce4cf48fe401b8fba006c4df871b0d4201040d493510e36007435089090c2e23ec9ad87fb0e3a1c8434c893b09d624e20d4c71b0d42010403b807500e601e4483801911da123c24a868b08fe240403c856703521ca401f804100ee174c3af85231a692406365951303fe1becaa7833691f701dc03a807300f2241c0d488b3115621d48f992e511f626bc31c9811307224041c8823f25d923ee0d48a09302228f200ec07700ea01cc03c89070352007447d92e514124a2c4f948fb8e364d6c45e876912e1007638d935b00ee01d40398079120e06a4b4c95130b52007445e8769240a4dc44a0401d803a62f44a29811126d00765199811140d006e3ee88fb0aae1c6c9ad81a91a5a34a43fd801b13aa274449989d30d360074c0989da803b11e40d486bd0e364d6c499870b117e4cac167838712dd006e38d87fb0036280c2348a0c80371c6c3fd8d2d0aae4d6c0d4801b1276286434d801d0c7228b200ec4790e364d6c49d81a90d7a01dc03a807300f2241c385872b117e4cac167838712ed006e696801b08d2288200dc1a90032005c00d801d083a13a49fa86390c8a27e247dc9130e3606a403a807300ee01e46968d29140e287c4ec841d0ff628a427493f50c7228ca3eec7dd120627ac47d49038e361a840d4803f12be258c4aa9207129e258431c89df12e923ee3ee89af0e361a8401f8041120623ec51d9431122123ee47d89a2920706a44df898b035222f43fe87692d864814497838312d123ee0d486390e361a84020803f240e1624315890111f6277c6868902921300fc0208a330b1218ac484447d808e11f23eec7dd11db1fec38d47dd8fba1c6c0d480410d4223b44aa895b0a02125423b847f12b225844e688bd252e4d54694894e91db266c0d480410e361a844f289e1117e22f4416929726e223b46948d2d092a264c23b935512fd23b638d86a10082289450981a90d7e010424784af259223b24f0c1a913ca06a435f872b0c8a26124a8c69727751f7638d87fb0352254435f871b0d42010445591f3135e18e439593510fba14042858a1892a322ac8f981a912aa4a2c4a849cd8c724d9c4bacd0d12b125c6902892e929318e430b95a68e3727344fd871b13ee1aac4b8894914760724698803f008234ca4b8c71b139a18944fb868f13c227bc38e88ab23e61aac0d4870b12e2191420d928b12ea281c11d987892e306a403a8073003a01dc03c897103e2254448396cd25ca27ca4c5c9852516262a4f7cd2113de264c01e8041091e059c0ba854711e527de686899313df27ec0d489e1139a262c28593b1137d1c6e4fd89e1139a06a4394807700f2287469c875b0bb234dc522871b13de16d44fb4d39807e010435585890c5623da50ec03f0082287435585891a1a18ac4814a1d93f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2454592863b0d522cdc38586b31af22ca420f98310a1e2304a63956f269a21d443e81410ad615b40d48403042a095423289429af32c946bc86a9166e2c943168423164e4a2c2209715118135e622d8b228d531fe43a995910d522ca26bbc46116491fe6592846116551aa66b98b230b6a18543868b25083e18ec3548b110aae0e1c1c68b1f15be08ec3fc4d7388b62c926b8c41d0c724d9cb6c88c087430e8458e8397163d35be080818b02b535a611d959710020dba6b3cc1b055e2c8a6b0c0510372121a6abc757276535262af869f0d19351e31596aa938b3484baa49a788a2032a4d0c0d9264e27ea4c1c39b297525f61c58b8a925b1d4caba85f50e8d23d60a08772919710749dc84ed24dd218654587531529205e40b8a850a122a1a40bc50d0a22308a40ad29b06611f96110976a8fa70abc4ee47cd813602fa31fc2af2e2515c618388268adf217c95287cc887715c44d389b51312266421d89a10fa618fc2b789ac8c7f18fc4be88cb00ca216443091f30fca20544de869709d62644a9292d308fe558427a816102ca259c9728d47138a24b43638d0d11452056316977d135a1d44c0989c48fa726843e9863f12f91f4e6a489bd0c5a5df44d687510ade271442c85012b2910ee4cc843b137a189c3e989c50ea25df23e9c9ad0fa6604a21dc999087620544c847d3930622fc22c87d312f9205631f941312f91f4e4339579117518fe22c89828877266431f897d087649c4445463f89d600ec01b83df1f0915c63e989b51ac220544be89a7131215c445f863f138a51cc4c188f511a915c642788670ae226849db85a91aad2056276841d0876205440b84bd107a22cc6b3892d0d324ee26b3c037288611dc4c4848f1f2a1344a648f8c8877188421d4571807200ec30e85708c7f18fc9b34d658d4212f43aa86c70e0135864da8d5b1321357623f89049ab71a8425e97ec9ab35b7c69d4d579176260a47ac5a910391f4e4d389bd136a1f4c1c688f48fa71d5c01a8039135a186c9d989a10ade21843e9825f04760e1c4b3456f8c2a15ba6aac8bb251e4a2a6a8c60325ed352e1f598809a9300e401d9424887700d401d841d09da10ea6a3c039006e5eda2b7c039007616ac2b74d458a4254922b8c6970ae1350e01881bb087a0f823d2c18d02660c1408f87a52469350631387270dee4f2269fc307161d005e00b92e09a7b005cc364d3b802e4d6269cc0172ce534de00b987c9a6b005cbb04d33802e5b8a698c0172e8905a600b8168890f005c2434d2d802e5b72694c0172855348600b930a8b37005c2cd4857802e215a68dc0172b45343e00b94209a1b005c96d4d0b802e4e72263c017098d33d600b931a9123005c4484c9d802e47c263fc01725290b1600b82c497ef005c91c4b4b802e48b2019c0170065021e00b8086967f04d463f4b3b967610dc21a9168967738742198e18961b298459f8b39103a2cea215ca27142a27fc40e8a42814b029421549dfad12277c44e4ab58aae1a6c16688928cf31a1c33f86830cf256f2398c73130e92916327864b040528fe99f8197030a3f4a08fc133023d28f609a84a1089e33d23bdc6410ef5266e025899a939b061c4e647a386161e8a4bbc14912ed002e070800a904f04044134a3b81c263c2519c509275d0d7e384835e945b1c24c3c43738d7a0dca143c399050d06861cc81a0945300e498b4a258a5e4cca510c6932b1d287e3869772943b1a64b6b49638096258a414c045105120ce1d2883293bb08ec4ee4a1b8c0661ca50cc64530bd2076320881c94271434a284a0d825e51824d7c189135d044e078811294130834b3b4a0781b65a82501c639169527ee06c97c293ef1abc64e49f38d5e560202ac04700a927c6357950093df1c3cb7249eb87325eba3f1c6950fc527a6357926a93cb1a4c90a49e18d325ae24efc6952b11181e303967093b700ecb0e49d98cf2561a4eac017082e08c498d4019886a00243c080ad0006003c00c49d386424f8a4cdc0e91aa925ce4b990df21fe0674754497392e646e40c28f0092e706240c38ee68a0b141c2828a8492a31da43fe82cf2ac6178c1b540b78c561aac1ef920703ae125400b83df09060b1494a80b7088d20be23c84ad28de206c417410786760ccc08396ea921b40dc0c58efc91ff05e473b4529af7a4de4ab442c393960b0c47f8529133d0b0e4cf88ff0586266c230897312a2108cb498151285e059c5238a3712f2274c48649d1889e3f224b9c981133e116447fc99b133e0b0c012807111ba27c447f89ff12a20f8423f982492a30b0c211862d2d2605c4bc348ff93a222f43b48951139e11fc9698151285a50bc4b988ff13a70e74c2849d18a0e014c43d984325ca27d44a991ef1239266e4cd899f136f11644c3499b8586238ea0989808a53118447442c38a52272c161899b11c6286c4f6841f1352268c4d792af117a4a5c4db89cd80a6013c0bf89bf889e409a4dbca1b11c601340278e7902ee136423c8a04935f01340278185030239e24d4c06d00d606d24cdc06d00d606d41618987133615044d1c053009a3a9422790e89337014c02691d08bbf2a145438521151213d44cd8a930bbe16bc54845df87d61b0432084790b1e177c43284af252e4ecc54a9373284e2a0a4cdca85150e0fac3208521151211e427a88db0d3e1b1c54894730b52) (ReplayFast.packedGroup 6 0x2c3c0c6816f20ed00466c5801101fa0ab4898838305d2552c1828307227e047c8a78d8b0e7e452c0b7906111e645243f7c18f099a2a220f7c54b2885047e17f83b48023047c7ad8d8b055a44c417493db00223e0208fcd8b02320b5419b86cb0d9e3632008c30702660ba41a387ef0f8a1e7c1c183b500223e8c39f811f1f3d004600881ef27c709e41d8411f8266048c08f8503093e2f042a58f96a7b70c1c09983470fde1f1413e98dd002205bc3d28f2a9b17362c78d94c31b163c6c6938d2505aa4f6ca6c93d11b1b627c7d14d8b9b160bfc6c694c3201d3fb61d08b369b1b362c17f8037055a44c41748139022e1e6c3ca87f7069a1b4ca61903d1fda01246c693b987161d8a6c6c54b2f9240ba6c5c2ad22620ba49dc93af1b1636348c7900f028604a49edc6af065a49ca9dcc2ad22620ba41c893af201e4ee4a6193d18d9e0b5419953bb8f021e5c08a53b9a7764f4436993b8a7a30e449e88c792a2a2f329e8c391073a050c094951515254eee1c88383176a54549dcd89f234d4ebe09c9549022d4e767a1847d1fa14e6e63f9566a6e718ac34f858096a74d443c044fb89f62d4a9b5c7130e221d7a8cec4332bfd14de29b91df0a7a4792856c04b009242b289ad19d0e7e4682898d135226208741079138a26344d4898821322b944d6108821f043644d29b1d13b041e457a855c213043e42aa9add0af0422433a9acc57d0f994d5630884dd2e714d4e08b951f07a14d4610f9778a69f456c32c91a2990b31c4234846119094d0e2ac85af13bd4cfe1ec8032a67b16d4bd8533ba3de5b34aef80312de94cce7d6904302fe3a12993c39f163d4c7e98f819102f60634733531f99ee05e40bb8e70a38b1bfc19b98a70372162268ccd171a3205dc0be8e78a3832a44843ca8b1f1311845424d179f12346468b4f899cfe3e940cc904c9c7f3c1c7de8fc32d363efa719c131025e3cca586c49d089a325a581d223036a052c3804ae988d22bb2055d8210155295609c87768bef062c3d042a994aa39042198e3283431d4434e86c7264e1c9c2fa87470a8e1c0437e82330b5205242fb871124e613d4b68862f27664f7cac881a3071606cc0b9816f070e0d6c1648b4b05fe2284b19831b0b4e034c4ec81a1167603ac154931f14ab10d421b91c48343303c9988c111ace2c3452a8ae903422c0a154ce3f055210d42198e4085533ba48438f89204a04ec1544e3f9c7e10d48e053319d9a113c8b9532db12611442268ef2a64f1d4434e86c702de1c9c2fa85fb0e8e4c96b298524a63f36f42278e38a637398c2278f92a62f085c10d9112a62310dc227952aa61f100400c44539cc63e4c7d08453237b3df47318f2d1e3a3d7409991bc9b2b08f46ca428983da145c1f582889fcb07b408e8fe4a617188c11c8709083e1924985887d108622cc988866128c54c2e336865f2b41161e1ec85868b971a0433d86ff0b961734043403f807e0dc28fac157107a484ca1e91f4a5eb1b1423c84ed27c94b861d892fca5b72fac4408bcaa59b1abc2b086d12afd0ae60ab82b889a711e428684d2a59308fc95cc55f0c561842396c23b0e5919ae459934d0cd6523a957c41f0c7628b22f8c6af2f410a26061864925be0a243f585f12a514a96ba08760a53708a413482c8a52b04ec09f81411e694a3e5438a970a162a22946c09d01460a9a654c57b1952584a940c0e9030610dc51d87b10f661e7c98e94ef2aad49e698083eca4e7554cad244b7894203f425b4d7da95209241d7864f1af949c6384945492831a844a08904a4df1934b884d1982f234623eac7d5293949b60ab926b9d0240fc0bf8fa89eff44648c682ef1efd498e0e08204a49b2f4c08e8cc49d1b04649be817702fe3a32921c139027a3c1a91cd039060a468a82bd0751e520bbc82b523582622682916c1c10b4d485693985fb2ca52f4635f86bb0d7a2f42905c407097147c60788086a39303940758dc6a37b0c1c154519b89865574093509f81ca03a46e04e0b809e01441984cc38a0e2eae1ce957d174b4804c1c4ba380a2089c0434ba1837a079a03ac2cf00e92e6e11d9752968b18f431d8637168913ee5d084fb0a022e6a5d0cba30a162e725a9cbab174a13dc5d04b4396a6116c5a14c03843e04f4940834c97e7466c2c74bf1878a2fcc60143c5878a2fc42308bee959341bc32c909694670fac5194ab7956e2afe283850309fa330a55bcab7159213dc55f4ab78a0213ec55b4caf8bfa17d4c6a4839807600e401a8e0a8e0b0b3cbd8957d0b5220043ff8705269a1f8419e8838944b32bc5124f37a186427c1778f3699a700bc01882e6992b3edc0bf8e8e944b32545128cd2a2d33e04177918ea23f141cc1c502182ce32741c04fdb884e10a40194f8d8da61d827c2d4c320393dd635783530dfd3b969818eb29c6b40eca6591a49c3b086c6644e19884e34ea6d0c0650d19367eb4a95aa9b3b01ec1ad4d998b56523a6cbc6b710ce2174a43858f09321b6a6c4cd890401365631e88769b13089411386fe9b0f193412483a903fe52a46bed709013a0aaa6bdc22d04660bf2445c6212b0a222a6bcc2cf138d33f69ed849092870bec0f049198da25322413c0e1104d245607f98b08f471e8cb0746a987c21aac2484403826a0ff467e41ad860a06b4992811e84ab0394b2a41a98b6a185434985571232)) (q (ReplayFast.packedGroup 6 0x5c41c580eb0906123c2aa854f2a4614bc008806104fe049caef8c8d1cab0ba472a4c8d9e863cac78d8f971f2203ac6464f5b86a61d6a13fc0112a46153c2aa9443071605c403084830a5e0ba45fb80ed04fe3d6c3c88d8ba49e429410a8d8a9eb73d0c7958f1b1f2e3d3c2038f15008e05dc01c82152bc509fe190812480c314bc15686af05d20204096835106b205143ad94e30e761cfc93c859f27ae51243d1902f0f261e2413f82151caa01840738d8a9cab1e4472a47a39e863c6c7ad8f8101d61e8a71cc117141a04ec81843ff9bd20ffc71c502f822e283409d902ea20b095c057427f9d623f7482c827f220950f678d8f971baa3d3c7ad8f91026a038c12b83fd1451499e9f692671a32060c7dc542b808a39d2a12ce0301c61e1206ec0dd01c636b2a10cea11cce57d474a541f9c8e256c78247a98f523caa9fad5650a491e168528fd11c06085412b878508f93c4e7848f191e26391c4b187b712b14fb609b9767022d0ffe1ff847ca7cb577c1f683c7878e12529f1d62d02d52cfe0238b3ea7b73d0c78d8f971baa3e447a780e71e2a011c01a83fd094208541945267a12643f468c95c0a47b3e7c7958f1b02423e428d1caf7055e2cb28a7c6f90ec5452e81e817f1e054526022818702fe4b3c205902ca27f061c0bf9038a273061c0bf8f189bcb022c0c3817f1bc942be09d812f1f951e8e0c087a29e2b04c409f8f14a10305fc0c28f109f17102c1ff8f8aa0c339840458dd49cab48f487990eb07fa4e72717c17f030a406a6c5cea701ba4e726b4c9ab0b5e26ea6afc71313e653c40924d538096354a6a7c0dd01c636ca693caf5055e2caa3c8c137022e49643c84d25826e353a67dd8010699281e35795230e064ee2424cdd91bf2101423e47f18d5e1e923edc29d2ae51e9603287630ebe1b1c38184c30e2659223c5d4f1024d0cb60c08e5480231964008411f8e7a5a72008c011023e433c07382b6860305c48cf8e2b086e51e215bcf7b026e0ba43d2411f823e04cc10d8389071600441c182e9056e0c047a196850f361fdc1a686d30ec64402180c21b01ce0c0417f9845275e3632180c0e70266086c180832d275e03f418283072c8a05dc0bf906121023a4414e83b0865b039c099821b1e5605dc0d287b50fe60d343698d8a8603039c099821b06025a1423e87950f6611b40d743019f3615043c5813304362f845e0879105a60c143da832d28d50ade08f813304360e241c5801107060ba4297878b10923d0c9d7968505fe0c1418087930f321e6c86e87890fb61e0c3fb834d056e413c1d88279053a3a9c06e818b2bb90ade17f815102e2380c15b9573273e1fc485242b781c643746af8279053a0adc75389fb29ce59e408e863b083635a45ee484985d2004408f852f0f1604cc10d838907160e0c0738791308a1ec43d987b505fe0c1418087890f2a1fcc08b834d1f020cb479583b104f20a745038e60865b3e040a881711baa0cb4ab9939f1e9e1fc630b869104ae5004573432d84f20a74730826182fe268208fc21b00220ba43f8811f02724ebc08b82ff0f361fdc1a6838b0da61d8c357903d0cf2512c248411f80221fc410d838b07061abc1748d251a4e3c6c7a180e7027a047c7178f5b19f63cac1308f8110920cb4aa98127028e5dfc6c5c7631f4521264248f9a84c304f485782609093212429f944b1f2d21260738be10f22362c54587b3085a055c42484f099f7039c10d82e91f3633ec955411f8d160b6c16a811e9c5f00443f88e2f05f942be3f9817b2c1d38be1c49249276e3d0c09e80e70436362c7a18d8d8a823e6a6c5c99d133230542338cc899f70bfcc22853f2c0a3e5a3f8c52f04360ba43f88139275e045c17f87950f661e443ec8fd08fe314bc10d82e91e363d0c073984505fe1f6633c944b28851ea64ad8e608f4b045c3ca87b3035e15048cf478b8266086c3c593af2d0a0c1c3ca90af0f661e423c5c21b1eb63d0c18398ac868f0c0c9d7430982d60ec404e80a30549047e92b944280230ba40088f7b02e605bc7159077233e038c07f81150f321e0cb2b401185d2047c00882ff02e605bc099821b275e0d1c6ea8f2b1f361fc4071808d263a596a008c11f070600441c5817302de0ba43d2878b2d0a1e6c3fb87990f060e441c4813304364ebc1a6830906021f6457387c30e1e185c34894010e3a63bc4588cfb112a1ea23ecc2e90436047c099838300220e2c0b9816f0f4a1e2cb42879b0fee0d3436986af056a11f41fb87d903de1ea412b912f24420be491283b48fb31a2c33f848105fa499c91083ed0b3d1ea63698173071639140f7c1ef0ec51e2e10d8dd51e563e6c04680e30fb20abc12b8f4f2ae60a74730818b13f61e2c98e87a9015a35bc2768a948fb302349f187d88f4b1e94b4287990f06086c9d78305210238bc8d980e32cad1e967c08f2b02021e9208fc21b00220ba408f82ff275e1abc0328d271e360cbc939411f8436047a3f7cde731de3ee208fc16f02e60e2c08f813905d2045c3cd87f70f321e0c1a686d30fde530c81e47ef8ec606c40948de71f72596481a411fa9863c6a008c2ad1b16004408f8f7b02321abc17482ff05aa0cdc587867f0d9605bc67e944320ee54740c78547269d047e6c5801122723dec174811f231e469c1c183b50e7e468c0b79077233e23cc3f7411f8616) (q (ReplayFast.packedGroup 6 0x3c747ae813d060e1dca6c8c2db28d636440ba824b013a0a9407c8ba2a87b0ba403083090da6423c25e8011098627a4a4e946105b250f2a59d1a128a23e72a1ec52b0586121a184c011211e105c156830928794a3662c8c77189a2fa4c688a9286130b5416d86890d0a0e241c1838b0d5e125448b802b035648dc18493db2d3a51d40ba43098d5a02d42ec8175044e059418441ab8d5e1254344838929664f6c946817528ce02540d5528d813a4a342cb82a0a9671ab405a85cf02ea1934946543d80221abca1e82fca93b1b9c20b8d7b2a1a35242e9548787722bf45f497d3179136463568d911a19245ea7f891705f95216b358448a8eb1f3404d806b1a5151ae3568e3d1b2301bca2485d293d334aca288d90922f245c2e789e923f5245e3268916915f0ee45e89839117e217445786db0d221f0c5e5946917d522be63b8c4d115e3072a33c6810d0a17642eb83d90c9a512404d8d28a8c7246c15788f8a8c3149c51291a528a23e82a2ac5252ffd353e156805f23920d346a7545184360d32a24c64d2ee150f6a7f8494a7fb2bd43e18a5315ce634457949e980de0f6469449178d021054bb88d29077e0f649fe85a680c3004415686af13d2018437b823307160e0c17b93b90eb6245c20b9519029a152c9128d4302ea03e4241847f303d245e357801100c21bdc9dc806507161d6c1c1823313d255942479523082a47ecb69864b0ae650f448b81750366350aa1ec7132e714e96389864b2d3a34b2030c9e9002216a4156838b0712423c20b86f50ec61d6c2a585450e2601940ba943d00c21a2c17e8d7b04ae175c2ba81d93122192cb4e82c480c30e241c582ad0022423c20b86f50ec615144f4854b02ea50f49cf81510eb60e0c03082fd05964e9401fd44915ce2bb456f8afd047a00faa24c2af1ace2c7c599823b007d4e9635793a5092950f6357838b00ca1d6c38983830c9e50f4345867f08fe0bf46bd97390aea1762a1ec38b0eb6193c35780650e260e241c18061092a0bf434082d9274a4f6cb9c848725ee183c9ca53db8ae618ca9d2c6ad07aa4cfe1f696a2a47b15d40ec912f0065476e327871300a206e492480330b8a15d412596a924420ebc1534f059a4e2ba657484691acd0d3609c952d069939267248f1f02fe3c124dbc99f136e2602897c24b274a0a92847c389071600442d49443091e1a2c20a82fd1af615ec92485d304ae1934aef8448a05f11a47cdc45b184d27a600886af13d21bdc119838b05f60bdc9dc875b00ca1c4c5a184172a2254640a698cb0a8a6244366864b244a350c8f5950b01620c6c2c482c50bfa07125a1c71300ca0e241199443091e10548fd96d33122192ca1385730f9a026cb8f82c52bbe5c1a59ed5b516862cf27cbc603256927a6008838b071227a420b86f527721d6c25f8f97045a01842ec85d71a86120424181d9312202c40194f9780221abc17e868b05b60b6424a8f9700fa01ac058933f0bb13e5e357868b092a1c4c03280111a8601bc71e96b50ae61f343278d739ae62bb422d8aee9ae70abc6b98d669c7b0b6c34580b51a19350e2eb9891010d27a603280112886123c341868b1af60bf42d4857b082a078c2e98d430c9a095e9cf89e9234501863579443092a1bd4a7f4011855a00448ed8061159248f432c82e91c8a3e8c07180ff022a1e643c195d704ae0bec89740618cb201823f7c6330f99018691e80610022476c174838b05f650f49ed87ef0a96453a3f7c0eb1f2e40bc3cc87830fde38f423e821505664164c778e0e9c7b101c2338e3d04aa423a3f7c7ef1bce095c7ee4f9781d637547cd8f1b1e9e3e5c21b8047042a095c09a840724e950f6a2186f903dd4f6e24195a4a47b05cc03051cd87f64732206c053081a021a8edc16f00c144160758e5508fa0acc7c8cae915e93956233846d182912d67cd848f1f2e04d4203853d096a12843c2d5df1f210186030922b05d21e1432c854123cd1e1632c922b0f223e8a030c78502ea19648828e550f0a018400886f91fa24ee47a196850f3a20243c98851209e14bc2a290f921fa0e2c0c784cd0eb613c4394845b0a3944160738e550f0a018400886af05d20e2c8a784bb0a8a196429790f329c6499a879d3e52479395603080110df201941c582f70eb61c4c08343238e26049c39c9552820f1abc3ec94cb06420c8c08394fa8f0b018400881712c0a395417482fb0cb21e1272ac6591ca93d6e0c092d09cab05c4030801105d20e2c17d914f0a5e1514b0287910efd28ee6f398e520691dfe0738f9b1e3637547a78f9f086e060c882877f1475362e20585ee8f0b03ac3c28f42991b150c905406185d2018491586591b163e8a030c65900c20044174944309060e2c17d87630da65dfc1ac8125191a40bc3ce883b1b16493c87990f9215e14f425c4c8d81d63d0c78d8f971e9e3c542038c8d008e00e410a93129b171e44646c5410a86476a030c6592886120c24785550a9e548c297956500220ab417480eb00c205d41c5838305f65d6cc0f80f91b16323413f95df1caa50f2646c2e9081a1e449ed427f97ee0894357807b06a20d643ad873b0e7e49e49e1859f27ae5122030c01105f603aca2184830d06123c03285550a9e14bc008838b071205c4030807f0106021420683dd07b6049c31980bf191a1f340148e550e763d6c9344061a886) (ReplayFast.packedGroup 6 0xbf43428917007e105c03285d90bae15cc3269467061100fea21848f0d16120420a94ff1af617642eb82fd0ae61a1cb66943a80230e2421f803f00220dfc37d956506b20d4c119806107160ba4a21848f09061054a9981250b2e4e7ca3189412c0606cc6938469313213ac7208efd1f3a59e4a568e388b2f00fc1bf835300221beca21848306b2049421f848f2a661054ab286e904660184156884713b217144f485970a4a4f023b9cc5b189e307c274877297a32ba423484eb18252ba660a84ed1889165ea6486d30b2d27a60d98941130e116c4c04847891e1054a21848307be174c32694492c0654d415281fb02de31fc05382c48fdb38147a280ab1fa51dce6208a9518b6313c5e58c1f17d6107497494530fda211a21fc389007e00441bf86fb091e0f24030838b0b5210fc9cf86170aaa1dca457ca5f16522c9c597881d164910fe01f801106fe1bec21f956500c24f042aa8524887f0e241c5803f06fe22bc00886fb091e0f242d4843f273e185c3b9c36b2346509c782443f80c200fc1bf88af00221bec3b9848f06a6120c1ac81252aca1ba43698233055a0bec21f89e9082a1a2ca249743010e0b1406680f8887f1bec24782fb06a6120c1ac81252aca1b4c21f89d90b8a27a6a6485978a4628942cb443f882a0f7c21f868727b922be008803f06fe1becab280610a5a15423b9c03f00220dfc37d94428b2f475c7d0903b23be0fec25b437f802200fc119837f0cfe22bc20b95112a320534264848928661dcc1bf88af0912004401f95112866053420b95190cfe08cc15686af05f60d8c2cb8589010e17f4b7082c5016205d404e80f8915f0dfc240867f002200fc119848f082a47ec1c496d3284e22bc0a4943b0b2e4b540d98f0507da47ba457c48f002200fc20a96d30ae6509c1c4823323f653fc1bf80610aaa3c14343c68b2e861ab21bfc03f0d0e0524008823300c20e2c15686af28861254a88951929fe0f7c1bf8173071250ec9cf9463259a342438a8cff1b4606ccbf28d268d0f0044a21803f2a22159c0a695190d0e08cc030838b0d5e0ba424a94ff07be0e241b1939f259a1c546958d631ada368c09b8215022e1e643e081d1055e359c2768b288d0f510c357849506ff004401f951107b254640a6823304af5b341b1403f80c20044847803f0d061a2c33f86870902120c23f848905fa35ec1c4837f097a095c0b988af0552110c2ef48af8da60ab435782e9160601ac07794610c9e476c152923d29e5095e847803f0d160e2400882fd0912120c1c585a9115e518c12b81d9273635ca457d08f06fe130c25e803f0d1600446bd82fd08fe120c20b838300c20e2c15682e915d205d445786d313d12ba60b8816b013a03e4b1648af80d602c407688ae93d3021ca59899f138613ac4cb48af858a06ec0ec81b9054a1934c53437f807e1a2c1c480111af619fc84784170bae0dfc0a5951d0ee706cc0438597a892518a1bfc03f0d160bf40088d7b211e105c2ec81d90aea175c1c486870cfe1a0c1c1806107160ba43569463058a1dcc0ba809b0162165c325808726960dfa3b9c4172c0a5a742cb864b066e0dfa356c6870cfe1a0c3269449058a182e04d8309ad3a05d201fd08f071600442d486af071212541e48309097a00fc9cf8d270c2e0dac8d186ad15d100fe847801106121b9c03084bd0da61abc01f849502de052c0b9838907060ba4581807d00d603bc2fc82d505b2182c9e08653897a4c9429283c11a75182e15683b5054249a4153860f2ca651822fcc2fd293a32a42f9c5f90c1611121b5d3710d2e534a184c6af007e1254847814b071200441c18061071653fc17e82d506d60c242f981b507624bf44a545f3a73e185cc6694870c721a4435983a1281d0c26030838b07120dac9cf86af007e125400894ff05fa0b54340816f211e0e0c2a388f32ffe633431c94870d660c221b5c6af007e125400894ff05fa1a04165816f211e052c0b98389082e12bc1c1838b0b520ab417489170056007c1258773115e06d44a580ef0c9a029c15384191a760e4494693fd0c36194c1e2823b06d620043ff92f12b2e21742f9865f0db522be356967b0bb11dce01f817302de00443578495122e092ca7f82fd05aa1a04847814b0712105c257838300c20e2c2d482ad05d206cc2a38ba311e65ffc1da82a30c6a1934a90948707722f441849323193622ba184c6170d225564a07928f0a26613201fc389211e0e0c030801105d20c24a31803f0da612f426186e713d2527416a87731ae60b6416a82db1a1a38f401581750b3651523b9d8cd07660e848c894511f0500fe030838b07120c2400883830d5e0ba424a94ff05fa0b541bf803f07624bf42e792071e09177e6b38aec807f0ba4030838b07060e2400894ff05fa0b541bf82d905b60b2c9cf908f082e1abc25f812527ca5a8c9fb92071296154c1d880d3007e054498f85df151d1a261578b3286ff4e7cc6683b30742521c8c88f830d22086cb3693ae86130c24030943d2782193c008908f097a130c174838b0da627a4a4e86890dce0e2420b82ad0d5e12546c893db06fe05d4a3a83c126490dfe84780110dce0184327874927820ba436984bd13d2466c2618389082e0e0c357817126aa0dfc14d93e50b4e015c15680f91a9e10ec4db8087041639543b9834d220a40423b9cf7d1e8a)))) (q (q (ReplayFast.packedGroup 6 0x43fc4b991e51f4215049f643d18dea556c17e8d8304d617e2066c03f03561b9c37a80110b8a173406682c10ace105c357806505d2360c8af8f6f0272045c3cc87c1102215d424a916d0d160f441f891728aeb360c2b382e9091215eca85947d2226498c12cd5e9226d033601f85cd0b8a159c0d586e7097a1bd420b83830d5e019400882e9019a1254341868b0902120c23f83f105fa15d438088a10c9e5894910973902ea09ac91e906f218240040bb82588e03289429391a51f42475c8e3813926a50966027805100d60b248af8f6f226e34fc80040cd807e17340d584c3097a1bd41c1806500220ba41ec857307be15ec35182fd0d0a0b6c09280cd0c9e51d40ba969d04b234a2066c57b0d460bf416d81250b8a173416c94c905d2096469485cb016203341da81750b36289429391e53126390c4b9843715310966026806b059217420d5c38b007e1abca21848f2a461c0434584151af60bf42bd986b2492174c01181ab080609622b7d06320ce41747928fa91bd6012410880fd2821100e0d881b3010d06aea21868b05fa123c2bd84151af6174c92486af2a4600fc380838b035609663af864b00c106aea21868b05fa123c2bd986b004610546bd85d324921204b0984832a4655941c181ab0582096404380bb01f2607c0ba4259807e0e0c247952328861a2c17e857b249210546bd85d30356359412c83b72a29096603d803f0d5e0e0c24795232886120434582fd2c2615ec92484151af6174cc35802903560b046b2852f038e0f241c585a900220ecc93c8a03019e11242b78175015209642018861311e245e7b090b312be3afa430d88f20c9096630b836b0cb6096457b456f82e25482201cc0d15d62c842b78bb683571934030d5df0b4d00fe1c4801105d200fc03082c10806052443081ab1ede45fc2ca848f22f254cc0b9813b1d9a388c47ec11711031e643c196808b2b105c26441ab80c2100c119943b029206ac33f8683007e0b040d9838302de165424784151a12350c1db88fc90c308cc0a493b90366152c24784150716350c3ad44038356120c01f82c100c2004417482fb10c2245c201841727c1100e4408233091e100c20a85670bb1100e8608f6f22fe444c8bc8137022e14fc3cc879d0f8220ecaf491370b32274c8b984032001245e430806105f622040d5803f0582004417485552a2212242b390c11ede444c09b81170f321f04408916d2bd20f4489b859922e52186030888110c24ee2440c2332a3247ec247486187161d6c03082330d5e192c4308417319615148f5831b27ca5ada430c38b0eb6192c1c181ab08fe19fc341806104661abc032848f168610540ba85d90ae65ce2343cbc918ee30745f48c4d1666220427682c6835700fc16080610466019400894432a3205341c5836313e64b343ad8d8280c300fc032801105d20e2c16080610d061a2c33f8481090635ec17e94ff091e105c2ec85d70ace15d40ec81ab02de54742cac6af00ca004425f81b30a8e152c93986868357182c3ad915f1ede45b409c81170f3220441e8917300a616540d5460bb122192c0d5c60b0065018601f82c100c201f404081ab036a1abca21838b0ec601f424a94ff05fa0b5416d801105d2495c06985d1a18245fc2a081ce8357018411380810d5e1254a7f82fd05aa0b6c01f82c1070600441748125035617440b783b122be3dbc89b900122ce41bc423c303031a2c3a2e8c1ab0d5e1254a7f82fd05aa0b6c0308081024a14bc03e803f0582004417480d3039d07be6188c6d103a313a0d5c6af092a53fc17e82d505b6018404081250a5e01bc16c8685288600fc1c583830b520194008875b03de151469881ab0b9e15cc1ec83df1a5217440ba969d0c6a0a12143ce1722c63d848598ff301ca4cda142c75b115e0a141a388611862313c1438bea8ba30e2c16a868502e251d4a6b86350ba11ab65a48b4d16a2299c40e8b5e8ba31d6c16088af050a0d1c4308c4f24da2faa1a3c6170d224a22184cf5105063942142cbc917d217441428c6a83571abc24a94ff05fa0b541c183b12a110186357849529fe0bf416c82d519fa00fc1c583830022175c10080610ec60bf416a82c105d206ac1d9915f1ede44dc8b39317068d06ae16a92e080c31abc24a8cfd0bb20f7c1ec85730bae53fc17e82d905aa0b6ca21803f0582004425f812500c20c240d5816f0366151c343cb4b0b2d0c269f293f683570b5416d81250a5e0b0400882e9035605d412b8d29013a073a12bc04d039f3b348608f6f2002036c0bf93ec83571a14032817128ea180c2a996530a590186357849519fa17641ec85730bae0e2c032875b03de350c69693a5016205d201fc03f082e018434584811af617642eb81ab05fa053412b41ab8cfe51243458d7b082e15d40ec86ad058a052c0d54061807e105c13c86af00ca0ba424a94ff00c208ccb6993d9029a159c1c5858b06c627cc96681ff0eb635d40e78d6c80c31abc24a94ff007e004448b82fd0716007c01382d500c2052c0f789d502de495c184807d036a151caef8597a2e63dbc83790012c6e460a184c14b082e06aeb1681b32c510186357849529fe0bf416a838b122e0e0c01f841700c202041138231035648dc184443fa18245fc2a0837f9d9a43047b7895f20dd0c26340868507161abc24a8065225e36449ed4061a9fe) (q (ReplayFast.packedGroup 6 0x1eccc7081e2814708a411782fc80ef510c241803f00220ba403b80a3019a048c86091791ede45fc8c281370a7e045c62c8799274216d43e082fb06c6444c17f95e9226e274c18d900122ce06045874123819a01dc01f80a32886548cab282c1059203d40e781230a4614da0e7c64f30b5048e62c95652bde149c51291e91f4240ec72190ff0b7e16f42f740cd80ee1552051c0772886120cab2803f00220ba4051817507062b84860917922fe14fcc0f812d22f23dbc8c281cf0816045c0a2879d2742570a051c01102e22b84a71843e80ef510c241848f2aca00fc00882e907160e0c9dc875b019a01dc0918175303e0ba4008803f091e510c24193b907161d6c0668077024605d41c186832a465594357806502d6028c2a780f90e764d54b1683dd07b618ca0a7c137022e496437441238a5e05c42a7873f024e577ca718575094e15ec48b85d3020217a408a8b0f0f260bfc182879f06c645541fc915680ef14bc1c1848f0792510c241868b0d06548cab286af00ca0ba416082c901e209e4327854f00fe035c07a81270e7e05d493c973902d65e442fe802901120aac10282ff00ee0bec4308123249e23b413f90af022e1e4c3cc8789029e5084753414f81924e0c0cb89d08247053c09b81170f261e643c4879f1266257c4b180fd0302048c76f84a11db9258e7348e7b12c639d24afc18502fe539c2279012926725bc4998dbb1b5e258c6db4933808a38bc0c284d71c11053e8408e611cb6393472c8e471f1600e40a7486190c24fb478a81a70f621edc3c480c51cc239344b18e5890c3493c476827f161e3f447de8fc9215e1f1e08b89630f3109fe7a18f2f1e7a3c1c79d814f84322cfa066c03f27720e2c3ad83832886120c2409523091e5594008808300f604b457080cd02ea053c17d81450f8e0f842b3816b013a09fc2a74309ae4633ba13fc52f05d209fc39f83091266045c3cc8861128239b40c08ebe928324dc0bf8ff286130c2408b87990f2a21843d986e886133d447a38f611b8e394418481b7041a4c323e3c1752886120ca91848f2aca00fc008842d02d602743e3854e92673ccc8408e508f8f14bc174827f2bbe1c0408b87990f2a1ecc3e38861a49e3a5c6fa909917311f1e07481ae8e033d9c8e48f0d1ca228f47b246e9834e17e607080db1b61078e85c8fc107f242da0a7c03f019a05d4036808307161d6c1c194430906120434586832a46123cab2806505fa053c0f183e10afa0764019969d148a1cf424b812a83c74edc0f1802902d50a167a88f5f1ec20c244c240cd95c24ee41c5875b070600fc0088171019a0d440a2828529ae153c39f84a70bcd17a67b38f8b31f23d922f3c8d715090a16570806d010614bc3ad848f28861a0cab2803f0d5e019400893b7016a153c162873f0e76538c21e9279048e5e4425382848ba73c347e0895f1cd915ee81f8f251f525334b1d4575a17e3db4765895f20d90a165a281ab0509129e98f926a83572a4c2da8a8c819b01eca2184830d161a0c247806505fa053c2a7873f0e7604ac9e89249276e4d6201fc389007d02ae7b790011c4602ac0458ecc807f00fc00880cd0dee08cc1a983590df6123c0d59533094d10ae21588ee894f608ca218483024a123c1748ecd22f23dbc8008e3901fa1e4c3cf816f20de062cafe95df22e50fc65f28bdb11762f72145c6c513dd06ae01f80cd06a60d6437d94430906049437b86d300220ba414582c1007e033417480110da61bdc1ac86fb091e0d4ca218483024a0a2c1e486832aca0e2c37485a90d5e01941c1855510e206ac0ba93c10c9e054427a87492e720e44309857307e2129c632855717961f0c6208beb189e2a5408e8b9b0d8a24cc4f744a7872213d41e4836b15ee2a346238be309d648221f8cc5b06d62b2c5e98c0105a617e2145d17921823dbc8bf813f0a7e38e43ce883b241506ae174803f019a1bdc11986fb2aca0d4c1c18555059203c406b83b507e1033601f80110d5e0ba40d586f5097a1b9c066828b05f21b4c253807d1605129ec11915f1ede4c5c1a6428b819a05bc0b9803f03561b9c26186f500ca00441748d7b3046360c8af8f6f22fe388c837950b027202348b68117087257fc3cc91730f06625c69c40cd807e06ac26186f50da6004417480cd0416089c6bd823105b60b548af90c11ede44dc092813d022e40043cd830730790336066803f03561bd436980110d5e0ba414584950d160bf492484a70582457c7b7913704220d32253c03f0356105c06686af0516125434582fd2492174c373864d07a34f942d3428b8356105c06685d30b1600fc26184bd0dea019400882e909120f4416d82d505b20be4092828b04020b0489b915f21823dbc8899001042253a409e81170f2a1f1a145c03f00221abc03281ab097a130c24483d105aa0b641658685082e03342e986e70dea12bc1c583830b520ba43269449010e15d4bff92fd05163644319962314925212145c39109ea512432683c9051603d414781750b4e05449aa83e3077e184c2cd857b18ca2fac1b688010ffe4d3443a882d0ad6196c330865d0bd2179c253923f198115ee1b5857b0bf22f8c1b6940131a21ffc330865d25ba32f22fccc0117a63314926836d126650022bdcacb1586513453f4575876a15d49a391668aeb035c07883f10a56121a1f8c527144a) (ReplayFast.packedGroup 6 0x400420480470bde135c10f911305f6457a4f7c4bb097e013404380f101ae05d4b02852f0d5e0ba42a2825713de42ec6fa90bd1f8210dc719961f2a8e4f9485b49ef85d234924d7c09d009a0e0c3578065021605ac4d3c47f1ab2137a12bcf691b8e3ccc7b58f0d250212949f28f64829f12fc25d852f05d2269c07c8087009e095c25d84bf01f2021c02796312c5a533425e852f05d215143ad895f029e21c674b90bb1bea42f44388fc0829f27a4027806505d2053cb9089af02d60a1c23f89f3076127a67b48dc71e6639447b589d1886e483a4d3c4bf097a14bc17482c10592035c4af960504c225bc17d8057130a3f4c88090a7025e03f42048b96930b015c09b93ed022e452c3cc87830812135c7088eb32d0244a24b7c52f00ae25bc7e9910121a204bc07e821f08121dda4b7c057006e04dc9f6811730ae25bc8a54261858209e47318f451bae3c74098826092bf09e429785450eb65d04c659307122e24cc47ec97312be5ca4b96972f027223f24b9c0371d32399c7538139008e28344b7c21f081250d24afc95f141a1e4c3c489fb134e38024afcdd91f9a62147e74933806e04dc9f681172e5a1e4c3cc87890192257c0c18db91df624cc77f495f9b5639dc73d8933886e087c204953c8193011489f8de5043e032422f92ce922f149c47dcdc11e0e392c79f8f4110e30664c424527820e149c430d1391c8e1c060c18e5e8a4f14bc0d387b10f661ed43c4931d039e000c00090610a4e14de9a88e528a4f022c06584511ba5073e0628da92cb63972083c13d02623c3a058d4e3016103b60bb85412c7502c6008803f00ce041c05892c102e210fa058d2c100ca0e2c9dc8171229e1d7c26184c101da149c0588123839e048c299c5410a7645ea0e7c4b9151502c626184c101da05c435780650a4e1c4c372873f094e14dc299806b0162073c34586530929073e03b94cd0d5e019417482fd0d1a542c16281b92262073c374cfc1248a11f20e7d4cd039d14ce46d80868a4f1c4c26084c30d5e013ca7883231abe021c09284810162545435181b90065041e9608067002214bc25d84bf01da149c083817106fd041e25e84bf06c60b5417f84bb01da14bc96080650a8a0e2c0b8875b0e521c4c1ac8107097215ec3d085d28a4f019c25d84bf01da12f429792c10d5e019400882e9071605c41bf84b78a8a12dc3ad40ed809a03b404344b78e5214bca668309096e0d6425c857b27da3a5c85d878f244d12e668c926a86b30d6479244b7a99a129c2bd85d3122e04041ac95e1161e0c1485843599ed239443c78f6a86131c4c094812706461b3c93042f39e8a15047ce427f8b5e337212ccc850b6a56320e7c0cd128215047634123a17614cc85e40cd826e0bcc0d240779ed215047994067807e004435782e92aca510ca91848300ee1b4c38186fd2efe0d5c1ac812507160e0c17d84b70ebe12e40ba981f05d2004401f9443090601dc36995230d5e1c0c37e977f06ae0d64092838305f612dc1c5875f097205d419e8683091e559403280cd04fe218412c812307ba0f6c0a786332e721cf40e7805f00cd09fe85c8e971bea3ccc7e090bf2476102c06c847c84b3048c0a7816b2c5a035c033873f0611048e7b68f671b8e3c347a38f15081600d40708047096903361748011007e510c24180770da6548c35787030dfa5dfc1ab8359024a0bec25b838b0ebe12e416082c904f201fc06b80cd024609fc85781170f321e0c12c87830a7a11a46ff96791d4509fe09b81170f261e242a1854108c23bd4a738e3a8247048c79f853d1e79048e2a185411f290336a2184832a461abc38183592efe0494369848f2aca0ba4066827f006e193c357870306b25dfc09286d305d204dc9f681170f321e543d985252fee0a3caef852702fe060c7778ef702463bfa293c963227e25648a482131fd50336a2184832a461abc38183592efe049436980cd249e23b47838f2f1e863cf402381350969033632794430906548c357870306b25dfc09286d3091e0f249fa97f7051e577c2d280cd2272396472d8b0d1cbd12e619e848f02e221c429384b90dd200dc38080471c6628343cc8861249e3a5c85f923b01be4b3a430c5430a8245d2380cff90a7a3fea374c8fb1e6512e62ba84b90a6e1cfc374924f21723f0481f87b9244d1ba618485e981d24fb229bc4a7151512e678680471c6612e225bd56528e6603a091c40b096d019e09b81231282045c02c80671d963aac26b87988a4f013407694d707b6021a25ccf671e8e102ca668039096b086498943f99b56596c73b432da1020cb4723427fa49e42bc08b87990f3a1e0c41d84b904b343bc75096811bf9033678a81a70f661ed498e9329019a3e2c25c8f951b9e5a0472d40cd8f6a4ca425a8f1a80ef510c345803f00220ba403b838b014603343b190c122f23dbc8bf9185026e14fc08b8c590f324e842da87c105f6089412c9112819b1554a21807707060e2c2419565007e00443ad80cd02ea607c008803f00ee510c345838b0eb60334051820b0102120c24782e9024e153c297873f2bbe073c0f1cf691b8e10dc38041cf8246493c74b8fc101be11f2091c14f12823b2c7628db11b1639b2066d4e328861a2c0b8852f01460204241848f05d215d4093854f0a5e1cfc25395df0af6174c71981010bd204543c987950f3e))) (q (ReplayFast.packedGroup 6 0x8bca66825711f604dc9f6811715861e543d989588193019c0008545003600fc00880c9213e27a448b82790581032603380010a8a0034105803f00220ba406494cd13de23ea064c01b00ce00042a2838302ea0034037803f05d20b0405182790d020b6c4d3816b01120324020c0e903a900061c5800d0416019c01f801105d24ee43af914f0da60004a66828f11f6250439f89ee80031abc00d838b0ebe019c9dc86e50da6453c0068085007e0b0411482230146193c351868b092a577c020873f055654d4066909f0001033601b801b001a082c01f82e9096e10fc09b80e9019a045c3cc834d056e1e0c6a985371da110fe21f84f188d2118454c44b7896e03a469244b7951610fe0ea89730f8a065c869847c83ab039406f8dac808309e435780650e26006c0ba810b07060034037803f05d2269c0b5804101120324074846f15160394b94401ba9c6006a091d0bb207e42f4062c4cd09e102c61c5806f0d5e4ee48a7936b0dca0bf434681d50589006e006817100ce02c400d8011087e0e2c04086af00ca0ba406284bd096e0d3c3ec40c587160204357806527721d7c9b594f11abe0494191868b0d4608844aa401b802202c400d82e90ba1006e058800d02e20e2c1058067007e004417494cd003614bc25e85450eb612e4394835927da23ea00dc01101625334006817107060e2c054820b00ce00fc3af914f018a3db47928f331ca201dc786865502ee041caf9895b14fa006c52c40c5a99a0ba447d81230e7e129c06640b1801a019c05182db05aa495c006808500ce0204357807d00de028c34080b104ba088c71e803f04521a2c24a96b50b0617d42d081710ace0f24117820b05d2132429795df018a3d14074931b2379031601b878d026e045c3c987990f1217a406287bf82fe05dc4cd925e8f1b1e343d4d0511d52062c7e9478d8f7e1e348288ea92c1a43b2062cfbb1cfa338481540b1801a088c03e806f014638f405f8099058200fc11486af010a1a2c24a96b50b0617d4155808905aa0b6c13c822f02e20e2c105808105d2049406293b90ebe1b4c394873f0f5202c2438cd170bcd1ea62f3834d2e5902c60a782f312c602c2062c03f001a020411780a305b60b54092868b04521abc03e8085092a01bc71e96b50ace02fc044802b058209e411181710716082c03382e90a5e12f42a283ed0eb61ca43d488711a2e1efc3c680c5110311ac2328a98818b03144b947bf8f2e1efcb428e3e90e303a409b81170f321f0401b926727da354c68c90552bd2417a3d4c52f029e02c4179ce4b1e7e3d043c78f1e8163041ca0f87a9008e03a420480b0829f346472440b1834e1ec43db878909ae0314726400d80ce00fc00880b102ea053c00682f32c0a5bdc3f8cf6f05d2430480080e9147a2832179c04d071605d401f801105d24ee48a7875f0da6130c2609605010e035c078828f05e642fc7e0925111d90bce1748011007e1b4c26084c3009a021c06b80f1051e00dc3728137022e1e643cd87f701e21abc032871302ea042c04e804d070600fc00882e902d64f9423f88a32f2217c44f98d2924c6161c898899b22e233ec8aa428f9eda3ccc03b8c031ebd00360a780b10706019c01f801105d200343f888810ba20ba416082c901ae0a3c438828f04f20ba417982e9026e045c3cc803700ae452c20484d7259e087cc2b82fb130a150489442f3826e045c3c9878927da15042308e4129ce3bf2147cf45051e1abc03282f3065a0ed436393c10dfe0bdc451852485e709e41798e631bae48d478e488185d21744b1482c890e338147e990fb1d52220450647f1816205d4b028066851f1b2c7ba400d829e02c41c1838b02ea019c01f801105d24ee48a7875f0fe20a3ca66800d13d227bc438400d8982130c07c808700a244c4a6686e50da60ba439f800d24a60a144a088fba17e3f04476c40908f90a3e01f80b102ea0e2c0a78067229e4ee435780650ebe1c4c372810b0fe213041c182e905820b2413c864f00d6035c00697412fee0a3c02089a702d60224064c8fd006e04dc49981170f261e643c48861018a0324b9648618a76150477d404191f621840208e471cba394c7278541060e29d2020c107008223b44b1c53b0a823e62476c9a114ea37241838dc4808336fc78b89d11e31003613c86af05d21cfc0008037001a25cc02280410f8a04bc50681970f32430c86e90d331e51f1602280371bb23f447e68fc32d0204e45a940418f8a28343c9878913f601049f28dfa8f8b011401b8dd91fa23f0c4fd813926a21e32006c2e9026e045c3c987990f8a1e0c066853711da494c35780650e26042c044800d02d611fc45185f127ca258cbc8818124c63b3cc6e8eb491db0fe40c08ee12cb636d229bc18502fe405cb408de0800300040e7c8ed1b823c1c79a8e4b1e863cfcb408409008e04cc10f8da6800309e4083832d0002073c2a08e5c839f11a42a0846129ca3742065c5411e2d00060d387b10f661ed43c4931d039e000c000906127ca14dc0d387b10f122684065844f1b9927be09b81170f2a1ecc0668ac313de2562561c17f03063b224acce6d12b23ff24f7cffb0a6a3ff24a0c0cd12823af4765821f0699053e0588383071605d4033803f002212ec25f814f009a581404380d701e227bc7b790c114ff0ba409b8117147b1e6409b91851c46) (q (ReplayFast.packedGroup 6 0x5fc8004683a18205dc800465582fe1e82329ce6d1586060439f8ebe8c6711a423089ce8bf313c454545f1947e3b9c86f817f2039112620a8a49089117a640583d2807f00fc72445d188fa15bc2d9c0451ccd15be01b95d48a6f4a5451a44b79f66060483d403d831a00f221fcf33215242fc10988fa881711bc074827f217d096612c827f84fe31621eec139026e04bc7e14349a1564d6a17ec4a70e7e12e214ac13300310a462df85b90b66338a045cea91c0a022c3f641e3809a47c20eed62d017d006e7b68dc71ebe006c7b141d5806e102423e98df1fc10456028808681470a3c85a924521623ccc9288df502720062033ce03043e37da01fc03f02f205dc723403f9e0e062c725401b827a087c20280188023491479a8f071b823d0c79c8133087d003698f9333030a060473240018712000400d803f0d5e019400880670146510ca918683022a0034939968d05d23dbc2f487990f06388c0f18ac8822b028ca21868b0d06548c24780670002006c077804d007e1abc0328011022a06c42a49273001a077404383f707ba14bc174816f03aa102c07285e90f321e0c17e82fb052a5954148843700b2018c8be84d722190bf617485e90f321e0c17e924922620d242b741dd8d5e0194a2186832a4649cc29784810d16123c01f801105d2082c0b781d5081617a43cc878303ba08ac072829506930a44b2a4295a0a641b47d495f520cd0a4614884371ff5077617485e90f321e0c04282fd044207742b783e101ca59ba08ac0a30002006c077803f2446281a051c0670002004400680a30a96388c008803f00ce3dbc00082e902de2b2407f81150f321e0c0f1429188ce11f212ec3070691078eb2c917e814700040a593570035019e000801b01de00fc35782e905822b84164829305220a54105800d0452028c117838b02de1a0434582d504ba1684a2184952986022497c94c90a96151c0f180e5096a019c78e8f7d1f3a3e0c7c98fa11e5a04cc0c687aa80cf11f481e90112056019c7ef44b588120fec8ec4357831e1eaa0f1cdd71c5a38c47098de9108e37ba058c409043e11f200dc00106ae608c006803f0d5e019400882e902de02c429781b10366006ca21848f2a461a0c206927303c617a43cc878303aa12d474096591d8d12d606c85d083ab14bc71185490a6d02c6000800d06ae608c05894430d06548c0b7803f0d5e019400882e924e6075401a84b72772281c36982fb2446035c2f88f671e1a3db47b48f47080e04d4023853d096917c62f487990ba21e0c74096571d8d17a6b42811702763fe22e8c08b0f321e0c05687930f125a0422d8ffb2c1641a20eac03f0022388471181d5140e086417d8e068163052c0b7838b007e004435782e9036a01fc03580d70b0e02c425b8261a29e1e92058c38b007e004417484b727720ba48a7875f26d602c42448b3b04c239447658e6d1d7a3b04204812f087f087c00c4261806a0114b3c87810f2e10fc7868f6d1ebe04cc9a840b18dca1abc03282e91a1617c40588e511d9639b475e8eab087e102419c879881631abc24a87290dca02c4329835881630b64357806513e6125437282e9087e09848988653016109861308204816302c41ff819303163ff22c3c14b036a3884711914f0f4a487c10f81d488173d9c7928f0d1eda102c7b545379bd6388470d8e1f1bba102e20587b8887f5a1408b81391fe10ffe3c987990f121e0cb25845b2cf10d5e105800d000200fc357806500220ba41c5838302de0ffca21848f2a461a0c3458481014610fc93981d506ae14dc25bcac91ede03fc08a87990f0612da29bc20b0146075404286af05d215243ad872906b202c407f81150f321e0c12a842d07c207742c182fd0bea17f4112834f31da1d3a1abc6af06ae1c0a0eac1d51b8d10fea21868b0146082c01f8011087e2b247b78e2300ae45e407f9410887f4ee41ab8a0687ff00040b7800d007e0044174843f0a96151c1ff8536896f3b34229d68122fd0ffe10586af00ca0ba41608229045e088c05182790d0a1a043459273092a577c1ff8e631bae036422943ff87fe12dc07f81150f261e242c38e7d1de658dc780458793f6539c0c9989287ff36f472280df07fd14de5648f6f1d9a388c8bf80ff27765a0225bd05b20f2422c84b80e500cd10fe040807d036a0002130d3e52f2107566d88e211bba037c47640b19d0241b47d48deb01b223b2033c1390f8d006e2a58547097634e4043804f0b2d00360b98001807e003400d838b000205d404e825d00ce58141058085002202c4147826103aa3dba130c28f097a14bc0ba960507161abc17485450eb6095c130873911f64fb4b908287056f06240c08ffc851f03a40728df484c31c4c4d740b1807e003400d838b000205d404e825d00ce581400887f10716097403786af00ca1d7c8a7936b01621a2c16d82d505b20be46868d29092a08d42c383c1077e18ccbc882090c9e505212ec06f0d5e0194160822901461a1434582db1a1a34a424a8587078218ccb0040018036019c00080cdac0a05d2064c5f91d2e03646fa400180360034033803f00220004064852f019a09847b740cd8082082c17480cd03ab29fc47d40cd808208bc4b740c9810201f403780850d5e0ba42e880a30d020974264400180360034105808500ce00fc00886af05d2000429785450192) (ReplayFast.packedGroup 6 0x401e81ad050a03a41ee83ff0cb2403c8c9804701fa10043bb820b042a44c4ae49116807b129c074813d007a01dc10d86591f0e3c6c01d8401008e3634664407780ee3db201ec13d01d2000424a868b090211fc0b8803d04e256ec1c7913107da529c0ea865931324e7c69384eb08d2470c4ed91d283ab0754836917d22e246748b541d581d210240ea847d0f2a58647d444a7894e15d679986591e85129e24a8481248a49441ee83ed051a03ac2358fc1216a42dc07e9544851b4e7432c88fa81db019c3a886e50df2130425e86f50d421b4c38980652a1603b40d680e9050a0f741ff8659201e0a348cf43ff81d23fc48ac80fd0a824cdcaf0934f03021cfc8a842859ebe19647bd41ada162196486740ed81da06f414281ac80ef04f407486590812087c03b899d13323322146c5411a990a160de80650e2600040b882712b76079c1c781e122624edc2be82dd06ea01f4a6b82a10f9a1cec6b98285051a0ce62998574851b03a432c8409094e14cc23e85d30af506b6000925104e256ec0f3828d276e535c42440ed82e200f6000803d01d206b419c8f4f224e3f74076905886731964204821f1e8e11f47ea41ad842e0ce40d683ff1e3506b609e80e90fb23cac6c68177020243cc5c281ad0e7e45a23ecc21707fd0ce610b813d01d2196420483391ff63c347d4854105de24f46894339842e11f43ec8217027a11f419c80772cd100f6928803d21361964852403d807a19641ff8f42807b3ccc81f8fc12d4a23ec3c9879d08de11ac3cf8809007a048c39f90b29093533421f86592739211e1d7833090272e242d58b8687ff0bbc1a6433f8e26588c1f081170c2200c41118a44822f1c4cb1183e10c22334c39e8330815f02bc3f8406380c6085c10f833f1c1e3ac47ee811702fe0ffa3e2c04b00923f9a3c2c049008a39aa008d245273a00441ee884908fa00647e345e9842e087c85240698bd21e1403445b3808e16ca2f4d245219637dc86788ed213a431421b87810ad217a23c2c44302663f346ec8fd11f7a3f1c21b8569182d01a641c8041248a01a43ba88130f021f1448588470f0a00646f8490b9bfe006487047858f0a211e6fc96811d391e162b4843307a5031e0288223010d019e3a884c30df2130425e86f50d421b4c000806703c6082c1148223018e211c3c280af02ea34bc49f810701d2242c0658f091e1600e40248cc8921703a40238955008e34bc0748039121615047ad8f7e927f0cc4083893f1eee3c3c7a98f710a820c2c5b4493f81d22504023893f12ab3d346e18541006a33224a0c0cb1e163c441818b68927f0ce43fa95ed04ba3d523c2c40108120fec3c28f86921700e466448479e0e3cd47a18f2f1e6204cc01c8307036e24fc84f80112bee577c79d40c783c6088c114820b00020f7406380e9108e02bc0ba8d2f121611b4200840907f6250489095df224525061779169201e0604b1d490b81d211f44a082ef12163f624a0c0e9006e403c6ef8fe32016637c21b800a908f03a401b81e30446082c07881170f32211c236854108fa15bc0248fe8818f0a3449f80c71282039423e8fc305de3ef24a0d4b71be1031e1ee8037022e1e6c3ca87f71282039406349419bb237dc12e8df2927f0004057428da48a10241fd95df21d5031e23e939d31be3efa057c0650e2605c413682c129ae0e3c327828d294e10f4688406780ca1d4437286f90dea1c4c0008067015e031c0ba88fd039e041c22f8787127e00e432a8e5d1c8e36a421b8047003249d472b82532a160de41c74655808a1dd43da87810caa3c5cb408dbe8f0f1e1c7bd82191e911e1e10b821f1e9d117e233840908be398478d87871ba924fe7a68e4d1b86011401a8da72d0119560bf81a708d21504b3c8dd0839f02bc0e740c780021fc2057c0df01d2392a033c7510df21bd400083dd00ce02bc0ba8041016223f402cc05908da102422f865505de38ac80780c71dad19567078eb11fba031e0bf80c680b324d402c833f0caa403c10c8fd68cab5a143cc86551dae135c75646558f2a1ecc0bf81a707fe1504713433f842e087c19f8fdd0caa3ac249ac03708fa0d24177900b1cde377cb4080451b4d23f6114826903c20b041c795bb048e193c1bb82aa869311f401b8ddb1cd23f6421b804500161dc2058c04106925a143cc87830f8a02c4476d0cb1bee5a0474c47c5a1f23a9cb408e02869301043e28e66815f1d443f840678df20f74032875109861b9426084bd0dea1b4c3898001022e1e643c1834902ea01040338d2508d211b42a088ed015e0e3c1bc950b08862df2057c25304d202bc70682171c4d202e76781811cdd174639f83772d7a0e3c10b821f04d244fc758406780820f7408b87990f0625cc40585d111fa11a4b3c806691fb00045c2480b88ce1024b3c8e0286930f7408b8799006e000407a880b0692211c234846d0a8223b41058087258202f449a48ed806e4b3c23e80451ced211e156893f127a2ea45ce80870c2e082c11192cf13365d2c2048ba70c6e1b045f9434987ba000408a85d108da2e1208ac20b022a0d22405c05f069a58423f8c26d05824b041c7864f044609241d682aa8fdb03bc65347d99e663c940bb8f0c8f731ee483281971f511f1e766906f031640023dcc19103163fca3d5cdb11bba062c6f5478da94241ba342d0c11d9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x538c68b40b398b22ae435b8c5913ca2b2a02fc067087d00f602f8545016600f40b885e705fa538c0ea43c19f5205f47fe42fd82ee06040c1907e81670064244848b007a017c2a282fd097e14bc032871300021cf439c80b30d1909d622d898682430c541ae40b3816602e4129806508261c4c136817104e209d4133838508d618445d18d432cc60f04b11806f0416171c0078d350ace532409083b104f2174c32985708edf40340be8faa8ca7039c65045d382ee060c82b906b0f223ca2090c00f024215c407381a70f661e543de85d31e165ab478445d3ac324fb47d582ef1f4d15c67d48ff11e1a3f544bf8fe08243174c07381a70f661e543de96850ca604842b896ad1e4104867918f5902423d5a329cf271ef204847b945d38af63c947b58f6501d204822bdc0fd01d2578217ec75329ae00040b887f1071e179c95b8d7305f901e6a6680788877019421d44a79a624bdcab881c10bf6286cb7e41d5a63e4ccc0c28e6483a3196473d41178ca62b0c0c38ffc80f314cc1ac857b01fe578201ec48b0826122400c8001007a017c25f854503aa094c05c84a729fe598c6a18ba3022a01e4a8485cf2992159c08b817101d6074208bcfc31e0e3f147de8fbf06060bbc9d740798172104c25f8ba300ca122c24487130e7a1ce434682530a8a0194209871302e209d41338385022e18442b385c700f203ac0e88fc31e0e3ef47e48fbf24860bbc1fd8a2883a342b40e88f351e763cbc7988f411e3e04cc1fd84a500720c1c08093ca83a311f4b4283fb0f32431c85087c105de0742253c019007a017c25f80010ba60d9410584a68ba700642448413091600f402f84bf0a8a075405c8115007a129e07595df00cd11ae032827104ea099c2c196230c2107563a980650002129c23581d5129610eca8444a786ba1b3ca48838e88d703ac156925108d65424a64806688d70194000843b8ea606dc1c741d5a9ae02fc04b8870836f1c4c39c83750d19048e39a950a823f085410d909c80bf006402f8763071a58a40328713017e00ac01480270e4a182ca70405f80321d8c245841309120004b14838d2a825ad402f872524fe579c4a140678cb21fca02fc0650e2602fc92e96b5004e02641c3872524fe1844add87350e7a0cc4b17868c807b104c00c800100ce082c01e84bf06ca045405c80f500be42c4a7f8217213504561058d43022900f62458413091200f204ac0b9010d00f610580650e261d8c01e838d00be53fc2ec91fb21360f642b998910c96489410b809b0f9a34d43b790b080bf017c85f843f2b7648ea033c48b003200040338095097e1d4c0578f331f8223ecb42847d29fe58d43cc83fb213642c43e090b705de2924a6485670b3257a485441078462350a04ac067082600643b18719007a3ccc85d8fc12d0a11f423684670f3a2024279403d8ec60e3407a91950079019e20980190002035c03394ff020e12fc6a18ba32c6a08c485490b11e663f04a66909b060e06dcb42809521aa1e4a083c763071a535c8ca94cc80cf122c033852f0a8a1d4c0838f331f825a14235879d101205c40914107800202ba033c4130032035c3b1803d071a174a01ec76304d60e3493f96b4803300f408f84430031003e09b81068013002421d800e8033000435086f50df2019c08f81d5094e00f4075801911d9129e10e82150436129c88b40198df212f437a86d31caa0062485c03107d90066485894112aa00644acc659201d006609e801892ab19646f34941826200ec00c89410cb238aa485c90b12aa19648114955806a250432c9192928304c402392d11992499408e893f88d23042485cde308fa372a476c11f0dea491437a86f9007a047c0ea80eb00ce23b4485893d0cb23f4249ed251003204cc0d6400f80761dd43c084392c56003c9f9490b8cb2380a476c65921c91ba65748c5a852b37d485a8fc1248a0a5221dc7812a750d2e1bb838e83ab047c01e80670df21bd43508001051e07547af91531fe245741ee9685080a011c3cc847d09ae129c88341d580ce00f4147811f0df21bd43508001069610ec09e801b83aa006c23e83011bb910ee3748f328697129c076430188fa00647fa411f807a019c3a886e50df2130425e86f50d421c4c000806502ea542c1bc810b071e094c08f834b08760a160d68659050a403cc10830088771d44000817506f20e3c10d80650da61c4c00080eb0cb223b41ec8d470c56075cb17860b05fe532421d48ed8cb203ac10d83e11492334cbc882ff08771fcc72a843b250e012c02390288fe74e741fd90ea823f019438993b707aa18c43f981bd2c5e496c9c38331023e00ca3f9c6312a6a09da1a5c6a10dea1be43728067007a05d438980652a160de43a88001071e23b408583ff06964edca9a8631282e09dc0de938718fd0ffe1ff8284869703a43a886e50e260194a858379071e1a8408586f9098212f437a86d3027a395448581bd2c5e099413982ff127a1ed43f9834b041644c4a818a4500a20f64b4e8032927b03a438981af0a661cec9aa490b8da603b46a383e11492334cbc882ff0876499402580471fed23b66fa92511e66212607288fa8acb2e840f385650d191f665c2846916f9174ea6b94cc894f082cae4913083ab1004204916a81db085c10f911080ef1004664403d81da019c3a886f9098212f437a86a10da6) (ReplayFast.packedGroup 6 0x24f22c4c53b0a82478a2c1c4a70d4e1ce439e8061007a1c4c03281750e4a042cb4e85831a0612522c1c17500ca1c4cb4e810b0912104c0b5830daae2137a030c0610d560c342afc5891a025a1a186c03d0d0e05d43a980612a12481c355855f00321c4c24483d92992160c1c292bf02c60dec1bc868d0e6a0c349ed9762861b12fc90387c3020e179c15b830d0312060432c9038861b49442ba80670baa02c215bc2b7050d041e18681068f870b0497182792e12010448b822312be0f7402c80b08b071d4ca8492070d5600041c7862b2df6160cb7f82770b520cc4307823f25ee22bc118c23108b62eec6188b7f12722f6a343c0612a12006425394e124fd129e00c8762861b0c34073865908df46dc7c091b3266e406a186c65921b90a1e9288575109237d2083c28722c10186083806084632c8c60f8bb917b224e45be41078ea612ec25f87390e7a0e44355855f007a0064389800102ea05441bb810b071e50c431583d92a16160cb4e81071a6a01bcc4891fa820f1aac000838f0c56160c2d482cb2862094c90382e70046090413b82ad2df6041c11882bd094e11bc31e8687068e2f2c3e1830d25b51a1e61f8c4d08f21a1a237cb3516662c7c30b86912801018639c86ab0abe00f400c8713000201843b183870c4e1624a858175064a0704bf040618d56006403098710b11018639c873d00321d8c93f846f010201848fd446f803211ba3dfc46108d2303a186c30d0ffd1e1675387851fa1158e2b18ad10b5e2b3a3dec40f09911e160cb90dc8bd30fec48045b18b6e16f42d88ce28ba711e49a14569a03e40d42b48fd88ae32ac453d8aad14da295c2da89dc85e72a7c1798ac0801b00343de45638b6a2b5225cc67b1a2110fe016816a85e713b456642b189d213bc56341d583aa2a7c5378a7d14c62b3430c96ba83ab11a42a08a6114f229ac4f08aa8829f17f4c2741158b9e17a414890ce81671b3c49740778ac64d9201ec01900ee00f42a287630d4e026e24a847f0a4901de0b88076812f16d4ae3407780ee053400c80012b96598c04d94e325ae025c05e80b30bce346425c8659227e3a42059c00129c605341b2820b2b9a572c5fb96632e960fcc2b840978032000403b95cb012e026e0a687530991025e00c800100ee0d74a4b838e80ef05c4a71807680f30ad41588ade80ef01dc05e803d003212bc000809b012e14bc3a987f101d21ca4000838f256e01e4b968d190972053c3e0821b0802585a03cc0790cae1964549939f0d221c74458885d0fdd025e07480bd012e421cb968d190972053c3e0821b0802585c23e853b1f6d026e03b80bb007a006439480010b6602cc200809b097e12ec3a981150fe2533417983dd0ba5026e05984011a2e16cc05e82f307ba025ca6687910ba60acc5294097a5822b8404284c880ef538c00c807700fe12ec3b1838d017e025c43880970e260194392809b0e7a075203bc17100ed02beadd950f24b5026621f857480ef02bc25f852f013200f43e280b910e253342f3972d1a3212e409e821b035e1edc3df8ba30f8201dc02387848f833a1c0bf8fae8f7f1f043df47f3830e39923f7c6db0d6e2a1a3e2c0af01321d4c2f384b900020e3c95b8d728f8319644148e908f7f19648424791a07e3a5c85d878f2179174e3bb847d01fe3e9221fd24524a20a32057c171015d10ee2eb85cf045a5e32057c43b03aa00643b187130e7a0e3403280ae8877345c2fc40afac521c943e64099815e09b404c41d583aa179a04cd2c105825cd4111864f01320aaa057c03d003209b4057429b81d21024664429781d2069c3da87b70eea266c4804077807603a403b426b808e1f12090caa715462a845108a9a8167438c74e90e10f1e4112057c73d01ea09ac38992c115c208c4b5784c90ea601943f7403da9c600f405787370a8a00640b8873f087e00341ef87130792019424584890d1a0f5405a8413095e13240368d3515262a1c5468a730d8a2792057c03d07aa02d405d848b0826122400c8001015e05343c880650e261ce4090868c815f00f421f848b0912006400080b30876538c3a980af02e20752057c3df017a0f24394800102e202bc1c78079256e2a4c9cf91a30c2e16d41b541c3aa12193cba093d6816710fc01e83d5016a02f41ef848b082612241e48019095e1d8c0b8838708de02040368ae10bb2070ca7180b303ab0bf40ea40b39f1202ca0e1c00f0792019438987290e7a1ce421e868d03860944019829b052e03ecaef91312e96174c68c84b9029e039c01b81110f321efc7d88d531f71174e00780790166039c2e981ab1b19174e43080450ba511be20984c8887f1c4c032848b091210fc39b868d007a1cec21e81c30e7e15141ea80b5017602f41ef8413003200043b18171070e0944237814d0f2111be39f846f29c61ef667b931f1cfe065c7d2446f8e26019424584890e6e1a340e18545082612bc264808100da04b4b0d85d9006603ec237440b81d6102a237c57524a20f2405987bd2bbe0a64237805e8f7b53342d985d388da1dda21fc03d07aa02d405d848b0826122400c8001087e12fc21d85d30f230d741b28bf70d9e0cec0378d348ba700f41ef801900021224245843f087654242e794c90ea612fc05d8413022a538c2b8c729000205c43f882f3299a019c47d443b817a10ea21fd1c102e2)) (q (ReplayFast.packedGroup 6 0x6ec15193e6822f006403384130992020401e800329fe00040089509299205d407886cf24420f7c0e1913100be0a540838763070e0f1459e853b07262f0202fc29500bd03c62be950900ca122c389874f2a16042c32781bd06f220541734067807a05d4032848b08261224001871300021cf439c81b72a16019c5d0830d04e65ce2033c003003253fc000803d002205d4032848b0e261ce40858489036e542cb17832522621f140de82cb0e7a054420983d90afa5a74b9c803309be01bc026806d12da236c20c940d099202c4129852f001e045c32986572daa26aa008c0650e264a6c134822901e256ec0f082c1281a091c327950b0e720aaa001c019000615140338010850f012ca15428587ba3c1c0998f3484af095c0bd81771fe5095e83281811f51074610d847c839f14949cc965280b30d24147962927861f6402c83f88137105c2ec96a301021ef2008c03d0006151400c873f0e6e1cec3b18725070e0044353809a812f025c62f8c628137000c2a2809a80230e34353871300021224209806502ea1a3408584c9010204b457095df00221764a7083d9245a182a008c6a70e26577c93f9791050e0a3c03281510022072ebc397388023019434682cb07c2588c12c83c500ee18444978331046e07ac14c8371100221a40088d8d08c211a402c8b9280233164bb48c548007000400c80032cc60534ae595cd17ee5d2c1b2820b007a00441ae974125ae110c0ba93e7022a01041f985e7022e17a432c877f227e11f40e84115852a4914146857480cf0004030c14d2b961322008c14d0e261224209848b00ca6324ae683650d9e58cc037874f292217d430284c910ae0452001c03d00ce000c00c80610396542400881cf051e173c29784b91a02119c19a874f041644c43278206839f173c14340118006018400c81cb2a12173c0338753097614bc01e8729091653240ba81cf06ce058c00841cf894e173c143800f051e06bc3d98795263a1edc3da8001071e094c12b804b1336073c3c396851475095e143828f001e06bc0ba8257050a19643bf98e92245095e143828f001e06bc12b83ff31d2442a008c287051e003c0d787b1100e041c00880d504f20e9c091c46f0cb20ada031c0652c46502a008c56f050d000e091800308be001e1c282c08007006401e806100ce072c0918011067e094ca8485cf0a5e3404007874f0c9e4ab40208003065a5cb40318439000d0cfe0008067022b1d4c1c74011807a048c0308019039654242e7811500220cfc22f94f700d1117e6809470867f0e1495b82c083c703c40f182bb01a5004609181cb2a12019c3a984bb097e018401e8019000205d4008838f013a03c40f182bb019d048e0308019039654242e780670a5e00f40ba833f001e048c1c28163058209e497180410a4e01644994123867e018403384bb007a05d40e59509299200643a984bf00020e3c137826302465484be891eb25c6010400784a70b9e14bc2c4921d04d610e466484d70f0d10e600785cf09ae117a19fc03d02ea072ca8480610032173c21c8163067d10e600c81cb2a12018403384bb007a173c3a98001071e09bc13181232fa20cfe97180b0824701943899623067e048c3084349826204f44ac8ff0801310e400440698b6601a20e5c73900ce1d4c25d8061007a0064000817506ee0e3c0e583490b0617642e796a30b2601f4aef84b9066e4f0c91783b08b070a3c0ba84bb097e14bc2c18467041644c4028808701f216c604e829d01a9119e007801b0cb21dfc0d796170f66002e233800a8b0705d41bb80650e261224245830d0216607c2b7c00f0ade27a432c877e8adf0a3c26bc0591a490a3e073828e869305d425d8349050e176403e93c2852b03ac1474287850e196414a4349897602c42e796a30b2648bcaef84b9066e0ec20e5c0670ea6000401e817506ee0e3c032873d097614bc03080190e2634bc13782630c225acc0588583039649049ff4003801e010425381a70f661ed43db931d0f2a000c1a48a3b2d0a0fe63c3845f0caa39821a4c00f08124d443ba84d70f0e58ec7eb4003808e011400183f88397003cb598d2f00820ddc1c7825323da072c2f48349227e5cb42e880071cc10d2622185e68397003c02082910b62158cb968349000f24d40e580070add0d2678991390e01072e1a496a529d6072a2c4c00f008209e415d895f00b2149a2c1c3770e721cf42c141cf852216c43ba40b18162073a008c0410b9e045400845838e261224245886080171e5400596851bcd129e01b8039006a370a237c4a701ce11bc0c481812071129e8c08fff0336459214ad0a5219e42fc7a182ef2849019e030858310920064a8485cf007a129c1c6840b00ce162414a45338b9e14ca2c4c38d2a12173c680874f0c9e14ce3f78d272346025c2c442958baa196414a4067871a102ca8485cf095e0f24244841329920e1c186806711f654843a786b110e214cc32c858891f723b41f0487198b22794629440b95c221c2033c5cf24a20a1c205806691db00acb9d4871ac524b9c2644583894e0e1c2c14861861a5ce229dc53b0a8211b47cc847d2065212601e81749053297c1578a528fdf110c59d853318290a56928828f052a42c23e2d74b244a1f0e0e0832505cd1a1e343817702fa40e2343cfb90306424a2ead245217e43947018fd101d6) (q (ReplayFast.packedGroup 6 0x70ea5483ab01650116001816f0a96006c0b9814b25f206d403e80ef070a0e343b1807f0d424f94bc881c30e7e23cc39e83910dca01943898001008a0ec411f82a503d6498c910950b04ee110c30983c50fb20b3c0eb87730bce1a644a894010fce055c96f8c348407006432c820883af0b3c0eb82030d3250040ab8bbe84072f542308bce83af13c453a4045800605bc2a5801b02e6052c97c81b500fa03bc1c2838d0ec601fc35093e52f22070c39f88f307221b94032871300025d0402283250406491ca8581b904ee110c30983c50fb22cf4b5d81ba808b0bfc1c68763000244c419b84b907920114a8193b70fb22cf41e2838d0bce24ec0dd4045871a351c092941703ae0112130cbb9178211645dd41c3871a1d8c00081c30e761494a3f847f241a02cc01e41c383865fdc0599521007908a62b2962f1a9108268cc919f1dae403c83b93111c55075e648865903760dac0de4045968a2fc459e823d037606f40eb8044824b17ecbb741238fb22cf40dd869930ea22cc3e8885f1f21045e244807707c1044e5bf8461170902e630b861518c902be34d856b2f8e2162022d1111eda41b448a915c8037000c2a5801b0d421bd40d087a48037000c0a5854b288900668ad90631d7a1e3c8ac40038036006400180010df2572c47b401b8002006400186f92a72051c96b833d0e261ca425784bb0a8a1d4cae6835d2cc60d9418c86cf063a5d048f5974b045617d430185ff07e64bdca8596af088217a4093960501a603ecaa994970d1e32442f38045115e006c37188a5113e21a43fe83f1292a2514612401b98ee2e34bd18be88033000c0a380190a8a006c04ac6f50b29006e00180190a8a006c350875104c1019e0ba80b9071d006e00180190a8a1cdc38987630d4e0194b1240198032000c00080670036051c20b86f527a608b42ec86ab0645006e00080190006019c11480af2e961cf40a381270906040ca2595ad012a006c3508494812b1d4c0ba8271071d019e00c9509012a019a083d38b1861025637a805e80371d8c353801b020d019e00c8003028e000414680af0972340419981288033025420b80670032000c0a38065024e0c8c01786ab267d02560018019012a019c0a380651a0a0c8a04ac0670e7a000c0a3800109761d4c0938027020605d404a81130fe10256094804f065656b411a8095071d0116a6682910cb20d643c881370eee012c0228ec280cf0a3400c950900ce173c355855e822b070410440a3b13a4964b0c406780ce0a34680874f0c9e180c2fa84b900ca5abca8480190006051c38987630d4e0e34aa9840b2c5223dc0928085066629142208029017e14cc6b980a280cf0a34680874f0c9e18d430186050bea12e4b5795090032000c0a384af000214bc25d875325ee0fcc22085e900ce0454b0298b8822b54243a7864f0c0a17d4027872900020e1413b817129c602e4043820b022a025c08b8b7316fe25142f341178d5a2c5c5898b1914422c5208ac097053203ac2f382732c2e3cac0bc8e6080cf5abc6488d010972051c00082ad05820e1414d8151260e048c19981eb012e196c444888710ce1ff43b48115022e019c33897a4853709b40ba412385820e141568147095e0544983833303d6048c04b865a8247222444388670ffa1da4b458123059e0dc411e8b5b16ca16445b04005826e5784002829685330ce43c8428f9e66244c858428d800601942458147061109ce79b90a3033a4d7c74a423199d233b4672422980ca122c0a3832283af28b42d5989b189106f6ac68c528377307c2348c5a82472f945fe9291180d045e0338115047a0dc43318b8f16fa232c5c1411597ca2ddc9488b7480cf2c5c9b88b1a807b08c459e40198ea212f437a86a104c2000a005c04b0092011475b400380020064001800b029a08ac1b24011a9b608a4134940d0d19002e0008713003200f4001800b0a8a1cfc39b801100ce1d8a04cc029087d019e39d87370a8a1a9c1c681072b764f2400d841707a10046244848b00ca05d4346810b06f258bc198986f2b75002e000800b00060064008950900be02bc01e8067013214bc25d8d010e9e193c1f9826b0bd2045c8988295022a003c664411784d20b0204cc0030032000404c8763020f0e340f480f1810a478204cc00b00060064008950900be4f243b1405f882e4b2a00dd3c9082e10ea008c7390e7a002c001803d00321c4c00080110a5e12ec3a9806502ea12e41bb838f04e65a7402f925b066e60cc000817506ee0e3c13980650e265a7402f801a80cf00dc01d80351b95006e000817506ee0e3c13482950132496c8988253076209e400786530035017e35595b703ae1254c4882c48023006400587390e7a00f4389806502ea0ddc3b186a70e4a1254085969d1a05002e001803d0032000420994ff0022019ca8494c901e2496c898829500be003c083852f035e025c3d9846f037a1e8c0059616820f1324040986f03d103c6033950929920004001803d002205d400c94ff0e520f7c07886cf244244c4135805f022e14bc3a98295001e06bc3d88851020e048c54a88d714e62a3c46a8a6915261c2414d828c8247048c0834117807a000c00c80010022019ca84817501e21b3c9108735082606ec08b428da472147c2e9851c837b3db42bd8ffe83771324040962902ea00043b1838d03c2) (ReplayFast.packedGroup 6 0x137c45140b3837600fc01e85250d8e1bc438980650216228c1be9793076201acc53816505be0a3201ec1bb0df61b1c00187490b2617d4327977d000600fcb0280b309ae00f2059d2fd30c602ca01ec0010079075687d8efd206e05fc0ea4289873e0a220ddc03f02e206ea173c5f10bf106ee001803f0d8e06ec2c984230e2656e43508393065a1bfc1be82f7071d06ee00186c70d421bfc26181bb007e1c4c1bb800100ca042c29284db114658ccb1387c3076221ac17393c308bd06ee00186c70d421bfc01f97ab0e9217fc389810b1146130c9bd864f0bea5df4302815106f20bdc1c781650bce215c03e954d051a06ea2f3c63313ae116c4f641bb99222cf41e281bd0fb208f434d82cf257a06ea1bfc4170bae08b4b3f403f807e179c29785470c5e538c05e80032b72000430585d10fe20bcca58882906fd194e47281ed11a518be2f3854702e906fe0df82008847108c292460ba89652bc2e845e7807e4b4c29240dd81ce03722ead03d0cb240022e9c659237517460ba80bd071d172e318824104ed16ce2fa97d88b2754843a4459186160c1c8c84303a03a3fbc18190108b133e6c60a457d8dfe58cc9c7442f8a3a10ba2b7c47913d515ae7638ffb031641a228ec90d212101a60349857027a1622235c2c129620e3a217c56323cd103e95c838e867f388c32c8e44855715044a340b3914202ca0eec1dd210606047dd41dd82f64fea07ac07100da1322033c56b1edd00fe033833f00060194155842f0a5e12fc25d846b0e321a9c9d992fb07ba4f94b5185f50c5e4ffc28e8287000205d499c92d901ea5ad40ee800f1e96082c207803f087a15bc04b857d0b1303a4b3a8433109a13ca2bec00f20a24674875440f8bd2003c1438563081e22049ce451da5c64ab4149802b0e9219fcbf1446b867e019c155800102ea0a6ca6b87f0885f0cfc03382ab01e205d414d92c080cf0cfc00180670d4e4ecc155842f00ca000c29784bb27ca0f749ff96a302ea538c17985630afa3e8c07e903c885f019c00192150a490aae2a395ea80cf019419f84f500ce19d433f8cfd039e10bc29083dd00060aaa217c33f00ce19d433f8cfd039e34043a186cd0e821c4cb1494e102ea11ac92e9653085d073e2a3951c80cf073c2a38175097612fc290800100ca0cfc001851d0b12013caa7944b07ba532c195802f295e1aacb1f838f00ce5a8c1388235010d16260ba94e305e6161e5438a8514d22a245498a9515061a546c7451d839e151c0ba94e30a4214bc032833f09ea000c97e82ab2a9e0f7407d86ab0b9e2b2429d851d0af9160e0bc8ee68afb173c29d94cd0ac657847d142ab82ea538c17982ab150e2a2454a93b11505073e19f9629000615f4bc980650a4a594c0e785f905e6051ca2583dd065616543558a1b0a76025c9d1457d8e925eac3019652885f000c97e94e1085e15ee8bf865923cd15be9bf87c102f205dc739451d82f205ec77342f38f520bcc749817f1f750bce0bc81771cf90ac617982b1155213ac54e446da53e0e1c28e41d188da44d481b81d11f39073ea71817501de073a19fc003097a149490a833f0d8e000499280650c06228c3a48375071d15ae32c8fa28acb11e4679455f8d0641ba0b4cac917a22fd40b48b8e867f000426184c10d4212f436387130a4a11fc24a932500ca542c213833f25f20a6a19fc6c70006180c3a49623071a0e14389855f00ce05d419f86fb136e172a2afc1732f260494b1396130dfd10f621e8e8d11fe4df2057cb3d078a08f4057442f97a206ea1ded02f181e118460a40af967a0f143ec81bd2fde1c3c30a8801015e4d84200842f077a4fca29dd22b21810be617c940c8a6713ac44545279f9a065c751451fa166063481f451d9a4e4e7c275989889d300dc66444df85ce498c12382a489af059c292446f99fa0fc21ffc3ff13ca314c2308c2888cf169c9fb81c12449117e12381c2872701941c944419fa243f40c7904e887f1adc35a8c3a850f011c143443d9d1a3ed20dcc1b914890f061e0818302ee41aa21cc26f26d1103e278829686c305341b043dd828e0f721ffcc59187e13dc62643f99f9a43640c6904a87e311fcb6f95252fbd0f76389812728961b3caa9428d858a0a32142c695112663aa007c00f05090f6634c8b8c874f103c1f9426584ca50da1c9d50b08850d26a55951709910d0611f9422867f099c21e846a86731c4cba597912482492a196c63108890c9605080d4864708ecae7430186022bf218cc6150d26216cac9430d83522cb2184c39d26890c0657281cd15cd0ade3448afc855730bc00dc45b1839000e00080030a96006c37c897685331aacc33428d8d56619c0194261ac624f8a104c6ab2a7d075e1ca93268387193c152416982d213bc0dbc4e9189d05a65458c5b188a2f8461b86990a1a055c68e4095875652d200dc0030296152c04a801a82472c741578ae4808b45a488d401b808a000c0a5854b036a03bc03e807f25f205bc0b9801b000258a435081a127ca0e3cbc881c30246193c1d693d68247052c2a581b500fa58a40d0838f2f22070c37286a101de035c035806525f21ca4103913102461cfc0db82030912110c2f487d904c235cc1a0858706020d62091c6a100ca61a40918525264a32740b4842708520b9401941238e525fdc10195210fb2048c1778d7306b1)))) (q (q (ReplayFast.packedGroup 6 0x5384007409f8d0e110200bc00300c200fc00285532c52005c9e18174802f000c002941900c200fc2a994e1019a154c00b4061807e052c0018005283201940b7809f25f212ec975806127664bec353838d125a17d41ee82c11a021d3414994c9085e4cb404b80aa80c3052c04f92f90976000c0029419007e4bac000816f00ca11ac1c2826903c6082464883a7014e530c1ee88a12c72122c1c88060814f5064217932d014e02ae7818e45212e54dc81e40a7a832025a04fc005007e05bc000806500065064394809f27664bec35385cf0bea0f743a3867f0d9e340467e835d29920f84a8e802b03660344053409f800a00fc00080650006506405584170bae252c02f85cf044e1aac1ee816f00060014a0c8713074e02bc06894c12732027c963864f081d02be05792c72f36070a057c0af1ae6165a057c3850c5609dc30287470e9a1b3c1d840ab807e00040328003000a506438983a7015e4b1c45093bd0c9e5ffc1c7835d0cea19fc11f8cfd272a547420181b301560a749cc8265046902bea608003000a50641d380ab8af60cfc9968437181d029e19f859701c612d40338ac901fe015c101821b14a90296a3293c10761022e06e80c880c30aa49968c8716722fbcb5d8b92807f000c00293bf2a4200fa020c5ff2a1616ca01fc00100c2001400193bf0bea00fca32960525f64f0425e860328320e9c9e7839106ee0e3c97b82530082075404582b10a820f143ec8b3d265a24ec656406182de00fa02cc3c12e6500fe00084c3000a000c350803f092a120c093848109724efc2fa977d11e612f4301860528320e9c36381752f26594407b806b014e00cc02c9455238a1bec0b4857a80b31b1c1c285f90b2e11b428e403f80021b1c0028003277e17fc389950b091217d4bbe88f3097a1a84302946502ea5e4c07b8375071e515403e827705be07942be403da17e3ffc0bf8eca802f06f42fc400f86f209648a585f8800b00140b8803e800b00f401f8003000a016401f8017000a10b401e96050006110c20981cf00c214bc9e193c5279e01f406b88a100020d8419f800f0a7618240334061807a00fc00b96292785005e002803d007e000c00b805986fe4bf41bb837f0d9a192c2b0871308860164aef806080b3110c31485770395005e01f80050006110c00b852100b21d0c1bb95b909160004303809ba82e0e3a02cc003007e581401e8005085a016404d80170a5e110caef9791008212d42f885631c8a3c0c02d91d8802f001401f8003084656e4000832d0696016401e80050886104c264814d07aa000c01f809b2c0a4bf4c1385f1002d026e0e780698826110a02cd3b70009005e00b827f052207442a080b0802f46ec81e8fa310aa469a002c03d007e057c00b852111da58fc04c80052ff6018402c804d013a0b1435397e280c3105cb514059807e581401e80170a42151c0af88ed000a5fec001963f2f2223b4b1f838b071a02640f384a70e3214bc25784bf09760f8402c82ad25ae02c414382a900c2615c8a58117043e01a40e84061824215c202cc0f904c2082c29d8287037a019c09b8296800b005c01f815f0a4223b4b1f803d000601643a287430a4223b405285470a5e581438984bf09760004032838f0872099414a84a701565a8c1f085e90a7600149e193cf053a57341359131001e3322002c8ed01f200141058260800b129c10483e10a760a540de800500cd016600192fd002e14840af803f00020e3c02c93c3278a4f3cc0f834100fa228432782a3005a081202cc0170a8e00041e8401782be00f401f80032c5203c40008017071a4bec353979300c2102c9d985f50bfa184c0f48059007a019401f87130e86042c1c896290136054429293c309b61a3424a87c505961f0c1e48097054a02ca02cc4a72766026c29d960525fa025c02c40ab8d5618acb9c4017807a0004030837d05ce1d1407a962902be00fcb0284f500061c4c29293c309ba005c020838f04a610e404580ab015e1622173c37d007a000cb14803f2c0a4f0c173437d807a57aa1bcc2592201057e1be85470a4214bc01e803f2c0a000c0b1815f070e0ddc1bc837b070a0e0c97e83a708be11249e193c5279e035cae6864f054656ec29d84b500ce161c26f96170cb24c5c8d344dfa00206048b3445f882e175cb51805f00de089c0e2828c8893151c1e8c03d0006148401f96050be2161a1bec4d7007d074672090fb206e3e7425a85ee807b12f401e41bd8a76452c32c86848377036c0708dbc822f3ba40bf9024807b00fc0b8803c81672cf41e287d9037a4bcc34d98b4815f15040e8403d807a00fc001800106ee02bc21195b9065a0e3a057c713007e06ec01e80b306ee000437d9605001e1d141c886f1082e16a4363800300ca042c29284db114612549f282cb0f86169c135837d022e62bc98c88a1041608b414a8b45094e02ba1bec6c703761bc4292803d0e8a00fc389806506ee000426d849500064ecc14c8573071e4d5412085e70b3502ce01e86c70e2602cc2118393256a00fc1be86c703761bc4389806502161d1420b9793314e00043e183d0816706ec05985c90b8a1b1c378803f0e2600f4032810b0e8a000429284db1146059c24a87c3089106de0db8c1e81671b1c0dd86f1007e1c4c01e80650216130c97c8745000602cc9b788a12ca25e4c03e80010a4a) (ReplayFast.packedGroup 6 0x1fbe34c8d1c8fb31204a1c47cb87be1aacb7a433bae1a0cea3e2c5b5291d0dce16783728bdb0b3c34a870f0bd91f0e9b893090e391f062d783468f7b1c5423f92cc8f731a64938477babbe4dca343cd2718ad102e1cd840b113509362848caa838307046c441c5849a0b8c0e242818d161dea076c281050644ca055c0ed0156445c10a915c8ba7174c8b343c7b04e53241e346558caa1a1c86d463f8d5a410c0cd8fa48c6718cc298863e8f6b084410d91368f5306ec06c8ea88f4b0ef43c847a395c20b041c794a910d51e46616845918351e3e350959905ba1dea3c3c4111ad62e8a055c21d01551dfe16292a68ef7343c1c047739a361392339c673254d1d7604b8c6130b231c23a0ca490192103239aca95150e2a2454187cb14d112de25b904921ae06347e547078e0e1c040c68e788e674b2411f887282bb1e4c3d3815c8d131a2474c45278a4e435c293904903223a82398d0f102f646aa383c1910e01195634386548e033b8c83f818b203118fe31f917a8de31b2c2fc4593a54e164a371c6e302f61cca371d07f030a3a3a343c68705fa3edc0c48fac8dc3185c64746ad831e06547e2468da0a23aa40c890de8d1341040c890c28d0f05ec0bb901883a7074c0e244b7a8ae12da293c52720f605e476f452782f6061474544b5896a149ca5f46838c3a1a5cc20467d8d320b3c95e4677826a05047e14657827a04c48044655a09a06347e7463fa2ee14fc85e4331818e0cc2319d17b22ea14e485d462f81fa511a303c67f091917a62f486068c4b01fcc04460b8d92286a303cbc728ba2b6a2f4cbc7072e17a22ffc2df0d9635222fcc6af2afd17be25889e48bd30e8c54045e782663f2a1ffc62307fd176e31c921109b117262ab870f059e5c648fe45c78e1e35e20edc2cf03b514f629e91dc8b670904019459b88fe14ac270453d8a8214f487a45978d4250e22c9cd5d0eb91626a55886a8b0f4a648fc457d8aae1854914457b98e2302c0e68bd68ae331c45e383431715158e539899314ed14de283839d0a6d1586460934d0a77176c8fe4537aafa4804a52451da05640f42c68fee89bb475c8f4858d229906de0db84eb09de304a25ccfab1d0605fc820448b8c4608ec95e43f989160fe225ac4b5030205fc77044b5a02e061473b448b891606040bb907c89173ed40bd901689132f9c0e68bc688db2eec1a18b7e88d74bc4b4b445f952213f46254449873a2faa220c70b0d764fa4972432382a20c8a21ccc2d085f0e741ee440f97ce0e6c598440ba402260a1ffc61d15ed01d630f807487bb1914312823b2afa522c978866727590f467c19141232244744bf9082878b064c74d43c18e0e09f41408eba87430e841e0818d032239f21e0ce93032e3eea1d0cee7203a062c84142178f72085a1bfc3a1318e3fb217cc22d04e20be21bec37d1d3e3f240c5904686fb0df4744817f1f610df60bc81771ce90de61968d17192a060c3f9436ba4920e2492d4361afea2b72055c219043e44c492d9106802f005c05598168697039498743498c721cc202dc3fb00b5091e1238d3c86831c343bd433f826e14da196c1511a310ae61cb82b8863b1c34bc242e78c3a0daa158c13f19190a9628897cc85331a746a042978c3618fa149c50f2fad0a463609700850f120414c40958d9e0252076c21b01d909be37d9662844308ac4a141b9844206e2136ce0b12d109ae31386e084b31a2c686423581c22582113c4fd1a3d016e072805a842f3afc736818d1d010826bcf89371cda060474b41db873a076a101d1b121ed078e584883307322fb20eac1d522c5076e5d2836c83ab5cf485941d1ab72073e1c694d683971a44c3a41c38c62049422341bda04e40e42c68fea8127024c6b74169a26256ec076415f8a826382090d68d11e5047e21b80e50ced045ea8d9182820b1aaca0140f9823e426c10b90b081c729242e394c881bb56eca068332819b43f432c90bc8193076c10440b3857a0aec04340b19ed619647cf40af9fb6594a04fc03726e9018630a861b15ed01062e7809e801f1a8437f400580820014030800f0006512c05e88a105810106007800500c2051c093802704da5cd2002c0af00c2051c0078003000a5064a25954f2c72538c18e832b005e03ecc13800b0082154ca6694e10992019c29d913107ee511a057c061028e000c00287130d8e4efc09385ff0d42554a055c187030639f2053c50d18450186001800f29c60104030817105e501860018005001e538ca0c83a7265a2a12020c173001d00fe06f80eb1d99003e00280030e26003c01f944b2a9e1b3c08280410e8d00fe0018005014e154c0018005283200fc00795210e8e34041e486b106fe4edca9284af00c1029e01f8003000a506400795eb2a421d1c3a684430cea19f4367841329924e3405580a7000202bc963932d01620aec1c740b1930e100a057c007076102ae007803f00060014a0c837f2bd6110ca9094c90e8e19d49c6867d0a5e10b4389857b0366000405594c127324b1cbce40ab80ce0cfc07284b5265a11c441188210f2e4c74b4296811cf90186a0c809707fe520a00bcfd321fe0664754400f807e00140018061002e003ca2588a10aa60d22053c2932c0e4d22007c01700c200fc00180052832154c078834908164b1c45093bd05260e3414d80012ffe23f413786752dfa)) (q (ReplayFast.packedGroup 6 0x308463a82f188b630ca0fbc6270b5216bc93f85812ebe31ba0f3c38b0d4e0e349db92b507be18a421d93e50c065c1a0edc6a707e106a644d8cb882b31a9c1c684bd276656e41c58727070e17ec0ac847f25ee594cac884f502a205c4c1297e3079200c40f384a7035225f460d8be715f62a4421c8c748353184c0d481db18f22bf45c68c3f1372318c6178a9324ee60fa0edc1f718ce2e1c0ed8a8c83ef1c3c2ab85292ad230845808c3310b208ec20d81d18c7621da0d4cbe317d214a45f641598d4e0e1cadc93b3071a12f40ac800503522f645ef8be317d22f746b88bec835312f4353838d2b720e1c0ac80050e4e184c1c593b30e1e06a463c8afd171a307461f8c4d18c618e411d82cf083a1af423c855710e506a625e86a7071a56e41c38159000a0e2c9d981a917022e445be8b831ae22e1a0d4c4bd0d4e0e34adc838702b200149d981a9188e319c3598639100a2a320d4c4bd0d4e0e34adc838702b200140d48aed15e62c046b88af0835312f4353838d2b720e1c0ac85b5059e001439385fd0bea4ecc25d84bf0f8a4cf411d81c92f72277442c839103520ab4909970b03ee0a8c1b881d102a205d42a381b305262e8c89541598e4e184c638897d18362f9cbed8afb189630f44d882cf0d2a1c3c2ab823b039211e435b85c90b8e21bc1e587cf0ffe1f7c9c9984906e20bc417a821b02b2295218cc1c9063121ce34d887e90d7101c1fd840122f245cc8b6891912c516ce2d998db16ba16d45af45b396b224345ab4245848a16ca332c13501fa226232ac4a1093e465a1e2c67b06650bf632a83c505f90a4e332886b0cca0a4c43949ed876a46e24f4c9e117b1279635c949e93b70e94591484193b621024f0cbdb08b62f9a4edc6c72b050c9608e8bca80cb019419249d780ca5e222c7c0650b1d212603288488f1f01943c746f180ca1bc22fcc0650bf12746032964884cb019413249cf80ca4d523c5c0650f152716032912e936f019493947cd80ca1f324b8c06512e109b6032826c935f0194c4349a780ca5ce24d0c0652d39266603292ba93270194919498580ca5e5a4c1c0652d5125fe03289f682170194085497380ca554a4b7c06528f525a603289f292c70194a85496180ca47fa451c0651145257e03292608c23019430842a587d60a924adc0eb11e92566032959c8e5b04ac094802700f6034233bc677070119c6338872c9047061480141ef83de310240ad2ab0be11a5e34c8697170d1ea628984d08dc7205435ac6b50c6e5efa31fc3a31795165e4118af085fb19542cb863f05fa3eb21e2c1890c7d06561e286e3032a06240ce8e7e8dc70f14371904d03223a921e2c7a912b20f14821495982fa061c74247a98dc6436a346c3910d19176e28585da8c6712bc319470782a21c1a3b9c7731159172634d85c88b0f13ac2c346ad810a25622cbc17d0d5902a605487a8890312042cb4169843605a212ec13304b913462769285258a197420e866927561342135c69504d5256603789c4905f1424417472d8d8255ea1fec3fd167d0a2e1ca828a84b30b6c12c4169867a05a2374c6230e590976108825c84e34a9416041b7836e1ba2110c27104410c2e5498a8709622a2a181c303060a0c2a4aac305206d251616284908f6b1ed49b1468d8d1a06140bd8e92905320a45484325864a184228fca6915260d0c539418d8a3e06340c090408a3f3f0c0bd8faa84af095c28f8fc08cef508c00644b9897219dc74c818b1f8519de0bc81771cdd0cee19d83348b2345042c8901c8caf102420391cc8bcf19dc32b85e72191181e33a8606926f0b1449b47338e6656ea4a1cc71178e2b6c0f88a80827f04ec09f8f329283084c6a9493d92660ee2185c30b227523fe47f8b7c927331dc5c78343179524de1ef93c685070f048b3913705063b3249acf6122a20bbc884491398b2244c5c249338d661afc5e44917856e31c23c3c44d08a23bb22ccc7870b32252a48ac40712291b6685c86d9217d0cfe19f9295122d19de09f8676925f2f6c61781cd1775245e48b90c8925b11442268ec2922f04e409e8f3c922b100420491be92270d0c5e0490d8b5e16d45aa490197d20d0c5da47a58f4a0ef462b48ff983a0d0c5dc4329880e0ca2236c46d185d206e03e8d9c84bf072430f825e8c83190440d884291fb01bc03683651c15182e1d3860a846316a411848798e16191c11c887891f713d4bde48edb132312a2edc4790bb5235e612845b1825226e44d850f0a16326244dcca50a2a32fa445c86b1103143c439c50b184521c615b9569234521aebeb8c2490c32e0c5df83431899216e36287dc8c174c041fa4231a76e08c20fdc1fb0c152156311929c88cb0fac23248518c82206e1f5881b10d21154bd9927a8ab70fac459855b11612136326977490931a84162959890670c345984823855e2c9a186c30d16650c662da8318904328e4be544418ab2110240ad3eb2ec908c61188ce6900f142ca6347f38d221b6a2c7c1452aa90c4e169944f262a0c4a232d27b07cf0a0ca3743478d3e1bf20a0c6910b5e1ad4c3a8347116622c4434885d2ed2163cbb286db041e0f9c232814106510a1616782848ef717143bd94088f9719340fd85a685d7217434a86150b6a0bac4e3455b90d220b42ad46298c521f2a2add78124f511ee2ad847b26551fc63b588b52945) (q (ReplayFast.packedGroup 6 0x2b465380d701e6532c711915f02720364837930722fe0cac19396810f6a1e04435877481b301243f68ca71d9a03cc71180d90f02114a06ccf6f015a532c8af81390f2e214a056c0490fda3b34c7b916720de06447b780ff009205cc711917f310a02b4b20918280bb036401a935d2d010126024805d22f204ec7b7405d8092038c09b90c080930174800804922f2171c08090c1011e01248bc917f00ba4004297843b1c46057c0a3812729c600bcb1f933082bf0404860808f22fe057c3d887890a5e10ec71180e9299e150a080c04922f2038e2a3918300ba40048bf804f31ee41bc26695a5005a009c2438a8903260316b268ecc80933dbc257855500ba40040718145006e360c4b88407034e41bcb5380ff0f2a031471195a5025200b41909137009204043bb98df041a46144f8911281c7038cb53906f02de611a0d3c05d31ee4002071c52f0f2a1ecc0d390c10b92038a0d3c1a700ba40040a1915f018a388c297879d10760f348c28799006e360c20395a50252538c02b92cf0f6a4c5c1958579065e257a0d3c0c51c460406a71803e81c7023c0d340c58f321e0c257917f00ba40042aa8437028609543c6405d80ba3dbc10c906f22fe04bc080852f02221e643c180c522f2101c99a84a122e6577c8b6843304aa388c07994e3007e16ec1e940c5825e0864837810102221e7440487930f4e14bc0a585472306063c26695e5018a02b404984a5085a10cc7118ecd22e6535c8b680f3081a038c3a042199ede45fcb468ecd025e03f40d181afa9ea5a020d1c16d1c450176860852f1ede04c4047805d2a0902b6072808d086e1df40564091899a0234bd6408f834608d42af86850a724004200809d31c6011c26f81371b0235fc274917f0a8233242bf81af0432388c3d987b7086e4c744129479015a11c423a861b0122023c418863b2de1086610c8213222644dc18d87da8aff08d40d194e30d0913a629c85bf09d114e601b8f6e89d308d480081a30d0a157c04e98e3026e100402384df199216c43da440187f610048b995df22d908d611a84e92306061c0be81891d9a41bc8b381032d063dbc8bc91830a7204dc2bf81711c460384692457f9ede00dc8af810322f2460c29c82ef222605c41bb8e23303e358407091370f6a012466492f7091e5fb41fb857f2ae1172607080db1c46150ea718ecc8a7f14fc8bf44e98b92049c03d84e922ce05ec0c2906f27863b32274c23522f2101c2a185c9024e05140958137065644dc3da804901d213a47b745c9820641bc0bc8ecd0346009c11a80d101aa01ec09488a10aaa14aa11ac1370b9217748b396052a9e512c837802f065605e489b87b51d9a0124a71963f1c4645cc1fd8235086e45fa2eec5c92996459a2e4c17b0b8f58148374137826e3dba2dfc54122fd16ee03680810106100a1e9c12f01fa11f4088820b0f321e745a5840d102220ec8c2916d07a616ec99745bda9c6388a2d1c5a31daa113c8cb45a388a2113476845818caa33622b7c9bf1cf114a67148ed500b6465a21ec3770879139e0b78380897f12f4a9144a996de2dac5b892a316d9128e7c78dd300b6397a057c167015d12663278748887710dcadf44399d760c1c73e442f861e1b5c254440f8a1a15ba1f8d39113a10f9e384885487bb188c06696bf04b506560ca8a8a8797128c24c90308783473c24d902a873725cc0954323868a0ca20fbc6c103ed0c6631b87c0844f13ac1134065a84601920fbc3eb0ab21c3c23c841f1126588443f881907ce17720f3c4790a1a47d20acc3c122cd0336311871c816312ec25e838d02b21d4c0fb809718e22bec058838712fa2f9c24481e71836622c616842f152102c60fb84bd012e30f40ac87530a8a12ec25781db189625f423c8c7118c21a4c2ab86b30e160e1c5f38489059e1794142840f0b52544c3ae409783ee05642a2838d097612f425780b103b6025c5798af115fa201c57b4097897605642a280b103b600040fb84bd012e2e3461f89b918c626d462697bb24ee0e1c5f44097897605642a280b103b607dc3a984af012e033414994c6819b0e1c5f1409783ee1acc058800102b21d4c25e84af039a03341e588bf10ba564c5c396f30d2a1b6c2d480972a260e6c41940cd97860c645b340b183ee18e400081590ea60e3425e84af070e02c449e8301019a0c8c0008b7317ba2ed448082cd04d622fc9458bda864707345b396f3073a158a066cbe928d22f22058c627070e00040fb81590a8a1a9c1c684bb097a079c0588afd171a307461f8be9059e1af4a6f8b33019a156499d8c6a819b08ec30d86392aee313497b88f308320c8a058c4bd097605640f38387000207dc2a585450d4e0e3429783f10b5216f42df85af24fe071cadd83dd27ca222cbde88c10fa25d7457c8be50c3608ec12d9849055a02c4b0b80cc87bb1a9c1c6927f2b760e1c0fb81590a8a12ec97b860327ca168c5478c19187630ac57c8b8917ca0e7428c83dc87e30fc420dcbd908b62f6a1f8c1f70d66000425783cb117e217436d869516fa116c5bf43cb83ee1acc00081590a8a12f494197bd07220e6c1ce88fd111611fc97b84e7090e183c30197a714bd07de0ac87530d4e0e3425d84bd095e31d45808c4318f20ee400086b717221a540fb86db114a4d343e28c6703ce0f2a0fbcc7503ee5fc21e5c1590ea6) (ReplayFast.packedGroup 6 0x30c4ae9741124503f607e89870266095410f82ab053e161c4cf429f809a014c14f8a308557087c07e813304aa261c029804d140a0a7e2758176843f263c099898700a6013402785090ade272c10f88da84ab0134029804f130e2944287856f05862854477821f8a1e107c029804d009e4a2c23c88bd252e1364196818b0a965a42099c0fd130e014c028804d009e04cc5288a27058623cc97b829f11de059c301854b097a146c4bd89a3149a28542b781f102fe259477796b707d6290a099c2c304aa265c4c3806d00d601bc038952511e6059c14f854b097a25b409988b1115621748f9821f11e24a2c46f421f895e014c021804d009e0b544f18a17149e1adc28b86910dbe1fcc2b789a308ae117410f862f270904ce4798167053e25b425e854b095e54944c380530086013402788db0556227c45e82d5119e278c50b8a4f0d6e145c34886df0fe615bc4d1845708ba04ccc0d42d5873a6072155c29f0a9654944c38053009a0b544f18a170c42145cab189a308ba0aaa16ac8f302ce0a7c4b6854b00a60134470839d1346254407482ab9a4a4e1214fc47f2a4a0094038944084ab14bc16140fd81fa083211ac051009a16342278eb88443014c02691d5089e3bfa10cc6270d4a008c037838d07165c12106c99f130e07de23089b281fb1d4c05880fc82b7056c8b740fd8a5e01b4035806f00e2153c07e88e1053e280207ec98f03ee03f44c341f7809a014c010801f004600940278a4b13f223a494591cb0ade22f424d84a1252e3bbc0c5844b0d4e1364bf68a2281fb014c026804f02ee472c2b784a108b6014c0268eef026a05cc2518e3701fa06ba0ddc053009a013c1be41a7801a1cfc1bc41a58d4e5fb20d1c16711e5060ea0d847f00064a9a0bbc78723a1057eb95876f030605dc83a415b889e3b220a1c2c1319a012209cc6cd08cd04de319917522ee14d485c411f8d6e17ba088c1c707b9040634a869300022eba07acb81177a0d0c61f40f381e2599206cc52101b2038c079800518e503ce0b7855081c7148427184e10c0619fcac540d98a425494bfe80d91861036e323987e81b3116c60f40d7847a07da068d83709da1fc2062c3870ec502b609e80e71c3902a628192c28147318c5c383431785024e10d821f0cb5023e86f85832105022648b804880cb42cc75f817920c9015e03289c501a100fe548839517cd00ee5f0883f18b9005e03d93c2802310742ed400f9cc6003c00b804f00220bcc2f8837712d900460078ea9007600440dd400f801e3b64035922300a63bcc0b98dbd02de3a4c0278e7d1cc604bc77e80d91e0214bc2a38ef907f61284af8403b809e39f4098803b05fe1e8201dc037001e3b640298ef300a23aec0278e7d00da01bc1ad836305d2283467c87990942250477c86fb1e05005e1b3800f1db2013c73e806d00d601bc0388d15002236f401d816f1cc63aa4054803f002e17c413084db00ae253418f83150bf226bc1b24057823a263a01fc12f01fa4954c1a80e30f6100ee0298ef3002236f4749804f1cfa00ec731812f1dfa036478089a90a8e3be4250898e80773a4c0088dbd001e3b640278e7d00da01bc75480a905e604c441381a505fe1ecc1ad879505d20222008c00f1db2014c77980511d76013c73e802300ae05c411081731cc60bcc7598ea91dfa00dc097820d01d20fec155400f931e003c0478799009e39f4b428e62801f013c73e80531de6129478084a11df2014475d821100ae0fec01f803b05d2013c73e80531de6128477c833d004603d436986cb001e004477481e51dc900ee01d804f1cfa023c3cc8088811f014c77983fb00a2013c21c88c91cfa129478084a11df23aec108813300ae266c9678ea90a8e2574231895281132834731403b809e39f40298ef3094a3c042508ef900a23aec108806d00e2015c1fd803b099200fe2a38e631d5203f407494468077014c779804f00a20cf473e84a51e02128477c8ebb042204cc36986cb04ba0cdc3fa82d5118e00fa008c04f00a239f40298ef3094a3c042508ef91d760844099803b002209743fa803f93363aa42a389a88023013c19e8051066e0b540298ef3077600ec1fd868b0cf6014475d8211009e39f4099806f1a2a015c9818eb32a06004417c8567007e36f43b88435079d012604790c1015a022404987c70b7a3dbc04790c1015a0224049906f0f8e03bc024979322fe45e408f96a68127023c86080d7011e43040d1917f011e4304b468ecd1ede023c86080ad01b64002044c08f218202b480080a322f204d406b8f6f22fe0224837816d2d1a03cc7114089811e43040569001014645e409a80d71ede04443c987a70202460c02485250996056c0498089018904067b780a322f2023c86080ad2002127c33240a3a2fe040404790c10092028c04790c1020201249118437011e4304024807f01de58a476686a129ca4f949984101811e4304056900122be04cc04790c1009205ccb288f6f1c46035c079c1af1d99036e09781ae8147388c0799222811f04048bc80db1c460384051906f026e023cb0290012c8e3dba06dd4e3014641bc7b7810122f258148008ecd01b604dc04796468147172404780a31edd040604780490a7e2a2a071c2e90f3e0d6c17f95d881b302341ab40d7815a400407e8f6e815b3dbc01b81430092360c3f680571d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x14f21e0c399083e14440ab87ad0cda197c333866f2e910746386841f03a10eee3af8142873f1434c29437d816206921bcc363073509561d5825512b10d8ea25952286af120c1728da0866f5ed41ce846a829317040a48554865f12444ec848e865b16b42d78c04865714242868a7a864f1a643488b8d000231c218fd44b025604a433c8491091e00bc041943e83eb11e4285844083a707d40e9431595260e745f442f982ee258a179c39d223d0b5661282d51511078e0f19341152d0b1608e9010810f51c41d680868587055c167859d2b5d0aaeba0854911410a861608048853f1a543599882851b051c3c54281a3e623ec2a640af847a19f2007c00f015d0916007824484eb003c49b4261801e251212cc00f10910956007828084a3003c3c74247801e1dfa11ac00f0ee502ce00780b28443003c146421f801e100a10cc00f204102de00780b68427003c4ea420d801e091a0fbc00f1c3106ee0078d3682ef003c69a416d801e34ca0b5c00f090d05060078d20826b003c41a4131801e215a043c00f1a3501c60078d0e80df003c12c406d801e131a035c00f19e90176007889080a7003c64e4051801e31fa027c00f058900ce0078032809b003c04340438c760502011c1971f6d007e1e583c0801f010c00f89b30046083400782751302009600083df285218a2007c9b3009e26cc4d282e9270e003c02e89c31396014c012804d00e2261c99684f5101e26ec02883e126d90146a17852c801f0134007805300a223e202ec04d001e014c1c5838d276624c49c388f9134a01460e49125089e261a027c001126100863ea88c0803f261c021801f11b626a409a401fb12201bc038805d0bae04c400f802111d6237c47285af009d0086028816d00d601b200fc05100d6014c026932d11d225e4c488a4100a6008400f8521141e288c0b583eb02ae422a098c05100d66244010801f000a290409885210a8e283c474816b07d606ea098c16d00a3008400f8023004a27e4002989113ea0094011801f004227e402e89fd0b5e01bc03885d713ce013e0298051009e47648a384a10a3901764c388db009a017411a813082db014c026932c826301ac098816d123d04c6035813102db01b49e041318d8e24a4002821f103a248405fc5210a9901ae035989100a2013c05f821902da084c110813113ea23747f289e682630134027813102ee07b40fb8e71023a2392110c053009e249c468891f123a0fac08e901282db0eb448d8219312226ac0b689868433253405fc6cf075602fa035c9b304320e440359891044201bc03885d700a201346b4894e84430e4402686c7017e08841cf8953046b030c007422187221b1c05f989111ca2374469816d83da05b210cc39100d6084c468839100d6084c48f839100d6084c10c892b0d8e24a448e9891124e01340278005043e207449081670741087e2d485ab0dfa1a7c4924219872201ac1098929123a62444938053009a013c03780710da616bc2eb891f11a20fac77881972051084e4738caf133101ae035891b12da0e6446d406b87221c4c0358051009a01bc15088e7195e193c487861083ef255c0f68a0a8263014c028804d026106f622791a880db0134007806d00d6014c027806f00e204d40da852104c2113c815818b211505de061865282db0134007805300a2113c8a24135809a014c9fc800f009e05fc227902a81fb57a4a768a08808703f402182c2817f0b749c04043817e1c6407e80430ec626cc099c0051ab9010e02180bf01fa1cfc46d8997133e01b403581b5009a013c27584b482633ad4227913c817f04c44e186d3008601ac028801f004a01340378071136604cc09a98910e7e0e3410c82c9017e0f8415094631676260209ac0fd1f1904ce36980fd0ec218b402180fd0e221b4c0358051003e008c026806f0e7e1cec1c682c9018a0a8412884230c2104c609880fd026603f416141338ea23164638846113f904c607e8a47145e11844ff40fd9366010c07e8131026626ec2d7898f1aaa261a099c7571366270c27a81330b5216ac4d28135132e261c22d88e2826b13449db8980826713d497288c110d2261c45d898e826304c43aa89ca8263010c07e81311396162c3a98521149a291c2d7842a826303f402185490a8a04c439f89bb00de162c03885d7136616bc4c788db00a6013402791ad0f0a38bc73d84a11de104c638c875a81fb261c02180fd0eaa1d5c27a805300a204c45078a411496291c364928b0b4a22f42e2876926e228da098c001131e24c431d89cb13861af430b86992b4d03f6021805d0a8a14b423f92a70eb50176c4889aa808703f4c4889ab009a014c07e8133130e01b4035806f00e21d546a18051008606f40fb8221046a3bbc8a182130262472c09a821f02fe062c4d1908902da05dc02e8e36843f23a42d788ea8263013402980fd0266261c036806b00de01c43aa8d4303ee088411a84091dde037c0289143042606f429780430a96001487488cd026227344a341f7930e1144036806b00de03f409980710eaa350c0268053130e06f422681f70a2e127c775800511d107de026805301fa04cc4c3806d00d601bc03887551a8611347788a0f0b5e28420dec05300a2013c0de844d00a6013402784511ce904ce4c380fd03ee6244029804d009e28ac50283eb1516145c2b78eef023a) (ReplayFast.packedGroup 6 0x8240bf836115ae2acc55e83eb22e105fe19388cb08b62aaa081c82911da4e7c068834a807b110c1ef803c80c7177c10480dc807b0f240318061020605fcb8181930e3a08c49cf803d15ad064e45988ab269a20f4ab48cd519625c94665417f864e0402081c917171a082452e8a6715ba5b1c56840ed870a0e0c3aa835d292e054400c97410d9e542408195cd257e05c49e1875525b20d748f586030bea5d043a980dd01da05fc0c3c1d5030e06740c48e96830f3b240c290bc82ff23b415b939f0d22205c68e84450bbd03b63aa92d906ba47ac31a95092e821d4c07688ed273e05f63868b3118d230b457d8b8b0ab2107c11c8623108a4812076c75506ba5d0410481d513a6312c5988c2d0a2203b208dd741279d0246405817f1045006639f83ab075a0ddc00c809107061d541ae81752ba6037408d8e8320ea061c820411b82363a640be8ed4823705e40c990cc81230e0c1d587550ae2000c00c873f0a9d00661d694c10031015683191571c2a456c8ac80911fe100661bb83ad07561cfc3a987550e52015408d838507060b041ae8019273e20a42ef83c509da23cc476411b870a0ddc39f811b11e60eac3aa84238706218208dc0dd00aa0eb43a9875502364e7c48b85df0d2255b41a5411b80aa046c1d5831e823703741d682c100aa0ddc1d587530eaa15ac1c1842280ab152c1bb83ab0e7e1d54a6183ad075605cc02a40798582006447688290696143483a8ed50316403202ac3852b620e0c02a835d0862110c216852f08e101561c18443070a0b04ad8851f0ae211b4233805507b6577c10f815b0ade4e148e5820b069601e408d960888e3577c2d18529184614346124431858220a470a915b22b2621475e4423927213b447f43c5ae8e41ca15fc389057d0d460a686fb0b290c9637b963485031f14140885886472a040618bf884bf1f449a68557047647f4a47939304be1944218959686173b5472f82ef1d5d0a6630097ce850b079c455427da40a2bda133c6cd0e260ebc0ff95132dde211c1e2975712be049a0fac17107010496a0b80bd024900de097803683a30c9462040ed81da3ae413e8ec8821f0d3c1a8804c806f011c01b810e811f1a3404741ab828a099a0b6d56b27e103765488a8502da03741ab8a89016212f4543800515261adc54b81ab0fae60c206ec0dd152a185c0e888ab0002558c53441d1950e03740e88a93210e07d41ab8a89152a13b4541800114d21a6435087d910c647cc38684792f762a5ca3986c71aca1d542d48a8511762a3c32593b525fa113c546831b0aae567c53941f5907a0d5c5448a8725622a120e8d0870002074453b80dd035622ac142921311622a54348835715121c3453482cf150e11e435b974f05d621bc5478a8d2f060e441c79509016e126c54141d181ba00040e883571512205c39a41d1800229a406e81ab11664d341c28a530f8a509c54641ab83962a5206ec29901ba2a4c0d58a8b03a22a5c3598639000229a434a838d14a6186c35383571512236446a8885113a0e1c53b85632de60b3c1c881e303ea2a3c97691ef2dd2092c980817683eb1acc34a861b0b5e07d4b8e97650db60ad415983228533037454981ab15160744142ca970d660d5c54491f330622a120e8c38d14a6186c0008a6906ae2a24bfd8a85151a0e1c2ab87c514ee216411d81d0835713c406e852f15260e34529800114d21a9c38895b90c5a1d840628a77050a2a340d5933d0fc61f4c4ee8391067a147c52f82ad0d9e193c238849108d6013a142c52f152629a41ab8a8907be4edc54292b5091a16a427c8423150e0c2c23b86b71b360a1206ec38d14a6000453488d911aa1b4c25195b927be0e1c3a88a8b14ee2a5cbe98a730d96131c45e92770ffa2a34abe83df240e4edc2e6829907220372263d813150d1296028824b0c21128e35384f11516355c3ab832e86af04248e08a91150a11fca0e88b6821304248e0416d88c22a2a084ca9102122a5430b8a85152e18e46ad8a932ab21454543410988fe128c08484bd254d04262cd8a9109460e1c53b8a9708fe05441ab8a73135e042416f852b02d9128e23f84a3150656e43b080b1254d128e548845b1509127e16696b0893713d42908a8927622a1a243c38b2b9611d69d995b90ce511c612589c513060a9a235c2df2f51119e28f846d0a222182232c4dd022e324a231c75d187a30b45488c4b103a31a222ec2dd0431115eadd844e88a74ba497f947688a34864455883d044d0d1e3638346889f169cb2e85a0889b00acb26444b95122efc08e8c3488830ee431c8bd928d22ee211ec2d3047a190c0f6937726421b0c436818b0ed9070633d81c088771c3c6ca434b8b2e30f209cc64b027104ee09d834a887304642c0443585fe15c21abc3971b3d024624f8090844717f4111424180fa1ab20e9c24103a5021e33f808685c31c5c1ab410385c200b4081833a88571b042ad42eb909e0baa142c70f0509103623f85928807142423244018982130c02643dda36a25548d04303860616421e2c675078902460c78090864303844064267864204a2111c60504ce1f32073c21d01ce11f2035c22300d50f4e38083d30326063c73843d39d0a06647d643cf8d1205ec0c28e82879b00045be43cb8c7218ec619429790be223c14b42898512047428b83eb0ce106863a881a1000a)) (q (ReplayFast.packedGroup 6 0x2c4a011c0dd16222dfc0618e971a4a394200bc829273e23b448b834b0e121adcbf98017185a2bec59889ad1362107c061882f240a188c11c864907ca22cc43e80ad1a0d005e48b93b10bbe1adc23c864b0d9e005c5778adf018620bc1f1848f240e167c1ed96a2802f1adc3849205055e22c417592071659004e005838500120cf404a875505fe14bc00985450a921cec1c180170582220c01185cf02d200d424795df007a207c5bf93af271100f6011800b00320e143aa875300120cf404a80130e76005c01a939f07fe0d2c22e88ed0b9e24441c195bb023200f43ae8045115e0abc13d8aef06822be201ac00b00320e143aa875300120cf404a80130e76005c16083830046173c0b485491106533448895bb0a8a0bfc2978035091e0f243ae8c6305ce31da01ac5cf0062611436c4031867a24d414780dd030a3aac1778e50802f0b74a539777002d008e0118009067a002c48882dd00320e1404a8013070656ec39d85490a8a13d43aa86cf05fe1c4c143848f240e1aac1fa895913a25bfc12a847700e201ec57086130ae605440fa93c3002e05a404584a700622e34147865713724a1a018c38500120cf41c18169067e1d4c29786d90062195c4e08cc88063002c00c845d0eaa0b7436783270e3a22ac41e8031006a01e418c845b194501e60058019070a117401e4035982231f42158c888063347426c841f28b60c64640402380120cf4005891100320e1404a8013070656ec39d84f508ba1d543a982ad002e4e7c476891706964ec490385de802f0b74a539397002e5282009c00b00120cf448887552e8256b43f285f500261aacb7f40138016525c1c1816f00320e14ba082c10eaa002419e8095006a24443f2845d0b9e03740c3801315c62c44157803c80270cf4139875d008a06240c2830a8017004c00480190ea61d54005802330d200c421180dd001a0fe4a71807905ae529c33b40798ae224e427688ff004a110c1ed80a30792577c17393ff0eb900c629088ac8047008c3aa8753001213d4290838302a215c449c846d10c2107c07a95af0ed622d40188073ad162e32018c861083e054407a95af0ed622d40e589388047004c0048755070615c4002854e80174aac009800900321d4c3aa98690046151439b873b0a4219e4be2812b025225fc1c094a7005e03ec04180812956147c2b8893908da218411b85fd048606fca11844f07de175c29392af02d207840058407301a468c09f40238026512c2a74013a98600642a480090eaa05bc45680130706147c233870707a6008c7474009870600242a4803102de525a018c009298600243aa835d00321524394816f256e22b4009838500f1004e95b94c080130e14009807301ba0024018972d01225d0495540918032004c95f87550ea6037400480312a120e0c160818711da4e7c48b8691007a61d4458885d2eca2cbcb9b8c2a802715140048031003201cc00980dc80b752aca5040138a5e02448658e992186432406f8197080e3f0ca508083025a3cd40b88df7086e06bc02d8013218e501486240918a5e024407494a1010604b40b880e7030a3b4c6d98e53086e1822073c52f1d9e46348c584071c4a10dc02d8321231250148c34073801200c400c80dd0d120f3c83881791d9d002601880190012220c9e78072806b046c4c54009801251c41c180352a45012e21c8cd9201a12748034035a8e21ac4ba080192a12193c3a98755095e00146388d01006a1a545e386df18d230f4bfe889f113a156438487692b3e47dc066847918362bec4c98c4a806b2ec434886df113e1da48fb9371172a0f7c5d640098062151407693c300f652842f3809500fa01fca7193c5052a092400c864f013a5c2439b83830eaa1c4c29780dd006a0fb492083bf0b321ccc41c891502fe2f1c02590cb24a237dc00490c4809724540bd817d043a012c0238181023a0ca48c5404ba016377c1909004806b179c04a829501ce0814bc880f902f60634804900b1bbe401c2038035009633241908215200a53fc7eb418d83024634712918b231200d421b83fd0942304410a844329fe445207cc29521963f0c8638df72192128401a843707fa304407c81e50885039e3e585d701ce3f0c79a925121ce11f2073c17b0cae05f410e80e72c2e3c3a073c18101ce3dc20bfc1ad02f619640bed18f0302403a0bdcff103024542076c0310032529ca5497c500e703740c690712e4e430a018c3830eaa0d74ae682dd0062034c9e194a680630e0c3aa838525b203b439d835d05ba006493e8031070261a4127807302f619dc06e417b828a06ac192974a80e71d5496c85210a8a0d7436795cd2b961d4c38993d907e60cecb868971028a01cc005868f024e082c0ba80fb0446053c1e4803d01ba149c203813f273e61d4459934d04ea21c209fd4cd00ca04fc03187770ae9018e0c2817b1d0100f6bfe8c4b166230b4324817c80630e0c3aa838525b20064076873b24fa14842a284f50ea60d7416e86cf2b960544bad8497091e00f4018806302fe082408185de82ff29c45628ad90fde2a92031c3df08c500f60fe86cf0e26577c9ff97910ae615dc4d0895902160f0c019403187061d541ae86cf05ba0064076975b092e07ac0a8838525b21cec93e85210a8a13d43a995cb0e264f641f9833b06f600c40b8803d091e1aa403184770206) (q (ReplayFast.packedGroup 6 0xe2c5c18c51188e2bcc1408c4a81f70df4544837d01ce0e1c1c593df071a31446238b8317be2bcc6258c132f6a097c40040eda8961b2c4e840e780224eca021c2c111da012200ac669107a1362008c3870236010c5ec838d15ce1a9c1be8bdf083a03b430c875717d203ec5b9800917da1acc4b3896b01ce037428997bd118222fc9a6886910ea21743e28be30c4e2f74008815302aa005433782d110f22c7c09f933b17c904fe34a86b30b5e1ad4bb4971d2eca1b6c1f4820f068a1d9200ac37d02362f7c06e800917da03b40218bd901f62dcc385875717d21a5428997bd117e2f74008815502a611e405886b312ce25ac23d932b0aba00543cc852d1b365a9c691411b823600241c68b01047603ec5c882cf0eae31e434a837d18a21c3c06e812da8ee1ffc401876b0136310a08dc38d06fa03ec076875702360372021c04301da00241c68ae7016203ec5b9875717d22fb41be8bdf01ba144cbde88c1269a1f14a138be2808703b41c6837d01f61d5c06e804302370e7441f8b83189a5bcc57940438e1e00241c680fb17222c04167823b06fa00246288c4308f21d5c63c86b701da0e34580861b0d2a0f2c619841f10fe010c2ac8c6718de0f7c9e4978f023616a40e3829682371a9c05887d901ce1d5cb66942710650466c1c97bd062903ee00080ed871603b207cc83f01b903b65c580dd071a2bec1c38be7001231d41ce97b525e22314c0e8c2c81cf0e1c0048757125e039c0768489071a0c04058942708b61102076c3b917d22f24638863928d203ea073c0090eae0ee40738be91792318c63883972b56155c31c88c1117a1ff407680f901f70e3457e40f988ee565c5cd8419099e054491840ed80121d5c1dc80e717d231c45e495ab117e318c169870b127a271c0008b8c81cf00243ab83b90912039c06e830909265b2446084af269a526cab440e797c607345e140df8466599206dc92d02b503663ad80090ec502b6235895f04da092c01940a3873a055c1b94021874a008406d409b8d6e11e4ba8839e81171adc045402d825204ac040802f005a0804227409387320fac0618edc81171a54167840e80f3213ca47407183d60a42011c71f0e42198433185e3058e0dc200cd06b1ffa3dac2fb8ec880170d2c02440098032002c004875300465ff40008beb1796037438786b9171e036434a8c4f00363102011c0190016002406e8023176a2f1c5de80710a422eec5df841f073e1dac00088b52d162d9a038cbbd01ba01c40008b6680e31adc30b8bb50d221c24b4582cf116622ac4348025177e23cc0a88bbb28021eec1c895091789009641e8479073e17ac437402381ba00640048071072a0b4c03c8025186a055c011402580320374004802500e201e4169839511e6054401140798012006403880dd072a1ae43488709023a00f40458d4500f2006e16983950035022e00c8009004a01c406e8395023a00f40458091879a306a045c019072a047401e82d30d22188497a807911e60544a004079808a312a038c07117be35144f4407197ce27845ec800517ba11e4247870907be2f8c2ab85b513be00c60008b72804b006435c80dd0e12002c00487530eaa13d439f87370a4200c45f38bdf17b62f7430b863b023a4ec423c8bd9002600045f2835d16e60d0c166807103ae009418881eb1436026a012c00116e61fac3f38875156a52040128be280e30b341a186b90d221c244f28d8528d900c629080dd0032002c1ca80311896112c022803d92a21f9c4f2403185a60e5400c86b90d221c240ab8023003711e4453801a804700643488c3d0c2e500200dc39f08f25f0200cc75518e230bc00d87550ea631dc0048be900162f246a28c4d01ba0b4c6388617072a055c1939400801703740048755003231c4bfe8be7187a1a4435b80231896055c28680311662193c1d797410a8a30b4005841f08c631a4ad7820d0c8100c60118c4b02ae0e6420782cf17160e2457d888d25de0332011c6cf0e26148423f8d452e8217e460d8b3117161884bd1401981ba1b3c00487550e26008c30b80190a4223cc23f92f71a8a5d040a885f90c0647ac1c8832730ea22ac909841b280253741678b108033008c3aa80090c2e0374297803d003200c45ef97a3008b00045c140318e12001406e803117ba1adc195847927622f640008b73284e2f8c17588b12d15010e2ab82eb0ef100c630b97a3078200c200ccc4d00322fa201ec6170e12001406e803d189a30fc5998be9185e143432783af001618ec20f8c6b073e1564421887d046e214201ec00501ba0bfc021800b0079010e5928b1f164e2ca420f839f00021dac0218b10807b037401e8be5187630ac624841f073e00043b58b89008722d4b45403d8d22185c31b803d132a264461a8c250f764fbc1f5886510ce12cc37187691112024cb45895b2e3900f62d7843f007a26344c48043184500f62ac861701ba207423c8bdb0f7200c60008b7e8047001406e87530eaa31dc0118b352e8214840058c6d0b5e07ba011c753188200243aa8c7701ba000435b8beb171e03641678695081e313a00cc3c1185d005e1c48a5a802720742d493b70659002eb6691ef04ce1aac9804009801600641c2845d00120cf4488809502321d543a9852f002654240ff84f50a8a15241608883299a0e0cadd80170062008a01ac63d0c76) (ReplayFast.packedGroup 6 0x96008838d15ea015c00c87510d8e1a749d9890918ae0e1c0028c5307221c145f0401980ae1a74073803b003211fc67e81da8033018400c801101ba0e1c0128c451896330c5ef4025870e018401d801901ba144c41f8be717c6047c0128097176a049c460809c80c3006406e838d00ce018457940678022037400c838d15ea141c01d80e7070e2b9c57d807911e6054404d403b8032037402b838d05d200ec0308af3070e019a030c38d070e20fc573403b803203741c38061007620fc08c406185d2015c00c801101ba0e1c0338c4517be2afc5d58c4a803300440968c51071a2c0462e80dd18ea186c00c838727662fb4167823b28ee20042348c212d8231bc18e8c328033319c34d8557025a31441c68b011392037400c838717da0b3c11d947718862004145934d00c2523a096c0e700ae1a74174838708fe019c237412783924d343e8948f10be16a4a898b1e804b1afc166869b0e16015c34e838717ce0094954411f8d7636649bc92c482332f6c2308be681cf004429540ad97c211845ed40ab95ea027e2308aee80f318e41c6801900221ffc97888c5242e0bcc4ce8af518a6018403c409d802202745f0981317b9027631c8011073a0bccc3f8c3681370b3c1ce836c812f18e41c68be5066e2be2033c6272efa1a741c680110e22166c23f816502c2088420685ff0dca1bd4114927e80c3072430f869b04760b3c40087ff269a1f443f091fd2726612448382f5080a086c04f4057803200446178c5908c231c2025d20707ae115a020c84f0a7500962ab88bf112a158200cc011004a2a2c00c80410b360e1c0a88c5d17c21acc167839d06da4bc44628a19184d01061c38019002200945458c450077004401d40198022009462b80050032004403040198032009434a82e9008205bc3698011004a0ba434a8019008259f41c6982300965d0469380490e221a9c033808112ee001454592b3066a1cf40b9872513ae15ac2e187aa80970ba436980250d2a006402080110e221a9c03380812cfa0e34c118977000a244c2478097036a020c339862702e60154343864f0e9e012c14e8056812f0044353848f0e22019c4bb80ef0097577c02585a3192d0206002952280cf0c7c36789b680830044369838d0d4e2a2c388806701025d0469382c100b201240ba80410d9e27440e7862700f6065439e87cc8083004400286a70e2201044e880830ce5020600886a715161c44040404195161b34367836304fe0102033c6d300220e34582800500ce189c04b86b10d9a1b3c1b18607299209fc1ae89130792012c0b68cc4812f019c2fa87250e8d019e0c18005071a1a9c0088a8b0e224bec1c380992a46091c4d3809d0c9e1cf469382c1030d0066002862d034a0e1c00c80992fa2091a00cc6d30022009417480970d4e2a2c388801900ce02061ae891306f2057a033c0190da6004401282e9012e0e1cadc8005034a18b41c687290d4e2a2c38886cf284e5d0409682711a4e01644e8849102ea020c040814529c602d40f494cd009e0d64055828f1216195cb0b40198da6004401282e9012e00140d2838d0d4e2a2c388967d12ee1244c11848f0cfe120c1ed89b700ce026c17f97411a4e530400c850d186d026e0088005034a0ba4033862d071a1c44489971b0d0e193c04d84a5048d026e00882e91226242c0258c36812f00440028061834a1492012c0ad0d6e0184073869509621b7c44e809b012e001406e838d034a0e1ca138067004a2b9c3f18be2804b1c3401240ad8136025c03080e7000a0e3457887e3284e30e204dc0110f4901860738097000a037434a86d305d20d0c1c6806101ea2b9435b81a510c20e1c386847901362ed2030c1270c5a046404b86cf071a0cf4073800501ba1a5438886a7070e1f64a13806709fa124424784770792047c16780610c9e0ebc056406180c21b4c186863d13d60e648fa86b70daa22142cb865a823f2f7408f8be2825b1b3c00887112eae18942e789d1036a192c13389a712c2069a093c11901ce24fc07380dd08d2304c23c870d071a2bb435b8695070e026c5ec411981ce025c00281a4804b0b3c01240e781ba1a541c68afb01ce312c3868c3d0d6e11e41c38be701370b3c0ab823b06e217b404d87fe81cf00441c68afb070e2f9c04b8c2d08fe1a9c06e8711187a12c435b80e70d9e06ec6d0816502ee116460d83d53049039e11d82cf0da60ba45e38571072a5b3c45c8c6104d61ffa058c8a10235025e1c3838d012e2a5c04b801116022fb411d82cf0d4e02c4628847f0b3605441b8849510020f249a691fd18ce04146108459186502c658082cf0e1e08ec34a812c812f004406e8507071a025c1678537073a20fc57994a5117a1ff41b681510b35025e06e8387012e02c45f18bdd112e2f9a058c0110da61d849d94097913a47cc28386d3294a0464a4940678022311462584611849006e386801a80230044adc8067002202c40b9855480cf039c0088067027e5fec1548a49012e5e443ae91e7086e3912033cc1b0d4e019a04bc4152d45019e00880e7071a0e2cbfd813f012e12442478475090e120c03f8083010a0fdc20a812703d20b242ea804900ce02ac075847c827f004407393df0d3a5fec058832e81cf039c2658011016214b42a6411b9052012207dc39d01b9039e058837d01f631341c680e70022)))) (q (q (ReplayFast.packedGroup 6 0xe640ab80d52106030404c91b509da320c06291bb047a62fc5e382830136016c2f840c58b524edca398cb280270224598800925fa02240638649018603545f28bfb018a207427685a917b2004ca398c7081ab0e640ab8ee7279e420a063c153028a051c09f811b023e107c15293a7073d024e2fa8bff158a2d3c65280930732030caef88a91dc23b6c2198c8a818b2c7c5f2832317f228cc5fd409397fe32fc5628b4f194a024c66b409b81ee002438986cf2c72151ca5595170136274402e833081631a6416780d680b7016c14d82c0815303d4562408981ba001404480090aa902260b7808881371abc33d80b081130024002808907421c4c04d86cf136e1abc33d81b10366025c015979502e602a4058d5172a4e031c96b83328153002435780670c0a17d497e804904ee06e432c8283115d026e00480050112023c0b780a8812f0024290809a812b000403340658056019445094a91afa03140b181f904b1019603280d907560e1401594af02de058c0b382c101aa06ec021804901621a1c27590fb305646d2032c3ab00560254091963880c70194031903f00ca018c0c88e96812b025401584d70756094204ac09507560e14160802b0e264afca4b816f02c6035414680970d0e20a40c688ed09d613f41014097830e04dc545409587560e14160802b012a04ecb1c92bf292e1be40b7816301aa025c09b82091515025e3438829031a23b4275809682770254015812302321492091c4d7295d00ae0048027000a00aca57816f0aa900ae013800501ba0064004929f070a155400494c3036200ac004800128e61704c16402b8582002c02b804900020d74bf98123023a0d0c808402781ba00640048075004e00ac1d582dd295e125c0f581b7187903d665f8b4f194a074466b402b8012009c06e8019253e03c461e402787060024325949900324a7c01692fd01ba0dd41bb83850056009c6b280f3001500ae5e380090c9600b4a0c87132e96169c22784112bbe00acb6d80d51b421a84355835d086a002c2ec84b9023a082c2a38173201240146ef813b1e1d009e40d835d044a01b4004982d029251ca00cc027001201e43a180190aa503ce1ae8bc70ae20b1200cc0f300f20eb40138009070a0062079c02700ea01e436794c3075a1d0c013800901ea03cc002854c81e72f1c08e903b0a1a0e1402140f1978e2cc463481d11859023e40a808e80f303c4013800901ea1b34079864f04924b1c06e852102d20a8c15381eb00f200140dbcc69185a0a4462540f381e21b3c95580dd004e00249e780f282d3009c00486cf25564f14079c16f0be103c601380090d9e1a04a5381b701ba02a604794c30741009e366802718aa1b3c3638c5901521a441c28af50706033448988b110ba5d9462b40a98226009e01386cf070a03d436380a90d9e2b9436786cd0d8e1ac41c18bc902ee2f145b39205116221743f985af178d02a62588bc8804f03d436786c7004e03c4a9184af01e6512caf5838301521ce495f816901ba047417e900d02a221842758a1327aa134a0b4c50309fe13dc55540a981ea02a406e40f18d8e19fc33a80f102d21242078c6c70d9e0e0c1ae87370e86009c36683dd060613ac0ea820701e2548a0eac6c70d9e0e0c1ae87370d02529c0b7816710c25fa20b4ccfd11ed009e0b487370e861b3c34081d5298604a409592ab00f6009ca5380cf011e03720eac1d502d21cdc07a86cf0d8e0e0c0d29011023a03720eac6cf0d8e0e0c1ae416981ea1b3c36381d50e7205a40eb84b101cd05a607a850309fe05a20ebd1df01e60e0c0d291a483ab1b1c07380f50962037407a86cf0d8e140c08e81d729864aaca2581d483af40b40798383034a40320eac731211906de0db93cf070103d636786cd0d8e018461d8c3f0d220e1457880cd116221741c180f52eca30f2005c0d90015074e38e93710d322dda0e8c1ed0c860a220e7c70302321bf20dfca25000a06fa0e6c69923f106fe22f8cd1049a331a0ddc18d054106de1249422829b4d3443a856d1062071c1568124809b105c0a6804c802300442ef41af905214641a541038e12517a008c011020506b600881d0835700441dd4101802204020d3c0110951069600889388343004431f419d802211220cbc0110f45065600881b6820f004408341938022174205cc01101710636008939e8313004466d40d9802203620c2c0110eb1060e008875e83030044632417f802226f20bec01115fd05ee0088c1e82f300444e0417780222f2a0b8c011166905b60088b1a82d30044559416180222dea0afc01118d9056e0088bea82ab0044618415380222b620a3c011199905160088cb6827f00445b1412d802231ea093c01118e5047e0088c0882370044675405380222e3a007c8a305c20b8c007403380a661a411a8381084e10a4172803280ef1c54242807682331bbc37c97ec8227004462d40ed8022313a073c01118ed027616f81d281371d343a58603300d025e21e84b4811353042aa4079ad1a155203ac00902ce038a033c011071d01860088c4080971aac02540578582022200cc2c10235004600c801100ae000408940578716015a005c2c10015015e00c8b8a807700fc5e34025828e03b200cc0570032009401d805700321b1c3a8869d12120e441c38025071a068457d807517cd00ee3a881a12fb5) (q (ReplayFast.packedGroup 6 0x30c73893e500fe034a00fcbe7187a0374028800d0d8e312c451801f05b20b6c23f81f705fe01bc01d805b024e594c0a88165289e0884978987719bd016e028811d189611fc00686c703ee0ba4362871505fe1a841cd82d300761b4cb298151289e0c4c3ff88030fd21ebc187805b04220d34065401f971603740938699001a1b1c62586a100a20bfc03b86c50e2a0e6c037803b023a315c59885030c9e30b404087e71056514c0f5844f07ea31a41f584ab204e404c25684af0e7e007a040c2d3024e1ff43b3945909de2bec4c98c1a801b312c0848c3d00a20bfc1da80850bd2312c369811d0102046400692ab311a40642a485450bce40547e2852f01d220dc158400d80a20bfc1da80850bd21b4cc46808f202e40642a485451f8a003425b94e3197610dc6f0408f80a20bfc33c944b1209020608e82ff01024074396808e810b014417f85e918960ed40c18109010a331c08e901d2556166a042c183187a01f6281852b237101466258c3d178e01440848c75185a191403e82dd135e31c41c1808507220862042c12717160a7c1c28afa80fb14645f394930c8a11fc38a812700f21ba45c58afb0f7a1bc46348d550b52077c3ae405188fe1b3c4b4806f18ae0d5c5c5807d01b226bc16582dd17ce1e44093869925a6012c0a88c610916187457d80af00a101f623f896917161b3c0378c57024e22846168b3108b2306c0258c610c3a0194bd18be680df00242908d512b1501b6093861d0dc2012c66f4069824e1c743e1805780962c1a028c985166101361ce8078809702dc9db9207045a0f7c025848f00be100405d8442809701347cb83df1a02012a026d20703b2041424180512569011e2e294092e221decaef95bb0e35006600c929e808703b40aa815b078205c201cc6af0d960fc4929403780a605f40e48180804b60e4a528c708023004425e8025029600dc1c492d6806f00940a58043004a0e24112822b00fa00dc01c80110a960094026838502e6049402385fd0c1a08fc4b081e3076e174c8da8e3102b210dc5a04047804a08ac008854b006e00e4112835d070a05cc04e854702d60494026807d010a011c098862b00ae5f540f183b7237605642d94057889a152c2a383e105520fbc1498464809b01f4042804d0049011e01c8025008e021403e822507120d7436885a1009b17d430281730261011e012814b00870e241b24039804a105c10986fb046609bc06f8135009a0bec17b894b0bb21b44a19862b04ee18344b140378022151c2a594192a320044023854b0a8e00ac0b780e3006e0d540524037802200142a3854b283200940648462804b00941158046804b00e4021835d05d250ec10580110a96037c012854707060004a6183b52ffe19fc0b9816f09c203745f38c4b02ae00dc2868c3c806f424c7db8f291bda03942048036808712f4008403980720094036831b072200442a3854b00de0ea40e2973102d601240c480690016015c0a181bb0086025cbf983270d6e1cbc23c8fa11b4a44b417693e880d300440d9854b02e601a2037c0110366019c25d810e80db00442a580a10556019c0b981b300d1009601280f7028212ec00840258022004c01285470a96011c03e8233044a0d3c02480670e2e0b7427385fd0c0a09244b080970506045c5984047802212ec10f8010807300441aa84c5043d0096008814b004a03dc117806d2e2d009603782790022004c2a3854b004a44747c191b90072037ca1d85d3048204840d440398092085401c80eb1b261bcc37586fb0b1e174c8dd901d0812011c09793cc804b00440098025268d01beb9880110026151c2a5806f009246e404bc1af028501be008801306fe00961c184bd06b90046058809702964be404d964f2cfa5944af58c9f004a0d6c000801105062cc2008c35b0dd60704451839307120042012d5eb0de6025c64f814b036a01fcb3e964f018202c41a892f9013600949f283530dd61bccbae9775062e07f42fa86051146258cb2f827700dd0096af59651193e00940a592f9078e03142e985d501ba14ac0cd8116818b14ac06240c1812e026caf586eb2f561d2423f860302de1392058c09702964be404d96512bd605bc14c86f3004a0e8406e409b92ea0cf405886f90dd6488cb1388a302de14940df809b01b902c6063979301625732034c10f069e0afc1c4841300d20302063c14b2e3e06d2062d32d1859030602482a90bbd02c61a995ea812f025c23940a98b8a0d1a043c087285902861d5801281373c0484a818b1c69004616080110091025e37c9628812700a4050826503c1022659394a91779020608e8f8480f3254445e94d125de480a037c1ab0376010c16080490d0e0d2c0e697f280b70474281819e807f0064a384027875a004a00bcda125a6059403740138012004c24c80790cea22843898379002e2f1c01f93a92039005e004801301021262009c0890026005c04b8ac4802f004c044800925fa005c04b80a9197e2d3c66b8bc707d6030cbca8027298200ac0494027804e0e9c2aa40279de643b444193cf03b9005e0098089012e3292009c089004e022400492fd0e26031c0098a6515a62abc55d8a810c92156420f850901620fac53880171032219422a84030ff606f45e394f90d9e17e200bc41f0c920d7c00b401380124bf404480c70996004c65a8b4717f2) (ReplayFast.packedGroup 6 0x1854024865b110e1da49b88052809316a42d583391711010630a855705ce196c0b0816d0876221201fc011002e0014389803b070a1a8405b80bd130a193c4b78425007e1c0c247803d84c20f6c02e803c807f1094350844307b64c640fd82608023004401d8033016e02f4318812506d600fc50d8446807f071c1e4803e802300ec1c280170d4202dc05e8041038633c42e5858507aa183411f8245009e25cc0858da1092204340c98115000a000c1bf83b300220c0c0d34041817a01042214003800612f40c140418792071c019803f8d06014a01ec09902e900eea178017097e548c00b86c7070a060c01d82ad0d921b2c35080b70dce00f41bf83b3102646ea01ec4fb016e02f4318823f04ee148c305836b09ba2e2201dc0170d8e1b2c33f83850d42094c01d816f0922052c0088cfd0dca012413480b300d60dfc1d983d08077005c36486c70d960e1401980bd04a612fc0c1804904d2548c26184c10dd61b9c059837f076648748a08e312322437c8dd911d027a03842db8a28806702dc5c34017816e2e1c30a8b8d0b6a02dc00b80bd00664fc401cc3c9088500ce30a884f11621c74029402f89fa1144376402b8376228409686390056019ca5481511b0e059c06e815f01da1aec289872b117a4a5c03095af083e0552015c0dd037600ac0af8d87012900ae0dd88a1025a00ac0178383033900be0dd88a1025a162c174817d0c3605fc0bc827905fe4a846c988c1007221a443a80e70b5e5c74bb486b523760acc15a83fb0b9e159c07e911d00be46bc47a82fb232100ae0dd83a9012900a625e80d880330064002800a804f00a4013800a8053147c1dc851b08d9009e1dc81a5003a24cc4a44025899613acc05401d8d220f62003c00700561e92003c007004e00fc0438524800f001c01587f90015001e00e8279000d007613c800b004a0abc00e8009070a027c343402580ca00bca618279003a0024012873f01ba00bcb3e80d90da61cf400f80650e2e0d9c005800306ee05cc019803d007606640c780291d023c944ba80ef019e015404982ef20a500ee7868fa91ff2377407f96a7099a02340ae4029807a06640c78e8112ea03bc06780550052080401d403d9ff6063c834403b831e419c82e8531060e2da2019cffd20d63dac8bb803312ea03bc06796a700aa00a4049879b0402443c3fb913305de0972019cffd20d6062c764402f803a009439f80dd005e0ddc02c402f80ca09e401795d3131605d2017c065003a009439f800b00060024094812b010600bc1f6813701b6309a012c06501ba009401982092556018a019c02500ca037413c8033279e095a019c0d300f604a2012c27929820374012816f042d009603294c2803f0004005401d805609e4005800700920abc1c280ab0015003e0ab800e8033002405f40178d220402007d21906de178c90d400d8a1a0b0a005c00b17ce0e0c0058017001a049c63a8b8b17ce00ac34c8065001e315c45988b109d64d341c28afb003e2cc400c83ad04920364350801d0096306c2998c3c803b005c63a864f15f62f1c166812718c25c2c00e81c9291e287402083c9223216a418286790ad1007e0939889001a13ac9858c2c801f0034093871f0e3a13ac036400b8016003c00680dd02ae005c0938c7531122e2c0098699059e0e4461e94010bc20b0a007c00b001a03740ab8017024e31d461e801301a20e4460d838900962becc288c608017005c0078b8b001631d2007c0dd001a049c167800f0bc6178403684eb08a5003e093800d01ba558c455883d2426089c62b400b803e1b3c389800d099617e423b8389001e002c35181c7004a00b62929740804b037457d823b001a055c01294951661009657d800d024e200416387d109d61a1c12d400b803e0e2436780dd001a132c09380d9064e5eac450806907220a14005401f801a03741b38127178e00ec16998d118ad005e06e8017001a20fc5f3401781ba00342898127002e22f494287691836012c9b88c60802f005c06e800d0a2652249728b311b0e31a200bc0dd178e00342898127002e30f460d88c3306d005e5e3801701ba00345f382b91879005e1c2804b01ba2f1c35f800d0a26049c43d88bd0ed20e0c00b847917161da43848ab504f9005e0938b9f240a2c2a007c12700ae0ffa006c01f187a003c019805105fe312c01292d301ba4aac006952508fe1c5408e80d9007603cc80e86af0e86005a007c03300a20bfc06e800d001e061401685e9076a01f2019c0252ac2312a012c791003f315c007cc4b001e01d4c448127001a31c4348805105fe059cab08383070a0364019831f06ba15c41c8901100d222ac8f98025199e047456d400f803e003402882ff001e62342bd800d00a20bfc4a1802d023a17a438a8c7103e221ec45f87e913ca2de43578379076a407200fc01f001a014417f800f128600b408e988d0bd231c42a2803d03e221ec45f87e913ca55945bc403d80a200b408e8127001a31c4605803d2aca2eca00fc00d00a20bfc007988d0bd2007a016c00d18e201445fd81f1199d007e06c89ec801f014417f800900de1484c0286cd06c6182c06e8c3d185a352c634400d9896356c3508c4b001a003c0068c4b02ce166a007c6c7001d003606e800d00a20bfc00f82790762312c01d86c7187a03c4616811d08fe1a84325802d0272))) (q (ReplayFast.packedGroup 6 0x16a419e854d103a1d145f28033015207ac18d8be3176a155c362849e802b003c0018bdd002a004431c800f0006006c30b9864802b003cc258003800e003400887090796000c619841f070a2c040008b910d32005459b98a50472240c6338111240d005600380030022132c1498c33070a2c040008b91188611e420f8709240a22c4455883d09b20544a548bcd0772040c42d8c6f18ce193402340038002004400384cb05260f2c30b80150d7a4d9c23c88bf117a20b43b4802316fe000c06e841f0042176c588815129522d9c08e84ad07d62e2432680cd003a011c34b40238022001c1e59367117a1da4b454015870a004400384cb05260f2c6118af11702107c34c9205002a22cc4a481510cce1afc1f380888037004434c8030802f005c0178010802f11845ed800f8022003c00080170022185c00d8c2716fe004c34c80dd0722055ca03401b80020d9c00d825300cd006e06e80010006005c26580110c2e0f040118b2b00360e540168bc0804700040118003801a000c5714023802e004c1c8801b82ae004430b803c801f003c06e401781f2005a00ac0150cc2197494984d8802b61d44a480151155005e00680111866005c30b801b18f21a440e588b3016e319cbf8814c80370034008802518ba30cc00b86170002000c05b86a1097a1a64b458c670fb222cc2ab814d143e16a42d58b3718de1b2442695130e06633c1f6401786ce0252007c4fd0045003600d80010022009c3df8017001a037427681570056144400787ef0722004c5c2402b96fe029c3f74027801a006c00389e0802f005c46b401b81ba0044013801b002e00343d4804515e600a690288ab23e660a461a402785e2003200dc3850036005c628800d002213b40008b910d32185c39188ab107a2fb406e815709aa30ca00dc385002e004430b800100362e0c5ef801faac622ac8f982d480370044006888109a1005e1de800d0002006401484f51ab6004430b801d115647cc22d8c333022308a008c03b002e0044076800100a603740aa801b025a0184ab0815b033a0b3cbee88208023000406e8061003604b402980a302b60e1400d812d00c2012c029817d003604b406e80610146056c23c86bd0c721c2c0138155004205c400f8177034206b41669217117e1fa4416801125be12b40f5926f020d007e06e80610d9652a46c382dd0752125c038815e8037001c01580ed00021ca400d8035016e02e40c0855700a61a6c01d806102b6037400f828b02ed00ae0998027804e1ca4003801b01ce000404a8053016e1a540c080b90b6a00ac0bb96cb114a05340aa402b81ce009c39480070036036404a80b701720004029815b114205c403080dd003e022c02080ec804f039c00080530d2a04b435986390e16036403080490226010c45f885d006e1b74013802b070a056c1678d9702be012c02680ed02aa102c22d81712fce0032026c0a301b9012e27a850b005203b201bc061025a055428a803680930184073800100a61a540968501302622fc42e80372609010e9458154807700ec0aa40378b52000401b812d000e001400d93b7030216d42d580e702be1a8436384812f225d2c38183ed2bbe496cc67814f091a5b8422180b5009d00de2d4803701ce16d4024403780861a842d48037039e1b240af85ab009306049db8016806f1a8435e87290e16055431d85a90002014c0768479083e005c21693b703021a6c2d585b902be1b2438186fd03061cacc0a85db0afa14bc45f88bd09e6054411b836910b6271c425815b02ee0b2c16887c9070a361c1c081f3032e00dcad4818d0636440a021c155097a00ee2308112804b14bc2658183156e0092017c0dd09fa14bc00381830049008e0ab84eb08a2008a00dc12d001a006c23481128037004c0068619003e05dc4f080dd072200640048061035a03b4362803b0a1a107400d80e710820e7a00fc0dd002600641d78042801b05ec06e80491842012c5ec801f16fa0b3c0268c13005e004c60883910a1a00342b2402f80962f640268c1302ae002c60a8195005d01360248c2100320102025c049000e3082024c00b02f6012402580dd0746276c1c18b7d17721a64a548d8702ce306460986bb0a262522025c0dd0002012402581a309ea05ec026869916f901361a4817a80970134c1c88bd0ed200040bd968b16f90126024804b09ea00a406e804d8a26304a025cbd902f60374026809080932f6407d801f02f62f64024807916f901262828c1480831e94a178035001500fe5f0893b1655007600e871c805300a40b788f28053154c014854e807b1a64a03403b8a1a055c23c86b705a6006c08e8395291a1f9c415842e8073039c01c8c59189a13ac06e803b02ae00ba01dc00717d100e6626800717d2037461f8013072200d407381e7071222ac0394035800e0252006c4ed31362f640068b7c80671b34227401782aa116c0bd40118fba0602001c0bd007200cc00185a905ce014a001c0110076005c00182bb057a10043508703039e0e1405e863108865f4401e4003802200ec00b86a1017a18c401a803f00061bfc2c4941708865f442f9842105f100d601a8011055a0e1401985a9282e10645018040807f005c1c280112a2e00d4131803b0d4202f431887030dfa01740c1854f2a4217cc4e78192806b004413182ad006618c401f9517006a) (q (ReplayFast.packedGroup 3 0x1604a8005285e0032002c009000a000c62880030022185c00f80448013004430b800900060114ab188b30002309403380110006011434c800d0c2e02dc623814d0b5260bca398461188900260048011001a0374002800128264b4c34b815130ea22ac90994dd1aee261404a40098022003406e8019000a26740009413170a1a5c6299875007e19ac4c28af4800b02b4006800317be549427a801b0022185c00c8bdd17da0f2cc324003801a004430b87090996003c00b800300362f8400a8bed000200145b98bdd08f2002401c80950d6e02dc5f182eb1162074a004c0dd17ba11e4009839117b60024a398d650902) (ReplayFast.packedGroup 1 0x58009000a001c001801101ba00040068c5115e600a45c1400d800a55840064009870a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37303 : (runProg 6 (evenMask 217) (s37303,get4 s37303 0) p37303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h94 h96 h103 h106 h107 h110 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37303 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3594,(R Z7237 u64 64),(R u1 Z4 1)⟩,⟨Z964,(R Z4552 u103 103),Z964,Z964⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5566,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2743 117),Z6790,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z171 68),Z3809,Z7368,(R u68 Z171 68)⟩,⟨Z1137,(R (R Z4975 u79 79) u120 120),Z1137,Z1137⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5658 u103 103),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2938 121),Z6920,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4154 u107 107),(R Z7488 u64 64),(R u1 Z398 1)⟩,⟨Z1344,(R (R Z5126 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2407,(R Z6030 u74 74),Z2407,Z2407⟩,⟨Z3101,(R Z7035 u64 64),Z3101,Z3101⟩⟩,⟨⟨Z711,(R (R Z4424 u32 32) u96 96),Z7685,Z711⟩,⟨Z1499,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1499,Z1499⟩,⟨Z2607,(R Z6491 u64 64),Z2607,Z2607⟩,⟨Z3375,(R Z7143 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,Z7269,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4634 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),(R (R Z5597 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),Z6827,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3860,Z7404,(R u65 Z214 65)⟩,⟨Z1176,(R Z4996 u79 79),Z1176,Z1176⟩,⟨Z2198,(R Z5726 u103 103),Z2198,Z2198⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6941,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z515,Z4224,Z7544,Z515⟩,⟨Z1375,Z5233,Z1375,Z1375⟩,⟨Z2430,(R (R Z6154 u74 74) u110 110),Z2430,Z2430⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7054 u74 74),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z729,(R (R Z4445 u32 32) u96 96),(R (R Z7729 u64 64) u110 110),Z729⟩,⟨Z1571,(R Z5389 u107 107),Z1571,Z1571⟩,⟨Z2661,(R (R Z6698 u64 64) u110 110),Z2661,Z2661⟩,⟨Z3424,(R (R Z7171 u64 64) u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3737,Z7296,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4696 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z5623 u32 32) u96 96) u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2818 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z281,Z3884,(R Z7433 u64 64),Z281⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5029 u79 79),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u106 Z2282 106),(R Z5794 u107 107),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 Z3013 57),Z6974,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R Z7604 u64 64),(R u4 Z566 4)⟩,⟨Z1397,(R Z5254 u120 120),Z1397,Z1397⟩,⟨(R u40 Z2469 40),Z6242,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3254,(R Z7079 u74 74),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4463 u32 32) u96 96),(R Z7811 u64 64),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R Z5436 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2690,(R Z6733 u74 74),Z2690,Z2690⟩,⟨Z3493,Z7190,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,Z7330,(R u4 Z154 4)⟩,⟨(R Z1102 u30 30),(R Z4925 u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u40 Z2038 40),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u57 Z2917 57),(R Z6899 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4092 u79 79),(R Z7464 u110 110),(R u4 Z345 4)⟩,⟨(R u121 Z1277 121),Z5070,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u110 110),(R Z5853 u120 120),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3076,(R Z7005 u110 110),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z632 78),(R Z4354 u120 120),(R Z7656 u110 110),(R u78 Z632 78)⟩,⟨Z1444,Z5305,Z1444,Z1444⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6342,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3315 u96 96) u120 120),(R Z7109 u74 74),(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨Z911,Z4506,(R Z7848 u64 64),Z911⟩,⟨Z1761,(R (R Z5514 u32 32) u96 96),Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z6755,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3566,Z7215,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7243,(R u1 Z11 1)⟩,⟨Z969,(R Z4602 u107 107),Z969,Z969⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5582 u120 120),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2748 117),Z6797,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z175,Z3828,Z7380,Z175⟩,⟨Z1155,(R (R (R Z4983 u32 32) u79 79) u96 96),Z1155,Z1155⟩,⟨(R u106 Z2164 106),Z5682,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),Z6925,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4174 u120 120),Z7503,(R u65 Z430 65)⟩,⟨Z1351,(R Z5140 u103 103),Z1351,Z1351⟩,⟨Z2412,Z6042,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7039 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z715,(R (R (R Z4433 u32 32) u96 96) u107 107),Z7698,Z715⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R Z5347 u32 32) u96 96),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2611,(R Z6518 u110 110),Z2611,Z2611⟩,⟨Z3382,(R (R Z7151 u64 64) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7276,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),Z4650,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2785 117),Z6836,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,Z3868,Z7411,Z228⟩,⟨Z1180,(R Z5000 u79 79),Z1180,Z1180⟩,⟨Z2212,(R Z5731 u103 103),Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z6945 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4240 u120 120),(R (R Z7563 u64 64) u110 110),(R (R Z544 u79 79) u107 107)⟩,⟨Z1381,(R (R Z5239 u32 32) u96 96),Z1381,Z1381⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6166 u64 64) u74 74),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3211,(R Z7065 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4450 u32 32) u96 96),(R Z7781 u64 64),(R (R Z781 u14 14) u32 32)⟩,⟨Z1590,Z5401,Z1590,Z1590⟩,⟨Z2666,(R Z6713 u74 74),Z2666,Z2666⟩,⟨Z3443,Z7176,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3743,Z7302,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4719 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5627 u32 32) u96 96),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2822 53),(R Z6885 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z304,Z3914,Z7439,Z304⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5035 u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2293 u107 107),(R Z5801 u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R u121 Z3027 121),Z6979,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4306,(R Z7628 u110 110),(R u68 Z589 68)⟩,⟨Z1418,(R Z5265 u103 103),Z1418,Z1418⟩,⟨Z2490,(R Z6278 u110 110),Z2490,Z2490⟩,⟨Z3259,(R Z7084 u74 74),Z3259,Z3259⟩⟩,⟨⟨Z882,(R (R Z4467 u32 32) u96 96),(R Z7817 u64 64),Z882⟩,⟨Z1712,(R (R Z5440 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2701,(R Z6737 u74 74),Z2701,Z2701⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7339 u110 110),(R u4 Z158 4)⟩,⟨(R u94 Z1113 94),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u40 Z2044 40),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2921 57),Z6903,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),(R (R Z4108 u79 79) u120 120),Z7471,(R u40 (R u4 Z352 4) 40)⟩,⟨Z1288,Z5103,Z1288,Z1288⟩,⟨Z2350,Z5860,Z2350,Z2350⟩,⟨Z3087,(R Z7015 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z645,(R (R Z4370 u32 32) u96 96),(R Z7663 u110 110),Z645⟩,⟨Z1464,Z5320,Z1464,Z1464⟩,⟨Z2576,Z6382,Z2576,Z2576⟩,⟨Z3331,(R (R Z7114 u74 74) u110 110),Z3331,Z3331⟩⟩,⟨⟨Z916,(R Z4524 u103 103),(R Z7852 u64 64),Z916⟩,⟨Z1779,(R (R Z5518 u32 32) u96 96),Z1779,Z1779⟩,⟨(R u53 Z2729 53),(R Z6763 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3575,(R Z7223 u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R Z7247 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z4612 u107 107),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1854 68),(R (R (R Z5589 u32 32) u96 96) u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z6805 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3833,(R (R Z7394 u64 64) u110 110),(R u1 Z182 1)⟩,⟨Z1161,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120),Z1161,Z1161⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z5696,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u57 Z2947 57),Z6930,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4182,Z7510,(R (R Z462 u14 14) u42 42)⟩,⟨Z1365,(R (R Z5195 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2416,(R Z6086 u110 110),Z2416,Z2416⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7044 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z719,(R (R Z4437 u32 32) u96 96),(R Z7704 u64 64),Z719⟩,⟨Z1553,(R (R Z5351 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2635,(R Z6532 u64 64),Z2635,Z2635⟩,⟨Z3390,(R Z7156 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R Z7286 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),Z4672,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1931,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1931,Z1931⟩,⟨(R u117 Z2789 117),(R Z6855 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z256 78),Z3876,Z7423,(R u78 Z256 78)⟩,⟨Z1192,(R (R Z5009 u79 79) u103 103),Z1192,Z1192⟩,⟨Z2248,(R Z5738 u103 103),Z2248,Z2248⟩,⟨Z2999,Z6957,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4264 u32 32) u96 96),Z7567,(R u4 Z551 4)⟩,⟨Z1388,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1388,Z1388⟩,⟨Z2455,Z6186,Z2455,Z2455⟩,⟨(R Z3235 u64 64),(R Z7069 u74 74),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z797 78),(R (R (R Z4455 u32 32) u96 96) u120 120),(R Z7791 u110 110),(R u78 Z797 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5413 u120 120),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2672,Z6719,Z2672,Z2672⟩,⟨Z3469,Z7181,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3750,(R Z7306 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1070,Z4732,Z1070,Z1070⟩,⟨(R u40 Z1986 40),(R (R Z5631 u32 32) u96 96),(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨Z2866,(R Z6889 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4056 u79 79),(R Z7443 u64 64),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1244 57),(R Z5044 u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2316,(R Z5819 u120 120),Z2316,Z2316⟩,⟨(R u121 Z3040 121),Z6985,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z599,(R Z4326 u103 103),Z7634,Z599⟩,⟨Z1423,Z5289,Z1423,Z1423⟩,⟨(R Z2503 u110 110),Z6302,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3291,(R Z7095 u74 74),Z3291,Z3291⟩⟩,⟨⟨Z890,(R Z4478 u107 107),(R Z7827 u110 110),Z890⟩,⟨(R Z1736 u42 42),(R Z5476 u107 107),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2714 u120 120),(R (R Z6744 u74 74) u110 110),(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3531,Z7200,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3797,Z7344,(R u68 Z163 68)⟩,⟨(R u94 Z1119 94),(R (R Z4948 u79 79) u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u40 Z2052 40),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z2928 57),Z6908,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4118 u79 79),Z7480,(R u68 Z366 68)⟩,⟨(R Z1310 u30 30),(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5962,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3092,Z7020,Z3092,Z3092⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4378 u103 103),Z7671,(R u94 (R u78 Z686 78) 94)⟩,⟨(R Z1472 u30 30),Z5326,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2585,Z6422,Z2585,Z2585⟩,⟨Z3351,(R Z7119 u74 74),Z3351,Z3351⟩⟩,⟨⟨Z940,(R Z4532 u103 103),Z940,Z940⟩,⟨(R Z1815 u107 107),Z5525,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2735 53),Z6779,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3582,Z7227,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,Z7262,(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4622,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,(R (R Z5593 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2756 53),Z6821,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3841,Z7398,(R u65 Z207 65)⟩,⟨Z1167,(R (R Z4991 u79 79) u103 103),Z1167,Z1167⟩,⟨Z2191,(R (R (R Z5721 u103 103) u107 107) u120 120),Z2191,Z2191⟩,⟨(R u57 Z2953 57),Z6935,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z493,(R (R Z4203 u32 32) u96 96),(R Z7535 u110 110),Z493⟩,⟨Z1370,Z5203,Z1370,Z1370⟩,⟨Z2420,(R Z6106 u74 74),Z2420,Z2420⟩,⟨Z3158,(R Z7050 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z723,(R (R Z4441 u32 32) u96 96),Z7716,Z723⟩,⟨Z1567,(R Z5368 u103 103),Z1567,Z1567⟩,⟨Z2649,Z6646,Z2649,Z2649⟩,⟨Z3417,(R (R Z7167 u74 74) u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3729,Z7290,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1027 53),Z4683,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1942,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1942,Z1942⟩,⟨(R u53 Z2808 53),(R Z6868 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3880,Z7429,(R u78 Z268 78)⟩,⟨(R Z1207 u32 32),(R (R Z5022 u79 79) u107 107),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2268 u42 42),(R (R Z5749 u103 103) u120 120),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3003 57),Z6968,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4282,Z7586,(R u4 Z560 4)⟩,⟨Z1392,(R Z5247 u103 103),Z1392,Z1392⟩,⟨Z2461,Z6224,Z2461,Z2461⟩,⟨Z3244,(R Z7074 u74 74),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4459 u32 32) u96 96),(R Z7795 u64 64),(R u65 Z840 65)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5431 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2679,Z6728,Z2679,Z2679⟩,⟨Z3475,Z7186,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,Z7318,(R u4 Z146 4)⟩,⟨(R Z1097 u30 30),(R Z4914 u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 Z2032 40),(R (R Z5635 u32 32) u96 96),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u40 Z2878 40),(R Z6894 u74 74),(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7457 u110 110),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R (R Z5052 u79 79) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2321,(R Z5834 u120 120),Z2321,Z2321⟩,⟨Z3072,(R Z6991 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z618,Z4338,(R Z7639 u110 110),Z618⟩,⟨Z1436,Z5300,Z1436,Z1436⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6330,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3311 u120 120),(R Z7104 u74 74),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z899,Z4490,(R Z7832 u64 64),Z899⟩,⟨(R u106 Z1746 106),(R (R Z5509 u32 32) u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2718 u120 120),Z6749,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3546,(R Z7211 u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3803,(R Z7352 u64 64),(R u68 Z167 68)⟩,⟨Z1129,(R Z4967 u79 79),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R Z5651 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),Z6914,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4140 u32 32) u96 96),(R Z7484 u110 110),(R Z384 u104 104)⟩,⟨(R u94 Z1319 94),(R (R Z5122 u32 32) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2403,Z6018,Z2403,Z2403⟩,⟨Z3097,(R Z7030 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z707,(R Z4408 u120 120),(R Z7681 u64 64),Z707⟩,⟨(R u94 Z1479 94),(R Z5336 u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2601,Z6466,Z2601,Z2601⟩,⟨Z3357,(R Z7125 u74 74),Z3357,Z3357⟩⟩,⟨⟨Z954,(R (R Z4540 u103 103) u120 120),Z954,Z954⟩,⟨(R u4 Z1822 4),(R (R Z5538 u103 103) u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2739 117),Z6785,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3587,Z7233,Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7239,(R u1 Z8 1)⟩,⟨Z966,(R Z4594 u107 107),Z966,Z966⟩,⟨(R u4 Z1833 4),(R Z5568 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2744 117),Z6791,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z172 68),Z3823,(R Z7369 u64 64),(R u68 Z172 68)⟩,⟨Z1146,(R (R (R Z4979 u32 32) u79 79) u96 96),Z1146,Z1146⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5659 u103 103) u120 120),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2940 121),Z6921,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4158,Z7489,(R u65 Z424 65)⟩,⟨Z1346,Z5130,Z1346,Z1346⟩,⟨Z2408,Z6034,Z2408,Z2408⟩,⟨Z3102,(R Z7036 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z712,(R (R (R Z4425 u32 32) u96 96) u103 103),(R Z7686 u64 64),Z712⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R Z5344 u32 32) u96 96),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2608,(R Z6492 u64 64),Z2608,Z2608⟩,⟨Z3376,(R (R Z7144 u64 64) u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7270,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4636 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2762 53),(R Z6828 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3861,Z7408,(R u65 Z218 65)⟩,⟨Z1177,(R Z4997 u79 79),Z1177,Z1177⟩,⟨Z2204,(R Z5727 u103 103),Z2204,Z2204⟩,⟨(R u121 Z2976 121),(R Z6942 u110 110),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z517,Z4228,Z7550,Z517⟩,⟨Z1377,(R (R Z5235 u32 32) u96 96),Z1377,Z1377⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z6157 u74 74),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨(R Z3183 u30 30),(R Z7055 u74 74),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z758,(R (R Z4446 u32 32) u96 96),Z7730,Z758⟩,⟨Z1572,Z5390,Z1572,Z1572⟩,⟨Z2662,(R (R Z6700 u64 64) u110 110),Z2662,Z2662⟩,⟨Z3425,(R (R Z7172 u64 64) u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7298,Z88⟩,⟨(R u117 Z1058 117),Z4704,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z5624 u32 32) u96 96) u107 107),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2819 53),(R Z6882 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z301,Z3885,Z7435,Z301⟩,⟨(R Z1231 u120 120),(R Z5030 u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u106 Z2284 106),(R Z5795 u107 107),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3014 57),Z6975,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4291,Z7615,(R u68 Z577 68)⟩,⟨Z1398,(R Z5261 u103 103),Z1398,Z1398⟩,⟨(R u40 Z2472 40),Z6246,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3256,(R Z7080 u74 74),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4464 u32 32) u96 96),(R Z7813 u110 110),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R (R Z5437 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2691,(R Z6734 u74 74),Z2691,Z2691⟩,⟨Z3495,Z7191,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,Z7332,(R u4 Z155 4)⟩,⟨(R u94 Z1104 94),(R Z4930 u79 79),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u40 Z2039 40),(R (R Z5640 u32 32) u96 96),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u57 Z2918 57),(R (R Z6900 u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4096 u79 79),Z7465,(R u4 Z346 4)⟩,⟨(R u121 Z1279 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2345 u110 110),Z5854,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3078 u64 64),Z7006,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4362,Z7657,(R u78 Z633 78)⟩,⟨(R Z1445 u96 96),(R Z5308 u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6348 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7110 u74 74),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z913,Z4512,(R Z7849 u110 110),Z913⟩,⟨Z1765,(R (R Z5515 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u53 Z2725 53),Z6756,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3568,Z7216,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,(R Z7244 u110 110),(R u1 Z12 1)⟩,⟨Z970,(R Z4604 u107 107),Z970,Z970⟩,⟨(R u4 Z1838 4),(R Z5583 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2749 117),Z6798,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3829,(R Z7382 u64 64),(R u1 Z176 1)⟩,⟨Z1157,(R (R (R Z4984 u32 32) u79 79) u96 96),Z1157,Z1157⟩,⟨(R u106 Z2176 106),(R Z5683 u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2944 121),Z6927,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4175 u120 120),Z7505,(R u65 Z431 65)⟩,⟨Z1358,(R (R Z5161 u107 107) u120 120),Z1358,Z1358⟩,⟨Z2413,Z6046,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7040 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,(R (R (R Z4434 u32 32) u96 96) u107 107),Z7700,Z716⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2613,Z6526,Z2613,Z2613⟩,⟨Z3384,(R Z7153 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7277 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),Z4656,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u103 103),(R (R (R Z5603 u32 32) u96 96) u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2786 117),Z6837,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3873,Z7412,(R Z249 u14 14)⟩,⟨Z1181,(R (R Z5004 u79 79) u103 103),Z1181,Z1181⟩,⟨Z2214,(R (R Z5734 u103 103) u120 120),Z2214,Z2214⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6947,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4244,Z7564,(R (R Z545 u79 79) u107 107)⟩,⟨Z1384,(R (R Z5240 u32 32) u96 96),Z1384,Z1384⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R Z6168 u64 64) u74 74),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨(R Z3232 u64 64),(R Z7066 u74 74),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4452 u32 32) u96 96),Z7788,(R (R Z782 u14 14) u32 32)⟩,⟨Z1592,Z5402,Z1592,Z1592⟩,⟨Z2667,Z6714,Z2667,Z2667⟩,⟨Z3445,Z7177,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3745,(R Z7303 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4720 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z1981 40),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2843 117),(R Z6886 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z306,(R (R Z3922 u32 32) u96 96),(R Z7440 u110 110),Z306⟩,⟨Z1235,(R Z5036 u79 79),Z1235,Z1235⟩,⟨Z2295,(R Z5802 u107 107),Z2295,Z2295⟩,⟨(R u121 Z3029 121),Z6980,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4318 u32 32) u96 96),Z7630,(R u68 Z590 68)⟩,⟨(R Z1419 u32 32),(R Z5267 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2499,Z6286,Z2499,Z2499⟩,⟨Z3260,(R Z7087 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z885,(R (R Z4468 u32 32) u96 96),Z7824,Z885⟩,⟨Z1724,(R (R Z5441 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2706,(R Z6740 u74 74),Z2706,Z2706⟩,⟨Z3505,Z7197,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3791,Z7340,(R u68 Z160 68)⟩,⟨Z1114,(R Z4940 u79 79),Z1114,Z1114⟩,⟨(R u40 Z2046 40),(R (R Z5644 u32 32) u96 96),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2922 57),Z6904,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R Z4112 u79 79),Z7472,(R u40 (R u4 Z353 4) 40)⟩,⟨Z1290,Z5113,Z1290,Z1290⟩,⟨Z2351,(R Z5864 u120 120),Z2351,Z2351⟩,⟨Z3088,Z7017,Z3088,Z3088⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4371 u32 32) u96 96),Z7665,(R Z651 u79 79)⟩,⟨(R Z1469 u30 30),Z5321,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2581,Z6394,Z2581,Z2581⟩,⟨Z3337,(R Z7115 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z917,(R Z4526 u103 103),Z917,Z917⟩,⟨Z1782,(R (R Z5519 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u53 Z2731 53),Z6767,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3577,Z7224,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7258,(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z4614 u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z6817 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z186 1),Z3835,Z7395,(R u1 Z186 1)⟩,⟨Z1163,(R (R (R Z4988 u32 32) u79 79) u96 96),Z1163,Z1163⟩,⟨(R u106 (R Z2186 u74 74) 106),(R Z5698 u120 120),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2948 57),(R Z6931 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4187,(R Z7511 u64 64),(R Z464 u42 42)⟩,⟨Z1367,(R Z5197 u103 103),Z1367,Z1367⟩,⟨Z2417,(R Z6098 u64 64),Z2417,Z2417⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7046 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z720,(R (R Z4438 u32 32) u96 96),Z7710,Z720⟩,⟨Z1564,(R Z5352 u103 103),Z1564,Z1564⟩,⟨Z2639,(R Z6600 u64 64),Z2639,Z2639⟩,⟨Z3412,(R (R Z7157 u64 64) u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,(R Z7287 u110 110),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4678 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u40 Z1935 40),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2805 u120 120),(R Z6862 u64 64),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z262 78),Z3877,Z7425,(R u78 Z262 78)⟩,⟨Z1195,(R (R Z5010 u79 79) u103 103),Z1195,Z1195⟩,⟨Z2250,(R (R Z5739 u103 103) u120 120),Z2250,Z2250⟩,⟨(R u57 Z3000 57),(R Z6958 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4266,Z7575,(R u4 Z554 4)⟩,⟨Z1389,(R (R Z5244 u32 32) u96 96),Z1389,Z1389⟩,⟨(R u40 Z2456 40),Z6206,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3237,(R Z7070 u74 74),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z799 78),(R (R (R Z4456 u32 32) u96 96) u120 120),(R Z7792 u110 110),(R u78 Z799 78)⟩,⟨(R Z1601 u96 96),(R Z5414 u120 120),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2673,Z6720,Z2673,Z2673⟩,⟨Z3470,Z7183,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3754,Z7308,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1076,Z1076⟩,⟨Z1995,(R (R Z5632 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u40 Z2869 40),(R Z6890 u74 74),(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R Z4064 u79 79),Z7453,(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5047 u79 79) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2318,Z5822,Z2318,Z2318⟩,⟨Z3052,(R Z6988 u110 110),Z3052,Z3052⟩⟩,⟨⟨Z612,(R Z4328 u103 103),Z7635,Z612⟩,⟨Z1424,(R Z5294 u120 120),Z1424,Z1424⟩,⟨(R (R Z2504 u104 104) u110 110),Z6306,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3293,(R Z7096 u74 74),Z3293,Z3293⟩⟩,⟨⟨Z891,Z4482,(R Z7828 u110 110),Z891⟩,⟨(R Z1738 u42 42),Z5488,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2715 u120 120),(R Z6745 u74 74),(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3534,(R Z7201 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3799,(R Z7349 u110 110),(R u68 Z164 68)⟩,⟨(R u94 Z1120 94),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u40 Z2053 40),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z2929 57),Z6909,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4120 u79 79),Z7481,(R u68 Z371 68)⟩,⟨(R Z1311 u30 30),(R (R Z5119 u32 32) u96 96),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2374 u14 14) u42 42),Z5966,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨Z3094,(R Z7021 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4380 u103 103),(R Z7672 u64 64),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1473,(R (R Z5327 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3352,(R Z7121 u74 74),Z3352,Z3352⟩⟩,⟨⟨Z941,(R Z4534 u103 103),Z941,Z941⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5528 u120 120),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨(R u53 Z2736 53),Z6780,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3583,Z7229,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,Z7263,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4624,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),Z6824,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3854,Z7399,(R u65 Z208 65)⟩,⟨Z1169,(R (R Z4993 u79 79) u107 107),Z1169,Z1169⟩,⟨Z2193,(R (R Z5723 u103 103) u107 107),Z2193,Z2193⟩,⟨(R u57 Z2955 57),Z6937,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z506,(R (R Z4204 u32 32) u96 96),Z7537,Z506⟩,⟨Z1372,Z5206,Z1372,Z1372⟩,⟨Z2421,(R Z6110 u74 74),Z2421,Z2421⟩,⟨(R Z3179 u64 64),(R Z7051 u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4442 u32 32) u96 96),Z7724,Z724⟩,⟨Z1568,(R Z5382 u107 107),Z1568,Z1568⟩,⟨Z2658,Z6677,Z2658,Z2658⟩,⟨Z3418,(R (R Z7168 u74 74) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R Z7291 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4686,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1949,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1949,Z1949⟩,⟨(R u53 Z2809 53),(R Z6874 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3881,(R Z7430 u110 110),(R u78 Z269 78)⟩,⟨Z1209,(R (R (R Z5025 u79 79) u107 107) u120 120),Z1209,Z1209⟩,⟨(R u106 Z2279 106),(R Z5789 u107 107),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u57 Z3010 57),(R Z6970 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4286,(R Z7587 u64 64),(R u4 Z561 4)⟩,⟨Z1393,Z5250,Z1393,Z1393⟩,⟨(R u40 Z2463 40),Z6226,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3245,(R Z7075 u74 74),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4460 u32 32) u96 96),(R Z7796 u64 64),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2681,Z6729,Z2681,Z2681⟩,⟨Z3488,(R Z7187 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R Z7319 u64 64),(R u4 Z147 4)⟩,⟨(R Z1098 u30 30),(R (R Z4917 u79 79) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2033 40),(R (R Z5636 u32 32) u96 96),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z2881 u64 64),(R Z6896 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7458,(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),(R (R Z5053 u79 79) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z5837,Z2334,Z2334⟩,⟨(R Z3073 u64 64),Z7001,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z621 u14 14),Z4342,Z7640,(R Z621 u14 14)⟩,⟨(R Z1441 u96 96),Z5301,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6334 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7105 u74 74),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z903,(R Z4498 u120 120),(R Z7844 u110 110),Z903⟩,⟨(R u106 Z1749 106),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2721 53),Z6750,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3548,Z7212,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3805,Z7365,(R u68 Z168 68)⟩,⟨Z1131,(R (R Z4968 u79 79) u103 103),Z1131,Z1131⟩,⟨(R u57 Z2097 57),(R (R Z5652 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2934 121),Z6915,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z387,Z4142,(R (R Z7485 u64 64) u110 110),Z387⟩,⟨(R u94 Z1325 94),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2404,Z6021,Z2404,Z2404⟩,⟨Z3098,(R Z7031 u110 110),Z3098,Z3098⟩⟩,⟨⟨Z708,Z4416,(R Z7682 u110 110),Z708⟩,⟨(R u94 Z1481 94),Z5338,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2602,(R Z6478 u110 110),Z2602,Z2602⟩,⟨Z3359,(R Z7126 u74 74),Z3359,Z3359⟩⟩,⟨⟨Z956,(R Z4542 u103 103),Z956,Z956⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z5555 u107 107) u120 120),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2740 117),Z6786,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3589,(R Z7234 u110 110),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7240,(R u1 Z9 1)⟩,⟨Z967,(R Z4596 u107 107),Z967,Z967⟩,⟨(R u4 Z1834 4),(R Z5573 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R Z6792 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z173 68),Z3826,Z7375,(R u68 Z173 68)⟩,⟨Z1151,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103),Z1151,Z1151⟩,⟨(R u121 Z2126 121),(R Z5660 u103 103),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2941 121),Z6923,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4166,Z7499,(R u65 Z427 65)⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨Z2409,Z6038,Z2409,Z2409⟩,⟨Z3103,(R Z7037 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z713,(R (R (R Z4426 u32 32) u96 96) u103 103),(R Z7687 u64 64),Z713⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z5345 u32 32) u96 96),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2609,Z6497,Z2609,Z2609⟩,⟨Z3378,(R (R Z7148 u74 74) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3692,(R Z7271 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4642,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2763 53),Z6830,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3862,Z7409,(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4998 u79 79) u120 120),Z1178,Z1178⟩,⟨Z2207,(R (R Z5728 u103 103) u120 120),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z6943,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4232,(R Z7551 u64 64),(R Z540 u79 79)⟩,⟨Z1378,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1378,Z1378⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z6162 u74 74),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨(R u94 Z3199 94),(R Z7056 u74 74),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4448 u32 32) u96 96),(R Z7731 u64 64),(R (R Z779 u14 14) u32 32)⟩,⟨Z1573,Z5396,Z1573,Z1573⟩,⟨Z2663,(R Z6705 u64 64),Z2663,Z2663⟩,⟨Z3428,Z7173,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7299,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1059 117),(R Z4714 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z5625 u32 32) u96 96),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u53 Z2820 53),(R Z6883 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z302,Z3886,Z7436,Z302⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5032 u79 79) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2285,(R Z5796 u107 107),Z2285,Z2285⟩,⟨(R u57 Z3015 57),Z6977,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4298 u120 120),(R Z7617 u64 64),(R u68 Z580 68)⟩,⟨Z1410,(R Z5263 u103 103),Z1410,Z1410⟩,⟨Z2486,Z6250,Z2486,Z2486⟩,⟨Z3257,(R (R Z7081 u64 64) u74 74),Z3257,Z3257⟩⟩,⟨⟨Z859,(R (R Z4465 u32 32) u96 96),(R (R Z7814 u64 64) u110 110),Z859⟩,⟨(R u65 Z1698 65),(R (R Z5438 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R Z6735 u74 74),Z2694,Z2694⟩,⟨Z3498,Z7193,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,Z7334,(R u4 Z156 4)⟩,⟨(R u94 Z1107 94),(R (R Z4933 u79 79) u120 120),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u40 Z2040 40),(R (R Z5641 u32 32) u96 96),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u57 Z2919 57),Z6901,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),(R Z4104 u79 79),Z7466,(R u40 (R u4 Z347 4) 40)⟩,⟨(R u121 Z1280 121),(R (R Z5089 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2346 u110 110),Z5855,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3084,Z7007,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z634 78),Z4364,Z7658,(R u78 Z634 78)⟩,⟨(R Z1446 u96 96),Z5310,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6350,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,(R Z7111 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z914,(R (R Z4518 u103 103) u107 107),(R (R Z7850 u64 64) u110 110),Z914⟩,⟨Z1770,(R (R Z5516 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u53 Z2726 53),Z6761,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3570,Z7218,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,Z7245,(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R (R Z4606 u107 107) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1848 68),Z5586,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2750 117),(R Z6802 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3830,Z7389,(R u1 Z180 1)⟩,⟨Z1158,(R (R (R Z4985 u32 32) u79 79) u96 96),Z1158,Z1158⟩,⟨(R (R u106 Z2183 106) u110 110),Z5685,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 Z2945 121),(R Z6928 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4176 u120 120),(R Z7508 u110 110),(R Z436 u74 74)⟩,⟨Z1363,(R Z5179 u120 120),Z1363,Z1363⟩,⟨Z2414,Z6058,Z2414,Z2414⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7041 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z717,(R (R (R Z4435 u32 32) u96 96) u107 107),(R Z7701 u110 110),Z717⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R Z5349 u32 32) u96 96),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2623,Z6528,Z2623,Z2623⟩,⟨Z3385,(R (R Z7154 u74 74) u110 110),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7284,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z4658 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),Z1924,Z1924⟩,⟨(R u117 Z2787 117),(R Z6838 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3874,Z7416,(R Z250 u14 14)⟩,⟨Z1182,(R (R Z5006 u79 79) u103 103),Z1182,Z1182⟩,⟨Z2215,(R Z5736 u103 103),Z2215,Z2215⟩,⟨(R u121 Z2981 121),Z6948,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,(R (R Z4261 u32 32) u96 96),(R Z7565 u64 64),Z546⟩,⟨Z1386,(R (R Z5241 u32 32) u96 96),Z1386,Z1386⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),Z6170,(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨(R Z3233 u64 64),(R (R Z7067 u64 64) u74 74),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4453 u32 32) u96 96) u120 120),Z7789,(R Z783 u32 32)⟩,⟨Z1594,(R Z5404 u120 120),Z1594,Z1594⟩,⟨Z2668,Z6716,Z2668,Z2668⟩,⟨Z3462,Z7179,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3746,Z7304,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z4724,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z1982 40),(R (R Z5629 u32 32) u96 96),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2845 117),(R Z6887 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z310,(R Z3958 u120 120),Z7441,Z310⟩,⟨(R u57 Z1239 57),(R Z5040 u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2299,(R (R Z5812 u107 107) u120 120),Z2299,Z2299⟩,⟨(R u121 Z3036 121),(R Z6981 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4320 u32 32) u96 96),(R Z7631 u64 64),(R u68 Z592 68)⟩,⟨(R Z1420 u32 32),(R Z5282 u107 107),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6294,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3261,(R (R Z7091 u74 74) u110 110),Z3261,Z3261⟩⟩,⟨⟨Z887,(R Z4470 u103 103),Z7825,Z887⟩,⟨(R Z1734 u42 42),(R (R Z5442 u32 32) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2707,(R Z6741 u74 74),Z2707,Z2707⟩,⟨Z3527,(R Z7198 u110 110),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3792,Z7341,(R u68 Z161 68)⟩,⟨(R u94 Z1116 94),(R (R Z4941 u79 79) u103 103),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u40 Z2047 40),(R (R Z5645 u32 32) u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u57 Z2926 57),Z6905,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4114 u79 79),(R Z7473 u64 64),(R u68 Z361 68)⟩,⟨Z1296,(R (R Z5115 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2356,Z5866,Z2356,Z2356⟩,⟨Z3090,(R Z7018 u110 110),Z3090,Z3090⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4372 u32 32) u96 96),(R Z7666 u64 64),(R u78 Z680 78)⟩,⟨(R Z1470 u30 30),Z5322,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2582,(R Z6400 u64 64),Z2582,Z2582⟩,⟨Z3339,(R Z7116 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z935,(R Z4528 u103 103),Z935,Z935⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5520 u32 32) u96 96),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u53 Z2732 53),Z6776,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3579,Z7225,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,Z7260,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),(R Z4616 u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6818,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R Z7396 u64 64),(R u65 Z202 65)⟩,⟨Z1165,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1165,Z1165⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R Z5717 u103 103) u107 107),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u57 Z2950 57),Z6932,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R Z4201 u32 32) u96 96),Z7513,(R (R Z465 u14 14) u42 42)⟩,⟨Z1368,(R Z5199 u107 107),Z1368,Z1368⟩,⟨Z2418,(R Z6100 u64 64),Z2418,Z2418⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7048 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z721,(R (R Z4439 u32 32) u96 96),Z7713,Z721⟩,⟨Z1565,(R Z5359 u120 120),Z1565,Z1565⟩,⟨Z2645,(R Z6638 u110 110),Z2645,Z2645⟩,⟨Z3413,(R (R Z7163 u74 74) u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3726,(R Z7288 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R Z4679 u120 120),Z1018,Z1018⟩,⟨(R u40 Z1937 40),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2806,Z6864,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z263 78),Z3878,Z7426,(R u78 Z263 78)⟩,⟨Z1198,(R (R Z5011 u79 79) u103 103),Z1198,Z1198⟩,⟨(R Z2264 u42 42),(R (R Z5743 u103 103) u120 120),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3001 57),Z6962,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4268,Z7576,(R u4 Z555 4)⟩,⟨Z1390,(R (R Z5245 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2458,(R Z6218 u110 110),Z2458,Z2458⟩,⟨Z3242,(R Z7071 u74 74),Z3242,Z3242⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4457 u32 32) u96 96),(R (R Z7793 u64 64) u110 110),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5418 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2677,Z6722,Z2677,Z2677⟩,⟨Z3471,(R Z7184 u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3756,Z7313,(R u4 Z144 4)⟩,⟨Z1077,(R Z4909 u79 79),Z1077,Z1077⟩,⟨Z2003,(R (R Z5633 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u40 Z2871 40),(R Z6892 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R (R Z4069 u32 32) u79 79) u96 96),Z7454,(R (R Z333 u79 79) u103 103)⟩,⟨(R u121 Z1265 121),(R Z5048 u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2319,Z5823,Z2319,Z2319⟩,⟨Z3061,Z6989,Z3061,Z3061⟩⟩,⟨⟨Z614,(R Z4334 u107 107),Z7636,Z614⟩,⟨Z1429,Z5298,Z1429,Z1429⟩,⟨(R (R Z2506 u104 104) u110 110),Z6314,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3296,(R Z7098 u74 74),Z3296,Z3296⟩⟩,⟨⟨Z892,Z4486,Z7830,Z892⟩,⟨(R u106 Z1743 106),Z5492,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2716,(R Z6746 u74 74),Z2716,Z2716⟩,⟨Z3540,Z7203,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3800,Z7350,(R u68 Z165 68)⟩,⟨(R u94 Z1122 94),(R Z4959 u79 79),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u40 Z2056 40),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R u121 Z2930 121),Z6910,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4137 u32 32) u96 96),(R Z7482 u64 64),(R u68 Z372 68)⟩,⟨(R Z1313 u30 30),(R (R Z5120 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2401,Z5970,Z2401,Z2401⟩,⟨Z3095,(R Z7027 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R Z4386 u107 107),(R Z7678 u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨(R u94 Z1474 94),(R Z5331 u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2599,(R Z6448 u64 64),Z2599,Z2599⟩,⟨Z3353,(R Z7123 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z945,(R Z4536 u103 103),Z945,Z945⟩,⟨(R (R Z1817 u103 103) u107 107),Z5530,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u117 Z2737 117),Z6781,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3585,Z7230,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7264 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4626,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),(R (R Z5595 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z6825 u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3858,Z7400,(R u65 Z212 65)⟩,⟨Z1172,(R Z4994 u79 79),Z1172,Z1172⟩,⟨Z2194,(R (R Z5724 u103 103) u107 107),Z2194,Z2194⟩,⟨(R u121 Z2973 121),Z6938,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z512,(R Z4212 u103 103),(R Z7538 u64 64),Z512⟩,⟨Z1373,(R (R Z5209 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2425,(R Z6122 u74 74),Z2425,Z2425⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7052 u64 64) u74 74),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z725,(R (R Z4443 u32 32) u96 96),(R Z7727 u110 110),Z725⟩,⟨Z1569,(R Z5383 u107 107),Z1569,Z1569⟩,⟨Z2659,Z6682,Z2659,Z2659⟩,⟨Z3420,(R (R (R Z7169 u64 64) u74 74) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,(R Z7292 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4694 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120),Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z6876,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3882,Z7431,(R u78 Z274 78)⟩,⟨Z1211,(R (R Z5027 u79 79) u107 107),Z1211,Z1211⟩,⟨(R u106 Z2280 106),(R Z5790 u107 107),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u57 Z3011 57),Z6971,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4287,Z7598,(R u4 Z563 4)⟩,⟨Z1394,Z5251,Z1394,Z1394⟩,⟨(R u40 Z2465 40),Z6234,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3246,(R Z7077 u74 74),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4461 u32 32) u96 96),Z7801,(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5434 u32 32) u96 96) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2683,(R Z6730 u64 64),Z2683,Z2683⟩,⟨Z3489,Z7188,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,Z7320,(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),(R Z4918 u79 79),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2034 40),(R (R Z5637 u32 32) u96 96),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u57 Z2914 57),(R (R Z6897 u74 74) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4080 u79 79) u103 103),Z7459,(R u4 Z340 4)⟩,⟨(R u121 Z1274 121),(R Z5054 u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z5838,Z2336,Z2336⟩,⟨(R Z3074 u64 64),Z7002,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z624 u14 14),Z4344,Z7641,(R Z624 u14 14)⟩,⟨(R Z1442 u96 96),(R Z5303 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6338,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R Z3313 u96 96),(R (R Z7106 u64 64) u74 74),(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨Z905,(R Z4499 u120 120),(R (R Z7845 u64 64) u110 110),Z905⟩,⟨(R u106 Z1752 106),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u53 Z2722 53),Z6752,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3550,Z7213,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R Z7366 u110 110),(R u68 Z169 68)⟩,⟨Z1134,(R Z4972 u79 79),Z1134,Z1134⟩,⟨(R u57 Z2099 57),(R Z5655 u103 103),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2936 121),(R Z6916 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4143,Z7486,(R u1 Z389 1)⟩,⟨(R Z1338 u74 74),(R (R Z5124 u32 32) u96 96),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2405,(R Z6026 u64 64),Z2405,Z2405⟩,⟨Z3099,(R (R Z7033 u64 64) u110 110),Z3099,Z3099⟩⟩,⟨⟨Z709,(R (R Z4421 u32 32) u96 96),(R Z7683 u110 110),Z709⟩,⟨Z1485,(R (R Z5340 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2605,Z6486,Z2605,Z2605⟩,⟨Z3372,(R (R Z7127 u64 64) u74 74),Z3372,Z3372⟩⟩,⟨⟨Z958,(R Z4544 u103 103),Z958,Z958⟩,⟨(R u4 Z1827 4),(R Z5557 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2741 117),Z6788,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3591,Z7235,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3606,Z7241,(R u1 Z10 1)⟩,⟨Z968,(R Z4598 u107 107),Z968,Z968⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5575,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2747 117),Z6794,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3827,(R Z7376 u64 64),(R u68 Z174 68)⟩,⟨Z1153,(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107),Z1153,Z1153⟩,⟨(R u121 Z2128 121),(R Z5661 u103 103),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2942 121),Z6924,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4171,Z7501,(R u65 Z428 65)⟩,⟨Z1349,(R Z5134 u120 120),Z1349,Z1349⟩,⟨Z2411,Z6041,Z2411,Z2411⟩,⟨Z3104,(R Z7038 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z714,(R (R (R Z4428 u32 32) u96 96) u103 103),Z7697,Z714⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5346 u32 32) u96 96),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2610,Z6506,Z2610,Z2610⟩,⟨Z3380,(R Z7150 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3694,Z7275,(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4644,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),(R (R (R Z5601 u32 32) u96 96) u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2784 117),(R Z6835 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,Z3866,(R Z7410 u64 64),Z225⟩,⟨Z1179,(R Z4999 u79 79),Z1179,Z1179⟩,⟨Z2210,(R Z5730 u103 103),Z2210,Z2210⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6944,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),Z4236,(R Z7562 u110 110),(R (R Z541 u79 79) u107 107)⟩,⟨Z1379,(R (R (R Z5238 u32 32) u96 96) u107 107),Z1379,Z1379⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z6164 u74 74),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨(R Z3205 u110 110),(R Z7057 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4449 u32 32) u96 96),(R Z7732 u64 64),(R Z780 u14 14)⟩,⟨(R Z1577 u32 32),Z5398,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2665,(R Z6708 u64 64),Z2665,Z2665⟩,⟨Z3441,Z7174,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,Z7300,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),(R Z4716 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1975 u110 110),(R (R Z5626 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),(R Z6884 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z303,Z3910,Z7437,Z303⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5034 u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2287,(R (R Z5798 u107 107) u120 120),Z2287,Z2287⟩,⟨(R u121 Z3026 121),(R Z6978 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4303,(R Z7626 u64 64),(R u68 Z581 68)⟩,⟨(R Z1415 u32 32),(R (R Z5264 u103 103) u120 120),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2487,Z6266,Z2487,Z2487⟩,⟨Z3258,(R Z7083 u74 74),Z3258,Z3258⟩⟩,⟨⟨Z864,(R (R Z4466 u32 32) u96 96),(R Z7816 u64 64),Z864⟩,⟨(R u65 Z1700 65),(R (R (R Z5439 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2696,(R Z6736 u74 74),Z2696,Z2696⟩,⟨Z3500,Z7194,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,Z7338,(R u4 Z157 4)⟩,⟨(R u94 Z1110 94),(R Z4934 u79 79),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u40 Z2042 40),(R (R Z5642 u32 32) u96 96),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u57 Z2920 57),Z6902,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4107 u79 79) u120 120),Z7469,(R u4 Z351 4)⟩,⟨Z1282,(R (R Z5102 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2347,(R Z5858 u120 120),Z2347,Z2347⟩,⟨Z3086,(R Z7008 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4369 u32 32) u96 96),(R Z7659 u64 64),(R u78 Z635 78)⟩,⟨Z1447,(R (R Z5314 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2560,Z6374,Z2560,Z2560⟩,⟨Z3323,(R Z7113 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z915,(R (R Z4520 u103 103) u107 107),(R (R Z7851 u64 64) u110 110),Z915⟩,⟨Z1771,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1771,Z1771⟩,⟨(R u53 Z2728 53),Z6762,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3574,Z7220,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7246,(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R (R Z4608 u107 107) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1853 68),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),Z6804,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3832,Z7390,(R u1 Z181 1)⟩,⟨Z1160,(R (R (R Z4986 u32 32) u79 79) u96 96),Z1160,Z1160⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),(R Z5689 u120 120),(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨Z2946,Z6929,Z2946,Z2946⟩⟩,⟨⟨(R Z461 u14 14),Z4179,Z7509,(R Z461 u14 14)⟩,⟨Z1364,(R Z5183 u120 120),Z1364,Z1364⟩,⟨Z2415,Z6074,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7042 u74 74),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z718,(R (R (R Z4436 u32 32) u96 96) u107 107),Z7703,Z718⟩,⟨(R (R u94 Z1548 94) u96 96),(R (R Z5350 u32 32) u96 96),(R (R u94 Z1548 94) u96 96),(R (R u94 Z1548 94) u96 96)⟩,⟨Z2634,(R Z6529 u64 64),Z2634,Z2634⟩,⟨Z3386,(R Z7155 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,Z7285,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z1925 40),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u117 Z2788 117),Z6854,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3875,Z7421,(R Z254 u14 14)⟩,⟨Z1186,(R (R (R Z5008 u79 79) u103 103) u120 120),Z1186,Z1186⟩,⟨Z2242,(R Z5737 u103 103),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6956,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4262 u32 32) u96 96),(R Z7566 u64 64),(R u4 Z548 4)⟩,⟨Z1387,(R (R Z5242 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2454,Z6174,Z2454,Z2454⟩,⟨(R Z3234 u64 64),(R Z7068 u74 74),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R Z4454 u32 32) u96 96) u120 120),(R Z7790 u64 64),(R (R Z784 u14 14) u32 32)⟩,⟨Z1597,Z5406,Z1597,Z1597⟩,⟨Z2671,Z6717,Z2671,Z2671⟩,⟨Z3465,Z7180,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3749,Z7305,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),Z4728,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u40 Z1984 40),(R (R Z5630 u32 32) u96 96),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2847 117),(R Z6888 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3970,Z7442,(R Z328 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5042 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z5813 u107 107) u120 120),Z2313,Z2313⟩,⟨(R u121 Z3038 121),Z6983,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z595 u74 74),Z4322,(R Z7632 u64 64),(R Z595 u74 74)⟩,⟨Z1422,(R Z5288 u120 120),Z1422,Z1422⟩,⟨(R (R Z2502 u104 104) u110 110),Z6298,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3263,(R Z7093 u74 74),Z3263,Z3263⟩⟩,⟨⟨Z888,(R Z4472 u103 103),(R Z7826 u64 64),Z888⟩,⟨Z1735,(R Z5462 u103 103),Z1735,Z1735⟩,⟨(R Z2713 u120 120),(R Z6743 u74 74),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3530,Z7199,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,(R Z7342 u64 64),(R u68 Z162 68)⟩,⟨(R u94 Z1117 94),(R Z4945 u79 79),(R u94 Z1117 94),(R u94 Z1117 94)⟩,⟨(R u40 Z2050 40),(R (R Z5646 u32 32) u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u57 Z2927 57),Z6906,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4116 u79 79),(R Z7479 u110 110),(R u68 Z365 68)⟩,⟨Z1302,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1302,Z1302⟩,⟨Z2362,(R Z5869 u120 120),Z2362,Z2362⟩,⟨Z3091,Z7019,Z3091,Z3091⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4374,Z7670,(R u94 (R u78 Z681 78) 94)⟩,⟨(R Z1471 u30 30),Z5325,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2583,Z6402,Z2583,Z2583⟩,⟨Z3341,(R (R Z7117 u64 64) u74 74),Z3341,Z3341⟩⟩,⟨⟨Z938,(R Z4530 u103 103),Z938,Z938⟩,⟨(R Z1814 u103 103),(R Z5521 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2734 53),(R Z6778 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3581,(R Z7226 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7261 u110 110),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R Z4620 u107 107),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),Z6820,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R Z7397 u64 64),(R u65 Z206 65)⟩,⟨Z1166,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1166,Z1166⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R Z5718 u103 103) u107 107),(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u57 Z2951 57),Z6934,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4202 u32 32) u96 96),Z7520,(R (R Z466 u14 14) u42 42)⟩,⟨Z1369,Z5202,Z1369,Z1369⟩,⟨Z2419,(R Z6102 u74 74),Z2419,Z2419⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7049 u74 74) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z722,(R (R Z4440 u32 32) u96 96),Z7715,Z722⟩,⟨Z1566,(R Z5365 u103 103),Z1566,Z1566⟩,⟨Z2646,Z6642,Z2646,Z2646⟩,⟨Z3415,(R Z7165 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3727,(R (R Z7289 u64 64) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R Z4680 u120 120),Z1023,Z1023⟩,⟨(R u40 Z1939 40),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u53 Z2807 53),Z6866,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z264,Z3879,Z7427,Z264⟩,⟨(R Z1203 u32 32),(R (R Z5021 u79 79) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u42 42),(R (R Z5748 u103 103) u120 120),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3002 57),Z6964,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4278 u107 107),(R Z7577 u64 64),(R u4 Z557 4)⟩,⟨Z1391,(R (R Z5246 u32 32) u96 96),Z1391,Z1391⟩,⟨(R u40 Z2459 40),Z6222,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3243,(R Z7073 u74 74),Z3243,Z3243⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4458 u32 32) u96 96),Z7794,(R u1 Z814 1)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5429,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2678,Z6724,Z2678,Z2678⟩,⟨Z3472,Z7185,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z7317,(R u4 Z145 4)⟩,⟨Z1088,(R (R Z4910 u79 79) u103 103),Z1088,Z1088⟩,⟨(R u40 Z2031 40),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u40 Z2875 40),(R Z6893 u74 74),(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨Z334,(R (R (R Z4070 u32 32) u79 79) u96 96),Z7456,Z334⟩,⟨(R u121 Z1268 121),(R Z5049 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2320,(R Z5828 u120 120),Z2320,Z2320⟩,⟨Z3068,Z6990,Z3068,Z3068⟩⟩,⟨⟨Z615,(R Z4336 u107 107),Z7638,Z615⟩,⟨Z1435,(R Z5299 u120 120),Z1435,Z1435⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6322,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3302,(R Z7100 u74 74),Z3302,Z3302⟩⟩,⟨⟨Z897,Z4488,(R Z7831 u64 64),Z897⟩,⟨Z1744,(R Z5505 u120 120),Z1744,Z1744⟩,⟨(R Z2717 u120 120),(R (R Z6747 u64 64) u74 74),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3543,Z7204,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3801,Z7351,(R u68 Z166 68)⟩,⟨Z1125,(R (R (R Z4966 u32 32) u79 79) u96 96),Z1125,Z1125⟩,⟨Z2083,(R (R Z5650 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z6913 u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4138 u32 32) u96 96),(R Z7483 u110 110),(R u68 Z377 68)⟩,⟨(R u94 Z1315 94),(R (R Z5121 u32 32) u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2402,Z5994,Z2402,Z2402⟩,⟨Z3096,Z7028,Z3096,Z3096⟩⟩,⟨⟨Z706,Z4394,Z7679,Z706⟩,⟨(R u94 Z1476 94),Z5334,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2600,Z6450,Z2600,Z2600⟩,⟨Z3355,(R (R Z7124 u74 74) u110 110),Z3355,Z3355⟩⟩,⟨⟨Z952,(R (R Z4538 u103 103) u120 120),Z952,Z952⟩,⟨Z1818,(R Z5535 u103 103),Z1818,Z1818⟩,⟨(R u117 Z2738 117),Z6782,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3586,Z7231,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R Z7268 u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4628,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1885 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z6826,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3859,Z7402,(R u65 Z213 65)⟩,⟨Z1174,(R Z4995 u79 79),Z1174,Z1174⟩,⟨Z2196,(R Z5725 u103 103),Z2196,Z2196⟩,⟨(R u121 Z2974 121),Z6939,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z514,(R Z4220 u107 107),(R Z7542 u110 110),Z514⟩,⟨Z1374,(R (R Z5222 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2426,(R Z6142 u74 74),Z2426,Z2426⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7053 u74 74),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z728,(R (R Z4444 u32 32) u96 96),(R Z7728 u110 110),Z728⟩,⟨Z1570,(R (R Z5386 u107 107) u120 120),Z1570,Z1570⟩,⟨Z2660,(R Z6694 u110 110),Z2660,Z2660⟩,⟨Z3422,(R Z7170 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3735,Z7295,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4695 u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1969,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1969,Z1969⟩,⟨(R u53 Z2817 53),(R Z6877 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z277,Z3883,Z7432,Z277⟩,⟨(R Z1229 u96 96),(R (R Z5028 u79 79) u107 107),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2281 106),(R (R Z5792 u107 107) u120 120),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u57 Z3012 57),Z6973,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4288,Z7603,(R u4 Z564 4)⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨Z2467,Z6238,Z2467,Z2467⟩,⟨Z3247,(R (R Z7078 u74 74) u110 110),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4462 u32 32) u96 96),Z7810,(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R (R Z5435 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R Z6731 u74 74),Z2684,Z2684⟩,⟨Z3491,Z7189,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,Z7325,(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R (R (R Z4924 u32 32) u79 79) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2036 40),(R (R Z5638 u32 32) u96 96),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u57 Z2916 57),(R Z6898 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R (R Z4088 u79 79) u107 107),(R Z7460 u64 64),(R u40 (R u4 Z341 4) 40)⟩,⟨(R u121 Z1276 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u110 110),(R Z5839 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3075 u64 64),Z7004,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4346,(R Z7642 u64 64),(R u78 Z631 78)⟩,⟨(R Z1443 u96 96),Z5304,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6341,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7107 u74 74),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z908,Z4502,(R Z7847 u64 64),Z908⟩,⟨(R u106 Z1755 106),(R (R Z5513 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2723 53),Z6753,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3563,(R Z7214 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3808,Z7367,(R u68 Z170 68)⟩,⟨Z1135,(R Z4973 u79 79),Z1135,Z1135⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5657 u103 103),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2937 121),Z6917,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4148 u103 103),(R Z7487 u64 64),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5125 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2406,(R Z6028 u64 64),Z2406,Z2406⟩,⟨Z3100,Z7034,Z3100,Z3100⟩⟩,⟨⟨Z710,(R (R Z4422 u32 32) u96 96),(R (R Z7684 u64 64) u110 110),Z710⟩,⟨Z1487,(R (R (R Z5341 u32 32) u96 96) u103 103),Z1487,Z1487⟩,⟨Z2606,(R Z6489 u64 64),Z2606,Z2606⟩,⟨Z3373,(R (R Z7141 u74 74) u110 110),Z3373,Z3373⟩⟩,⟨⟨Z961,(R Z4548 u103 103),Z961,Z961⟩,⟨(R u4 Z1828 4),(R Z5562 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2742 117),(R Z6789 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3593,Z7236,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37303 ok37303)
