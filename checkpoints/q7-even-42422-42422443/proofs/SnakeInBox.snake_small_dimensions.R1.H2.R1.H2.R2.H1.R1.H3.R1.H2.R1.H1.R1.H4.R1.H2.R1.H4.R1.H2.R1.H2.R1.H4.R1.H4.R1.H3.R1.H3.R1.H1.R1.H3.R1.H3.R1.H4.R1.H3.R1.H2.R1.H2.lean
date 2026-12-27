import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s25615 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131950321729564) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1117005965339246622) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 124807858749510) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2023669)) (node (node (lf 11476770955) (lf 963882479369502796) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740197) (lf 8855364995867386429492) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 882806691430170636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007707)) (node (node (lf 10182728842672787832836) (lf 126450682544156) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819325103) (lf 1080981565830021206) (lf 12819325103) (lf 12819325103)) (node (lf 843875) (lf 1044931880506163220) (lf 843875) (lf 843875)) (lf 3195163)) (node (node (lf 10551960965571011592206) (lf 1080977167783411740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758980291) (lf 1022401787740766228) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 936857586492899398) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 1335443) (lf 113258623778846) (lf 1335443) (lf 1335443)) (node (lf 1360112928808026126) (lf 136347495727134) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 6107586627) (lf 124808529952848) (lf 6107586627) (lf 6107586627)) (lf 2007157)) (node (node (lf 774698310208405636) (lf 113256409186309) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16577405079) (lf 9372080995515052818484) (lf 16577405079) (lf 16577405079)) (node (lf 2040025) (lf 792716007318929422) (lf 2040025) (lf 2040025)) (lf 17114783983)) (node (node (lf 1677910037) (lf 1135001672419213340) (lf 1677910037) (lf 1677910037)) (node (lf 11953832472922519257092) (lf 1135043453861691482) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 828752501456273430) (lf 131407143297191) (lf 131407143297191)) (lf 3391803)) (node (node (lf 88255274378863047984037892) (lf 139646433181724) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323589) (lf 124806919012374) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484301) (lf 8560289163674697580624) (lf 16980484301) (lf 16980484301)) (lf 3424627))) (node (node (node (lf 319495) (lf 138547525812254) (lf 319495) (lf 319495)) (node (lf 8781442908838841073806) (lf 9297969755648862617644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564237461) (lf 1022435876628267088) (lf 14564237461) (lf 14564237461)) (lf 8523800679)) (node (node (lf 927837190347636870) (lf 136348368306266) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 136901614280873) (lf 9372080998813587701818) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810637) (lf 7969741115451901263886) (lf 1810637) (lf 1810637)) (lf 3227907)) (node (node (lf 50031738724379) (lf 927840484519739420) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466154191170060422) (lf 1022395190134030348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 8560289131788860375062) (lf 66528037642281) (lf 66528037642281)) (lf 3490127)) (node (node (lf 8486285992611741450374) (lf 963864884028997662) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523106831) (lf 1022425977399590938) (lf 44535523106831) (lf 44535523106831)) (lf 17114734831) (lf 3408255))) (node (node (node (lf 1253509) (lf 963869285229969460) (lf 1253509) (lf 1253509)) (node (lf 1080961228892078224) (lf 9372026947921477763116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106488855) (lf 7231790286609372577804) (lf 48934106488855) (lf 48934106488855)) (lf 1693419988264583256)) (node (node (lf 1543675923) (lf 1135039056419192944) (lf 1543675923) (lf 1543675923)) (node (lf 1024059) (lf 963883575995449422) (lf 1024059) (lf 1024059)) (node (lf 14967038159) (lf 5682272796012252938260) (lf 14967038159) (lf 14967038159)) (lf 3162383)) (node (node (lf 237589) (lf 1116994970222805020) (lf 237589) (lf 237589)) (node (lf 14564270279) (lf 1022398488803180558) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 8560262112390119358490) (lf 811083) (lf 811083)) (lf 3440987)) (node (node (lf 3154485291) (lf 927843783054671902) (lf 3154485291) (lf 3154485291)) (node (lf 131405532684431) (lf 1022435873675477028) (lf 131405532684431) (lf 131405532684431)) (lf 16175194289) (lf 98959536390149)))) (node (node (node (node (lf 286731) (lf 136347495137287) (lf 286731) (lf 286731)) (node (lf 95119232770189) (lf 117654455762974) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 124809469362270) (lf 14027448521) (lf 14027448521)) (lf 2007219)) (node (node (lf 13624270987) (lf 112156897542151) (lf 13624270987) (lf 13624270987)) (node (lf 828761849185206420) (lf 1116991671688183860) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 8191237151226128269324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 12147957909) (lf 139646432690204) (lf 12147957909) (lf 12147957909)) (node (lf 139650796044462) (lf 1144031961552814166) (lf 139650796044462) (lf 139650796044462)) (node (lf 57731139018789) (lf 8191237155624174780436) (lf 57731139018789) (lf 57731139018789)) (lf 3244321)) (node (node (lf 237593) (lf 117653784674332) (lf 237593) (lf 237593)) (node (lf 927853687049044106) (lf 124806918995988) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8389533805) (lf 8191246189211708604484) (lf 8389533805) (lf 8389533805)) (lf 3359083))) (node (node (node (lf 1089541) (lf 8926216222) (lf 1089541) (lf 1089541)) (node (lf 11142328842320922066958) (lf 1135033558256893982) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1728659) (lf 127558584090728) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 43433863553039) (lf 117656670470230) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577454231) (lf 9298086856935755857978) (lf 16577454231) (lf 16577454231)) (node (lf 51133398278171) (lf 7969669057857863204878) (lf 51133398278171) (lf 51133398278171)) (lf 17114718399)) (node (node (lf 5972893717) (lf 918829986595848220) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 1117019159478976612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870067985174806694) (lf 999895884366594070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195205)) (node (node (lf 774711505958748292) (lf 138546787418140) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 121509793800333) (lf 1022435872735952918) (lf 121509793800333) (lf 121509793800333)) (lf 1957999) (lf 3424633))) (node (node (node (lf 1368199) (lf 94566926204972) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 9297996777246626889772) (lf 97318524526761) (lf 97318524526761)) (node (lf 16443482261) (lf 1022438076188426328) (lf 16443482261) (lf 16443482261)) (lf 16712130775)) (node (node (lf 5435957263) (lf 139647037456474) (lf 5435957263) (lf 5435957263)) (node (lf 3959840795) (lf 112156897656908) (lf 3959840795) (lf 3959840795)) (node (lf 1826911) (lf 104465953832974) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 102264984453258) (lf 1035926877187244060) (lf 102264984453258) (lf 102264984453258)) (node (lf 4899528773) (lf 1022407284762116108) (lf 4899528773) (lf 4899528773)) (node (lf 136905372803273) (lf 990888685380272154) (lf 136905372803273) (lf 136905372803273)) (lf 3260753)) (node (node (lf 7046766629) (lf 1135001672419213342) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465414) (lf 1130524463084568602) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040911055) (lf 3539327))) (node (node (node (lf 1384593) (lf 1135006071070359604) (lf 1384593) (lf 1384593)) (node (lf 3959840787) (lf 7896044228741662457902) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038389123694614) (lf 855766401967898636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 16712130777)) (node (node (lf 10403094675) (lf 1144050653720461432) (lf 10403094675) (lf 10403094675)) (node (lf 8389091373) (lf 9371909873022863589454) (lf 8389091373) (lf 8389091373)) (node (lf 139652943757518) (lf 8191029990041315360788) (lf 139652943757518) (lf 139652943757518)) (lf 3326223)) (node (node (lf 761885) (lf 963882476215304220) (lf 761885) (lf 761885)) (node (lf 15638012101) (lf 1022408384407977998) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 990893084097871908) (lf 1941731) (lf 1941731)) (lf 3195229)) (node (node (lf 3154468875) (lf 1135009369000722462) (lf 3154468875) (lf 3154468875)) (node (lf 8781587041621250719886) (lf 124806382272550) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 132507057660081) (lf 102263641554972)))) (node (node (node (node (lf 1138821) (lf 139646903238684) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 1144031961552699422) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948557) (lf 124807858815046) (lf 16174948557) (lf 16174948557)) (lf 2023603)) (node (node (lf 42333143932939) (lf 1080976068271767559) (lf 42333143932939) (lf 42333143932939)) (node (lf 1098977826827436180) (lf 8855473082258443518004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549287205854838808) (lf 8560280119092047478796) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 14020088513050675347548)) (node (node (lf 84023517438318590189256710) (lf 918828887084204060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 14161584323) (lf 9372026971011221946454) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 8560280123490093989908) (lf 1892455) (lf 1892455)) (lf 3260709)) (node (node (lf 11208532131) (lf 1117010363385823260) (lf 11208532131) (lf 11208532131)) (node (lf 51132727140365) (lf 1022431474555158548) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315693645) (lf 8560226106682844512324) (lf 7315693645) (lf 7315693645)) (lf 3375473))) (node (node (node (lf 565253) (lf 126452763508766) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 1135043453861691422) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564352149) (lf 1022438074846249028) (lf 14564352149) (lf 14564352149)) (lf 16712114357)) (node (node (lf 81605370723245044590043142) (lf 1080981567239487574) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1107986675349635222) (lf 9298122885732774887482) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 104576584816600607743361050) (lf 792718206342217742) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089209)) (node (node (lf 14563877015) (lf 95664222879772) (lf 14563877015) (lf 14563877015)) (node (lf 98531217785703672605851654) (lf 1144052852273938532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 999900282413105174) (lf 66528037642343) (lf 66528037642343)) (lf 3227975)) (node (node (lf 10846892702916925472774) (lf 1135033558256893980) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8117504253868195217548) (lf 1044959918186889238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584210991) (lf 3375485))) (node (node (node (lf 598033) (lf 1116987274514333740) (lf 598033) (lf 598033)) (node (lf 132503030849681) (lf 963864884297777196) (lf 132503030849681) (lf 132503030849681)) (node (lf 1098999269854691476) (lf 1130525567025397852) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 2089207)) (node (node (lf 9731956877) (lf 131948912345095) (lf 9731956877) (lf 9731956877)) (node (lf 105015911211163) (lf 1035940071327170636) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 7305793436785970806798) (lf 69825364451407) (lf 69825364451407)) (lf 3260681)) (node (node (lf 102264984453258) (lf 1144013269854748700) (lf 102264984453258) (lf 102264984453258)) (node (lf 5436416069) (lf 124807321583628) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110232232) (lf 990893083426783258) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3178841)) (node (node (lf 15637749927) (lf 837768490630152222) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 1044959918455324698) (lf 122609573945543) (lf 122609573945543)) (lf 16040714415) (lf 8926298119))) (node (node (node (lf 1646761) (lf 102263507681338) (lf 1646761) (lf 1646761)) (node (lf 12148170899) (lf 9150666020136072118318) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 828747003226963980) (lf 119311441649815) (lf 119311441649815)) (lf 16712114361)) (node (node (lf 12013723795) (lf 95660598870044) (lf 12013723795) (lf 12013723795)) (node (lf 1024053) (lf 1035941170838798414) (lf 1024053) (lf 1024053)) (node (lf 1827033) (lf 7674539170375017906196) (lf 1827033) (lf 1827033)) (lf 3277077)) (node (node (lf 2080595991) (lf 1080976068271767580) (lf 2080595991) (lf 2080595991)) (node (lf 8560262142083443769540) (lf 1022424877082640398) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958115) (lf 120958628528220) (lf 1958115) (lf 1958115)) (lf 3318163)) (node (node (lf 12550774955) (lf 1035940071326973982) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (lf 8892402629997261095088) (lf 8926216220)))) (node (node (node (node (lf 1335431) (lf 98964972404766) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 138546787336222) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174948497) (lf 124809469427806) (lf 16174948497) (lf 16174948497)) (lf 1859795)) (node (node (lf 81000834017453136398098436) (lf 1144026464464650316) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819308711) (lf 9150666023434607001652) (lf 12819308711) (lf 12819308711)) (node (lf 16711885015) (lf 7674512145478718750734) (lf 16711885015) (lf 16711885015)) (lf 1720444884832141422)) (node (node (lf 14429659287) (lf 94564711235612) (lf 14429659287) (lf 14429659287)) (node (lf 8338874188302428700867) (lf 139646433263706) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 855768601662275606) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863)) (node (node (lf 1351717) (lf 126450683035676) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1022401787874983958) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 8560226107782356140102) (lf 7315497005) (lf 7315497005)) (lf 3482023))) (node (node (node (lf 1613957) (lf 136348502523934) (lf 1613957) (lf 1613957)) (node (lf 131403384938639) (lf 6862999537914772619308) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836805) (lf 1022435875957178438) (lf 14832836805) (lf 14832836805)) (lf 2023543)) (node (node (lf 783705509597364358) (lf 1144031962022789206) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 51133398229021) (lf 8191048001141289992206) (lf 51133398229021) (lf 51133398229021)) (lf 2040049)) (node (node (lf 972878684850667668) (lf 1135002771930857500) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 127007486173379) (lf 9298276037806919712880) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642341) (lf 8191291199919214952470) (lf 66528037642341) (lf 66528037642341)) (lf 3375437)) (node (node (lf 11745419427) (lf 1144046255204073500) (lf 11745419427) (lf 11745419427)) (node (lf 8707854109071898083468) (lf 124806919045146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523735119) (lf 3473789))) (node (node (node (lf 1253511) (lf 963865986695086126) (lf 1253511) (lf 1253511)) (node (lf 1080961229026328744) (lf 1144008871808548908) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1761367) (lf 7674485122781442850828) (lf 1761367) (lf 1761367)) (lf 2039929)) (node (node (lf 14026940557) (lf 139647037456484) (lf 14026940557) (lf 14026940557)) (node (lf 9224227823600260169882) (lf 8855473095452583051340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232641437727) (lf 8117504219226196017166) (lf 52232641437727) (lf 52232641437727)) (lf 3195149)) (node (node (lf 6241361947) (lf 102260621656092) (lf 6241361947) (lf 6241361947)) (node (lf 7047094345) (lf 1022435872064864268) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 8117459189826991996954) (lf 909421) (lf 909421)) (lf 3293529)) (node (node (lf 12416589993) (lf 1116991671687872542) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 124807321780260) (lf 122609439695047) (lf 122609439695047)) (lf 1657386792662171752) (lf 94566925828124))) (node (node (node (lf 1812045835) (lf 1135009369739460666) (lf 1812045835) (lf 1812045835)) (node (lf 12550824099) (lf 9297996781644673400884) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 101166882062348) (lf 135804653068487) (lf 135804653068487)) (lf 136904835801273)) (node (node (lf 7748434236364146507923) (lf 113254932398108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557138461) (lf 9371981930616901648462) (lf 3557138461) (lf 3557138461)) (node (lf 1810641) (lf 828752501322055700) (lf 1810641) (lf 1810641)) (lf 3227927)) (node (node (lf 6375596055) (lf 963883575726948380) (lf 6375596055) (lf 6375596055)) (node (lf 6107553867) (lf 1022438071222370318) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 999913478297469008) (lf 1859787) (lf 1859787)) (lf 3424613)) (node (node (lf 11745452171) (lf 1144026463994478622) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418129) (lf 1022439172344627238) (lf 62127843418129) (lf 62127843418129)) (lf 974931) (lf 6711115783))))) (node (node (node (node (node (lf 90119) (lf 131948911755271) (lf 90119) (lf 90119)) (node (lf 3020201997) (lf 1135020364117164062) (lf 3020201997) (lf 3020201997)) (node (lf 12396716465226405969936) (lf 124808529838160) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 2056437)) (node (node (lf 13624254603) (lf 112159112249420) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740181) (lf 9298086853637220974644) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 936849886958714892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007675)) (node (node (lf 10182836931263069331460) (lf 131948911771676) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 17114325179) (lf 1117010363385856086) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 990893083024130068) (lf 1892579) (lf 1892579)) (lf 3490079)) (node (node (lf 253981) (lf 1117005965339246620) (lf 253981) (lf 253981)) (node (lf 13758980235) (lf 1022407285298987028) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 999913478834339920) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383))) (node (node (node (lf 1597587) (lf 113258757996574) (lf 1597587) (lf 1597587)) (node (lf 1360147563759878182) (lf 138546787418142) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 6107586579) (lf 124809066823768) (lf 6107586579) (lf 6107586579)) (lf 8389599349)) (node (node (lf 918813498284261508) (lf 1144027563976278094) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819259559) (lf 7896125300132025040954) (lf 12819259559) (lf 12819259559)) (node (lf 1777817) (lf 828744804337893390) (lf 1777817) (lf 1777817)) (lf 17114783967)) (node (node (lf 204823) (lf 1144008871808172060) (lf 204823) (lf 204823)) (node (lf 97926681079912863791333380) (lf 1144050653250650202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 8191093041535610290198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522875)) (node (node (lf 88255274414894044227608580) (lf 126450683117596) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 114912724033677) (lf 1022424877619511318) (lf 114912724033677) (lf 114912724033677)) (lf 16980484269) (lf 3252619))) (node (node (node (lf 581639) (lf 139646903238686) (lf 581639) (lf 581639)) (node (lf 8781505959783715651726) (lf 9371756731943835041836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443449493) (lf 1022438075651555408) (lf 16443449493) (lf 16443449493)) (lf 8523800663)) (node (node (lf 1187857) (lf 138547391594586) (lf 1187857) (lf 1187857)) (node (lf 136901614280857) (lf 8855365009061525962828) (lf 136901614280857) (lf 136901614280857)) (node (lf 2072797) (lf 8560036925811680657422) (lf 2072797) (lf 2072797)) (lf 3416479)) (node (node (lf 50031738740763) (lf 963869282075574300) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486466157489772093574) (lf 1022398488668962828) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807751456828358694338600) (lf 8560027925209495666714) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178833)) (node (node (lf 1384489) (lf 94564040146974) (lf 1384489) (lf 1384489)) (node (lf 52232238784527) (lf 1022431474957811738) (lf 52232238784527) (lf 52232238784527)) (lf 16175194319) (lf 3441023))) (node (node (node (lf 1384581) (lf 98964972798004) (lf 1384581) (lf 1384581)) (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 8117234002149041668108) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264484952)) (node (node (lf 1812111379) (lf 1144046255673950320) (lf 1812111379) (lf 1812111379)) (node (lf 3959857181) (lf 963883576666538062) (lf 3959857181) (lf 3959857181)) (node (lf 17114587351) (lf 828744804740546580) (lf 17114587351) (lf 17114587351)) (lf 3211535)) (node (node (lf 6241361941) (lf 1135009369000722460) (lf 6241361941) (lf 6241361941)) (node (lf 15638012103) (lf 1022399588314824718) (lf 15638012103) (lf 15638012103)) (node (lf 614443) (lf 8191345245313766752282) (lf 614443) (lf 614443)) (lf 3473755)) (node (node (lf 3959791659) (lf 963872580610506782) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 1022438072698765348) (lf 131406606491791) (lf 131406606491791)) (lf 132507057856689) (lf 98964972404764)))) (node (node (node (node (lf 548875) (lf 136348502523932) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 1080981565829988382) (lf 97318390243469) (lf 97318390243469)) (node (lf 16174948559) (lf 127558583976040) (lf 16174948559) (lf 16174948559)) (lf 2056439)) (node (node (lf 11476885643) (lf 112159246549068) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319140) (lf 1144013269855060020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 8117504218126684389388) (lf 1777753) (lf 1777753)) (lf 2072701)) (node (node (lf 810731505810817156) (lf 783720896249823260) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 9298194958719975735382) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 8560181044298291658772) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277089)) (node (node (lf 237585) (lf 117654455762972) (lf 237585) (lf 237585)) (node (lf 1679437) (lf 124807321649172) (lf 1679437) (lf 1679437)) (node (lf 7584194637) (lf 8560181070686570725444) (lf 7584194637) (lf 7584194637)) (lf 3391851))) (node (node (node (lf 106501) (lf 9060433950) (lf 106501) (lf 106501)) (node (lf 105015240155303) (lf 1117024657037197342) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134467) (lf 1022425980218163268) (lf 14430134467) (lf 14430134467)) (lf 8389566517)) (node (node (lf 43433863667727) (lf 117656804687958) (lf 43433863667727) (lf 43433863667727)) (node (lf 855785096216887446) (lf 963872581550260282) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584825608357357961290) (lf 8117243010447808053262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17114587327)) (node (node (lf 729113) (lf 927837185984806940) (lf 729113) (lf 729113)) (node (lf 1630279) (lf 1135033558256894052) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1044931880640380950) (lf 1908841) (lf 1908841)) (lf 3227973)) (node (node (lf 810740302977712260) (lf 139646433263644) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 130305886822541) (lf 1022438071759241238) (lf 130305886822541) (lf 130305886822541)) (lf 7584211047) (lf 3449251))) (node (node (node (lf 1630343) (lf 94566926286892) (lf 1630343) (lf 1630343)) (node (lf 97318524526737) (lf 9371783753541599313964) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443285653) (lf 1022439175700070488) (lf 16443285653) (lf 16443285653)) (lf 2040055)) (node (node (lf 139277) (lf 126452763508836) (lf 139277) (lf 139277)) (node (lf 3959775259) (lf 1080976068271882316) (lf 3959775259) (lf 3959775259)) (node (lf 52232909938767) (lf 936849887092932622) (lf 52232909938767) (lf 52232909938767)) (lf 3178761)) (node (node (lf 10403070090) (lf 1080962874132037660) (lf 10403070090) (lf 10403070090)) (node (lf 5436416071) (lf 1022408384273760268) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803241) (lf 999895884635029530) (lf 136905372803241) (lf 136905372803241)) (lf 3342673)) (node (node (lf 11342766245) (lf 1144008871808172062) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 999883786316136474) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911023) (lf 9059942405))) (node (node (node (lf 1646737) (lf 1135006071204577332) (lf 1646737) (lf 1646737)) (node (lf 1482931) (lf 8486430111093989425198) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 7674521151578461880332) (lf 119311441748119) (lf 119311441748119)) (lf 16712130745)) (node (node (lf 12013707411) (lf 1144052852743716988) (lf 12013707411) (lf 12013707411)) (node (lf 8389091357) (lf 1117005965339344974) (lf 8389091357) (lf 8389091357)) (node (lf 14967087321) (lf 8559964871516177481748) (lf 14967087321) (lf 14967087321)) (lf 3178773)) (node (node (lf 1946329101) (lf 112156226453532) (lf 1946329101) (lf 1946329101)) (node (lf 14564335817) (lf 124806382075918) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 12752191664) (lf 2056429) (lf 2056429)) (lf 3244381)) (node (node (lf 3959775243) (lf 963882476215304222) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125297806) (lf 124806919143462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16175145137) (lf 112159112134684)))) (node (node (node (node (lf 1204357) (lf 139647037456412) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 6711623710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432081) (lf 124808529903696) (lf 14027432081) (lf 14027432081)) (lf 2056419)) (node (node (lf 42333143965709) (lf 1117004866700378188) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098979476296204436) (lf 9150620987438333214772) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1549304248486395928) (lf 5534689832924518449166) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 1139548161054703836)) (node (node (lf 10256777027746147745798) (lf 927836086473162780) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624729795) (lf 9372062999808240975958) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 8560289130689348747284) (lf 57731273252903) (lf 57731273252903)) (lf 3309861)) (node (node (lf 12013838499) (lf 1135024762163740700) (lf 12013838499) (lf 12013838499)) (node (lf 51132458639373) (lf 1022435872601735188) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693613) (lf 8560262135479863541828) (lf 7315693613) (lf 7315693613)) (lf 3408241))) (node (node (node (lf 1155205) (lf 126452897726494) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 1144050653250650142) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787653) (lf 1022439174357893188) (lf 14832787653) (lf 14832787653)) (lf 2072821)) (node (node (lf 96216999387275) (lf 1117010364258517078) (lf 96216999387275) (lf 96216999387275)) (node (lf 1107989974287171734) (lf 1135009369000984634) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825607806998102042) (lf 828747003361181710) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2089201)) (node (node (lf 12416393365) (lf 1035923578652311580) (lf 12416393365) (lf 12416393365)) (node (lf 98531217821732469624815622) (lf 9150666050922397696102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243913) (lf 999903580947988502) (lf 62129454243913) (lf 62129454243913)) (lf 3260743)) (node (node (lf 10847144904496058220550) (lf 1144040757645852700) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707800064226900869260) (lf 1022407285701640218) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735143) (lf 3391869))) (node (node (node (lf 335897) (lf 1135001673023848492) (lf 335897) (lf 335897)) (node (lf 132503030833321) (lf 9298122878036193493036) (lf 132503030833321) (lf 132503030833321)) (node (lf 1098997070428668052) (lf 1044959922884509788) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16577781975)) (node (node (lf 11879456911) (lf 136348368306276) (lf 11879456911) (lf 11879456911)) (node (lf 1126004372998078634) (lf 1080976068271964236) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 52232909873183) (lf 7674728318260832927758) (lf 52232909873183) (lf 52232909873183)) (lf 3293449)) (node (node (lf 1946378261) (lf 918836583665713180) (lf 1946378261) (lf 1946378261)) (node (lf 5973286981) (lf 1022424876948422668) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129196200) (lf 990896381961666586) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3211609)) (node (node (lf 11879653541) (lf 927840484519739422) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 1022408385884373028) (lf 114912858267791) (lf 114912858267791)) (lf 1974385) (lf 126452897726469))) (node (node (node (lf 7379454317793767374980) (lf 1080966174076698682) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1532083) (lf 7600896326860307644468) (lf 1532083) (lf 1532083)) (node (lf 122609976631495) (lf 8117261023746805940236) (lf 122609976631495) (lf 122609976631495)) (lf 16712016089)) (node (node (lf 14161207443) (lf 98959536406556) (lf 14161207443) (lf 14161207443)) (node (lf 368669) (lf 1080977167783592014) (lf 368669) (lf 368669)) (node (lf 1827025) (lf 8117261028144852451348) (lf 1827025) (lf 1827025)) (lf 3326229)) (node (node (lf 2080595983) (lf 1117004865827602460) (lf 2080595983) (lf 2080595983)) (node (lf 1663051) (lf 1022425976594284558) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 122058140155998) (lf 2056431) (lf 2056431)) (lf 3514795)) (node (node (lf 11611234443) (lf 1080976068271767582) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 1022431475763118118) (lf 62127843434573) (lf 62127843434573)) (lf 974965) (lf 9060433948)))) (node (node (node (node (lf 1204363) (lf 102263507337246) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 139646433181726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855378520966094717072) (lf 138003608961118) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859763)) (node (node (lf 112709673787531) (lf 963883578881130574) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819308695) (lf 9372026952319524274228) (lf 12819308695) (lf 12819308695)) (node (lf 14564384921) (lf 8191020979543525720078) (lf 14564384921) (lf 14564384921)) (lf 1720444884832141406)) (node (node (lf 14429642899) (lf 1035922479140667420) (lf 14429642899) (lf 14429642899)) (node (lf 1613893) (lf 1117024657037197402) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 8117261029244364079126) (lf 131407277777063) (lf 131407277777063)) (lf 3359023)) (node (node (lf 55528894275619) (lf 131948912263196) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 1022407285433204758) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517101) (lf 8560262142076933308496) (lf 16980517101) (lf 16980517101)) (lf 3506545))) (node (node (node (lf 1105927) (lf 138546786844677) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 7896017206044386557996) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443482329) (lf 1022438074980466758) (lf 16443482329) (lf 16443482329)) (lf 8523817079)) (node (node (lf 927820697673220230) (lf 1144031962157006934) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711622837) (lf 9372026955618059157562) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 8191093037137563779086) (lf 68725718605853) (lf 68725718605853)) (lf 139654890193136)) (node (node (lf 1269787) (lf 1144009971319816220) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 9372063014101892137072) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 8560226081394077073430) (lf 62129454227529) (lf 62129454227529)) (lf 3359055)) (node (node (lf 127005338427555) (lf 1135043453861691420) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 124807321698330) (lf 1695823) (lf 1695823)) (lf 8523735087) (lf 3506557))) (node (node (node (lf 1384583) (lf 95666437832750) (lf 1384583) (lf 1384583)) (node (lf 8855234388183685070992) (lf 1080958476085919788) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 52232775721031) (lf 5682263784414951669772) (lf 52232775721031) (lf 52232775721031)) (lf 66528306077785)) (node (node (lf 14027202705) (lf 1080990363332509798) (lf 14027202705) (lf 14027202705)) (node (lf 483381) (lf 9150621000632472748108) (lf 483381) (lf 483381)) (node (lf 69825364418591) (lf 8191327224318187470862) (lf 69825364418591) (lf 69825364418591)) (lf 3244301)) (node (node (lf 1946378261) (lf 102261292744732) (lf 1946378261) (lf 1946378261)) (node (lf 7047159881) (lf 1022438071088152588) (lf 7047159881) (lf 7047159881)) (node (lf 893003) (lf 8560181047596826542106) (lf 893003) (lf 893003)) (lf 3342681)) (node (node (lf 15637815465) (lf 1135006070465789982) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 1022424878559035428) (lf 113813078204559) (lf 113813078204559)) (lf 1657386792662171728) (lf 94567060045852))) (node (node (node (lf 1812062219) (lf 1144016568860000314) (lf 1812062219) (lf 1812062219)) (node (lf 12550824083) (lf 7896125296833490157620) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 936845488912203788) (lf 122609976533143) (lf 122609976533143)) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 117653515780124) (lf 1220629) (lf 1220629)) (node (lf 8389042221) (lf 9150666037728258162766) (lf 8389042221) (lf 8389042221)) (node (lf 1777873) (lf 936845489449074708) (lf 1777873) (lf 1777873)) (lf 3277079)) (node (node (lf 6375596047) (lf 113255738097692) (lf 6375596047) (lf 6375596047)) (node (lf 6107521091) (lf 1022439170734014478) (lf 6107521091) (lf 6107521091)) (node (lf 1859755) (lf 1044956071641022556) (lf 1859755) (lf 1859755)) (lf 3457381)) (node (node (lf 12550758563) (lf 963883575726948382) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226540220488) (lf 1044959919260631078) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 974899) (lf 9060515868))))) (node (node (node (node (node (lf 548871) (lf 131950455947292) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 1144027563506122782) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448525) (lf 124809066709080) (lf 14027448525) (lf 14027448525)) (lf 2007267)) (node (node (lf 10403045515) (lf 112156897542149) (lf 10403045515) (lf 10403045515)) (node (lf 99517816152213) (lf 963869282344288308) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1044936278015803404) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072827)) (node (node (lf 10268876947) (lf 136347495153692) (lf 10268876947) (lf 10268876947)) (node (lf 140200551866543) (lf 1135024762163773526) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 1044936278552674324) (lf 1859779) (lf 1859779)) (lf 3178785)) (node (node (lf 253977) (lf 1135020364117164060) (lf 253977) (lf 253977)) (node (lf 13893198019) (lf 1022408384810631188) (lf 13893198019) (lf 13893198019)) (node (lf 1941613) (lf 1044956072177893468) (lf 1941613) (lf 1941613)) (lf 3506535))) (node (node (node (lf 1597603) (lf 117656670355486) (lf 1597603) (lf 1597603)) (node (lf 1360147563759878158) (lf 139646433263646) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1761491) (lf 124809469476958) (lf 1761491) (lf 1761491)) (lf 8121131109)) (node (node (lf 918828891447050372) (lf 117656670388310) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819259543) (lf 9298077849736501100602) (lf 12819259543) (lf 12819259543)) (node (lf 16711884953) (lf 855766402102116366) (lf 16711884953) (lf 16711884953)) (lf 17114783935)) (node (node (lf 5972893719) (lf 810743593928343580) (lf 5972893719) (lf 5972893719)) (node (lf 13758931139) (lf 1144052852273938522) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394278) (lf 8191102048734865047574) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3350935)) (node (node (lf 99517413499043) (lf 131948912345116) (lf 99517413499043) (lf 99517413499043)) (node (lf 121510062301325) (lf 1022425977131155478) (lf 121510062301325) (lf 121510062301325)) (lf 15906480301) (lf 3375481))) (node (node (node (lf 1171591) (lf 139647037456414) (lf 1171591) (lf 1171591)) (node (lf 8781505959783715618958) (lf 8486340038001930223660) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16443482309) (lf 1022439175163199568) (lf 16443482309) (lf 16443482309)) (lf 7986798679)) (node (node (lf 1140973581) (lf 139646903238746) (lf 1140973581) (lf 1140973581)) (node (lf 1116994424494424216) (lf 8855401037858544992332) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 16980353229) (lf 999895883829723150) (lf 16980353229) (lf 16980353229)) (lf 3514795)) (node (node (lf 85232590957989897477251090) (lf 98962086723612) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 8486466157489704943750) (lf 1022399588180606988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 104465417060378) (lf 136905372803303) (lf 136905372803303)) (lf 3211601)) (node (node (lf 2751782949) (lf 94564711235614) (lf 2751782949) (lf 2751782949)) (node (lf 52232104534031) (lf 1022435873004388378) (lf 52232104534031) (lf 52232104534031)) (lf 16175194287) (lf 3473791))) (node (node (node (lf 1646725) (lf 1080962875541815348) (lf 1646725) (lf 1646725)) (node (lf 3959857203) (lf 8855247898978539700270) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8191020978444014092300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1693419988130267224)) (node (node (lf 1812127763) (lf 1144046255808168048) (lf 1812127763) (lf 1812127763)) (node (lf 8389091381) (lf 9150548944137946316878) (lf 8389091381) (lf 8389091381)) (node (lf 17114587343) (lf 7674521155976508391444) (lf 17114587343) (lf 17114587343)) (lf 3244303)) (node (node (lf 237581) (lf 1144016568389681180) (lf 237581) (lf 237581)) (node (lf 14027399365) (lf 1022401787338113038) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133264657432618) (lf 8560280126788628873242) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139)) (node (node (lf 3154468899) (lf 102260621656094) (lf 3154468899) (lf 3154468899)) (node (lf 8781650092566125297862) (lf 1022439172210409508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175177937) (lf 98959536390151)))) (node (node (node (node (lf 548883) (lf 138547391594524) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 1117010363385823262) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448465) (lf 15235268792) (lf 14027448465) (lf 14027448465)) (lf 2023651)) (node (node (lf 13624369291) (lf 1035940073407561804) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 1080962874132430900) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882121) (lf 8191291194421656813580) (lf 66526426882121) (lf 66526426882121)) (lf 8389566557)) (node (node (lf 1237015) (lf 810742494416699420) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 9150666042126304673878) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 8560226080294565445652) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326241)) (node (node (lf 1297053187236364304) (lf 1035945568885194780) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 51132727140421) (lf 1022424877485293588) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194605) (lf 7969930296323065118788) (lf 7584194605) (lf 7584194605)) (lf 3457387))) (node (node (node (lf 172037) (lf 8926298142) (lf 172037) (lf 172037)) (node (lf 97318524477583) (lf 1135039055815114782) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 1022431477776384068) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 81604190059559036492267526) (lf 1035945570965700694) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1107989974287270054) (lf 8855401027962940342330) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 104576584825608357357961242) (lf 8191029986742780477454) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9408965512754617893054)) (node (node (lf 10268893333) (lf 963865983540641820) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 1144040757645852772) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243941) (lf 104465953898518) (lf 62129454243941) (lf 62129454243941)) (lf 3342661)) (node (node (lf 810742502202318980) (lf 1080990361923141660) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 130306960629901) (lf 1022439171270885398) (lf 130306960629901) (lf 130306960629901)) (lf 8523751535) (lf 3187075))) (node (node (node (lf 204817) (lf 1035922481221517356) (lf 204817) (lf 204817)) (node (lf 132503030849709) (lf 7896125292435443646508) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269854691524) (lf 1044959922616074328) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17114783975)) (node (node (lf 5435957261) (lf 126452897726564) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 1117004865827717196) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451415) (lf 999900281876234254) (lf 69825364451415) (lf 69825364451415)) (lf 3211529)) (node (node (lf 12483518610) (lf 1116991671687872540) (lf 12483518610) (lf 12483518610)) (node (lf 5973286983) (lf 124806382059532) (lf 5973286983) (lf 5973286983)) (node (lf 1117024664621465800) (lf 1044931880908816410) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424599)) (node (node (lf 11879653543) (lf 1080959575597105182) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644899552838074382) (lf 1022439171539320858) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718415) (lf 113258757996549))) (node (node (node (lf 1384601) (lf 1144013270325116980) (lf 1384601) (lf 1384601)) (node (lf 12550840499) (lf 1080959575597465646) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 8191029985643268849676) (lf 122610110881991) (lf 122610110881991)) (lf 16712114409)) (node (node (lf 14161191059) (lf 1144052852877934716) (lf 14161191059) (lf 14161191059)) (node (lf 434221) (lf 1135020364117262414) (lf 434221) (lf 434221)) (node (lf 1827037) (lf 792718206744870932) (lf 1827037) (lf 1827037)) (lf 3195157)) (node (node (lf 51129237020685) (lf 112156897542172) (lf 51129237020685) (lf 51129237020685)) (node (lf 15638077641) (lf 124806918946830) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 107764488994884) (lf 1941707) (lf 1941707)) (lf 3342685)) (node (node (lf 11745468587) (lf 112156226453534) (lf 11745468587) (lf 11745468587)) (node (lf 8781650092566125265038) (lf 124807321796646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132506789224625) (lf 112159246352412)))) (node (node (node (node (lf 1138823) (lf 94566925828126) (lf 1138823) (lf 1138823)) (node (lf 1062946280693907620) (lf 131948912263198) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178579089) (lf 124809066774616) (lf 132505178579089) (lf 132505178579089)) (lf 2056403)) (node (node (lf 80999653353768227677749252) (lf 1117004866834595916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819308723) (lf 9298194940028278063156) (lf 12819308723) (lf 12819308723)) (node (lf 1777879) (lf 5682263785514463297550) (lf 1777879) (lf 1777879)) (lf 2089087)) (node (node (lf 10256777031044749778950) (lf 963864884028997660) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 14161600707) (lf 9372081014206750490710) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 792718206879088662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3162407)) (node (node (lf 11476983971) (lf 1144031961552699420) (lf 11476983971) (lf 11476983971)) (node (lf 100344827939109294114947140) (lf 1022438071625023508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 8191345268403510935620) (lf 8389501005) (lf 8389501005)) (lf 3441009))) (node (node (node (lf 1220741) (lf 131950455947294) (lf 1220741) (lf 1220741)) (node (lf 105015105904783) (lf 1144052852273938462) (lf 105015105904783) (lf 105015105904783)) (node (lf 14832787605) (lf 1044959921273897028) (lf 14832787605) (lf 14832787605)) (lf 16980549813)) (node (node (lf 113809185431691) (lf 1117010364392734806) (lf 113809185431691) (lf 113809185431691)) (node (lf 1107989973884518550) (lf 9298194943326812946490) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810525) (lf 855768601125404686) (lf 1810525) (lf 1810525)) (lf 2072825)) (node (node (lf 14563877013) (lf 1080959575597105180) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821735768226848774) (lf 9298276032309361573990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243881) (lf 8191237156723686408214) (lf 62129454243881) (lf 62129454243881)) (lf 3293511)) (node (node (lf 10847144907794660253702) (lf 1117024657037197340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132620) (lf 1022408385213284378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7449927759) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 1135001673158066220) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 132503030833297) (lf 1116987273641672748) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098999269451923604) (lf 1044959923018727518) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2023655)) (node (node (lf 14026940559) (lf 138547391594596) (lf 14026940559) (lf 14026940559)) (node (lf 1126004372998078618) (lf 1117004865827799116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 8191237152325639897102) (lf 69825364451359) (lf 69825364451359)) (lf 3326217)) (node (node (lf 1946378253) (lf 927843783054671900) (lf 1946378253) (lf 1946378253)) (node (lf 7047028805) (lf 1022425976460066828) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 999903581216423962) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3227993)) (node (node (lf 12416524453) (lf 98962086723614) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 124806382256164) (lf 122609573945487) (lf 122609573945487)) (lf 62129722695761) (lf 139646903238663))) (node (node (node (lf 1138699) (lf 1116994971095728186) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 837768493448773684) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 8191048000041778364428) (lf 122609976631447) (lf 122609976631447)) (lf 16712016057)) (node (node (lf 12013756563) (lf 102258473943068) (lf 12013756563) (lf 12013756563)) (node (lf 1024045) (lf 1144027563506303054) (lf 1024045) (lf 1024045)) (node (lf 14832836817) (lf 8191048004439824875540) (lf 14832836817) (lf 14832836817)) (lf 3162391)) (node (node (lf 6375596059) (lf 1135019264605519900) (lf 6375596059) (lf 6375596059)) (node (lf 5302231115) (lf 1022431474152505358) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 127555698294888) (lf 1958091) (lf 1958091)) (lf 3375461)) (node (node (lf 11745452195) (lf 1117004865827602462) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434569) (lf 1022435873809694758) (lf 62127843434569) (lf 62127843434569)) (lf 958547) (lf 6711115781)))) (node (node (node (node (lf 1335435) (lf 102263641554974) (lf 1335435) (lf 1335435)) (node (lf 1062946280693858444) (lf 126450683117598) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 127558584041576) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 112711552835723) (lf 963883579015348302) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577454265) (lf 9298276004821570879540) (lf 16577454265) (lf 16577454265)) (node (lf 136903762043081) (lf 8559955861018387841038) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884832075870)) (node (node (lf 963853893275631750) (lf 1080958476085461020) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55530505150531) (lf 1135039055815114842) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805324288199) (lf 8191048005539336503318) (lf 135805324288199) (lf 135805324288199)) (lf 3457327)) (node (node (lf 55528894308389) (lf 136347495645212) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849485) (lf 1022408384944848918) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177933) (lf 8191345275000580702288) (lf 16175177933) (lf 16175177933)) (lf 3539313))) (node (node (node (lf 122887) (lf 138547391594526) (lf 122887) (lf 122887)) (node (lf 7010555477762724118670) (lf 8855247897879028072492) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836757) (lf 1022439174492110918) (lf 14832836757) (lf 14832836757)) (lf 8121147495)) (node (node (lf 7600842263877932630150) (lf 8926298202) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 9298276008120105762874) (lf 16711622825) (lf 16711622825)) (node (lf 68725718491165) (lf 8560027918612425900046) (lf 68725718491165) (lf 68725718491165)) (lf 3162371)) (node (node (lf 32437673631771) (lf 837768490630152220) (lf 32437673631771) (lf 32437673631771)) (node (lf 7896134315035445444742) (lf 9372081028500401651824) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 8191327228716233981974) (lf 66527500738601) (lf 66527500738601)) (lf 3440975)) (node (node (lf 15503515811) (lf 1144050653250650140) (lf 15503515811) (lf 15503515811)) (node (lf 44535523139599) (lf 138001461231642) (lf 44535523139599) (lf 44535523139599)) (lf 7449731119) (lf 3359103))) (node (node (node (lf 1646727) (lf 837768495663366196) (lf 1646727) (lf 1646727)) (node (lf 1080961229026328720) (lf 8855473077860397006892) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 792714907673067532) (lf 52232775720983) (lf 52232775720983)) (lf 13872496543863466164312)) (node (node (lf 936845489248256140) (lf 1135033558861054054) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 483373) (lf 9298239989218691383372) (lf 483373) (lf 483373)) (node (lf 69825364353055) (lf 8191345238716696985614) (lf 69825364353055) (lf 69825364353055)) (lf 3260685)) (node (node (lf 51129237069837) (lf 1035930175722176540) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490512069) (lf 1022439170599796748) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 8117504225823265783834) (lf 909387) (lf 909387)) (lf 3359067)) (node (node (lf 15637881001) (lf 1144013269854748702) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 1022425978070679588) (lf 122609439694991) (lf 122609439694991)) (lf 16175194345) (lf 95666437472284))) (node (node (node (lf 9597722763) (lf 927853682350473292) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 990888684440748044) (lf 135804116066455) (lf 135804116066455)) (lf 1024123)) (node (node (lf 29139004465171) (lf 6040043548) (lf 29139004465171) (lf 29139004465171)) (node (lf 8389042205) (lf 9372062995410194464846) (lf 8389042205) (lf 8389042205)) (node (lf 122060556402896) (lf 990888684977618964) (lf 122060556402896) (lf 122060556402896)) (lf 3293463)) (node (node (lf 17044242358287) (lf 113256409186332) (lf 17044242358287) (lf 17044242358287)) (node (lf 6107521035) (lf 1044959917650018318) (lf 6107521035) (lf 6107521035)) (node (lf 2056395) (lf 114361961480272) (lf 2056395) (lf 2056395)) (lf 3359079)) (node (node (lf 12550758539) (lf 113255738097694) (lf 12550758539) (lf 12550758539)) (node (lf 12396576851988690042896) (lf 15235219632) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 679987) (lf 126450682527751))))) (node (node (node (node (node (lf 155659) (lf 136348368306204) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 117653784674334) (lf 97318390292621) (lf 97318390292621)) (node (lf 132505178595533) (lf 124809335144540) (lf 132505178595533) (lf 132505178595533)) (lf 2007251)) (node (node (lf 11476787339) (lf 112159112331340) (lf 11476787339) (lf 11476787339)) (node (lf 101716973625493) (lf 9298122882434240004148) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 999903580276899852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089211)) (node (node (lf 12147925139) (lf 138546786844700) (lf 12147925139) (lf 12147925139)) (node (lf 17114325167) (lf 1144031961552732246) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 999903580813770772) (lf 1859747) (lf 1859747)) (lf 3211553)) (node (node (lf 253969) (lf 1144027563506122780) (lf 253969) (lf 253969)) (node (lf 13893197963) (lf 124806382125076) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 7674737355146901635140) (lf 7584194661) (lf 7584194661)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 117656804573214) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1360147563759845390) (lf 1117019159478976542) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1728707) (lf 138003609010270) (lf 1728707) (lf 1728707)) (lf 8121131061)) (node (node (lf 918828891648401540) (lf 117656804606038) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161239) (lf 7896134307331279798330) (lf 12819161239) (lf 12819161239)) (node (lf 52233044189211) (lf 7674521152677973508110) (lf 52233044189211) (lf 52233044189211)) (lf 17114718431)) (node (node (lf 204821) (lf 837765192095219740) (lf 204821) (lf 204821)) (node (lf 13758963909) (lf 1080990361923141732) (lf 13758963909) (lf 13758963909)) (node (lf 8781695141208057757862) (lf 101166882144278) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567)) (node (node (lf 99517413531813) (lf 136347495727132) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323533) (lf 1022431474689376278) (lf 130306155323533) (lf 130306155323533)) (lf 1135039063399170220) (lf 3408249))) (node (node (node (lf 1237127) (lf 810742499852582956) (lf 1237127) (lf 1237127)) (node (lf 8781505959233624260750) (lf 8855274919476792344620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 1044959922079203408) (lf 14832672917) (lf 14832672917)) (lf 16712130791)) (node (node (lf 139279) (lf 139646433181703) (lf 139279) (lf 139279)) (node (lf 1531963) (lf 9298122895628379537484) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1044931880103510030) (lf 16980353229) (lf 16980353229)) (lf 3547567)) (node (node (lf 85232590957989897477251082) (lf 98962757812252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1646665) (lf 1022401787203895308) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 936845489851727898) (lf 136904835915977) (lf 136904835915977)) (lf 3244369)) (node (node (lf 7046766631) (lf 1116987273641295902) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 1022438072027676698) (lf 52232104501263) (lf 52232104501263)) (lf 17114718439) (lf 3506559))) (node (node (node (lf 1253521) (lf 1116991672560844852) (lf 1253521) (lf 1253521)) (node (lf 3959840803) (lf 9150395804158429397038) (lf 3959840803) (lf 3959840803)) (node (lf 103367511432038939215151126) (lf 8559955859918876213260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712130793)) (node (node (lf 10134659219) (lf 1135043454465704056) (lf 10134659219) (lf 10134659219)) (node (lf 3959791645) (lf 9298122896727891165262) (lf 3959791645) (lf 3959791645)) (node (lf 140202699579599) (lf 7969669061156398088212) (lf 140202699579599) (lf 140202699579599)) (lf 3260687)) (node (node (lf 6241361933) (lf 927853678659469340) (lf 6241361933) (lf 6241361933)) (node (lf 14564270277) (lf 1022407284896333838) (lf 14564270277) (lf 14564270277)) (node (lf 1958125) (lf 8560289133987883630618) (lf 1958125) (lf 1958125)) (lf 3539291)) (node (node (lf 3959808043) (lf 1116994970222805022) (lf 3959808043) (lf 3959808043)) (node (lf 8191291231262545068174) (lf 1044959919126413348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175177905) (lf 98965106622492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1135024762163740702) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432137) (lf 124807724597316) (lf 14027432137) (lf 14027432137)) (lf 2023635)) (node (node (lf 7453250302387237781643) (lf 1035940073541779532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1144013269855141940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 8191345237617185357836) (lf 66526426882073) (lf 66526426882073)) (lf 8389501021)) (node (node (lf 10256524826167014998022) (lf 837764092583575580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624713411) (lf 9298239994716249522262) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 8191345242015231868948) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195173)) (node (node (lf 2617548835) (lf 1080981565829988380) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1022425976996937748) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389501029) (lf 8191291225207982391364) (lf 8389501029) (lf 8389501029)) (lf 3285391))) (node (node (node (lf 303109) (lf 9060515870) (lf 303109) (lf 303109)) (node (lf 131403519221927) (lf 1144046255204073502) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564352197) (lf 1022435875822960708) (lf 14564352197) (lf 14564352197)) (lf 2040053)) (node (node (lf 81605370651179753903570950) (lf 1035945571099918422) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1107989974287270038) (lf 9150548933142830039098) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825608357357895706) (lf 8559964868217642598414) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2089213)) (node (node (lf 12416393367) (lf 95663551791132) (lf 12416393367) (lf 12416393367)) (node (lf 98530627489893313900199942) (lf 1135043453861691492) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 972878684648833046) (lf 66527500755045) (lf 66527500755045)) (lf 3162439)) (node (node (lf 1368103) (lf 1117019159478976540) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898132676) (lf 1130525562327777302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584211023) (lf 3219847))) (node (node (node (lf 335889) (lf 1080958477495304236) (lf 335889) (lf 335889)) (node (lf 132503030849705) (lf 9150503889449974857772) (lf 132503030849705) (lf 132503030849705)) (node (lf 990910679371776148) (lf 1022439175968505948) (lf 990910679371776148) (lf 990910679371776148)) (lf 17114783959)) (node (node (lf 663569) (lf 131950321729636) (lf 663569) (lf 663569)) (node (lf 105015911276699) (lf 1144026463994593356) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 999903580411117582) (lf 52232909938719) (lf 52232909938719)) (lf 3227913)) (node (node (lf 12483518602) (lf 1135006070465789980) (lf 12483518602) (lf 12483518602)) (node (lf 7047028807) (lf 124806918930444) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465768) (lf 104465953931290) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490135)) (node (node (lf 12416524455) (lf 1135002771930857502) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1130525562596212762) (lf 114912858300559) (lf 114912858300559)) (lf 17114718383) (lf 9060515845))) (node (node (node (lf 1646745) (lf 1144013270459334708) (lf 1646745) (lf 1646745)) (node (lf 12148170915) (lf 1080959575597547566) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881943) (lf 792718206208000012) (lf 122610110881943) (lf 122610110881943)) (lf 16712114393)) (node (node (lf 10403111059) (lf 94560953024540) (lf 10403111059) (lf 10403111059)) (node (lf 434205) (lf 1144027563506221134) (lf 434205) (lf 434205)) (node (lf 14967054545) (lf 828747003763834900) (lf 14967054545) (lf 14967054545)) (lf 3227925)) (node (node (lf 6241361941) (lf 1035940071326973980) (lf 6241361941) (lf 6241361941)) (node (lf 15638143177) (lf 124807321600014) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 118759605272664) (lf 1941675) (lf 1941675)) (lf 3277151)) (node (node (lf 11611234467) (lf 112156897542174) (lf 11611234467) (lf 11611234467)) (node (lf 8781650092016033906830) (lf 1022424878693253158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16174948529) (lf 117656804573212)))) (node (node (node (node (lf 1204359) (lf 95666437472286) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 136347495645214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174948553) (lf 124809335210076) (lf 16174948553) (lf 16174948553)) (lf 2056371)) (node (node (lf 81000833945388945089052676) (lf 1135019265209892940) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416606359) (lf 9371981916323250487348) (lf 12416606359) (lf 12416606359)) (node (lf 16711885015) (lf 792714907807285262) (lf 16711885015) (lf 16711885015)) (lf 14093884496544902529118)) (node (node (lf 118207768879251) (lf 94564040146972) (lf 118207768879251) (lf 118207768879251)) (node (lf 14161633475) (lf 126450683117658) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 828747003898052630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260711)) (node (node (lf 8338730055520019054755) (lf 6711623708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1044959918052671508) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389500973) (lf 8117504250012521594950) (lf 8389500973) (lf 8389500973)) (lf 3457393))) (node (node (node (lf 1351813) (lf 136348368306206) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 8855220876281263800364) (lf 105015105872015) (lf 105015105872015)) (node (lf 14161584277) (lf 1022431477910601798) (lf 14161584277) (lf 14161584277)) (lf 2007221)) (node (node (lf 113811198697611) (lf 1135024762768031830) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622761) (lf 9150666026733141884986) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605901) (lf 8117261024846317568014) (lf 68725718605901) (lf 68725718605901)) (lf 2072817)) (node (node (lf 14564139161) (lf 1116988373152940060) (lf 14564139161) (lf 14564139161)) (node (lf 118211393167559) (lf 9372081023002843512934) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 8191246163922941165590) (lf 66527500754985) (lf 66527500754985)) (lf 3342663)) (node (node (lf 15503532199) (lf 1135039055815114780) (lf 15503532199) (lf 15503532199)) (node (lf 8707854107422429315212) (lf 124806382174234) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7449927727) (lf 3441021))) (node (node (node (lf 1187975) (lf 1144008872278605868) (lf 1187975) (lf 1187975)) (node (lf 797232803100295312) (lf 1135001672419590188) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098999269854576788) (lf 5534662810227242549260) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2023639)) (node (node (lf 11879456909) (lf 139646903238756) (lf 11879456909) (lf 11879456909)) (node (lf 1126002723126591642) (lf 1135019264605716556) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825364418639) (lf 8117459183229922230286) (lf 69825364418639) (lf 69825364418639)) (lf 3178765)) (node (node (lf 237595) (lf 963872580610506780) (lf 237595) (lf 237595)) (node (lf 5973352521) (lf 1022431474018287628) (lf 5973352521) (lf 5973352521)) (node (lf 1117024664621220008) (lf 8560172040397571784730) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3277145)) (node (node (lf 15637749925) (lf 1080962874132037662) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 124806919127076) (lf 131405666967695) (lf 131405666967695)) (lf 13577312605488510992464) (lf 9059942428))) (node (node (node (lf 1006739467) (lf 1135009369605242938) (lf 1006739467) (lf 1006739467)) (node (lf 1466515) (lf 9150422829054728552500) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 8559982881516640485388) (lf 118211661586583) (lf 118211661586583)) (lf 16711884985)) (node (node (lf 14161240211) (lf 112155286552604) (lf 14161240211) (lf 14161240211)) (node (lf 1024029) (lf 9298194954321929224270) (lf 1024029) (lf 1024029)) (node (lf 1810649) (lf 8559982885914686996500) (lf 1810649) (lf 1810649)) (lf 3211543)) (node (node (lf 2080563215) (lf 1144026463994478620) (lf 2080563215) (lf 2080563215)) (node (lf 6107537483) (lf 1022435872199081998) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 936857585956028486) (lf 1958059) (lf 1958059)) (lf 3391845)) (node (node (lf 12550791339) (lf 1135019264605519902) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434513) (lf 1022438072832983078) (lf 62127843434513) (lf 62127843434513)) (lf 974947) (lf 8926298140)))) (node (node (node (node (lf 1597579) (lf 112159246352414) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 131948912345118) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 124807724646468) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 112711552868493) (lf 113258623877198) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416508055) (lf 9372062981116543303732) (lf 12416508055) (lf 12416508055)) (node (lf 1777865) (lf 5682272792713718054926) (lf 1777865) (lf 1777865)) (lf 14093884496544902529118)) (node (node (lf 1253401) (lf 1116987273641295900) (lf 1253401) (lf 1253401)) (node (lf 55530505183301) (lf 1144046255204073562) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608413863) (lf 8559982887014198624278) (lf 128108608413863) (lf 128108608413863)) (lf 3522863)) (node (node (lf 88253503491431971867082756) (lf 138546787336220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301381) (lf 124806382141462) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177901) (lf 8560280156475442823248) (lf 16175177901) (lf 16175177901)) (lf 3391859))) (node (node (node (lf 188423) (lf 138546786844679) (lf 188423) (lf 188423)) (node (lf 8781505959783715651750) (lf 9150395803058917769260) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16443449541) (lf 1044959921408114758) (lf 16443449541) (lf 16443449541)) (lf 8121147479)) (node (node (lf 927837190414786694) (lf 131950321729626) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846287601692) (lf 7305658328797149446158) (lf 1567320846287601692) (lf 1567320846287601692)) (lf 3195139)) (node (node (lf 50029859676187) (lf 918833285130780700) (lf 50029859676187) (lf 50029859676187)) (node (lf 8486430125394151096454) (lf 9372081032898448162936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642313) (lf 8191345243114743496726) (lf 66528037642313) (lf 66528037642313)) (lf 3457359)) (node (node (lf 15503581351) (lf 1144052852273938460) (lf 15503581351) (lf 15503581351)) (node (lf 52232238784583) (lf 1022424877887946778) (lf 52232238784583) (lf 52232238784583)) (lf 16175194343) (lf 3383707))) (node (node (node (lf 1187973) (lf 927840488345157684) (lf 1187973) (lf 1187973)) (node (lf 1080961229026295952) (lf 9150666019036560490540) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 65426915254343) (lf 828743704692031500) (lf 65426915254343) (lf 65426915254343)) (lf 1693419988264583272)) (node (node (lf 1204243) (lf 1144040758115811430) (lf 1204243) (lf 1204243)) (node (lf 483357) (lf 9298276018015710412876) (lf 483357) (lf 483357)) (node (lf 12913288357382577569822) (lf 8560289127390813863950) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326221)) (node (node (lf 1946329101) (lf 1080966172666970140) (lf 1946329101) (lf 1946329101)) (node (lf 14027399367) (lf 1044959917515800588) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 8117540254620284813338) (lf 909355) (lf 909355)) (lf 3391835)) (node (node (lf 1400875) (lf 918836583665713182) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1022431475628900388) (lf 122609439662223) (lf 122609439662223)) (lf 16175194321) (lf 95666571690012))) (node (node (node (lf 10403029131) (lf 927853682484691020) (lf 10403029131) (lf 10403029131)) (node (lf 3557072917) (lf 927840485325258804) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 1044931879969292300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1040507)) (node (node (lf 83417800140907063963435012) (lf 6711132188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8388976669) (lf 9372081009808703979598) (lf 8388976669) (lf 8388976669)) (node (lf 827491) (lf 999895884232376340) (lf 827491) (lf 827491)) (lf 3326231)) (node (node (lf 52228882915343) (lf 1035941170838618140) (lf 52228882915343) (lf 52228882915343)) (node (lf 13893214411) (lf 1022399588717477908) (lf 13893214411) (lf 13893214411)) (node (lf 2056363) (lf 936856486981271620) (lf 2056363) (lf 2056363)) (lf 3408231)) (node (node (lf 6862972516324592599178) (lf 113256409186334) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396716465226540220432) (lf 124807724531780) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 111830139851395718072385586) (lf 126452897726492))))))
set_option maxRecDepth 524288 in
private def p25615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x170c28185451cc93b4602584809d8b0afc7624e91803e0e1c7484ecf884a114a74ec62f1d393b360a9815f18e53b2e2e18ec986fe0faa763ce8f004203bc0e082b49d8b0af40394ec39d86058c0b38c649d87343c0af8c8e8033016c00c81aa9d83005400b814a9d5f00d401c8eae9d7f140c75c4ebd9d5a21b2757c4a1089d3a967528eaf1d5a3aee17b87e29d7315143238ea09d6f06bc1114eb5883e1334256473f8f321cfa759c4cd0d2d3abe1788ea49d4f0bb44294ea59d4e3aa4752487785ba21da752c8531d663a947574eb38c623abe17688689d5300cc01b824d03da085a753ceaf05da214c753806300be3aa412b4eb18b02086a757c8691d5b18c47524ea98c5e3a944348eab03e23aa2755c033006e086a754c2db10ed3a9601a803704d63a9238dc7bf0e353a9e019803704393a9615d828e97f707145fd4e939d260152751c05f00c6095a750c5bf0a491e0643b82db10d11cf63c087ab0e793a7e24b847e8ef71e643bd4e9d8942114a74dc6870d1208c41844e998b661452367c7a30d9e0152386c74b031a1c943864e77880239dc02a4e7f80aa39fc0cf4e9785260ac274ac7790f561eda115c22b03811e7e3a886f58f5a1bd22ffc7b50f3e17fa742c18d1d0a1be2376c7af0dd93a4e74186cc8db303840884147828e1b62748c34107dd3a3e02380490569290617782f314813a3631687a18f561e842ff4e8b883201ca744c6e50eab1e8c3aa4e878e0a1b863d686e09d0b1e8c3844e6d9d0a39b45824e85899a135c5764e838f5e1b62740c04700920ac253ac2f105c229d2571c4cd09a22b8a73fc70f0d9937c602a8df10ead39f626083b49cef39dc3674e7b86ae04ac24984031cf31d5473bc7a30e8d39d612a80728da30154368878f1ce71d5c24948d991ae23640394e7181aa01ca737c13700e5053e24b8482829b053c00d814c9cdb13445734e6b849a39a62e2824288af0ad415680ef025e0472227c44f0c0e115a3a6c7ab0e991d063b987409b5f16b426686431b5d399e39387228f071e643c14e658676148a39dc7bf0e75146628085189c4f07dc34482731c4d398e32085b30d2d398606980ba9cbf0cb428a4e1d8f7a387272ec60904f2113419280269cb714b42ec454f8a9e39660ec82c49caf101c1f44e5586fe0eba729c36900e539466f880549c9f075c2aa4e4d892a1d72364c5ad0d911e362d686968acb1e342b247b38cfa190c34d46c38d861eca725c3f30bb5382634083770b2a3822724c1f70b051b2634087bd0d923872723c2591a951d7621284828d931d7434b86c90be61ec434842d38d1207dc18285cf0d5a18441694e458f7e1d7270ec681095e12b42ae8e1c8d3b19fc34e4e438676369a720c5b90d391ef633e87bd0f821b2436187b10ebe12bc256855b0bea1a4271fc0ef029509762138429004d096612e806904b138f634483031b4538ee34483030d59121e24a8481890e183c2404e398b86160a71bc387070a009a71ac67f0d221c7c34cc67f0c8216cc34c4e338a06172419d86530a5138c61bf8e0a9bb3140c28381c09b5f36bc34b47898d921e242b247658b3e376410a824d03811b1636287649c5f165425b8e2d89a219fc71686910f621b243ae87bd1b7538b626883790b7219fc2f985f50d2e37042554e2b8f6a1d7a714c3830702009a713c30105a537066e0875e9c4b008c0a54317811a0c5c07b80269c47168c10a4e2185e6253270fce010f8538762fc86969c37141428380269c331a2413982d89c2f190c26b86969c2b1764709c7b30f6a1e4a708cdab0f21383e21284849c1b16346ff85d90e361efc3c84e0b8b4a375a704c7c10d861d7c3de86c90f6212dc34885f50955381e2d68e058cfe1a62701c68905a537de0fb82428e3f37dc3de46c78d8e1c7a34fc67f0d3d38063d587809bff0784111478b8f16159228cc32d0a3137f606b825e8d3f078434f8df5044537ee2b287630f321e3234bc67f0d2d1ce63ae87bf0e7137e63ae8df78f7e1ec238ec7990e3937d638e87990f8937ce06080bf0036019c08e4df18f1e1b426f7c2770c3e03cc1574ded861a0cfa117c0490a3608bc0e04293806e072c0c881aa85130a2430482929bd71bb40a3c7af0e0d05160a38007028903b607680eb0c3d37a613682d29bcf195c08e40a18b8a029c050859d010607e42c14de584d60aba6f1c03504d609dc0854da78caa369a6f0c035026601ca290c5030a42160a6efc1910351377631b828c9bb7012c189837f067937660e681cb04290f661ec8da506860d041e8830d075d36961ae835f075d0f661ec8da49baf1a240f885829bab17241bf85829ba701240e780729ba303a40854dcf81d204cc0854dcd80960d8c0394dcb81ee052a6e4c5030d0e193430f4dc781d20a1c0854dc580660282387c7af0e1d1cbe3d6872e881f103c0394dc383e2086c10a82d700fe035c051449d8c92127423f4dc18d861f026dfc26d052136f632b861e9b7719fc2dc83790d2e17e42554db982860b326dbc2730c3d36d6344827305a51c863da87209b6719fc3ae875f0d921b0c3d887c10d22156434b4db18dc21eb43a14daf8aca1f043c5c7b50f1536b631386609b571efc3de4da98c661a4a6d3c5030b9606fc2944da586260d126d1c6510d592bc62d585af15e1153e033806d04c115362a680710a9d) (q (ReplayFast.packedGroup 6 0x1f47ce4fa798722fd42898c4c9f4b19d40ee8fa09f4713b41d74fa189da0ebc7cfc3690aa53e7627683b49d37034c1188e9b0f913e6e11880b89f3301a403380d7058a19d42f84f978c821a6470f87969f2b0f641f5433784620cdc3ae83b31b8f01f405c475d86ba371a19bc1d900960dfc7c2833700e604bc3ae4f938eb61f0a1ecc4ed09c20f627c8c18f033d3e3e10581a89f1b2e5c13f8be69f170b6c17682ef121d3e2600f8dc49f0f0bd417082f114713e1601c8033076536f634482731b793e0e0f88e189edf09cc7b74f818b9206f42944f7f8b92160a7bec07f02953dee042814a9ef303440534f7784e60aba7bac1c91ca13dce139830305a93dc6033825e9edf0c047b6c1f705b13dae3cf81129ed318ec34d4f6782760b5a7b2c6430d353d8e077811c8f6b1ed40e0801d02953d860f08f3e9de30aec7784e678c761c7a3b3c6370c3d0b363b386c51cce1f1c1664f5f8b92194c19d85228bf70dbc2ab42cd8d3a1a6c2af85fb05993d762c786909eb716ec34e4ef184d63bc27acc26b05760a2a7abc1ed04313d560f682429ea707b42c14f518b9e0c143564f4f86f216f41e64f4d9c6e160a38fc6910e3e1a6a770cee105ad3d2e202837f1e3f172478f4f498c8e14a27a3c6530a493d1613682d49e871ef434d4f418a56149279fc0ab0b7a089279ec58104313cee03583289e7310942284f37864a113269ec26d0519336e69e817719b53cd62e885829e6709b430f4f318d8a1f1c34d4f2f8c76188c6d94f2d8b1e18a434840c1810e0302795c1f11bd13ca60fd8f2783fa0972792c0811b893c8e0d282149e4312e42574f1f86760f926d9cdb30956156c2ae86910e3e1a5a78ec7310e8d3c6e6d584ab0aba1a5a78cc52b0656148a78bc30d06793c560b884669e27171c326836106de148a788c5c70c9a14a429181d10aad3c3e212844c816707e405982429e1b38ac2554f0b86421cb402a4f098c4a142a783c4c1075d3c163b687a49e07021405c4f0183ba154277fc6250a5e197a3c2c1f105ad1dfe0ee85548e9f1d6c3b0417d86f2107c3bf87851c561d043a784b3079a05f42344efd8d9a1c640d84efb8986114277cc13302153bde04280c09deb03b40854ef38e020c82778c63105193bbe0428e609ddb021405d4eeb880a0dfc1f24ee98b2a1a42773c6231db7165425b8ec71bf21a42766c0d5017d3b1e20f84b71d6b0ddc2554e9983b61542748c379095539ee0f382cc9cbf076c2aa4e5d8e9a11926f9c0d3017d0f9e2ba83e69b8f0c341a046bd8d7a1b026e1c27b1cb936ee0218ee89b5f19fc6d74db98d12370a3e4c0451dcd1efe00a8e908f6b09dc76344579d1e115a3b2c0490ec9028601980a08f5f033c73d47ad8c8a397a34fc5bb0d3d0f6602583d88f5713446dd47a98d0636e23d1c5011db51e660b18ecc8db300fc36c47978a023a62115c04904551e3e33f8eb48efb16c46ff4779808e37ca3bbc1331b8d1dce03f8dca8a1713fc28540ff805a03fa28ac5010a29068601781a0833f00bc0cf432380620c8a190c031064102560158094812f00ac04b409980560262089c03f0225044601f8110822b00fc08a410f807e043a056c03d015902be01e80ae816300f405841b3808206ca0d8c0410361040e0168102834700bc0d141b5808206d2080c02d02010cc602183308667010c199432f80860cba19ac04306691a6e33f869a8a2f140428b47718f6a1dda3b6c7bf0ef91c5e3c787168e231e3c38846dd8f1e1b72373c78f0dcd1d263c787488e671e3c399400f8f46003a395c7a30e551be63d186f88ddf1e8c37747318f461cc23a7c7730e9d1c0e3b987028acb1e642b247698f321e5a3adc7ab0f511d2e3d587788e4b1c943b6472d8e4a1cb239bc7250eb51ca6392874a8e4f1c9439b47198ee21c62389c7710e251afe3d786be8e2b1ebc3b447018f5e1ca236ac7af0e011af63d686bc8da71eb438a40558daa0152366c6d300a91b2e36680548d831b2c02a400f8d82003a35fc6bf001d1c8e39187270f921a5a3afc7c10f6a1d7c2594e418cfe3902166c68305991a4633e8690895f1a0425744b38d0212ca255c681095512b634084ac89631a04258450d89fe1432287c4ff0a1d39860228e609d43140c7504ecb880e3b2a735c1ed1cd5379e0238de6845f07341174da98d0a36a26f6c04b1bd9388e0f88e229c2f16e470b4de98d1237a26efc1cb1bbd373e01a8dce9ba300d46e841c1809207021a0c04b06810d160258344867f012c19f433d80960cf21a1c04b06851ab634386ac9b471a1c6d141a9806e06a216cc68905b1029601980a4814700cc05141978a0e065a18cc5050631042e01a810a817b011405e40c1808a0302294c5030a510476023811c817f011405f40b9808a02e205dc0450175029e01980a68a4f140c29345258a061492291c5030a4506b601b81ac835700dc0d5432980720ca216ac68905a90b5e34482d68d271a143494ed9808a3b6276ac67d1da9006601b80189d53167c7544dd98092376235ec6bd001d3ba61a58e769dcf02e40438ee58112160a771c3410a0a0c5430f4ee18af607f40fd861f085610b40134edf8af615e40478e1a9dbb008c00d83889db716cc28b4ed981aa0f3c04480ba9daf07dc18082429d73140c0df8eb89dab1a043418ab29da7136c5734e658c92) (ReplayFast.packedGroup 6 0x3c7a2e0c559059224d42e0864f1c75407613686890ecd156680e893b09921a242ac892d204609b481389331cc61f0c3ad86411ffb0b2449a89311dfe3ff2814c52f1fb9409e28186530ecd409622983a908a1408e4928feb05e224e280ec55909c624b23b3c4250ecd406632582ae8e3f0b5c13187a08ab3156480e45a985921acc49a45598b523fac49c84c9059224d47f3892f1db624a420886b31fce13244978edb125216742ac852b08b224ec27486430e3e0dfc34d84b5075e1f1418d877b203116a680e85a91fd624e422c84c9059224d47f38689125e3b6c494859d082217c427686b3127613a42d9837f12660ed42818dd501ae382c0fe8dc4a03b3fac49c84c9059224d47f38689203a24ac272892f1276107c76d86431d6624a46d987c50b3a12d43bd8fe105ea0c6c35c8931121624dc2c781f10a1637542978932a03b1164164893507761acc27447ad8a021eb280dcdf909610b267f58939059224ec17a82f11216249480bc1f1060637a2807c6911bf23a42802c64d20093f8e2e684e51c751f7e3288db68fbb145432e832b091611fa3bac5cd1b450ec63dc87690bad0b2649782c91fd624e42c48fe720461a4425b892906fe0ec449985030b92382c17a890a876316b47f58939201e0b247f3858920461a443ba892d1d661f0c3ad87c50ef6190c25b8929080a0dfc25a87dd0fbe407480d844d076210a47be8f268eeb3fac49c84b7125210141bf84e1202e3c7c3ba89331b563f8a811c7b11b56408c34c8932a04716b47f589390f6236ac759892d2046183c3ef87dd085a0b243dc84e10ed2162419d8f5f0a56175c1f88f1f1f0238da811c2c90b5a1ec46d58eb3125a138424a90211fc624ca810c33b0ca611fa7f1cfe31cc5405e2708feb127216247f384b5096e24a41bf8405084a125478f844d12660c6c7ea89309d67190c75942c99fd624e44959017084a24b470b8fe7059140567318e1712664054496501f8c9636da80bcfeb12721624807892b20223f9c80b89330c82398c3e287c30f821dec3ad86c30d2212d480e901b089940767f3848b094224dc298865ca037406c2968930a0370c6c7f390198a1624c280bc655201e140c6db50158a0636f2809c12d02154046268892ea01f3fac8058938a01b14e432e500b85e218dc49250098c7618bc49b50078b42131c6d4500586061cb2801c62f084a36f26eac5031ba9400618d850a9b6f1a246db4fff8f861d6c32e4ffd8d7224da7fdc63705153fe629685ab1fd93fde7f589389feb3f5c32e4ff38cba3c1428a4feb8c663faa7f8c65f1fdf1d6c3ca4fed8b1a17627f5c6b7126a1abc49d85ad0d6a24dc31d8e050f8a1da47f28585126214e42ec4fe99f2638127f3c9310c52189449c86b5126d3f9626186929fc71354478467d8d0e19447d742c98f8238ac3e1867d0fba1f7c20e8425125a24bc32184d706f212cc09d8f27124e0b243d084ff12613c9e30e8fd11e4e0b5a7f0c4051ca93f7e7bf87c48ee31dc43c94fdd866e1f0a7edc5390a1a3f5c32f4fd98a72142a7ebc7710f4d3f56296850a9eff1da42ec4ea58c1e19ea6f2c64b057637922a5c54b1d4a01ca6edc341067a376c7bf4fd381e603c430f4f4980fa03446e280a31f0a02e4393c37f0ba23f02006c00d000e0f04057832f0e4e1ba26f3c12d021618dc6f38de30c3d0ee62a88f490aad0eb61dc856d07610e761d6839d0b051c36067870d07f93f4613c81fb05ad3f3e067874707fa0eec7c246d38da606c410f80b89f9b032c015803f01c21b2c3768fc89f9715bc2c083b49f93057c0804fc781c6054c08046ff8e4e1bfa1f6c30b06410f9e1f383ec9a6f010c01f8d368e5b171c35646df86421cb436f4f7180da3dc2764c5cd1d913f16300860f08a13f0e2b3857507693f062d28f529f7f19e42aa4e158b1238527dec34f0d9d3eee32a85cb037e14927dcc56d0b0208521d3c5a3072f18d434942b3872e0e9c2c142ab856618441554fb783ba0dbc33c85569f6b10bc21f861e8df31be408940f581ea187a7d9c5c90caa14927d8c0e102013ebe135861e9f5b064c0d54285850a042a7d5c0ff1f4b001c04a429785420a5c30f4fa38cae120a3b7c6e70edd3e8603f80a29f33022c0a546e380ee02bc04b8e830dc53e5613b8026836b1c640da4f8580fa034405d4f078c3618341584e7d83a606aa70ace150d2139de71b8f7e9ca700e4729444b86ae033c73b43378eb6197a050c40706fe02842ce8e7d066e3c1a1efc4cd1e5d0f6631b825d08a50cde1d484fc81430cdc2ce84070b8602842f88e9b080e170c1bf83e90b3a02841ec829d05323a82050c37f0b3a101c2e183df07d20f64203837f0b860f7c1f485eb066e0ce428e851f01410ffe03d80ae8143101c1bf85c307d2012c14d86ab0b3a3e1405083090d120a542c182d103fa07ec7d1802704ba187c22580f88143101c1bf85c307d2012c2ce8f85048207e40fa857f004e09dc05084290c3d0286203859d06fe170c12081ed0afe13b41da86371f3202821fdc3fb00a20ffa1efc5c307be3e5414c8f9d8caa14a27cac1dd0cea101c2ce837f1f410cde1bf859d080e170c28183370cea07742a983631f4a0f9219bc4070b3a170c2f8850306fe3e7419b8f949f530d5c62343378c1a140c1bf83df01a60cda7cec37f07d20f9406982310172))) (q (ReplayFast.packedGroup 6 0x443e06a83d51dd944362e185f1221715b41f5510989321202883c59f0be10016018872b0d9e0014190510581ae43c2881c0d31e0544060628077078642d46d8cdb107f93e9608082011f4943fe06c83a51f4143f6788854ca13705cc84d408b811a022c2c150fb811a0e2204dc09b004d43e61378026a1ef0f0c0bd86e287430e841944f338b860dfc2ce8582872b16541bb84b707292c1e3448f3295df09bc1388e3695d3034c3e44a1186be0cfa122c245142228142658a1a848b091457484d3160d091626c84cf15dd08f61228577047943d62d882248c6b37a431a90f38ade1a4a876d0ed075d3f562c38fd4a1e301fc6e250ef8b3a076c2f68e53075d43b62d28dc5075943ae2df85229f6304847d84735a04e042a23dc47b023909de3008452836b06d439a40f984ee03e207bc33d216e0d0207ac0f701e943a603b80c5012d439e1048582a1ab0efc86a50e5831e06c20a3c147012d43761b08072a16701ec859506d86be0f4c19e46df81b241b2337c66f0cd23f4a20ac38f0dbe43721ecc4150651087637d810e8427084c2b7821c8027006c00b801300420f62871c6ff066524a6494818ca1c30d8c1a050df8752028a3b7c60105420a3226fc0c90786129c057876f09bd4376066838f012d436e1c88096a1b301e404b50d7824e05e484f44e78c9e139c85450d586960cba742c12302e23a1408850d3818a02ba868cfd30239433e15282a90c3d43361b0833ca13f038484f50cb80fa034405150c98616118c19750c781ce0472862c29d052a187a422c1d71b99210e422884300e50b160ee82c49f7b010c7de50c38026005c03940118022005403950c186960efc1fe4fab9d063eaa85fc30f065142f6021830b1e150a0614081aaa17707742a950b9861a1d7419e90b78b9214927e3c1271f8d020604080830b0511be23790aea16b0f0c0bd80aea1670f04057507b805a41ea858c30b0a260cc2857c1311ec542b647c88fd09a22422855c0d11b890f3e1e783d70b0542a62e686aca14f0f6c1f085828d9b0da42ab41b380820d3c28986cd0e3206ca852c02f024a00fc1ad8f7488eb048c07281711d0a043a079c47501e60472851c425092e18bc22950a18e663944000832ea13f058c84ec18d1bd6040284dc07b015942660b0815718b5425e0b28157168d425610a821b01ae028a849c461176142460428e1aa11f055c5e84935a0be24d2843c57b210d42365eb827f1711422e0638b74a11336ac34d5087843641cc10c5085857640d2841c6190c0a0c6c229508182420384087506b8a5a2b6a833d067186a0d446234bfba0d62fec5f34f9184fe3e4283fc5eb0a9941f60958127172541ee72886f10201371e0688dc6a0f305945a750718af6186c2838605043208546f89070a0ef032c83ac079012941ce2838e7ca0e30a340d5506f81aa01f4836c3a5014541ae0e481c717a541a6018802f17b5419e1ac8355185939fe0c78e7ea0cb032c0678b569f571bb47d5506392de14bc4b6506181a608c412f504f82c2413a82fc01500ae028a82ed00917a1416e1439034a0b3168c82bc6051fc9415630c860508a5414e0209051807a2da2827c16516853fbe7f785d8a09b302c0e38be888db0d84236504b8bda3c02824cb8f08c22dfa823c06900ce0b12822c06f00e20b12821c163175541066278159179940262819008a07f048c0938ba908fa2e4a811c4a717551e7e088879f092140268049023207b14c429c89a2a077374402c8df0a073055481c447d825a11f281cc0cb00f205c404a8147828e063281bc1cd056140d62838f5ca0671864302844ca063006c051502f82460442816c043007e2e92815c60d0c32140c282848509060f4419f50238a0640564d6852f1349404e283901183ae06aa805c41f095911b6281850508da0d023f1c7e30fce01ca1cfc39f06ca0ca2740c60d0c363a026f8c0351be140262818ffd934e26d429689ae9fd7140c4a589490a5a251a7f3c50300ba016c2a84fd998a605640b18e3b17a22e5c02c8dd08b833f645ad815f02aa2e542e08bc69fb3059c0ac8163168e17045a14e3b98a6056471d4f5d83aa06aa732cc3d189611845d64e3b97a2314c0b18167172e2d7c6f8c0e9126b01fc70d49338a0601bc0368550925f16b431d8e04925b37c4248492b8e661d5a23ec0e7021511de23b847d0c3d24a638386ed01fd249606b8dc4921706ac14981d70a4923c62d2821a8b8304d46e845a98c4a3f622acc62f203d0b267fb892f059224d47f385a9127623c42e0892d0c86136c34d87c105ea242c2cf81f11c56156420f8edb1b6624a425a841105e2249413682d7027612cc1b98379076a24ac04e809f01723b2a498c41f096517062e089291cca24ba2e0c2c9126a15647ae892b1c7624cc2e0893b126238043e1869892633d744958559059224d42e1840b06fe0f9419585c1127638ec49986b9126e18ec3cb852f126139962e0893b059224d47ae892b1fd624e42ac8fe70b2a12dc34887b70eb6399471a89329ccb10947324f5d8b8224ec7ae89330c82109480890090f861d6c7fe4f5d884a194c28185c112763fac49c85592022125424190090f821b0c7ae84b520161a2430f845104da09ec8094f5d9fce3d7449850098b72405480486969ccb3f9c7328f5f204224dc295848b0c76197271dc37f080e) (q (ReplayFast.packedGroup 6 0x327dfc4e123a92b5e2c48ad685030dbc7df419383260a026e6cdcd00e601141f350298c5240a27eec6251fb9164629785911dfd36a62d18da89faf3f5c77f51a38c9a468a8f9c06f00ce106a8ccc4e12331392e2c58e4aa3e30b7c17089bea3df0d6c49645919fae16428f6c52b1a6147ae16f82db129d47a61868328a3cf170c1f451e58b5a175a8f1c5950b1e25b2800c5f1075e14ac8004f4d8b863d323cfc1250f3d0fde1fb83c8a3bb18dc2268451064e47728f0c45108aa127c19451df8d0616ec0f38564a01b18948064f538d0a3d4a8eec10900e5164631285910a192c1626d8b04a3b7120c3298deca3b337b422951d78a621eb28eac42523a7125481051d1828212c625c84b0a39f16e42688696848307b412051cda1960902102c205041a160a7a5c4e11e95472e0558f4e9ea717447a94f7f8a723dfa8e4c5890d21471e0ec8de0a38b00e401983b69e330dd42eb8f1907913fd629c8ff50b51470e2988514a38318ec3c651bf8f1e37066e08eb2a37b16b475951bb9bbe0ac278ac4db1e29464e1bc91929cbb39743e151b98aee08628dbc5b909ba1a5a8dac59f0431096e0e6825a9f2b09d47ca4f3f8e3a3cfa8d9c63b235146c601b8035052146be3dd8ee8a35b170c20385f0a11342243d251ab899a3cc43c751a98b7638128cdc40723362972724c5c51c91469e0e68256a27f101c89f4a5d8b3a101c8b34a5b94b614bc52e51a59d620eda8d1c5c70a453d4e2d190591ea546862d885daa33f193c23f492982a624a28cec5010b6a0de42b2519ba1560fa28ccc40509f91d1629586318c9618c415d867a8e031c043a243238a120c8a4e5c9cb0306248a752c6071d49465e3238522a32b1824308867aa32716f42b247178092012c29441b183621c5c37d515b8b56456a8c8c0710381463e32784e31ea1463609d8f6ea31745b449b518983220702169c2d30591461e743818c828f01e40658155028d24a60718127125137ae6f5818ca30b1d1c3958322a30714c431e865ea30304ec7b6c2731ed9450e1819142a2ff07c487c517d8f5a1db42ec4f598c623d628bdc5930a1545e62d78f40a2ef3eec89d8da684870a641214c83819e137a640cc83071a32028bac06f00da155a7a0c3f30bad08f60e7823c9aa3054c6a842238e3a1da411185d9035e3d0289bc26f226d45ce2e3864d0a4945c62e6915882fb0cb40be87aca1531394854513783de44da758c56d1d6145661bf91588ee31dc418d83aca2df00dc0198212a2db173c1838da2827b04f40a1899ea2d70b7c16e892082a3007c0a84ad78b16161c56b5169880a459e1bf83b482a3008c0a84d318ca63a821c4c1d904ad0c3e1878388999b3334698817b1945459617789daa2c707c413682d6a2c305c4696515f86f212ca725c5af1c9545760bd8ca0a2b714c42ec5159880a0faa8abc2f31391295e1798a56a2ab173471e4b358a722cd27b6c30305b215dc71e43ab87360eac2c14305860a3db27edc5871fb512c61bb84b0a2a707c487b5151a12a01fc10d47718b0e14e42d487710bb1452e2b38575075d43ce87982d6a29345240b1914aa29f16c42ec514d8c8e1492712c01f1c49452e0ac8ceca29333f40a98d488edb1db43c85147826204728a2c08d00fe0ed2591c21921963d52589c0db04c12bf65918afd09962c4a11fc23f1cc2091a8a1cdb50aee368a3d9c4db0f65450626a869aa27f0dfc2ce8ecb21560ed289ec4d50d393c36759841f099a3c343e0511780fe02923c4cfed0f121e42262c4c5222d44ee0ee83630aad3ade75b8ea09e4707bc79141b984d606940dc41f58a723a120dcc1f50372065a89cc58f0c521432742c5b11d0944de0d28196881f104c207513589aa050c25b8f42a267135425d813f1c3944c62cf81f1042944be7f88fd0a25b3f744974fdf8b5a161c49785391fbd44ae0f88db4a253369c7dd912786c60cf287bc27305ad39f62d288f11cfa08627f8c01d0042052a745cff10bb1152e20b8e8a8a9315242a54e778a0639da770c6891dc1370e30e8dc2a13b049c84e509f8246427a85ec349217906ce0e381b2a0e315a483850a180864282225c12b089505f6269817c9dc7012c77150b9819643da742c5890bb1137e0728e8480f701ec26f400d819200327e6c1231f99379e0738de69c1b16c470650b3819242ca85ac0c9216942c61aa90b0a07f0d7485c4f91838a3e4281cc12b207d3f260919038926b00cc49a46e3824e3f22062c0c50dc53efe0ee8fbe9dff18f477f511d81ae4472892c1d71f3d448e1ea8ecc87430d941d04013820e004a140c1d50501431e09690c68d9b075c36645a98b0e16a2843c569210d41de0aa90768f5b16d43d64f818caa3e027c7c1d31f1d1e8e32087a28db3048436c47978c821e5a115c1cd04551dde01a8776924f0b24493511581a24452855c07d21551cb6326872c9e2f0d7478b4ded86ba37b26efc0371bbd33360bb8179199943e61818db484e309c487c5121849a3d5a88fc4d1095d08a605585bd09ba1a5c3e2871d0e7e08a42b183cc9cdf0764737511d83a6082c130511b83b6155a88cc0d9014d445e2d08692a22b01f47c285d1017124ae22d91151256124288ac45b077e0cba889c07100d6097a888c03f024a1b3a0d0c1c70a12063c0d04ee580e201ac2e885c304bd08e60fc82391dc9) (ReplayFast.packedGroup 6 0x2b0249dca9b006e3a0454b88e50c1a186c283860517fa074c0d4824d1bb20ab470983091dc245f417b893b183945f651a8183137d442e1b7845287470e8c1944f078c32181422a4e758a0e00dc0e98e75035111c6281850508e20d02709ca8f0c36181483990c705192f4e5e9850917dd2cde46f852f11d10f6601c850506ca0f647624a9795362cdc54b4b3f85ee26aa59bc50305ee4372598c6190a0a181472c9045026e04cc229845115f313041944a9b8d72239254bc8e51662140c59b852f0d722cfa547c60d0c36140c28382af04563c1a28bc6450a2d298661b8c2b071e2d52472ca9b14c20aec4728503151e1ad457c852d152d2be635a82bb0a062be454bca9705e22cda57cca8f0cee161c15d85ab15f2176435a860d0c3218143ca8e130e96380455085150c5a19142858b150636428c22684ed08fa120a57cc5ab0c0a183454786770d6a161c15d85710af21864281832b0bb21e543a58e13154218b4285831b089a12d427c84ed08fe0f9457c4e138f261b0c3ca874b0c3218143148f2d0a1612d47094b2d81a201ca547c2bb151e1ad41788b30961307446ec4af58a0601ac034855095372a6c5fe4af18a0614149254a9b8a062a6c2a6852b11ca15c42bc86190c0a076c74c910b00d60db41b1836906de09841f49059089a186428184b509da127457c8b2d16622bd45788b090b1245f257cd1c5166e2be431491fca38b161c2d585d90f2a1e4c70086c31e5a2bfc3d68b1495372a6c82bc56920ad2a6e54d86baa217034c12f90718c1a186c118822d05593f960738ede9577074c0d44a9b8c1a18148e24a618ad218147f248e58c1a15a4302910b1576298454d923511ca41c433d8fe4a0e315a4302920b1a7a10f434948e5a4ca48d45308a9b22162aec47285030a0e49740eb91630aa2389c8899070a4cb48d45308a9b0c361814145523594c22a6c2b4860505763f967f286ba94c348d41768a60a46b41641788b3ca417128435d51c5894219ea8cbcddf1e0d46361b38450a25b001c371510b85ba0b8453090591679424607790909277140c2b885791276154c2a6806b06da0d8c78183e9130e442c0558908a21717ac5b54efb884a12543198efaa1bb26f44d5852f136540764d989bd0a6226e2738c36b1ce13d4693387c09e7f195c80e4f218ace442a72bc2fb05fe1f8a1efc41f07bd0ec62ca86230a620ec47744e418b86012c022837f1cad2cee2dc920a9673171c32687169667188c31d912c8a8b15148cb4845806e2112244c0470096122258dc40507592ade2d28fe086f70dec2594a9987220f0c0624a5f80964372515c5810ade47124dac37f07460c341f445bd8b461a4a2afc12f1ec5089e2af8a99044e2ce426185bc844f089c4da455f936a297c59c8227844e28ac58d91330d8a157a52fc4c3136a36a417c8a5e8abf2c6c515822709aa1f1c720451986ee3c82113cb3b24ca2adc18185188443089c2af8220961b069492b4afb89a60de40f3814309663cfc3b14a71896e3ba22dec9b5074e0bcc52f45198ca21a548548f51246a2bec3b18b0d0e3a1e0c8c68ab724d206bc28c8b33037e29c42de8a2b0156089a934d2350ca209cc22b8f72a46b1944854869509c645b49328ab7145648d47b652679c56447a667c173199d390634e869b0d3239042dd864316662bec5388e4316193d467a88ab724cb2cec8c6c6af05c22ce27a8cb3b21523d448c6813b24ca28ac91aca7115f602ac77b8ccf09a62c6a8c6cf6d24ca28ac91a8b1a9ea33d448c692658992138c8548b0d16362bec8afc41f22bd1e8e34c8e1f0f45498e1af83408a33191428c4f9d837a3e72930c0d304bd1e262c68788a4bf140c2a9525d83ae06a228cc5b50a31447e1bc911ea4b701fc0134e7b9e6212ba391c5fd0bf21c8c73d51f1a3e2259417b8ac0a4b318dc01b8035051d495e6ef85292456149292ac2df120d494e29787aca34b16948d25251883e050c259524f89ca45b27f9c63f065a16d47f94f418b5e3d02926c1611939492e1b1833ea243167c89047dd8c7a1f72924c581075d491e069822d234d4916195900d8a5e1e5a7f9c52f1fe53d0629c8f409e37391478d4113830a044c0c04f938c7647047c9900c84530cac11452438c862642920c2e112c148fe0a68fa103e2086291ec0d71f4148ee0f39192a473134472052378a5a289a91ac13f136948ce2d6869ca46314b43d6417d8c8a05f2917c13b096529165228ee8a45b133c763522b86c6075c2ab52298b3a392290bc379242d2cbe298852d165d489e2e683e4a44b16b4911c4db0c861a5a910c36106814876324867a9c270c6c2264ab58bf2197a522ce132341257690e8ab5098625741798da91489487e26e8e40a43b0bdc4ae521b89723c3290cc6270cbd485e2dc8f0ca42b16b478652138c861e32908c64b0cf5483e3618f2ca41b133476d520b8c761a5a0cac1950561053e212814e9cff071473f520980ee02b2903c367007201140698e6ea40b167420885f0a4070dfc20383aea403029488b81fd05ad47fe2f0808092570d3449551fd8b5e38528fdc4cf1db53cd60fb8f34a35f1b148d751f9883e132c7484e95a2723a5479651cd8b8a07b412691cd043147de16f82dd124547d6070907aa2d70ddc2b24e498d123922191c355064505fe170916a80f705fc03d400d8696)))) (q (q (ReplayFast.packedGroup 6 0x30cc25385790ae230b41f583c312f505ae5a9815d16e2045404a8c3109de11b4616838918560f04062415d822a05742788c3282bb2b0404a85690af224ec1d78045000e2e347c38bbf186205740b54ac1812a30c40228007171a3e1c5df84a70ad215e449d83af21960e244b5493b89f604523cfc46109bd04568198095800e2e3421e8c2f012a0d5c27c8c2c812b001c5c68095177e10f46178c0f16e22f6c2768c33158224ec08a8ba3008e37c45a984911d123f5a08acc33127630bc56084910ea21bd408a409589da2f6c5f78c2f0f3e130427c8047000e2e3401a80e71c3601d46198175185a2b0404a80cf09221d443aa86e10e1242d40c68b7102aa05aa3cfcc3317de30bc0ba8ba320e6039427c8c2d06ae1e7a5edc00717b62e32739c60d0c32011c0258484944f24d45a94a0da14a39ca500ca27141a0cb45004ea381ce386a61ac50320c5307e238844c981f01147c34bff8a0614149314bef800e10f45c64bdb825610f46174ac19866001c5c6845920e6431c5d1493b800e2e3401a817902f62e8c5b880472121001e0038c0e869f141c282803324b507160e6822d1bb105ae8658b52812b0d1c1ab834b209630ba003cbff000e307c0e2815f02c62d4c87f8c30800f071449d8c3501f6186c2838605000e2d4c7c78bdb052209fc2f78fea800f071483c8e830196001c5b880771f4a0252003c0cb000e071449d8c35183e41e4376804502d602145ed81c9024e3eac07f820101be038470d8ba31d460d3c923821f15822fba003c0cb04fa41e47418fe5012a001c8128e590cee40c2781c2311e0540c607d9054a04b41e4376811f02013f960e28fa58402076406d85ef04c1307e5df90790dda3f1a0e2cbff1f4a2dc48128b5300ee41e4387908717de40c402090811d0600b40938fe502be2f6c0e286cf0e12063460f906905362e8a812c5071f1e2f6c8438bef20f21c3c376827f1f220804492807f177e056e071815b20493e9683c870f210e2fbc81886ed008a05ac5ed81271f4a00cc03e8e1b01be09fc0b080fe9f4b421c5f790790e1e40c40b59081024e1bb47418b5302be3e945ed81c501a6076412b821f158105ae02281d920f23a0c2838037206a06a47c7827d04022d4c0b58fab20ea04845df9091174540c66168507019203345ff8b7116a63e3c8188bdb04023e42840c347210141e683c90878532307a840c503185a0d5c8338c2f0cf242ea83cd0790536307a83cc6f70c1a186c5d182b5210241a45ff507388b2140c282845d08c630bc9108c2aa0d305dc5b880d304623c0c0b88bbe9dfb01040e386ca958301045ed9069031e3bf21a7c34715820d3c825c47118550a3630d8605051a41ca818c07d1249409609380fe9fcb21bc100816501293f5e03b85030a0a42d48698c2d07760f1c5088c2a9f53031c5b54f9f8a5e14b41134f8d82e205cc5b14b9f973e039c5c34f87806a141c282808501d2009a779c61b0a0e181492c828b051a3e3c7f24e13973a2ec42898ba497e7058483c8df117112fa65898c3697cf07642bc86190ad218141da845101ae37825eacbd506b60d646204bd59f52313259fc34f069a31321cfc505073d2c4e623851317e52b061aa835b185d2afe615850917b92aee0ec8b1295433be454bc4c1206124ee281836d209523961b788e491db057c0aa8b8091cb076c92f486f8a0e2aea1c4cb53072230b2143c2870d6e2392143c57b0c360a1c1c488ed10de2afc1c488ed050e00cc49d8a9711ca15c430d85690a0e181455082b705720a442a58f8f0be12a8681a8f8d15412afe5608389050e24ec30c85030c0a07742a98b0906de114c4768abe958324ec33a838912760aec5509085152e3e341c4893b05762a8447682871be215ec30d82d705b62b021c4c28707120bdc4098abf8af6186c437cdf105ae47c21c4c93b07122afc4378b098a0607747cf4abf87120a1c49d86190a0a181443783690cf22a6e812832887130e24437c287152e186c283860505e20bdc4a882910a933e3c605438992760e2433c9054871324ec0ee886e850f0a1c1c485491536066454b850305c22cfc4ae8fd7157d21be30c85030c0a442c2a942878a0e24ec1c4854910de0adc54d81a911ca448454b8503161244941434b09861230a2143c3890a0e24ec43782b7153606a447285690af6086415c88ed1cea0a1c30c860522152a6e1c489cb15360b8417a8a4a939715ec2b4821a90df24ec2bd8569206a086c7094549871215241c4893b0ad215ec842821b12760aec7c38a628a93080417a8a9a871324ec54b88e50712152415d920b210d1526035857b0ad2140c85d8b5f0a92272c12a82188a9301a428382010352080c5f343899c4e24ec54b908704020e242a485030a0e302c5a681dd161249742a9836306d20dbc01580cb17d22f541a3836d18022ffc6028041038a300c185812b0d960e3c7794549927608041c4893b05762a5c472856905da21bc2a48c0aa41715ec30d82d71b9e413c1768950a10f272c49d8a970af615a428190870576086c0cc8287209e26fc4d589b3137a3f5e7eb9138a3fb2d7c5d88fc917a1215e75488568a930afc2a4493b92762ff25b2cb9902ee2d928bec1d1038124ee49d917d151d47162f58c1ca2fb181430d828b08fa42344a882f715413b860e68dd89c273e1c54dca6305ba) (q (ReplayFast.packedGroup 6 0xe8c3068605020a0c9c5c68be70cf6402208ac11503b60414729409b8c32181404d8450823f310c0b18b908137026c00383a30ae215e408f8c0f02d637c40258e7320be0fa41c5821d069a2df45b88a9b11390d36025816b19062f541a6847500761ca439b8403188230dc5d38461092100ee01d87050a5e14dc3e780548e0b00ec28188cd0fa614f402a44758a0614e429888cc869b012c0b58c8317aa0d343948737092631045bb8c3907820ff21a6c5790ae2012c1f48049007605ac6418bd50a060d3482680550f9a1f4c5b58be8869b05ac64185071f1e05a4506421d9ce6012c02485030ffe1fec3f78fa717d22dc4297852d0f5d047e08f80070746026c5ea8e7920b611d481c847d0216037c5c6821d180219641a6870517a10d3600383a317aa0d3449d875509262ea45f0803f005e0724367493b8e1206340b88f8d174e432c1c58fce843b40e45ea800700723f64382815918922f8c5d590a502e20872382c503178a2ecc5cc802f039200fc496845908c21d745e044759bb215a43028e790d2609f482d86190af2001c1d1809b17aa00e42b88ea30be2076406b8f0108ea04ac6418c411892011c7448de123ba01f41ae8b7707d230e41e0893b12f511d62b88569000e0e8c2f880d703b2186c2bd82d70c0a1a4c13e905b0e0a11d473f804521960c9c6f04e7f96ce39fc5b44475838a0a7c23a8b629e03186c2bd82d7178a2ecc0958e7f176a0a645dd4e7f805e39fa751c09b1e023a8c5e84e7f808239fc17a82dd12c53c0673c905b01360d34751c63120113a260238ea2869b001c1d18bd50072141c2828c4d069a04ac02380e70e0a009c03e8b7c9cf3001c1d1809b17aa00e430685070a0a181433d8c2b1cf237647448c012012011c0738bd1004e01f45be85490e093a2600383a30ae2186c2b485070c0a17c47c7828a9cf3183404d86050cf6047c00383a308fa042c5c68c011bb3055c0b48bc69803300482e4b8d80360e8c01c85710af615a428385f1171a3e3c492832721293006804834c971b006c00b85710ad217c449280d704a601ca1a6c0070a062ec45c684df08b21d7208fc0070746026c01c86190a0e1414302806f00da0164033811f0652477422881051df240ec0d5802700fa0d345ea8bb90e0a2db2506cc4917c628345d5434d9772056460b409b800e0da404d806d180224ca04dc505000e0da419485031bb2026a068c35707fa39e4248409b81a21414003836906520e2c1d1809b186e0d340ee8c108137001c1b481150a06026c744925f0d721542744c05b03b61e7e6f88bb681370344282800706d20ca41c581150746026c0ac8c43069a077460b434d8a06497c2a886590ba61eba04dc13b0a0a001c1b4832907160e8c01c85030a0e0d34744925f0aa219642e9879f008e039c04d8e529d130774609434d869a010c0958505000e0da4194838b0a063a242e984030f5e1d1c32c87550aa6449424881c308b2118436790c7005e2e6a744c34d008604ac28185510a9a070c0eb865909261d443ab87550dc239447e78e65005e2d9a068c505000e0da419485031d1230e40688e9918093a2600385031bb337b48cc875c81a3174c003811507460da428283291bb237c45e28c41071615e41a584030e861b847328b7701a243bc6024e6582e642ca6ecc05b1fce300635c925e8f3f1ebc5e18c370f3e2e9a1ecc3690a063c041ec8b0881672f6c5af8b59169204ac0594077818e140c003836520561d7459f8c83205a0e8c5ed807716be2d645a28b5516921184059c1c9125901de00383a317b6031c282836506520e2c01c85710a0e01dc87486db0dae1b3c37081c317f62fbc024821f004e01cc05680db016605dc14c8ba0926b140c003836520561d7459f902d0a0a0ca41c586190c0a11441d180390a0e416c5ed8935008a035460780271bc201d40e181d918022d360658b4c9803320c6004b3f967e30e41ad8c3e990704ac0918ba898033944365870b1d06063404b8b4502e22d1a49acbdb205a2df45bb8b6716822d8c5b9835b02560724065893496d72dac1e08c009867010c0208bf09863311c1c88b5e985f1aac8548f84985b0e448744c2b825630525edc02f00562d22382c03d000e140c0b98bdb031a087c382870b0dc20ffc1dd8ded17de39440178bdf21662f725f7c1c31bb22fea5edc173230e426a5dfc0cf21152e8e28185070d962fec606822b17f91c365b08b8f17220f043864b83805a00bc5c14b8d97a2311c5d88c8316e331348498c3e95b7140c56c8adb0a722b42596c447051904de02280390af215a42828367087204dc1948b2d07692be6282836915f12d4e1e98dec95830d7457c4a9b988e0f0461f4a99824247d22f6c5030bda3a62513c6190a0a18148c683289277259c05384b720b2261249ac46112590e8e2828365074511be6278c3b08c62eaa04ac095188a0f0461e43899cca0e2422d845d17490e2661c846317510d3e282807f07523cec86f416b808e03bc1a7415d8ce6153208ac6190a0a18141b48a9a812b0f0c1e38c36800f045427d8389177e0254618816902ba2dc40b58c3302f6001c5c680e90af215a461683af1532289a0b5c007171a0e245df80e902ba2dc408a8095186215e42b484ef08de0ebc5d1816902ee24d40b54389822a13c408a84fb012a30c40ac815d16e2) (ReplayFast.packedGroup 6 0x314496806f20920a6c5c5406f807604ac06286d10d961bb4496806f01661164095810501b6057c5aa84611ec62d1206dc6590ae215a406d41058cb215c42b48b4711da036e80481030be209f459840d18012001c1cf8bd5013201e428280010716111c02a80d1065201bc035803b013604ac2b88579069e432c05183e90036036c01680b3125a2f0422c8461023a2e6206dc12b171e2e045b083c11cca1b9437487550d9e1ca42488493005e2284200845f0cb63f6a068c03b0256001c1cf8105172200b44964055800e0e7c5df90cb20c900060038009073e03440048007073e2f5404c809b00f2000401d812b022a06cc06280550d963a0c06d811b088e2e3a08dc39f088e0eec5c88b8107822d847778b8680ab00ec09580c500aa1ca408d41b3800e0e7c22383a917222e3c1e090cb16c104560048007073e2f5404c809b00f200ec095802d0d96015474186ed0e52045408d83a9125a1b4408286590806174c2988ada8237001c1cf8b5716aa43042768b5c822b057c896809681b7055486c40c5805a00bc015821d168500ee619829f205900060958007073e00e406280db020a0ff43a387290dde1d54249803b0002111c5c7802d1f8e01545e0803d205a42445b940018e623ef400083310a5e1304442410588b204ac003839f186e010c2308ba7025e3d8c5e180b3088e2e42059c1530165036e003839f01a3030c5df906500fa437a062c12b09221d4439780c5019e2efc61b8c03066a071458940c589221d5c06890a1186d01e600380790011026e095800700120e7c2818505188e033c04d8ded06ba1d741dd832908b20e2c068409b8256001c004839f01362d7c62380cf17aa30fc021802b0d961bb404c8447125a2e5c22c8b710dc604bc06f811c813730fc021800700120e7c62380cf02562f542238b97005a24b43658b710dda05ac7e38bd08133001c004809b013230ac1cf8bd50a0a111c60a8c13169e2e2406783a9005a0ca41ae8c11008624b436584610dda2e847e3816b177102ce071907a813730740e48bfd165a2f5a04cc00700120e7c60a80cb005630ac5ea80791822010c496845b09da306203cc505158101de0038447001300240b28009013605a45ad40098c321814003809906ca11442828329013600e4306861b0a06141c082807708260f641a380cb001201e411581cd1bc201cc09682ae80f3080c6054009800e00e404c83650a0a0ca408280db00ee0314095809b0a060f641a3802b00f22d4c08a800901663a4a03cc09b01321414003836506520314082803900ee0f641a3802b01b604ac59f8c3300f21b3c36d800880ef041430c860501321144023801700b23a0449a905b00ed002608280c502561414003809906ca0ca41c5809b0072140c1ec83470012025c3ae80752056046c70d40db8c321814228850703862fec826905b03562a3c02380db23b90026015809721d200245be8b6903662dca03cc105018a04ac282800701320d94194838b0c321814228809b0072141c02280d507b20d1c065807903862fec8ee81aa87b318343028ec50cf501e6607802b0d9e1b0436d809700ea002403c86d317690d1e5af82038822402208ac50506ca0ca42818043007a1fe43fe8b7316fa14b46f68407100502ce1ad8b7d0a0a001c1b283290716140c59f835b1bda0f441dd80b318a9041604c800706ca17b42828329020a0f645fe410588223f9a062c0c50132001c1b285ed1809031630c8605000e02641b284510a0a0ca41c5809b16b2032c1018e83018a00ac6268105167e3e9c5fa81151df9080e04b90e900f22ddc6078bc4822b2d642bd85690a0630ac82d821b17c2080c48d41058132026c5ac80c5189a30e4282800706ca0ca41c5810516ee07146024105819600ac281850721d21b6c36b86e1020a070410f920902ee308c1538ba8820b070c0e78c2b1f790316282800706ca0ca41c585031bda2d4c1e883bb16ee312c059c17b0189026604d80070af215a42818505076a0ca41b48105013231346248b590722059c4b7896d186a14b44b986b912e1026608280070a0a15a404d8579076a0ca41ae8369068e289c095811509221d4c3ab8e830e2a0264059816902ca2d6a059c749019e1c14059802b072230ec0218e510392305c82d8be281672d54021847501651c16281896f12da14b42014099819e001c28285690af20ed4194836900ba00e471d8c5316be30c404c853785ea12fa08ac105000e14142b4809b0af20ed4194835d06d20d1c0378a2708b204548638b70822b15a42bc83b50c1a181408a81c9043a14dc33d8c1702ce0e4461a89728a6f416c5fd8bdd08c20a7c5cd421d88ea2d2208ac5690af20ed410e811500562f6c23ad05b169d0876021902d18762d5410e847d02ce18c4404411588b204ac06785690af20ed472886cb0eae3a0c2498115043a425c32c80cf201213f42e986b31b760d361dd84e8843b30ec5aa8167072230d208acc0f043a30ec5aa811516e5087622c84611ec62d145d58b63022b059c6164105800e14142b4809b0af20ed4194835d06d20d1c5138c4116ae311c61b812b0056032c0218115020a24b208ac1c91826416c5ef410588b211848638ba68137001c01c86190c0a0e8c04d80c3019e2efc6218c03008a01f470d8169022a11441d18c47008a00e403e8e1b2196))) (q (q (ReplayFast.packedGroup 6 0x13c02290910099013e0008503006e013c465404d8012032c00380c7168207145a5906500aa2d7c03b8b550a260114000860d0c32140c5a3804d006a04b45a88231218e448c23f8b5d1ce205d40e98a1d009f14245a4404d8196002400380c7168241945a38b4302a6186c3028b510462448c14d8b5d051a0a2c846817511e5002600380cf018600245df807d1f363082004c507000e031c2818009009a08ac5b7404d818e00240268b730002001c02a8b7d0a0e3e3c5b3850900a2013c0618b690a262db402985430f0e17bc3878abb04020682029c1d90ae215ec32c85ef1576097c82c8247060e1aea026c0070186183430c8bff06be014c1e88079009a13d4241404d8186031c0038009000201545be85071f1e2d9c2848bff06be014c1e88079074a11640268051009e0c6c30c860508e22ddc2298491025a039c0858759223209f43898201034501e60258001063618643028c1f0066183430c84831cde2a3a03bc3d300a50026004860521fe000418d80451be2186422a400980fa001c0048e6080a7140c2828a10801301f40038055018600247cd8c288013001c03e83d500a6030c03b8175001101de7cd8bba8013141c0038f8f00aa01f400483bb07aa0f4c029860d038a013c0618001063615c403b8f9b0d5a0a1c05c821f00f22f4c55f90b10a2606d203cc3d307aa0114019807d1c36183430c8a13099a282423f8117080a39c41248f7880ef00042818b9b1c261b7c2849023162d014e00380c300a501561b685ec80a702e41188c24801300240b881791f0a0f545e64009800e01f402280331c36141c7c780df0dbe014c0e2804d00a2030c0008055017a0eec1ea83d300ee2fe45f8830b08c60024088407781be0134087800700a2013c37e86f70df61c4c36a873300ee056403c8c3d17ba129c0c7814505ba0b6c0cf4079821a0004185832f2162118c1c48c5506d617b203bc001179a43245e0405580fa01140198e1b00aa037c026810e80ab001c118821f038a141c7c7804f0dfa1c645ec90e517d9014e00381c5009a013c0618be317ee2f1c0c7817100a602f410f81b1021d014e086804d00a200041dd83d507a611bc61d81110616002637d8733065d001e0678fa9169a300c03e80070dbe301a003cb4d1f52011402984b5019e300c003800900020c6c30c860508aa11346f88bb709de302425388fc80a7058c0ac879f170d00260bc8f8507aa3022003c045006601f470d8001063618643028b9f01f641bc22a4001800213ec003800917f9001e2b4800900ee01e40038001087211045138579076a015404d80c500a602640b18c0680a7015400380010872314c029816300860d2c05940c58012000400385710af6140c28381c3209a04dc12181c08167015409380b315322f440b58bb0813302642b88569001201dc2f8900880a70154003800108720d9c6298c3f08da11c4029409b813200042b88569001201dc2f880070872110408f9009188d0266250800080ef000400380770cf22c2203bc0010a06057403c8055024e00b4003800106ce140c2e986730aa6016c0e181d100ee37b461980990d9e30441a58c12813301e4003800108721104513838b0e8e304c201834b182101e600480cf180501de003800108721104513838b077601dc3a383fb182501de00085790ae201dc27883e480ef1bbc2b48007000210e42208a270af20ed402a812706ce00e42b885030eba11b4238845907d601f470d80df0202410c02a81270df101560048007000211045c340098ad2001c00084390882289c2bc800909f60ed2029cc5521ae2ec201dc0e302e64272004c0d70a0e3e3c00383a3001200041b38441007215c42bc861b0c0a0a4401d8053240e39bc5df80470092012c1f4805500ee2e945b18b9b078209fc42f4077800e000421c8441144e0e2c0708fb1213a1bc437981770e221c945bc8b6716d214dc7c84055977e001c000843918862dd45d38177213d014e00383a300a6033c6094053800e000401d8009024e141c7c78441211a040c37686ef07460d9c2818c0d0456304c029852b238a3a62029cc1d000e00042208b830872289c1c583591dfa2e8c7e790508077001c000844101ae0d9c01c803b008e39bc5c4403b800e00042208b7f151e048c003800108820e8c5c8843901ae0024513838b06ce00e49038e6f16c2012c0bb8b8f06961c32004c007000210e4220816102d22e52000c00700122be400081c30132001c00485710af615a428185070076072402983a900aa0a640e08bd903523e3c59140558a0e41347c78bfa80a7000401d81c700ee02640298077000200ec0e480990386413c281850703820a645ec850703524214890900880a70154029804f0386141c5c2904d16962fec5ce815f206a06a413e82011f563f243838bb5031a05dc5b4806f17d9015614f829b17d900ee03b800100a6013c0e180990af615a42838b97007640d40d4827d0402058402a8b5f04323eac383818d18520a6c5d891fd02ee2df4037c0d31e05015604c80010076141c2a4403b97f60a646144001800e00242238001172641f404c80790076001c004839f1882033c5ea80b3178a01541a78b5880ab00040038009073e2f545c980991f9a2ea414d8c22800302640038009073e2f5403c803b013604ac282800107160ca4223805501a2) (ReplayFast.packedGroup 6 0xddc04c84aa81cf03f4073416b8c3a3a7207ec16b017a066c07e8846833702f4030805f00c6019472b416b817a0b842cf8eab03e20bc442e41378b7e1512073c2f50052017c031884f018b097c8b7409b8b5a1762014c09b018a00d401c8137214605ac45b864300521f0436180e702d62352014c06300c2017c032802901360314731869711ba16b475c88e082d705ac04d8ead1c4e29d20b5c16b013600e401a90a301ce018c030805f00ca00a406287b11b56398c0cd923301363ae4031806100be019401480c51eca22c20cdc0c5109a22b4754921311b505ae04d8ead1c4e066a09bc09b022f130c75740e78136031401a803921463abc25a84c109863cb446188b7112e0ddc78685ad0d72238204cc69500c2017c03180650132039c26d88a481fb0bf43ec409b81fa045c0b5813701360be4406419b85f60ba442e4117822e05ae17a80fc822f03f404d88770136230c0c7811706ee05ac45b841f018a133431d8f6f027612cc36287c7228220f20c7c0350072109424a845281fb026c0b58117018a1a5407e818f1d521aea0c7c63b10a6188c53887b11b56450440a40fd813605ac06288491d5203f445f8b331185026e04d84c3031e36a4424418f806a00e4261844f0916018c03286b70aae3bec0b58117018a0ddc0cd88cf115216b40c7409b806a00e4261844f091618cc22a841d00c6019435b85571df603140b5863b022e017c01982010b3209840ce837703361f4446788a9013616b48e08f0d0f8a1f0c25c87690e9a3fb42ed84670a7e15041c883f9153231720cdc0c50c7618940cd88b1099a3eec46d852f1ffe398a0cdc0c500c2017c031806503350676062806100be018c03288bd117e066e0148f92831f486c3fb416b822e031401a803902d612d426188c111ce201c0c788b3084a1254229862114e21ec47229133106d063e321841f099a36cc31488d282d7234c08288b3022e03140b588e70d6e089c46085ad06ee3c3425c880682d7045c08288b3018a18a490688c082bb0ddc25b8f0c822f00d4019803902ba045c449415d82ba046e08d888682bb00d40198039022e0572048c6950121057631280c50c760514245849502ba1e94330415d818a36ac049869a828b189401a8039089e12d42618883112e0f7c2c78691110238b43dc842510fa1e0c2298fbf09c21804446924508fd04de31b863310d104a67b782731c8606fc32a845681fb22fc29c88bc818b03f40628899023700d40198039022f1304227810d89f60eb2062c063021a019408b8557025203f447488d70c4a238c08d865f0f4e38ac07e88c506ee031425c8810825303f408688e90c7a3eec46f411f85e223aa08dc06100be018c032853911b1045e07e81170d6e23aa062c06300c2017c032802901fa12bc09d8f6f018a21ea08bc0fd022e02f4436411781fa0bec42b411589fe3a32086c0fd1d5e130c40888eb05fa3af207ec0fd09da45b207ec0fd22d9040630e845481fb00d401c84f1089d036e17091ea81a318043078454818b0504408409b9152133445e40939102133444140918122229426b889e8123024426684cb1145024645c84d1113500a604d8073006a00cc0148037007213248b680112186036c07380c509aa134c3ea88a31c86428c24a8425020a114c26086371132052c408886d0aa6235c09f8b371aae31dc67b8d431ac20c7418f8093012204a407e819d03361af2062c0c5099245b404d80732186004406d80e70202034440d4105806a00e424a844e820320f401a8039092a1094229863705ca2062062c4c922da026c03980db018a039e04c84d5099e22e2062c09b018a01ca06dc82903061fc2068c14b1edd031601a8efa817b18dc13591b0813713248b680470096026c4648843099e121c45d409b8096011c26484870136136c26a88a68137209c266882a8133210c41484cd104901e6020803d1a4a32b404d80d100f202642ce8d2901a6096a04ccd37017a036c69c80411a4a01e404d80991bbe348c0628c6d071e22242848d290bc6350206dc09b013217a4694409980f2031463680411a4a34dc6ef81011a46350404c88d11122142406d91e91a6901e60628c6d013634dc2d2859f00f2036c04c889080f3026c2cf85a5007a32b469b91e91a6a039c69c80d500f1039e04d859f0b4a03146368099071e2242062c09b0082349469b80e70b4a08442cf8d230202350404c80c511a104060e883630a3e1542073c03d215632b206dc35f06ba34e41c78d3481a30104692803d195a08dc69940c58a1202f669a80b386ba47a204dc03d195a026c0698d28813700f465680411a4a34dc5d78bad013602cc1f087c88133026469440b3817a007c00e8087011214848c8833e813700f465680411a4a34dc5d78bad046608e485380ba8133174c0208d25007a32b411681cd24c101e61e9841a80ef10c4221861e80ab18dc49e863300a70bc44b1405180a2363c1e08d8880a30f1c1e18d86809f000418d8f06809b000418d90328013420c000400780a2000406580c7000e00248328b4100aa07145af8b4b00ee2d541858513009a2d140278b4701ca05c402983330dfe40ba029c07716aa118c2308b5d09de2d62027c00100ee2d541858c0f221e2d0c5ae817908c6438c36c404d81960024003906500aa2d7c0638b41038a2d2c03b8b550a26)) (q (ReplayFast.packedGroup 6 0xfec11e44ef935e260c4c88e43126d137e26f84ef0a2a134c29b451589de137c28a85378d5e28a228ac4ef09be132426785430a2a38f42e686af15ed14564ae814312ba145416d85368a871abc58545378d5e2a5228ac6511c9a1a1c0cf8571029a1ab414d8bb889df137c26484ef0aee0b8487c895c89df38f4170895c89bf132426f84ef0a2a133c2e38e3d05c20bdc47a451596721cb429b85148a830ddc53884b7203514de719833b23a610b40de82a709020f4427d8f1e8a2b1acc2e38e3d0a2a0b842e38e3d0d622abc311916d14d216c429b8aa3096e385429c8aaa8a6f29a42d884c1080a45645558dc70ee114561708aac89df137c26484ef099e1abc2e38e3d0a2a475455882db150d145635785c71c7a140c343851505be3efc4c94515833e2ac2277c4c90b8e38f4357925513d1137e26485c71c7a140c34384df09de1abc50189e909960b6c507819f13b513be26485c709be38f428184cf09a61a1c3578ae715520b6c0cf8a8289bf13242e38e3d0a061a1c26f84cf09a60b84553819f05e229ca26fc4c90b8e38f427784df09960b844f044ef8992171c71e85030d0e0b840cf82f113a1137e17089e2894f072c8c444878d0245aa18cc25d063111861bb8f0c805f00bc018858f08c111d62d98eb286bf0fcc1af4471898636a2236c7ad1c3e385a233c4c3074d1186314850e80173e4413f87110de2002a014c0291d11117e014909088b700a452f443b8052477221cc0291b9910860148f4c883700a47ca440f8052103a209c0290a950ff60148aee84e300a413843fb805239ba1fcc0291c750fde0148f2887c700a479343e1805239da1eec0291dbd0c5e014831687b300a476243d58052370a1e8c0291c6d0ea60148e2884bb00a412e43a38052386a1cfc0291ba50dee0148db8804f00a40134073805201ca1b5c68902990d9e489891b122e048447742798052185c13d827903e23d321b2c4251bcd0d7e2ca8a4486bb164c7bf434f8b0e3d021a3c6251fe50cd6340923a8667167c8e6425b8b86096a121c587048500ee0a9803a817b0fcc05e432f8d123cd218fc6a3185d05f62dd8722824316d40be400b8242002a0b5c0d502d50bee1368ffa81230e1c0484129860204a2174c42106f50b9631b8d3c85c718dc58342918c6e0a4203cc03f00f10a3e31b9010851b1674800428b8c863c5212dc37f2335090e2d58e5a847316bc1fb416d8c4a3fd207fc6812325025e01890bc806f42d4743816c8017038407f4005871e001436d80970006002c01b4233841644120c7c2f7031d08b618385cf1ea908ae6f18076843b109424b81108437159c2b683e884071804303848483f312f477441b5880a3bac1f391151f8506ce1f183dd0b0506c631b828e81e704bc079829683471d043cd419f84d6067a0d0c46309bd067e32b87668077031c01d419d935226fc7ef89b68337017c4dd8b2109722b7a02fc05f097a12dc4ce418f85e20bd448640af8dce1ccc057800b065d05b60bd818c82d70f4c05d4145884a192474f41258d1209b4813411f8c7e16bc19685310a2a1cf41e4411b89ae137450341178cd619c407a41118c5e1142086c35106b2362a082c4d71f2503162d787690e7e0fcc78c40bd86ea16bc1e440b7810a1efa04cc02f1ee9024e0928110812307e405b808e80c70abc11582b080bf25cc25d8acc806f00c41c783511e1500ce2b38577043500a605e806300660bc4753805f005200dc04840658ca23f8a01bc03700c700cc75d8868806f00cc01b86b3023d018619e8f1080a309cc15a4033822e00ca01cc05119a633541df8cd0806b18dc33e4033806e00a402f80350066018c03286af0d6e235c474881111c6097c2ab853918fe3404261816d1af500de01b8117007100de0498037017a026201bc0930052017c031806104be00e401b8e23109e0bb405e886481270314014805f00c6018412f8039006e3f7c08288711c46212c1768092820b03147ef82db0125031601c802900be018c030825f006e041443a8e2310a20bb4062410585b6031207ec5870b76396c708869881330184439886505c6200201cc03901322032073c6371b7d026601c80610052017c031825f006600dc10982f310a5024e05e886280c30264049806100be018c03282f3017a1f8a062c0bd10cd0266176809380721adc429859f1d5602f40f887808123018c0624039806a00cc01c80fd089e043401a803901fa113c24580990126063c0488eaf01ce224c7c9888681fb026426082f70fd5024e04c862f0126130421d8893028a221a049c62f0c6e02640738035006600dc01c844f020a122c04880931126219c51582fb11e22142049cf9302350246019803901262c6c048409981ce026407e8621239229c40cd40fd8132039c2d680fd02ba05ac8e4819b897a1fc20b5c629117903f60c780350072229453886230c5622cc430816b2361026604c80fd0132066c3d88dab01ce24bc403419b8f6239140149133102e039c3d88e45226616b40ae8e2f0336181c30080990f721da43c1819d092a20847df84e108fe0cac41b882d201a20c20cec8b303ea22a20cdc0990f6236ac07385ad0052063c07e815d10b246cc45940fd8f6236ac014885b2366230204cc7b11b5600a401a803921463a74757841d096a026442d88a50c8646a204cc7b11c8a) (ReplayFast.packedGroup 6 0x1a1c023807304961b4c2ec87950eb600840e080431b4604740cd8edd0409066e1b085d30a9a013c24587570536047421f80df021a066c6338d131a22327468683912201066e093907b0fa6198c0cd402180420472104c80306c2174c2a6815100c21abc24f84fb0946013c24586a900663f0c0e986db0fa202e438781d58342202413e8748817304740108429006a06aa030c4a300c2083485780b9093e013c104809f04223ee41cd810101a220b40ea81cb05610c3e0b081691a210846705814c8413018410680b900fe127c34385d320be3e848658ff100d209741048821009e106c24f85d300d2155c06190af0d5e13ec245821106c20c3a20dc035208d0c3e07180990e0e1bb43cf8d008423013c403841a841301fc0278209042206ac2c18637061d106e01a85d300d2155c20d80c30f4d106e399924c841b01fc2bb86a90d96053205cc061093e128c02786870ba6035c88e8207041e01243ac8fa10a4202e485783ab0202034414881971cb2018a05cc0d71f4201fc27d86870aea1a842e790ed1bfa3ed4192841a80c3127c2e980b922fe018205cc4fb041a42bc10985d30a761d44332880306c202e23a8c56d1e7902e6109849f09463fc405c8e25010a011412e91e10c6e06ac0348eec8173032c10980dd0ea22094401882d0386075407180b8905b3b0403948298ace46e2106c49f0ba60834410cf111c4a0cf240ad2411375200e0b2816102d2318a106c4fb009e200c10683ad085e00d40e98ff10355083640181d3041a013c3438815040a1a1c0458edd02952056354814d1fe23cac0d54803893e174c72f86af09f6128c100848b00663ac433290af102a0d844108049104a040406882910d5a01bc063800b10052086357849f0ba6397c75884fb0cca205425190af09162084412ce250651208606980c306c204041488e59199a200a40ac807102a0594648480785ee201a40dc5390a622b421b0c5d306c1206640c8d6502a6344240cc16302b233da1b0d03d1ff905461b0834280c30544030475782621d5a40bc1351de91f661d580d08f4b174c2a687a51ae91486343917323461f6429046658b4a0ed2331c6630be6199240ac16302ce319a03dd14900f5202629f87a78f4e1d42187d0fb061e2022408c3031eed203610890e69013109c22a43198632009a339c0f1055914ee339853a900f2cbc59a8b2a8087010c020803d197d14ee1b78e4e805700b4018802b18c1038668080e11a55043629d810d1b320d246c847a58e1e14fa05ccd6d000a3212044c0d30db6092405c80bf003e02243b8c341244d06361e883e4813333340c6403f81c60d6436780990ee21f4c84f8d20800700fc01e80030f49200e3a883ad0f4d2006400817102ea3502400cd1f02f2359a3fdc3e706c21f8a3fcc08507d514fe3fc8a210a622872086c34b021914ee29d853f0a662ca23fcc539246d040630481008fef15bc92447f1a2da371a3cfcfb10f3d1ebe8d187ae8fd705ec64f47a78dea0fcc3d347e38b9a0fac1f383850681002e3998cc3193a32bc0058cbc8f5f1bd43d383f31b06332c1e38d808f4f27d44f889ef068e27aa37aca0305e2274a375c833104e20e44118347105d106e02d841a8db334540ba8d2888c705c40bc8d5481c33ec407086eb213a1bd406786d91aee118c6bc479f8f4e040a071c1270f5d01ee03d879f01c642723acc1db0eb11f66189833c8fab0c1c155430d81660c346ed47d39ad207246c240498092073403947a784fe34823b8cd05039233e21b4c36901660ee2388c7110ee11e6e3cd86ab0f4d1b6e02286da8fa3030c063804500e51c460b9817119251c3e38787108f9f074c0ec82888197032c0678c7a818f032c06780c718b11f360bb817919891efe1c890b88f5f048c67147a78e1a1b9a03dcced19fa33ec64b807b19fd1e9662b8ca721b632aa0d8c1d303b206c23cfcd4919da351c68a80cf213d00ee6808cc7007635323cdc70f0dcd1e1e672817719311e063078b39161a09723b8cc9502ee33823acc555167201ca3abc687023a1a947e947519a1a367c6d090d71a751cde3a487370e1a05e468f4749824e37ac0814741832e097239ecf17067a0c5618a84548e6f359c38689288343344c67b8ceb0342342a399c17b02ee3502397c17b02ee33a2394c1230256339a337c66f02391c962ce9202882b0c2c20a43b38ad215e41d9472382e60dac5de471982ca426238ac65309091c4e7c5893d05ba2432388cd1902ee32d2387c17302e23292386c17302e205d4656400586a20012382c52b23451bfe19280268dfb18dc28186551f5d1be61d48e0a895b107c26784ac8de712ec25b896c8ddf03a47be46e98af215c41f4436586ca431a1b3c36712291b9e65881771a291b8e0ac86df82a6343a36dc0d300e51b5e1bf85c907d11b5602481d100e51b4e2d885af0b5629aa365ce0304f6052a35ec40d081201ca348d0ad09aa13744bd467d899a13444bc414f8c92053a33cc5ad08c1196e68e8177197118ae2558377095a254c09f89de846b08d476c85828c2f18dc13690f28bdb27140c189188bd318ec90c45e384de06a22a5c61f089a0c6c000454981d2052a19bc625066d08fe2e581f7060206fc7b78129047e0214123426584ca04522a2c6570caa1d722a1c1d903aa084a29bce11069d14561358ffa847b))))) (q (q (q (ReplayFast.packedGroup 6 0x10f421885d3094218dc24584f105120a0c6e48281007e00d42e99143029a425c8048800851313c400185d303aa0a22065c15702d2032a144c151086203ac5fe8034807f010c29f803e850b27dc25d89ec82a305442e984a101d613c439684f70b8e193478986370e7a468c2948299042105462e984a109f603ac31b800302a213dc278804f0016062c0ea85d3050213dc40184f122860534044c361011109be16f82f705e62922108c2891bba1b34080420d841a059c0b18c5c81d7000c3438211087a04d46e8810b01d609bc328807684df15ec2e082d70e2508f68a1814c842313dc001880309e2450c389420d98fa057c67e42098ad215e41d741c183823772103c18f12420bb44a741d5a2da09620e5c3a90dfe0c620e0c5e3051106860b28c8a8337059463e418b84d637720c4c68701ea052a086c2711bb903c60bc8cde81c31b640bc81711a95037e3cc8cf302aa318a001c4f70005002e098800a81732a6c5be40a398e2057c677406185be0bdc4f440038d0e000c2e684fb093e13c40518443086211040308ab720be432c3f183eb0a0619346e483fd102d0186051843108861a1c05c85030c9a372403088170506145205cc0030146128c2788431093e13ec3f180d10172489c1a08023006a042a068c5050af21dc2051c00309e2034405187f122e1028e068800309e2128424f84fb0b9a174c82f90cb0fc60f9c1f5864d06720e1c05180d71f7248ac85b819104ba242c31b91e081a3000c06885a522d10346278849f09f6128c00180df0172489c070864d0eba0342070c5d30946127c25080b9244e03c485480e1023a008c15380f681e303c4915821281e3076c36d40e18172489c02285cd0d0e174c059810101c218dc14881a708aa3b8c03980e3816a1e02070c0b9244e200c07086db1cb240da070c213052645cc07b8361004a06ac2a18d7481730f6c05c875081bf000c27884a1093e13ec2e685d30fc60f9c1f5864d16721cb41c38eb1245642dc0c8829907a209741538811029a03e2065c16518e502e691383e71d62074c36d40038942000a01cc09d013e43b2008cef11f5a3a5a001c4f10022000c22185bd086204d486384410d0e174c27d849f0072140c3268f111b920184076833d04263ee4085801f1f0a0b8c14180b9019601a404f85570f3635d406f890514620bac4f340df8a7227fc5098a0913de288c2658ee68073004400184430d0e00e47c282130176194403040bb8ad215ec10c4061826a03b414280768073174c2a6849f09f600440018135218e1a1c24580cb0f3614fc375804307f200e4352822a807313ec0018431026a431c2e9854d0886004424f80cb0f3614fc22080bb09161bac0a885bd07f2018450080df00e600e404e8ad71aea08f433186d31fdd00e60e180a301720e2c7dc81a70071037e20d87a48177174c2a68213075a02ec0cc88f7120223fc2c88904819737440748f7d042603740d3882c8023000c09a84310886004404bcde31b9100462e980030022127c377911b218e122c0658003026a431c2e9849f2236004406b80490dde0544357848b0042200484786eb00e60fec12486d300c2280404b809d15ae17643ca875b0cc5025e09a84fb0882110c34380a301720e0415586a501da01dc085826f004d00e637a818b0312025c01c406182ae356a008c5d3093e446c27d8003218e11042458061002202ec065c3610131004609a849f1ba203a40a5801500220fec0a681d305f5018635783ad15ae431c12586d300c202ec1b085d910021e5447f890111f623e470092308177008401f4061a2fe053201fc16502d23242005c687023a19447e9400380c21abc24f84fb0946013c2e9800300163e1401f8f110e7a3c5c19e8607003e008c189811d0172106c8a48f73199a01541708906817343b4051403f80063e1400580610d5e00fa04cc801008500fe00c83610ba6153401d40198ba6153440388188017000c24f84a30402174c24580d7223a081c107911b0092148401f836100323e140058043920223fc47d88f9068e241200cc003040e127c01f84a301ae012403086af009e011c03983fb0f9e006408e8da301e21d5c16b80db00a900fe00182070ba6127c88d820f0a421abc403830e8043060c29f40198d421aa4339811c8007018424f84fb094608042e98803003219342e38f110e7a3c5c19e86370056008c012890b023a084c88d8e5922e6038c0e686db0fa2026438387090e163a0c37680030f3e317c388819b20ea00fc67840199006018427d84a30ba605442a683610042084c00c8089008601a408e801b01750226401880101c1010e02780b8803313ec01087510cca20a4065821310060d842e9854d02a20184357849f0946013c24580dd0336049c00c80730386069c2a181cb0086037c3cd87ae8033011c00c827d0e6d008624f84fb09460224104880306c2174c2a6815100c21abc27d84a3009e122c063802103861f3c0ec81cd03a6010c75886650336049c06f88010f5d037e2e9854d1b461d5c08e843f01be043483d419b98ce344c6888c9d0f7e3432010c4fb00c2174c2a6880306c2031c0a886af0946013c0108fcb11e202e440081a1120e0bc43a4402189f601842e9854d10060d8406381510d5e122c010880103a900863578ad709f6200c1b080c70412054424f84a3009e) (q (ReplayFast.packedGroup 6 0x63635e818c87ff0bc453f42fd85fa0bfc51d43b5882216741da43f585e6298a17cca8705f2294a19ac1e706690f6e36287c716750f367829182875714cc1ff43358b16088a11cc6230cb907ae3b48e4a815b0cb42da86450a02107c265837907561d8c3b0873f0f061d341e683c904721eb423284690baa0fd429a9111066a0f6c37281eb01590ef63b4871d03ce46848ef83bd21e90eae26583aa8dab06647fd46d3818a1d8a364c4271e6d0ffe0648db107fd131e3a2914e818b162c06243ab8282457a1cec41f23a1036630686c88107029c6e280d9073a0eac2ce8083075d12e625c84608077131c01d416182ca058463246cd84e6406218ad2210eba0c522cdce9b0b36168c12c46cb84e61b2a1d9c00106360eca365c3f705b11b26302861b0c32152a2bac6050c1a19ea2b6c56d0aea17c20e5cfd11c3207f40e546a982d6007c83646a5999e3552339c6730d43118c68c467d8ade15dc2f8466b8cd619c409790d08ce705c469946638e5e326a159c25d1e6e009a105c5391fb906b610581ac81b3036415991188247048c69742b39e4a0aca32dccbb02ee348a2fdc60f0899178e0b08d0e8bbf16242c689208bb319b4333861e8b8314c44ae43b98c6e3eba0cbc1970771169e71382c88b2f47fc49243f98b2e0fe22c8c6231ccd155e312865e8aab16b46e084b284cb1a0c13242c384d60aec7ac864b23750b06844866084df0b0c160410184de04020f7c1ef004d14fe8ca864b0c623a5a29dc62f1e6d14861bc875f239d117e27f85871b5d116e47f89050a5e240221cc5df087111562cf8e38888742ac052911901060faa0a9c15319ea0554632415382be054c63a443f876a177c2c1439380020e4c1c68b56887317942c1442f9a2e05dc6594251808a012c1f3424f849e0944039441b84a6095403943fd8b3a46b2160c2c100e50fe62c785ec87c31624364433d867a34fc0bb8cdc855b182415642798e1a196c0bc87ea819f03bc7be40cd8c3609e2002c0cd000900de067803687b71a048ce43c789a6472a08dc4d102350ec62729170873719444084127824e1ca21c7c04508bd088e2d88222870f18f48144385808e3bca1c0c5ab07610d1e613817517790cf60bc817b1955065e0eb8196867315e42b883ea85230a446ce8c8f071e3652189c3130cfa25ec26b8988862726544d084cb130d084640d8210861f3e146e390cb21560dfc7a942eb95fa0bac26884cd15c90bae57584d716050b1670382ab9c22026a13ad041047a09d47a442a3a1962adc855429599020e441c98d7e85230a44644838d19190a461c883931b1d08f611e815902ce31d2144c24b049201ca142c15702d2358a141c16102d2055c679428185021b8c0b18cf485031b7c6b1427598a205645e7423d991e05546b141c182ae05a45e441a182d206820d6c1d30359010e02185ec835b07040d64021804205d40bc8d1a842341ac56a41d583aa365a0ffc5890b1625d20eec7cd22ba34a20eac3c719b1028e051815502a6317a0bfc78702be05fa0dbc2e30299066e1388290832b02cc85f83e882ff31ac0bb8c5882a3158c498410182fe243c17a896281f33e345b240df8f32037c0ac816718b503c647982f1120d038e306839d0fb103462d2821881871c4c06d8f8b05e628e205ac97507e6261204cc285097a0a1425c8a1880f708c46f9404f8dce05cc0b88ca08043358c0b88d3e8033055c65b400389f600640018431088604d4272849f02021a946f180208007000c04c80190b9a38f40a640218d0e187c6e480d08017052c1e887f880071abc04c80030ba6075404c8019000613dc27d804f00f6008400586371eda1c6438940218006006404c84fb00f6128427b85cd0ba603c438c80211dd60eb421f842f0eba1cb46e480b51f6e084438940b58eba1934151903e8043000c00c809909f601ec0788719004218dc389403f8a3e0ac2010c00301e2006404c84fb00f613dc02784a10946127c2e686870ba600fc06181010d4a45b401082c503ba1dfc86282950872038c1484021808a0544010861d05621b540de80b504b90086022804f0c3e03e42d382750f920f8405a802082a315540a881d10c3a0ac2080c01901321dd201fc0030032026427d807b0942127c27b87750d4a04043438299052a45cc771803e8203006404c84fb01e2000c03d87190eea1a94251849f09ee17343438101008a06548b982a3037a06dc6e4825d016a01ca0cac1510c3a37743894151809e115430f80f90eba09d40c6410181ba0f9c3fd845b036e45ca078c01901324552061c04f0946127c2e6868701ba0f9c1f586d5108a012c2b68581070a0e1c18691e102021d0204cc4e50031025e0b4819a811305840b28c5c80f742ac2e683eb1d920e1c05240438a5a246a01fc7190ba643f4788808880770dfc2d083b480471ccc0788cae804307fc13a8194803300fc00c86ef003204d42218431012e006427890c7094210f42e9848b0a9a0084400804302ae05a46b2401989e208f424f803f0ba612840018019004617ec78880691f124332011c4f1003213dc001803f215613ec34a91a3219a007c0118dc5124a451c061879b00f5006635784f709e2000c01f90ab0ba61284245854d0032249400d914700420c3c04c402180420d8200cc01906c200ea075c26d240100fe0a890c701d6) (ReplayFast.packedGroup 6 0x14bc198404d81b20004281838d00522b4c56c87471f3e1cac1f68c3e806f00242818505007a0364004836f0a06153485d85d3000e00c4000829f18260e3401487470e560c841858c10806300242818505000e00c42788037007b12549104037800a313c2bc8c530002310c1a885710ad230ec1f2830b077e00dc2e986b30be2100419882870e8e1d0c28987310dc22fdc86a8ee1038a136c10f80b116f100de0028c43077e314c01b80d9092a000c35d403780020c2c06c8227066214bc5794031800a03644728c0680530e342014009809a001627c8571000a01142bc804b09da0fbc30c860d0912036436f80470a0613dc1c488b5115622bc44e852f0171001627c84f7098615ec30d806b007a13b4004847d000a1bfc047802910de00c47fd40298dfe0e3c014807508fa03642b8861b0ad2141c03e8c2b1ff649742f89009006d023e5f9807d8af6186c018c29b1c060402002c02900ea04b406c80010636140c28280bb139641fc82d8c2b000a0e3c063833917e600dc804912108363b841b89053038e0d1422c8030800b272c82d850301b202ec83f80290af215ec30d909705ae023c0e281c7000a4024359912106123032002c001188e00145af4037988e315401b8b7c807b01ac1d980010636183430c85030a0a320c2768483001201f437f8c0f06720d141c4803d12d225e44c58a61012a0c745bb8b7512562dea01ec4ed0a0a140c30c860d09060024035807d0dfe303c19c83450712141c074802700ea320c07c803d10de141428186190c1a120c6078339068a0e24816800700622fbc7138100807b141428186190c1a120c6078339068a000418d83710712320c01e91970c363fec17c403d981e0374283850501d2009c03a8353026637841cf81c3007903e660784ed01b2140c2a686b30dca0a1a03ec0bb1396416c547406b8af6186c0048df105ae13b407c802908fa130403e806b070a0a6c18982b580c20e8a035c02900fa0ce45fe860d0c3215ec2b485030a0a416c10a80a700d60cfc23f90c681f313b40048df101f20b9c54780d70a0e3e3c28180d920fe1864306848300020c6c2bd861b0a0a07648e3837106920d143b28339056a028486542e7801237c427680f90af615a410a905b17f903e630c860d0906186c2bd82d70a06141485580f906720d141c489c105ce23ea1d1c90706b30b8447a434981b218342b886bb1bfa0c1c356403186a6000401886c1125a1b8438341c7983a071c5f5431396de05cc5dd429f80020d241a88c3681b3128406c425f93520b844ad40d984be184c27c80d884bf186c28183590aea1ae44998af51fce097c37a80e91be20e8c03a8dd11ff6075c4228551181e1ba43588353053e000430c861301b213b424e831284bf0d642ba861b082a3fec0eb86b90a0e49742bd85691fce1bd4384821904be041c83883dc8e13186c7fd85071f1e2ff220ac6f506b215d435c89330d6a404c20a83590aea1bd435c8af51266013454b810a86b31bd482d835902661ad415d8415939615ec30d8dd108291bfe2bd861b082b0b5c0804359809a19d437a863120b6000418d85710c3215ec2b48aa101ae0d64260821501490c4e1898c45187a10545ae435380020d441a98c40853f128430980d909f21bd4375860d0c321bfc23f85a3053e303c38446ff8dd61ac414386f50a061414863829f181e0ce41a283890dcb14142818339068a1b9437f429f853e425a384c33915e218c237fc18313f50a7e250829e8dcb025408d8b7a853f184c14f86f51be2417c26080d8853f184c06c86f50d621ad437584f9053e15d426090cb06722bc437f429f89f21bd435886b50dd6140c282867520b6130486583390dfe0d1422c814f053e00a45fd80750dca04ac0ab8bc48dcb000418d9067007b414c0008031000e00f449686e50e0f312c62090b516ed1bfe14386190c1a11fc86382790712283c4fd8a071c5e27aa12fcaf504bd1bd6000831b0c323a72375c61309da13c406c435586aa1a4a17fc43521890b9e17382ff13d11b7e02e805b24bd19f68f386df21c219f2049c6fb01251b9e1bb8e7a8adb0974228442f8356084a0aacc6902aa34620b8c42f02e605c465142178ada0a3c10b46e380ce0e6e7b1839a86630d2c1988f1d0801007600e8015003607cc21041238256048a36fc67d0a3a479a36dc33b0e290d6600d8ef906b1198631d8fe90cc11b661a8918508051b4e059814482bf057c683443d884a10f2242c4850d9f02cc22646078c5e4842301c51f22f9168e23e814e82cb055c0b28c708787192470743598012114c3018080807f00fc90842a3875a452c151915886af1804303848280730eb41d4803886ab168c2d0911683ab07541df83c319ad09de1ab86d31b360d546c64041884a09dc726403d8eaa1b3c2488041007a33021abc35706a20d646c946d386a60d6c6c8402d805a00c46844645831e29022dad0590b69155617785548bab10948ec919e887b11f421e84828b6b07c42d188290ea2160a1ccc4510732114a2aac2df05ee29e229ac5c70c9a0312299c5c70c9a1b4a17ec2ff1e5a17b217cc2fd05f1140620f855482cf14040b3815918dd14066a4815518f9058e280816302b233ba280cd511a050abe15a82af208a0e7a232cfdf0bd9110e8d48df51bfd0d062e190ab1d96110a012c0250681))) (q (q (ReplayFast.packedGroup 6 0xbdc4cd8971120602d434380bd14e21ec4722922d131e193c72683651d9e18dc178894a817b13242718ee7131d02d611389b909aa0f7c7178f2f1c12263c4c0841d1cc6138481089ac80eb000401684b500ea07fc06c8907133e26ec4ba86bb0d0e072405e8993084a193c8cf8e4d06560d94767862103ba26c4810872d130a02d414d84d31b0502f61bb84cf083e12ac3b187610e7e1e0c3b4875b03aa261405e91d722f20cac38289b083ab1da43c185cd03aa26c4326916d1c7a24e419a896283ab18fc2d585310a2e075490c8fed035e0cac4a78921226e489c00983d0839325d41bb84c909ca138c4c280b51326047c8fc85331361036625a80d9133a25ac10489a10c4647243dc81c31332171c0e48e3d03b30b844ac41c98b8e193426484e5018a25ea06cc4b50d76093c31191c90f721e0c3b480d911ee07640e488fb084a467c19581d51202408447f834f11f107260e48ee681b312d431191c90f6239143db875b0f721e0c0ff828701b20a7c4b48425233e0cac0ea896f204225b44b3853909a62ad4807429f899e107c25682e1230218aa06cc4e509c60362143c001096a188c8e487b90f061a1c2768287084a193c8cf8e4d06560d940ea8ecf09be188c8e483770f623914257813b02863db402a42878c4647243d88e45245a0ddc0e484af05c204ec7b68956849f00043438973120a13b410889910c9e39341b28ecf0c6e0bc44a64211899e3b6c31489a68413267431191c90f6236ac49741d98992138c77388fa81b3259c8fc896880eb00b417b80750306286203ac00105ee12d40c18a3113ee1aec343807501b2076450740d99462107c06c84b1073a04ec7b689e881b3162c3b1876922da273c8a78539144501d64fb8377099213942718a0300ea036450741dd879a07520ecc64f1c9a0d94767863700d5075631e81588393137c0e1c62323921edc0afc75b230505566fc84ac807b03a4077803c82071824308843d1d9d03668fc811f0ec614d4514407981d23dea016c02d0c5e01e476780d9133625c44db8903131e133c76386c50f8e1ecc35889b881b318bc03c8ecf096a036417b8b1d145a2c3c56e80a3027e190c37340d98d620bdc59e4079886a1ac403c899b12e226dc48189b909aa13b47178e091302398c3d989ad2042263a03cc001086a18bc80f82f705be2ae2016c6b1000200b421a84ed00f205142d186491c9a0cac17183650afa0aec318852b0176306c06c90ad12123c7c7cb890081b315f48f884dd09aa3e5c4bd8f1f133102ee0c182b480f3000421a862f096a02ec06c81c7011201e42d6901f007d02ee21a8103056a00040a690c709da09e432590cb01760c24118855502020ee42b58f56820700042ac40e380021a241718ef480f302242d682e101ed00fe4ac895308c2255a016ce9d0852187430a862f1d9e00fc27686b101b2071c071814d1f323fc46e58773010a031c0168079023a380c0a680d9038e0c047b88d7280f3333406c402d800200b432c86750cd609dc011812700f205543688493038607243a986ed0cb606ac13e81030cc5038e3178ecf01b2071c0718ea50a56057a0e3c1c5132a133c4d041c589aa136c4c4415f83fe02242d682ab0d3903de4cf897508c2264a071c0010c2a18bc767866b01ee038c06640f783b2038206cc8fd11ee241c47d8909099a0022044c9bf12ee26544d08edb0c5226aa03ec2f5124500fe01f86b103060bdc51a403f9d3a18bc76784ed007e0bdc06c85ad02be028c214811d07c61dcc044807c81b33bc42aa408986023dc404440a389aa2c1201fc5ad0c5e3b3c17b815f007e18c42aa8ea5057a18743178ecf07ee07146e5808503ba380c213860f05320364180911301ed00fe30e86150c5e3b3c33a803f014603666e58773010a05841f380d8838b038c36540a3800209e47a480a282bf286450784b913ed05662d591c282ab336c096c17b02f232a207cd0cb04f20a6c0c540e384f2418407040dd854e090418440d989ba3b4a066c67302ea1a8205dc46302a902e631d9242816327e41f98a04812b1a940ba817b196900fe33386750cda0d8c01f8ee2811f000480f407d82be321a03aca0307e627da035c2f722c90136170895480831014151403d892a010201bc4cd0a0100c62dd84428053109c29d40118b3e0332004c4b71c121e342f983770bf246bc25540078c960042002c60b01c5000600084fb00110006003800500020c6c1048009005200c401b905f072500de06c8503112a223c297888a8063011402586e9000a000418d820901b21b7c6238b7d071a2a6c43f4029800e011402586e9008e0014306861909e2313c23781d509122272003d057001213ec00485030a0a00f401b8031000a000418d8209001215c430c85690a0a181400386eb092a4784251849f009a174c35985f11cea093c770802907260e3406b83fb182500a62bc857107ca000418d9067000a08242818029188e01d45ef4029800200a43a3872b064201ac1858c3e809b001c06c8001009a0e4c1c68df1188e2f0c0ac9008809b15e42b883e5000a000418d906704120364281804d188e31141088ac51586132c565404d81b20004281804d042230fc62a830b21821c0419040758a122fa4568406b850e000418d806b187a2afc5718ac880d70364000830b0db20c8c5f282eb077e) (ReplayFast.packedGroup 6 0x2c02122c4a10661075612281d50237091408d84cd09aa27ea052c59f01490cd62e48f1f20420cec7ce842d07a10cc6261801083a701a40e9923e865f10948cf41d582360752191d0c704f10c86766823b0469004627c8010863b13540a0c4d11405007609f814113d10006000801c8633000477a422b800208aa041c00101050c4e000859a861b00042cb430b8002176217fc00108710bf6000845485f300041dc42eb800210fa173c00121a10b8e000830c831300040c442c980022032151c0010df10a7e000866e846b000411a429d80020d92079c00101e5067e000819e822f000408b41b3800206ca14bc001065d0a3e0009228840b0004102428780020a5a03bc00100ed09de0008420849f0004718421780023922045c0010115084600087268413000479941c980020b8a040c0010101071600083ce81eb000407a41b7800243120bfc00108ed0596000876682a700047e9412d800236da093c0011e9103e60008fc0806b000401a40f780021f22076c00101d9031e0008dee814b00046eb40898002160a030c0010c3d00fe2c491e4807b0004801401189820042016c23f05910046000802d0d0e00442238433088a00f4271864f02ca433c726403d802210cc0168061007a00fc000808912c60b6c01a894e811302d40ec8359099e02f47739240807f1ac4016403d80221114219802d00021f7a016c061002212d4219802d007a00fc04491f1014a25d44cf89bb12c60ddc31d890709aa04f473d4089896a132427091f1024e267c4dd8963130a241c31d812c807f00f40168061096a47c40a980b9035a03e44ce8973120a44d44b0403d802200f427686d2807b00b403084b523e200f44ba899f1326133420f8eb50d8a1f1c35c91bd136d00f6030802d23e212d435c82e112be16b401f402d80020044222843300c212d401e802d1b7a031c04480f701b316ec05340c7835a05fa053cf6f059100f6000813b002211142198061096a031c6de803c80eb240426a8998807b00040d6817f00ea1f047318db70caa00f203ac17f1c5601d406c899e80eb1b0c71580a700ea188c77441ad838e0584484417f932a26fc4bb89a11dce26f20b2c72d09ce1752030c18300c20044219844703060594035800104da3cac171829d1bb905960c18012816302c4517411d854e1202051c0b308fd00b6000802d0021008e051802281df2c7c2678b10818f0004016c4450866407a008c02d0d660042038c13f027a2aca015d117005500f67b489ae8023004401684ed01de00f44df80010d7226ec31d8975133e0ddc21284b5120e13548a08e7b0f8a1f0c3e0813b027a1e0c3ad8e2b12c612ac34480710bea195c0cf8e4d1352253c16a80c724320a9c8f689b0818f16cc29787dc807b03bc01684ed0d72004408e803c814b12d405280bd096a16542c880c70d21047621284b5014a047434880c712d6135447b40c78b2a188c21284b52042031c26a8e351331031e31184b50b2a38d448040a592e6267448280c70b2a13548108e09014900f601686b9002212d44de89770c463ba43dc87b70f621d6c72291f1002200b427680ef096a01c44d086b9084a24240bf84d3130e170c810803d1ede05920bfc0010d1225dc1bb86b9137a12ac25785f90276195c0cf8f6f1c9a254416a8165054e47b490c416593661e0c4de8425059216dc32b90dd0fb903be01686b9002212d407789bf02a725d44cf89930172107c1bb84cd1e6212aa077c02d002212d435c8089811203bc03a815302c3071447d84cd11f9054e2ca8590811324240e38088825b04f47a891b6824f031c2c88595017904768f1859082070bc44a840f98b22165403a40ef92e626744c88211120901d603a896a818f25cc4ce8e2f130502ee09482c8814f25cc4ce8ec7132102967318591135d0046000801103060ad479f806a80e309b4081403d807a002a015d0cb014a029c13c801b00ce0472009c2f722ad004605d8209005a13b403880bb0026004415a91f105ee028a011cb15099e2c92009c0010b3e05347f8836b03e208241dd85c3003a11542108dcb01d2004c077806b08a645441478f5d004606b488340238002049c2cf85d3042e00ac12685eb15d209dc09680c7004605fc20087470eaa124424984db099e2c64463853d089502ee038802d09da02ec0b091530aaa0ad40a990cb012a09e486380f882c300042cf814d1fe2389487d81f11bae17844149151247e1dcc377806908a618dc0d540bb805a01c42768161002202ea0a9c1532242431c1848672802300443c241618b86167c0a68ff10016004421480e908a60dec0b0828f219648f48864071820200b427681b700e2082400083410c8a0f8c13682e305aa0a740b241a9941e133450c4071800200b427681b70d120724322912f07c6004c13682e305ae0b5414e86fd0b0207f428a8319068601c40d441c9800200b427681b70d12170c1a0815308921914897801304da0f4416b82d507d60bfc2b78e9b1ae506de0e481b70413091417b8e6c83ab2b8426d89fc836f000488b813b096a19140b08435036e18e40ea869b0f8238ac36182fd01b2295a0eac2f707e907262e1800b00261912005cff100150366257878f06ee2b1a05ec2e112a502d6170895680eb25dc1ef8968805b01d401689b7030628b2016c001005a01d411384b50c46)) (q (ReplayFast.packedGroup 6 0x128418d81990a961dcc8d243398d1209b407c89090d320e1c2368335920a05ec47d43319e5a23fa07cc6af120e0bd407882b5202e23ba025c04b01f1002e00583388037002c00d41a180160682008c00b002105d60058174862f002c19a42c780160cc2122c00b04890ace005856c8073002c01c41cb8016072a151c00b0d950a2600582b284df002c13742778016106a138c00b05110436005810c8337002c0cd426180160a8a12ec00b0d79095e005843a8407002c13b41498016103a09bc00b0825042e0058270815b002c1fb407380160f8a02ec00b062d016e00583d880b3002c1ea405780160f42025c00b0751011e005825c804f002c0134045801601ca00bc08b029500563b4915a8017005c02280150016130c27e400b8016005a022c047002a0e3412b813700b2015c02d805d008a20d43e5882710862ce410180ac808b13240238015071a095c09b804b008a20d441385ad0c86042c411882b0d2e12e43e2881f0ed21b5c4198243105d042e02386950699011e1c682570096011c41a849509020d4408540ad9066208c41580ad02922072085c38d1082162402c805700b6017427184e1108620ac41182c71c5900567608015002f0e3409b82f71081005600b84c304ae04dc02b801500b60e9c6e2826102cd005e02c8017021604dc38c8283074a417a1c6c183026d01de03b8ddc858f0b1c09b425784ae0bdc09b42c7897620aa12bc6b7026e095c16f887884af3b0435b813705de21ac8b182f310a9094632191aa82931944181814884071394128414984e63a3a09bc203026e1fa418087d702923b0412b4149826e1fa413981f11d820b5a09bc2c705b60b743f387db026e203c31b85bd002e005402280470fae0524276827884af015c022804700b6095c02742038fae01140238ec10e1d04de1c68ec1026e1f5c17887e700ae0114023805b22c609840274137808a04dc02387d71d8209e209bc7d71d82011c02c804b002e04dc3f784f109da080c79c82e105ea042c3f491630fb504de22c84c9071e204c02587f309d239043f68595245a12dc36285910f8e202c73181370ffd0e3e1c786b310090e3e358880b0c462ce43ff863d0a6216ac2c48e8a871b0b843f440a39f8a028c227432991fe240c7ef890483a313742698b24831b3d7c71981d10ca6172438b8f8123a610b424d818c82333d7c71981d10652046435e8334834702ac0d14389902a0bdc16f8abc870b0b7448e437b86fe1694044437184d605921b2c0db06c90dbe2dd922286173eb4185436586ca15544b143658aaa0bc4170893c8347392c0d185af06ea0fcc1e5436383da09348908f851cd10d5e544836314ee0d944a689d909aa04fc1ab87c11c5644cc28c8a9d200e29f21b2ca9f06c629dc710917f147d0d8e16f894c86af3d6c7318a67047e2a4a1aac48106ae10948ed8f0e86a72774177890885d7390c03a401b8706006c0ba809d05d50d4631984c50d0a3bec14e84c30c66002c32b8350812302040484351884a12121a7c7630f8a1eaa1a4c5a304390a7e252829e850f06dc14380cc819309e414e80c8868b0ddc01b43438c0217ea1a0c691215a26842698986804b0d8c301851f004900062cf8000847b08f426789f8867f0bcc176818f129d051e1c88146802313ac0084329808e3b42191c425028a125402383310c5e1b3a189c5bd0bd90a2e344819e850b25a411e8ac705e6293414282ef074e29ea142c23d09862b1a11ec2f712d106d6105892e83430cc427e417b8c9218bc212806082db05ec49340b18bc20222015c6431d66133420f8e5c80171adc26184a1092a122c27d84f10d5e002c07790071b5206b405889bd137224244bb89ab005605b418d82908163401c24580b1044e26744c8890512e6107c8de83770f8600dc3a6828a8163122c7b487c30eb636b405889a50c4a0b02058cda9200e122c7c9898b132e17b44a3896d05ba02c41bb813b006d04161bc803681df02e44ca863f137902c6245861712ae13347c9895a80770b6c4b2400b80161abc261803b05de2a2c1d382f314b100ee00586af09e21adc26184a309421254245803b047a136c0778b030c7624bc17987c314a21d6c1d38dad150900ee24a86b701620cfc250800b142e02c401d86af09e213ec2618495091616b40ea810513aa046e3138660820b0e9c4e182dd13ca185c1cb86351c4e445c04b856706263c82058c00b0942285c00586b7142a122c7c98a128077002c35784f10d6e130c25184a1092a122c01d81d5047a27f450d8a07142e28540828a1280171abc27884fb09861254005828503aa032c3198685024e3c84349400b8c66130c1aa84950942130c35b84fb09e21abc191813b083e060c24f84a30916002c0da81d5099a00ec4fc8a3313ba12c431f874f1b59002e7608e25072e159c2d081a110060ca4074800b023602c414889f313ea3f7c4f743238306130c24a8da905e6270211ec6330d0a08f4093835506460a0211ec23d1d8606d47128ec11fe23d8c083802705c702140f7c169067906d611e8dd11d8500ee3428495080a00ec09384f1098210141bf81b507d63c846d285730aee0b8c8a5417b85c23fda0bac1f303dd03260648c9b02e633d2064c17b02ea3252057c0c9078202ba19cc4eb066103be19c80ee867f0ce450584db099a285219cc4d509b6) (ReplayFast.packedGroup 6 0xa5c05142dd89b2068c8c542398d2a162c298863d02b245e4195832d0f2a1d6c11c848b05ea0cbc1ce891482b3162c29881590eda45e20b0c2dd200a26bc4d8862302c20d7c25b899885bb0b740b081e70d060dd42d7858b1c961e4c3c584ff04bd0b764b1896103f2188c0b6835f096e2562112c6af0d6a08944de8471053f02e448f42258176130c01d8633017201d429b8312825313d416340bb82522614112829f130e02ec14f8129130a261c23382dd12810a7e09489850d2a00ea0b0d16d02d904a6094898305ea244c0b0898705c245fc4aa421f8ed206320b0c29f166504a6094849902c20e2c17889410c6e10940a283290d9d04a635889870b5a04a44bc4161899225ec004898702c2138c4bc41619db618a44be404d809a0fcc0b08987043e1ac4175404d87e625ec1f9804d12f21ec4722821f245a00b2026c3f302c2261c10f838b0c9e138c24a8297084a01341c741618232087c1f9816105d7260c3118a7112f505861f9821f02c20bc44a0416187e6087c0b089790c921094026c1c90099087e1f98985043e089635a8982843f0fcc4c2821f1282089416ec63b00ea1f0c3ad9219053f14e44be422587e61abc4c3421f87e6261401d83f3130a119c05dc0bb122505861f985ad025305744bd41198f621b0c6d5812880eb058434c80750b5a1a740b6869505d60d0203ac11900ea3d6c34a8340823346a4321892f132206d435a894305e2264a03ac5ad053e1a644978f5b0992046403a412985ba0c5c91982250f2616b4016913d125e1a64094816d2342162c2c48350825300b426d83bb043e04a401e84ee85bb48cc11287930b5a0cfc0c682dc867f16242c5833f09a20d4218bc5ad062e08943c982dd031a162c2c4833f24720d464b5834da00e267a19fc967200e26120c6c5d72342063218bc3170b5a0a7c2d6869d09921a6449789990233267407c833b0232442218bc5ad016a190c70242dd8d3225fc91c8998853f44f401642258b5a00b490f913d244626244bd85ad0d3a132434c83f100ea03e418b4125894218c205cc02d058602e409282f5132504962d6922305ea1f1438e80b90586089429580bb040226ec16e834d12c6049414f8631067d0a7e344829e824b09cc32582b10d9a06bc180877d02d902e635a80bb058602e4112899109b614ac1b0812506a21a7c4c181af1f650b0e11282c30a220d8411282c30a5a0bd435a89a8858702ec112852b05860e9417a86b507250e964c18f5f135d0e4e4c28f5f13610b0e161816d06e300b41a8d21f1bea3d82161c2c3044a14ac7dd86b505ea26a429689b0869b080415d833e858702ec16e8e2712c108962c6809b0f2236ac112921f00590896112858d01361e446d582dd058a48cc34c864302520bac4aa823f12fd04a605a897902522632112c2010b1a026c1a880bb0f2236ac0b691a91c1a06bc38d85ad03c208947ad867f0bee1e241e2834d05ea0b7417682c30d321ad44d843518f2236ac0b691a90c861da41c942c39c6625544a08ef10d120a74161434d869a02e4719898281770d441b885390cb20ca405d43a3840204021b8c5d30d2a196435d43518c76163416240bb81760b744ad40bb8b1a02ec1768946817718ec2d6839706e2168409d896d058a381429583610f8a1da4725897d1ebe262c1a2899680771abc19486b70d6a26e44de84711246163405d803b0c4a26aa01dc03b074502ee1a880ee807726f44dc803b135614e405d8e8a8077259401d8951074e47da05dc5af0b6202ec4c343a3937a26e480e89b30b563a2a05ac0b512860b6c4ab439d93262654178894305c2405c4ab43938f8a24540b691a901720bd435a8992836b06d43e2816182c248ca0dac1b5016a262c2c3826d0d121da415d864b1c4e01dc263816c836b262c34a899101de06d205ac393016a264a1c9c95708ce0b7448a43918d6a26fc170803d12c90e3e212835508fa028a1c6c59f0946127c27d82770be10e26267925083a710a413d8060835707c48a8912f03a606aa1b8c3290c2d04fe09f851886b324f41b8895683f31abc358835903f20e221acc6b10d5e2af435781f912c60a060c189e883f345b431186b30b9e132435184e509c60d6455681f9154e0a043dc435989923b9c17b895883f307e44ab42818b161da406285c122f109d613a828101f603221a6c92f0d3226ba0c8c2990a2904b6139812d0562064402e433984d618dc863876f05cd0cd632b82f883bb188c19681dc831b14ac092cfbb02d903e619d818c81e315dc2b780d501ed00b6092890706b2049448380f10f6236ac07c8909005a1a64480402d805a1a24092890701e21ec46d580f9121246a48d9864304e60cd2198cef1053a3792092c6b7024a1ad4482432989da0a5e27c84f70341049632c80f906522422078c0f111ee23fc3148a7111f903c607c89090d160cc447f82f501e20ad447786890b4a07c409288f906fe082414b8dd5120605b407e8900824b23fc2c78629096a0ce4344826d22c618dc47f80e70332069c1a688fb02f6049422d434d8276169407c89091c2e135c3e287c10ef638ac287831b069a0edc1b9893111f90d3604f8773089a127c251804481cf07c48b180e70dde23c219cc68904da458c31b858f0c5212d407c89090672240481388fb0c86385c3e28fdd0ef6241428591390c8e)))) (q (q (ReplayFast.packedGroup 6 0x1a43e08e2b0f8a18bc2ef86470b920184039813b02a2088a034d1bd1cc624547a5891a80b317b4260815f00d21ae402c40698992134489f891280b3016448782e10d6e248202cc4c100b2244c3928327064a0c6c12d8a5d0b860dfc48f863b0b3a1a2414780890102020c0b681fb015a058403485bb004e1a5c1fe827b0f8a14ac2a9851d0ef6018478486330b1e248202cc91f09fe16740af868109820de42dc805908221adc1d7892106360fe459d87c50ef6159478481df0a5e246c2df80890d12040202cc581031e16e40af8379123e189431d84ff0d021adc49083f916761f143e187c10aca38ac02c8915083e24c43d082cb04c60b5c4874059870616042be84c1092a030c02c82d68187067c061418f82be0de448f813b034e0e0c35b892116761f0471589310966245420e8495029603a41cc8637031d069e09d815f06f2247c31284c108221adc1da8921220a0fe459d87c50f821dec715828d1262063c2b9819f1229063617a89bf017226da0bac52d0589057e48b82f50699011e31b86c90b4a18dc791804703e605d408382b2808f169479182150432069c04e809f008e095a08cc11902be1adc4a5804d200e24fa0afc1130455053e7b380368227169c4a281191282057c4a8814f129e044c716858f128d044e0a7894f128a12d40af895102322504268837924721f143e087691c56044c4a58e850a56251c0c6852d094218bc4a48647023a19ec77c8111083a48bc0394113823225044a2815f12a2053c4a792390f8619fc35c83570c76188c17a890d03e2251c27f8113027612a438f4113823225044a2815f12a2053c4a792390f82251c27f867f0b720de43e2858f0aca07940f487c70e0638ac26887e10fca12cc49882e908461afc37b8112846b39f404e8058822700b40558112829f057c4a881191282053c25a8da906e224320a7c15f12a204644a08945069e48e438e87c11c56447c09d9153005a3d8448641198652057c4a88235129604644a786b5128e3f7c1ab4119847224f411a894b02be25442d689450cfe053c08c84b7127e10144a384ff04be250c321841f237a1f143e187a104c609c418d8ab70fee0eb448682d706ba1dcc3778e9d06ad09c60af8951046a252c4a2825f128646f43e2877b029e046425b893f128e08e449e8fd512921724127818e84bf25140a78119096e24fc3458239127a08d40af80e30d75053e31489468207040c0a74119846a252c0af89510232472211cc23505c2253c35a815f031908d611a85c30d6e253c11c893f049e08aa11cc2390d720d5a11cc94502be254431d862314e21ec46d59141005908d648686b705ea253a0afc6950d5e1ac4359894b128e057c115c0db1279057e713895102da057c2e3822b0f2638ac13983031c7a132427184e505aa250c4a089450276457a115c58706ae14e48a7415f8b0e0d5c29c815f0f2a453a0afc9490c4a057a112c2f105b601543498962843f25d402689b683f314a4893852483d718dc0db818a83a702fc2e180f682c3179c186401982c20062048c08b0121071634485b4826b04d411540f18afe03c208ec68903a503e6719833b01f204720d1c5810cf9020e7928082831b252c1ab89511fbe251a0c4c601055905962d286870762049c272829722d1042e085816482c3032c0b08127061e1a24038c2f7003b01c400e416181962f240934159892a0d520a2c3d7046a03c40e2401d803a2862057c34b015d047e0168a0f0976281a051c4250145040e3248425043a072423e40e38c5e1a24324842502f6125c10e8f0f03a60724071847d1df20c9c03686db0aa2465205dc27103da16940688215013e069c022407d817601f40c7868b020203ce01a8303015a36d205dc6590d1601342e980bb0d761a2c07985310a72268c4b6864d0b8e169412f86870c6e458c045818881e716bc2c485d70f2a1a2c170868704fa194480b83590c7e0cdc12f40bb8d16040c06d82f122fe24f2026c58b009a02ec2d78225018a03cc08f8145137a268431184b714e20e043dc821f13650516717899d166614e44cb411f8b5e162c4df89bb133e18ec8e787c50ed2175c298818d136103ce194811f044a031407989bf009a0e2c0a281590c920c8c7264159863600b44ca89a1072a1ce49164145894200b411280c501e626fc31780bb1e1e26544d0922d03d61d8a08fc0f3018a0e4427440f3844a02ec1ba804d0b16047c324842501e638bc178894503920762079c0f309a2267a079c649094218bc2d780750f8a1cfc3b483c907964794195852b028a383c90e802d01e60a6c391411f844a02ec0ac811f1325056605d8e2f1312047e70b81eb0f890316358811f044a26ec0ac80bb009a03142718990818b13241ba85af0b1603144d7832d07921cec3c885da818b132432685c7018a1d8c763899c823f056411280bb009a05840b681f909920dd40d189b1023e138c4c941a38b9e13241ba864d018a1d8c271899f005a264c1c481a283f3013405d84c906ea16bc2c584e3005a07e43dc87b10e7e1da472283c90bae0cac295853123462634916899883f3188c1ba8a711312047c4cc82e1034708fc0fc4161805a056426481a30175056611280bb02c208e44dd863d02b20cac1968993092a0cba11cc02d017608940b08687071608e416e89910c9e12542128483053a) (q (ReplayFast.packedGroup 6 0x131403285ad227a13543e082f31c5604fc527406585e62952018c3291b52041435b8329006218ec35a85ed00ca291c0918a3723521f0c03e8a3d072e18d42b383370a5604cc52d407d8062041435b807c8247389c52340658d6e0194082c3291b5200c4232407d85de2472018c0f90d6e019401880f90d6e0bcc4af403181f21adc19486b500fa389c082803105da2992018c1050c760bb48d480310f8a1f0c38e875b152206bc54681230a56155a091cfb315023d844eb410584e6080431d83970c6a159c08281231fba14ac09982f3135904ce32a852524ae0642091c63b23523da44e684d514d904161008a6f164e00c432a81af24ae14a4292913b1ff501f607c863b0d6e1ad428885b31c0a1f0c17989a500fa0cda07cc2f3017103de07b81d115da0c7457f40f79432050451a40f38d1209cc16b856f0aee160407b83ea818f000c35d40c5805a031417989c6818b0314518802d08ce03e2062c5d300061a2c35d40bf85be00b2032c06501030b7c08240658cb2000c35d846705be0e12001c06505be000a032c00300ca1abc14082f70007194403286af0d0e000c22c808112c60bc41ac408180061a1c0cf8104800700b403286b30d5e1ac405a8003017e03144dd89b7133e04f429884cf024202044c240c585c2000a05fc6af0d661ac403280b500060b844d8802d133e04f420f84df0102261457d816d018e45b2040c065029a1acc19486af09ca45b46b180bd02ca391a001c065016a00b432886b306521abc358896312c2257c02a8003010225742e380bf12aa03144a986c9225207e40b681af01560884363879d03ea256a05fc0650d5e258c35889610c4600b44ac91fb12a60594080408180ca1abc4b186b112c21acc4af81dd12aa0bd448781c302ca02f2032d14302463dbc05f86a70606048c0fb824709e2019409980f3010204e2079c0bf0606138c03290c702be03cc357814682670194271839a824702fc03280f306061acc35781230266051e035802c8267138c0af8f631ee235aa091c0bf00ca0c0c0918d4f02e63322091c4e30d461394278806501e60c0c35983290d5e1a1c16a802d0c12058c18c8f711ae20b5413d861d0c1202642268f17039502fe03283030652051c0bb84f109e61394271831f0ef23bdc6f980bf024635f46b881331a8905de0bb8f6c828f45b47b7918f00ca13943718eec8267051c63c40bfa2c2353a032c0f30d62411c1398065026602fc7768304826709cc18182d501e61ac4359917f0a9e0c0c8a186a71bee138c278806504e6194482390450abe115c15781cf026605e43da8f171e2105e6194844e82ef45b40328ef682bf33240bb8d2c817b02f40af89bf133e25d41bb8963096a00b40a684d502860b3449884b3132610742fc85fd02fa125434d816d0f821c843d481e3124205e427984e1043e1714126859f066617c40d781bf0a561e8c4d84179979e028c14e8fa282bf02f44cf897506ee258c76a86870d6626dc10f81ff09ca00b40a6814302be05b42d881e705b604640cf80b5099e0e245e58dfa82bf1acc927821e817b076425b80bc82a311ac19a41378ba6444a08fc6690cee01da048c5d10121031e3268687060e369c0df8fbb22ee1f540c49175018e11ea06ac4f309f60a2c2f7813705ca431c2f280d51ae633346938d6f08ba1adc27c811f1ae103563448ed901aa085c0e941378832105c09b414f8d12080c0fe8026826f0adc15c8044820b0b6c08c40ff826e09740a489b9009a25da07cc2ef06ad004e009802c81c700b403581c90569030e13f8d6881030a9c6da40698102128403440818102068205bc96b12ee259c0828970810302040348689018646540bd80690102084c05b8631052502de0348081018607c40718409042620a48ca82d7229a02dc71f853e81c707c404080690186465416b91b501a2084c8f98f630a7d030e03481f1236a03440e282130a86064c16b82c705760afc12e87771006087c041c2f10231020634480690426075c1b681f1236a154432380d122fe19b4040861d05ae03d4701867501060b9430e80c301f247cc39a40c382120974044c1d51ae5020e34480690426075c1b681f1236a154432380d1058e19b4040861d0cea20a4149842f06d2065c158817f218e113a040c1d70d1207241854041808208f4567407d86c240541134069a2fe07c48da81c50d7501663978c9302f2198a021c62f00c210c433d4023804606a451a4041850a136c26689ec806b016449180350d66247201ac0591246130435785df006a244c35884e50082247c18d85ed0a7216a43a587950202453c1694035806a016449183bb00861934034404380860d9a034c05912461abc490806900b2248c17082f1121e04640e480ad0d5637a2034c059124600d400183bb0d621abc48f892100fa0fc40d0403580b2248c21286af12420bc401a811880b3057c02c84d50059016602c891d0bda01a448f863b04164702034d007124217b427f8059123a177c0af806906f20224041816d00ea02043e281df01fd022680381008107057c1bc8059123a07dc040c68905e20464136817b029e2452034d007122604047138059098217b480389210c5224740af80690f82040407189150c8613fc340841f0bfe098c3e287690102090c48d408182da016426080e3122a1a240af891d200e) (ReplayFast.packedGroup 6 0x5cc01680478c763f748a04029807e002400183290d7204f40a380290352011c05a84e1017a05cc016814d028613546b14047807e000c09e8153017a19e40b94029807e014c01f8003027a1ae40a380750f8a1da405c8165065200a40ab8ab7064e16948b4809f094218bc2c3809b007614ac0ad864700b619ea014c4a100060ca4014803f0d72051c2c384ff027a02e40b280750f8a00241dd83bd02da161c04080470492092c01d825702b6185430784250852172c0fc81bb009501560018082807f0b84004c00900062592004c1210c96048400486b912bd0026092800912aa03fc05a815f1c2e1f143b482f101720464487826b00120134061815f0b1203fc05a812100aa128433d803f0a5625748a78ddd0a8e05b408480ba824b057c09082f10576046207fc15f0012048435c895f009a030c02a82450d6225944ad862909323c3c193831b1e721624324845905860bc403a890f02320d643e2826b021215cc2bf877b1faa143c285895d033214ac7a38ffb11e2027c1cf403f8242000c4b286b912be01d43e2878300122554918895a8013049409086b112ca057c07f80b5007e09140d086b90992257c4ac802d0b12489417880b900121f1408c890f01861dec13585a51caa459c4ad831b064e027c314850f04de1b52092c4a1024103fe090803f09c212640d0403f82421ac44b2805502be0fc4205840d0812257c07f80b509321924178807502321f1413787690cf614ac01f40ff82421ac44b2840b12be16b40af840501fe254a090c12512be04844b0412580062594092802d065225644b0863b0b86102c0af862309aa450417a87c51c12243c3bd80c3156e0dfc52e895b06360c94193809d0b1e143c14682f1033209dc08c8109033504962e9802d02be25844aa800312ca18ec8db89591c5e030c17a890f12b6257c2ce805502be000c35c84c112ca258431d822502320e1c7ee895d0a5616fc902838d04a609540e886c904ae1854214801b037a0a22063c5d3018d04862e98659018d03fe0ae8958818b245c0b284b70069018606282268073266c0a384b712e10016002803902320a2c0c84005934226544de8459027a0184002892305ea04f2002c0ff018e26ac09087b90e7e16fc32a813d000a3eec875802d02da0cac1e382e1130e093c4b24121818e03fc2df8655027a26f431182f514e2248c4bb819105e20294344827303e204641c182f91b960b5a07fc0c7027a26f431189b301fe1ee417a8a71124625dc0c8868903e24374104802d0242261a07fc0c70f061dec4d989bd08b20ca409e8623135643742c792530a16261c18d872500c325dc0d68ee680730bc409e4005800a26e401c8082800b14ac09e85dd0bd606441788689226207c40528119033206948da863704d6458c74a89a100ba12dc0308977000a041c1304039827a18a42e980c70cb219d4092841d0c3a10a46ee89a1086e042407f89230072064207fc5d3031900e609e832905f6458c0eb81a5027603fc01c854112ed020e041813c824b04f404189bd03a604944de41d38cce07240c840c381860bdc4a941d18b7e34c475085271e2e0d0a0e7c0d7234d04064d082f702010106020802283970fa41e184e8838b12843b9811081ef07dc0604031806203da05ec0310179008e0188022838700c410341bf806239b20c6c0310319004e0188012803b00c400e41a98062087a0d3c03106c901ae018806a833b00c40ff41978062191204cc0310131064e018819c832300c48f8418f806220fa0c5c0311075031e01880c6831300c4507417d8062280a0bcc031139d05de01889ba82eb00c451841738062267a0b2c0311241058e018899282bf00c44b1415b806226c20abc0311309054e0188974828f00c44db41418062286209fc031146904f601889be827300c44f4412f806228a2085c031145904060188b2481c700c44ed40db806227da061c031154902be01889c8812700c45114053806226a2000c031068e02540938001190e014c7a2827d019a0a746aa8d0702b61bc436e83a320ed000601880cd068e0a740298f45012618dc198818b025e0a841438101067210ac0858001018d024e0018347012a049c066829d0e320d02029c347012a049c066829d0e3200c408c80db040e3e0c02940718536431c0c540198186340a008c03100e100360188183027a00c40088169001a04ec0c184e309920de409f84af02720f6c51a40118062003409d818309c227f409f8a02801b00c40c184f309e2004422c81690282055c00c82831aba357c14e8d1b001a356423c847301c50036057800d01250516074880282830dac0e0408b8bc2179c0454139806204e4518413f89c6138426484bb0f7a04fc70e83e10d8a1eec79684e10992287c4ff86b91676288209fc4bb140a0de425786c50f763cb4512413d85ee286209cc03105be00f44f4407f80fe01a2099c0310201048e0a99146806b00d44884105828a0c82075ce27029902c6058821880fb01742a481ea807719040ba40318062041401d8329000601f46d48a4b05b6290a03ec031020a00ec001846723ee292a01dc03100761adc194900700fa119c0758e2704b2025a082c03105e600ea03ec0310076000c032c18306a500c635a80310d6e089c238829f0d6e1ad40188227018a11c435b86b50062089c17783570c6e))) (q (q (ReplayFast.packedGroup 6 0x37a48b186891fe201f200bc0cd001d005600684e8802702e40b2400f800a003c05f81390d12012c0cf80e2801f017c007813b002616ec0bc8f6f007d004e0098027031200ac01c8013004e062400e8175002a1234247814100be385c3e1875b0c76005c2ab80928057000c0098189002a122c02f81bf004e385c3e08e2b0282107c74884b506f213a43e2873f07920fc427e4017800600bc07386550312107c02f80271c2e1f0c3a687c50e7e06fc007801d02ea18ec0c7818b0a563eec291817906563d3c23480a901ca043c04986fb0a7a394200ac05f0026009c0c48e1702821f0c3ad800300560cac196812f005e195402f801d02ea18ec0be852b002a1972009c01301b6017c01a81888027017c00e81750c76000c049862500461a5c3e287c30ef61d6c00985390cbd004e0078013025e19540778083003a05d4312837f0982061c0a3831b002e02bc8bd85930a5604947dd81cf216d005e077837f014a00fa009c01d1dfe05d2007c189003a05d4001803d0f861f0471580130282008c805893105d215841bb837d001e00563128092801f017c33f801d02ea18ec09c8141083e063c0c587a104d2099c007876b05be12fa009c03d002600dc02f812f0b661a243e08e2b031200b400a81f1002e05048df893101320de40898026802f017c00e81750c76064200ac03d002604bc3e28783031200740ba80af002a005c2978092802f00b402f85b30f5a1e5c013832b028246fc25a812101310056097801d02ea163400a4013807a011c00986370caa1a2402f801d02ea18ec8b1809301ea082c07380d5002d012e177802c808f01ac016403d806e017c00e8f6902e900de0018022803b011c01e80030282017c0c480230c86107c01b92171e36009c3c8804b015a158c2ad855d06ee3acc8df80db0f8a04ec2d2871d020e00b400e868903e23dbc6ea8179025e453c8d083ab21e902b601b81890282017c90a8106809702bc02f80f9020d00de01b8093017e04e4344800300be064c02580ad025e041c01780fd042205e2056c5a50c5e023c056864b023a1a240018dd5005e039c08581bd04c1064e02f81890c86000c0118141032604bc11f817901f21a7c0d7810a832711d43e287691ff2041a0c8c20b012501de1b180768117022c03b40b1816201da05bc5d3016d053e0a78076831b174c0d440a5814a01da00dc01b00ed061e1da8076830b068c03b4183a36a01da0bed0eb00ed05860b0807682bf39a403b415d85fe01da0aac3fd00ed051e39280768287174c6fe413fa24201da096d20500ed049614680768243096c03b411594ba01da089c20900ed04362e98f708143028403b410b9d7e01da084ce6b00ed041e35c80768203178403b40ff8b8a01da077c5c300ed039e2df807681ab167c03b40c38b3a01da05ec5d304b102ee1268076816b17bc03b409f882201da041c40700ed020620580768077161c01d407f89a2148200dc5a5003501e60cb81c28037007c00d4077800a042c0c1814680c3049c38c8329024e01e4065405f800604fa025c005015d011e01682df027100fe00e802c80730cb40974037813200b201ac02d09720502017c005027e062401385d3005e018404985870a7200d2017c02f000a04fc0c48027012612842c38745006b0aac70b402f800a04fc0c4802701c6385c3e186430cfe024c0a0841f06f200dc22f8265022a04ec0ef813904c60b5a013c17d000b0bdc0238027007e0bd401a80c522fe0012013c03f05e20bdc08982f5006a03148b1813b0d1a1a3c25a80470d121a540168e2702da16ec02584d5227a1f143bd802700be269c2d280e7033e066407789910a1e107c18d85211fc2260a013c03505ee00b401f8e2702da16ec025913d09aa0bc408982f5018a458c09d81f10d1218ec013802f1fbe0e1c01c89ad0b4a1bf46ea841d0a422602017c027006a012c01f82f105ee044c17a80c522c604ec0f880470d121bcc4d285a5033e2ccc1b081b5006e37541bc897c804f00d4025803f05e20bdc08982f5018a458c712912f1e5612d431b868901aa167c01786f3228a009c6e581b6805f18ec17b82f1007e044c17a8035018a00b4713816d0b76012c89e87c50ef600bc3e08e2b09aa44bc8b1813b0d1a1a241c38fdd0a7a01dc1b9805d12620cd437e898c80ef18ec26a81f10d120bf405285bf12fe1ff41bc8931030e06148f782c080970bdc01f8e2702da44bc178811305ea00d40629163008e1a244cb899d1fbe46cc4cd838713321bf42df805d014900d617b804700060bc401f8113005a00d48b1813b0516012a01ac2f7008e0bd448b891f124618ec26a91411c1200d2025c1c701de012c08089ab132a0554796404b8d363d0c3e0920f132d011e17b82f1007e044c13586370d1244bc713864b05760cc47788f5900ee484418180ed053a0ac4253851b0a3e49748b1812d02960814042807f09e6072a017c02f0fe900fe17b8008805316242c38052804f009c083810c8013000c01f80290012020405a813d02ee014c023815b0a5e012a023c177005a04f402984db1ed21f1438e80830a56011c0b940838caa04f47dd816d0326079c2dd8eb6810300fc0148177027a18ec32b8081005a05cc0298fdf008e051c297815b0b7e3d7c7508fbb0a46055c0d7822902d9020601f802902ee04f429580530097) (ReplayFast.packedGroup 6 0xdac00380c70012200c074814b0116025a004c0ef1c4a0dac8559117220a033c76b8113024204b41688185004a0142003c011001200440a684a1058e18bc325801106d6003c8958273011e1dcc6e5912f10060234042829d03de008c7ac82bb005e081400382b08023000c8a980130612004419481691aa5004e00983290381004e00b85d11ede069c00981b90c6e031c194864b1de23d6406580ed00ae0b2200bcf6f034e004c00b80150001005e34383070662031a009c001002601dc18380148027005c07f80bb03da003c009815f04820a640b84017827e3dbc00b80131f09005e05d822d0041004e0f680d5000206cc00581c08013006c0a640078ae608bc0214005800a001c00e8176800f00140b9800702ae000c09e863b001e00640b291cf0f8a1c740098f6102d9001e00f813b000200140b98009001e000c09e84e10016058c01380290b0207dc0b685bb06de1f14029877b000e020407780090d12001400c816509fe164c312848702a6005c08a4029800a000c09e863b001e05cc26a869b000a00640b280090d12001c08981530b3205cc00f813b004e000c09e87c500a613fc06c8486804f0014004801902ca0784053401f803e00140b98637004e00140b1800701de000c09e863b001e1354004868900321a6c12887c1096a38ac498837702a6030c08a81470106044c8558161136a07ec0c2811d029d009e1458008803f001400c816505da046200cc0190011007600381068033001c00e401782c20492009ce270011001e0028009000604f40098007005209b4344801b023e389c0b68003027a01d43e28769098d001e03c8017034e006c02a800502c6001c00c81f1000605cc013802b006600d42d2809d042a069c344912f21ee033c274814b1baa404408b84a70c96007a01ac153006a0d12019c01b0006035c0868137028601240ed80530076056c32390b709d100ae71381a6804f015400c80750f8a1da40d381a107e200a48d085a6803300ac0d34007834e44bc00b81a7003601540028163006e0ca40f880030d1209cc7138db505ae043409d80070ce20af40db8173004e01741a2866502a5001e0d381f1002e006c0028119001e09cc16b80371c4e04346e88f63220604dc3258329199a0ac427981cd000e39f40198019031a054c0ca8294806f069c00d805500ea1f143bd81f10232084c06880690332067402984f10c5a1434897852b1eba181a00bc1a70d12005c1948079093207c4002834909c244bc0c6823502f500d609d90f6804f052412e8026805f002c0178031838a200a017c00b0dde025a011c197034e3fc400d802f0046002c217806d1ba2200a017c00b0dde0712011c1a70006005400582d1059e3fc4344819700ca006c011837b080a3b942e48fc301ae033c02d864b00c5008e0d3801b00de008c0018015005e083c2c2800b034e0b3c264868909e613c4919880304361f146e780b30ed20d0c04d852b008500be0d380230006005400582d10d124544119880301d237440a580910219008e0d3801d032d008607f80bb01ba042200fd1950561005e00b81a68003000419481c100021a240044001803e0b1c0d0800f0002032407d802101460874063809e8043007c163800f0002032407d8279012a0084088807100e6069a010c00f0002025413c829b003e000c0d080c7010202d4044401f801e000404a8279003e069c2508016803f04c431b815105520b9a00bc01b00f1000600b8495002e000414e82c7034212041e98158802f005c000801f086200ac03c81c90ca2003c000829d002e007c0158127088213ec27b83ad0042008c0e380c505220bd40a9402b8942006a00fc01703421aa401790f6802f018400440018002005c0d38637003e0b1c79c401f892a000200bc02b0002007c00b84fb09020f4c03d8030803f000401581291db209cc00f802f02ba040c063401f9db205fc0b583d305aa007c0438ecd046e08ec508815d1e8e19b4063402b800212540d04001801e00ac0d380350002005c070807b0462034c07940018056069c0078001054a0b5c0f88078806b00ac0d386a9005e0b5c13981a68057049c31b832901be002401584fd08a200d408282a2806b11442278311074100c6070800e80570ca409380df001209b431b803102463dbc32a82a9062a00ac16c40318652049c251849f001e00c406980e08063037c004800f04da01140d880e0805715dc2c0802b018100be2bb858101ee07dc015c0f107c90076083801b805644ac1808003001e00748a9813b005e019400d803109aa13741ff401b800600ac00e912b0602454c09d802f002a3bdc0638329006a006c06a8e25001e07c434490fb0162033c19e401b80060ca4063802b003a44ac1809153027600bc00a86890036052c07485e2806b000c015801d22560c048a9813b02d200be007816d068200bc002813c805f0464017800502ed00be01a802f0c763d6c3e387030f8238ac3e1875b0156060409585e906b600dc0028172806f0de403f89310922108c7b540358b76046a017c00502ad00b60b7833c8057031c0f8868901aa044c13982d7003a06aa011c00f04ea008c25e8040804f013405b8284803b07c4063801d0306009c172916303e237a431b86890ee606da013c01d018e07c40c186ef22c5007606391630d12040404580a503e2)) (q (ReplayFast.packedGroup 3 0x4325800b06d604d401781a08017000c0188000801300041b5829d0022001c001800106d60a7408380bd001a3d8c03390f104190006000800b0006001c08380090d123dbc05e8013053a4522009c007017a003c02790ab02cd0026003813280070024000800b0506001c09980090002002c00380032156032a001c0091ede000c1398689001e0004005800d218e001c3878013018e13c40b08015240209cc34481130242051c0aa80a103f6180c2a282b080270024000800b01950026007836b00120ca400880e9053a0b8c0a54011801e004440180cf005a0162008c0072156200a004c14d00060054005800d09e6) (ReplayFast.packedGroup 1 0x1400182450002001c0058009010a42ac0a2814a801703ac00040098006001c007800903de13cc08380bd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25615 : (runProg 6 (evenMask 217) (s25615,get4 s25615 0) p25615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h114 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u32 (R u30 (R u16 Z1609 16) 30) 32)
  have u28 := (R u32 (R u30 (R u16 Z1618 16) 30) 32)
  have u24 := (R u32 (R u30 (R u16 Z1620 16) 30) 32)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25615 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4034 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1076,(R Z5009 u79 79),Z1076,Z1076⟩,⟨(R Z2055 u48 48),(R Z6466 u24 24),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z207 65),Z4478,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1316,Z5369,Z1316,Z1316⟩,⟨Z2237,(R Z6831 u28 28),Z2237,Z2237⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z462 u42 42),(R (R Z4746 u78 78) u79 79),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u91 Z1590 91),(R Z5792 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7116 u24 24),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3443⟩,⟨⟨(R Z731 u31 31),(R Z4855 u78 78),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u117 Z1903 117),Z6106,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R Z7712 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4078 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z5044 u79 79) u114 114),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R u57 Z2100 57),(R Z6578 u31 31),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z2946⟩,⟨⟨(R Z275 u78 78),(R Z4529 u114 114),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u91 Z1377 91),Z5417,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u112 (R u106 Z2280 106) 112),(R Z6905 u24 24),(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u4 Z548 4),(R Z4766 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1734 u42 42),(R Z5835 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R Z7204 u28 28),Z2658,Z2658⟩,Z3591⟩,⟨⟨Z887,(R (R Z4882 u78 78) u109 109),Z887,Z887⟩,⟨Z1962,(R Z6190 u28 28),Z1962,Z1962⟩,⟨(R u117 Z2787 117),Z7840,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4116 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1178,Z5086,Z1178,Z1178⟩,⟨(R u106 Z2177 106),Z6654,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z333 u79 79),(R Z4638 u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1435,Z5586,Z1435,Z1435⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6966,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,Z3321⟩,⟨⟨Z609,(R Z4788 u78 78),Z609,Z609⟩,⟨Z1815,Z5954,Z1815,Z1815⟩,⟨Z2684,Z7290,Z2684,Z2684⟩,Z3686⟩,⟨⟨Z966,(R Z4912 u79 79),Z966,Z966⟩,⟨Z1984,Z6266,Z1984,Z1984⟩,(R u117 Z2834 117),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4278,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1234 u96 96),Z5189,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4714,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5717 u109 109),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨(R u112 Z2432 112),Z7037,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3382⟩,⟨⟨(R u30 (R u16 Z664 16) 30),(R Z4823 u78 78),(R u30 (R u16 Z664 16) 30),(R u30 (R u16 Z664 16) 30)⟩,⟨(R u68 Z1853 68),Z6030,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z7390,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3737⟩,⟨⟨(R u53 Z1027 53),(R Z4968 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2022,Z6382,Z2022,Z2022⟩,(R u128 Z2894 128),(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4039 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1108,(R (R Z5023 u79 79) u114 114),Z1108,Z1108⟩,⟨(R u112 Z2061 112),(R Z6482 u24 24),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z214 65),(R Z4491 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1335 u94 94),(R Z5394 u109 109),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2241,Z6860,Z2241,Z2241⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u106 Z482 106),(R (R Z4750 u78 78) u79 79),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5806 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2576,Z7149,Z2576,Z2576⟩,Z3471⟩,⟨⟨(R u32 (R u16 Z770 16) 32),(R (R Z4868 u78 78) u109 109),(R u32 (R u16 Z770 16) 32),(R u32 (R u16 Z770 16) 32)⟩,⟨(R Z1919 u109 109),(R Z6126 u28 28),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2755 53),Z7800,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3801⟩⟩,⟨⟨⟨Z35,(R (R Z4090 u79 79) u109 109),Z35,Z35⟩,⟨(R Z1155 u31 31),(R Z5049 u79 79),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6594 u31 31),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨Z291,(R Z4598 u114 114),Z291,Z291⟩,⟨(R u91 Z1386 91),Z5540,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2302,Z6912,Z2302,Z2302⟩,(R u128 Z3246 128)⟩,⟨⟨(R u4 Z561 4),(R Z4772 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1761 u114 114),(R Z5854 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2665,(R Z7235 u24 24),Z2665,Z2665⟩,Z3633⟩,⟨⟨(R Z913 u114 114),(R (R Z4892 u78 78) u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1968,Z6214,Z1968,Z1968⟩,Z2806,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4158 u109 109),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1209,Z5113,Z1209,Z1209⟩,⟨(R u106 Z2181 106),Z6674,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z341 4),(R Z4648 u109 109),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u30 Z1453 30),(R (R Z5681 u109 109) u114 114),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2401,(R (R Z6983 u28 28) u31 31),Z2401,Z2401⟩,Z3341⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4794 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u4 Z1822 4),Z5974,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2709,(R Z7339 u24 24),Z2709,Z2709⟩,Z3692⟩,⟨⟨(R u4 Z986 4),(R Z4919 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1998,Z6280,Z1998,Z1998⟩,(R u117 Z2844 117),Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4306,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1254 57),Z5226,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2215,(R Z6755 u31 31),Z2215,Z2215⟩,(R u128 Z3084 128)⟩,⟨⟨(R u65 Z418 65),Z4726,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1509 30),Z5724,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R (R Z2453 u79 79) u109 109),Z7050,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,Z3390⟩,⟨⟨(R u30 (R u16 Z668 16) 30),(R Z4840 u78 78),(R u30 (R u16 Z668 16) 30),(R u30 (R u16 Z668 16) 30)⟩,⟨(R u68 Z1860 68),Z6050,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R Z7518 u28 28),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3743⟩,⟨⟨(R u53 Z1039 53),(R Z4977 u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2026,(R Z6402 u24 24),Z2026,Z2026⟩,Z2901,(R Z3996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z5028 u79 79),Z1121,Z1121⟩,⟨(R u112 Z2070 112),(R Z6506 u28 28),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z2938 121)⟩,⟨⟨Z237,Z4499,Z237,Z237⟩,⟨(R Z1339 u94 94),Z5408,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6879,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,(R Z3179 u64 64)⟩,⟨⟨Z515,(R Z4756 u78 78),Z515,Z515⟩,⟨(R u65 Z1694 65),Z5813,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7168,Z2613,Z2613⟩,Z3493⟩,⟨⟨(R u65 Z840 65),(R Z4873 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1939,Z6146,Z1939,Z1939⟩,⟨(R u53 Z2759 53),Z7806,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4102 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,(R Z5054 u79 79),Z1163,Z1163⟩,⟨(R u106 Z2166 106),Z6614,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2976 121)⟩,⟨⟨Z306,Z4606,Z306,Z306⟩,⟨(R u91 Z1391 91),Z5557,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2320,(R Z6920 u24 24),Z2320,Z2320⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨(R u68 Z581 68),(R (R Z4778 u78 78) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1788,(R Z5862 u114 114),Z1788,Z1788⟩,⟨Z2671,(R Z7245 u28 28),Z2671,Z2671⟩,Z3645⟩,⟨⟨(R Z938 u27 27),(R Z4896 u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,(R u53 Z2810 53),Z3873⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4178,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1218,(R Z5157 u109 109),Z1218,Z1218⟩,⟨(R u106 Z2185 106),Z6692,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z361 68),(R Z4679 u114 114),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1487,(R Z5693 u114 114),Z1487,Z1487⟩,⟨Z2415,Z7009,Z2415,Z2415⟩,Z3355⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4798 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u4 Z1831 4),(R Z5994 u31 31),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2715 u114 114),(R Z7349 u28 28),(R Z2715 u114 114),(R Z2715 u114 114)⟩,Z3725⟩,⟨⟨(R u68 Z1006 68),(R Z4938 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,Z6286,Z2008,Z2008⟩,(R u117 Z2848 117),(R Z3951 u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4398 u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1271 121),Z5307,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2224,(R Z6768 u28 28),Z2224,Z2224⟩,(R u128 Z3091 128)⟩,⟨⟨(R u65 Z427 65),(R (R Z4734 u78 78) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5738 u114 114),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7062,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z3417⟩,⟨⟨(R u16 Z706 16),(R Z4845 u78 78),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1865,Z6070,Z1865,Z1865⟩,⟨(R u117 Z2742 117),(R (R Z7639 u24 24) u28 28),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3756⟩,⟨⟨(R u117 Z1058 117),(R Z4997 u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,Z2908,(R (R Z4018 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),(R (R Z5034 u79 79) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u112 Z2076 112),(R Z6522 u28 28),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u121 Z2942 121)⟩,⟨⟨Z254,Z4510,Z254,Z254⟩,⟨(R u91 Z1372 91),Z5412,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u112 Z2274 112),Z6895,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u91 Z529 91),(R (R Z4762 u78 78) u114 114),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1706,(R (R Z5827 u109 109) u114 114),Z1706,Z1706⟩,⟨Z2639,(R Z7179 u31 31),Z2639,Z2639⟩,Z3505⟩,⟨⟨Z864,(R (R Z4878 u78 78) u109 109),Z864,Z864⟩,⟨Z1955,Z6170,Z1955,Z1955⟩,⟨(R u53 Z2763 53),Z7821,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4112 u79 79),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1174,Z5074,Z1174,Z1174⟩,⟨(R u106 Z2173 106),Z6634,(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2999⟩,⟨⟨(R Z328 u79 79),Z4618,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u91 Z1423 91),Z5582,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2357,Z6929,Z2357,Z2357⟩,(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨(R Z595 u80 80),(R Z4782 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1803,Z5869,Z1803,Z1803⟩,⟨Z2677,Z7280,Z2677,Z2677⟩,Z3671⟩,⟨⟨(R u91 Z954 91),(R Z4900 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1976,(R Z6250 u28 28),Z1976,Z1976⟩,(R u53 Z2820 53),Z3877⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4218,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1230 u96 96),(R Z5171 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2189,Z6725,Z2189,Z2189⟩,Z3052⟩,⟨⟨(R u68 Z373 68),(R Z4692 u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1499,Z5698,Z1499,Z1499⟩,⟨Z2419,Z7023,Z2419,Z2419⟩,Z3373⟩,⟨⟨(R u16 Z656 16),(R (R Z4818 u78 78) u109 109),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R u4 Z1837 4),Z6010,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z7379,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3730⟩,⟨⟨(R u68 Z1013 68),(R Z4949 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z6366 u31 31),Z2014,Z2014⟩,(R (R Z2881 u24 24) u64 64),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4416,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1279 121),Z5338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R (R Z6818 u24 24) u28 28),Z2232,Z2232⟩,Z3098⟩,⟨⟨Z436,(R (R Z4740 u78 78) u79 79),Z436,Z436⟩,⟨(R u30 Z1517 30),Z5746,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R Z7084 u28 28),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,Z3425⟩,⟨⟨(R u16 Z712 16),(R Z4850 u78 78),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u53 Z1885 53),Z6086,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),(R Z7675 u24 24),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩,⟨⟨(R u117 Z1065 117),(R Z5001 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2046,Z6438,Z2046,Z2046⟩,(R u57 Z2921 57),(R (R Z4027 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4035 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u30 Z1093 30),(R Z5010 u79 79),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2056 u48 48),(R Z6470 u24 24),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z208 65),(R Z4482 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1317,Z5371,Z1317,Z1317⟩,⟨Z2238,(R Z6833 u28 28),Z2238,Z2238⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z466 u42 42),(R (R Z4747 u78 78) u79 79),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1592 91),(R Z5793 u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7124 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3465⟩,⟨⟨(R u32 (R u16 Z761 16) 32),(R Z4856 u78 78),(R u32 (R u16 Z761 16) 32),(R u32 (R u16 Z761 16) 32)⟩,⟨(R u117 Z1907 117),Z6114,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),(R Z7720 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4080 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5045 u79 79) u114 114),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R u57 Z2102 57),(R Z6582 u31 31),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z276 u78 78),Z4550,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1378 91),Z5523,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6906 u28 28),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,(R u128 Z3243 128)⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z4767 u78 78),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1735,(R Z5836 u109 109),Z1735,Z1735⟩,⟨Z2660,Z7212,Z2660,Z2660⟩,Z3596⟩,⟨⟨Z890,(R (R Z4889 u78 78) u114 114),Z890,Z890⟩,⟨Z1963,Z6202,Z1963,Z1963⟩,(R u117 Z2788 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4118 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1179,Z5087,Z1179,Z1179⟩,⟨(R u106 Z2178 106),Z6658,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3011 57)⟩,⟨⟨Z334,(R Z4642 u109 109),Z334,Z334⟩,⟨Z1436,Z5659,Z1436,Z1436⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6969,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,Z3331⟩,⟨⟨Z615,(R Z4790 u78 78),Z615,Z615⟩,⟨Z1816,Z5958,Z1816,Z1816⟩,⟨Z2690,Z7318,Z2690,Z2690⟩,Z3689⟩,⟨⟨Z970,(R (R Z4913 u79 79) u109 109),Z970,Z970⟩,⟨Z1986,Z6270,Z1986,Z1986⟩,(R u117 Z2835 117),Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4290 u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1235,Z5192,Z1235,Z1235⟩,⟨Z2207,Z6744,Z2207,Z2207⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4718,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1506 30),(R Z5719 u114 114),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u112 Z2433 112),(R Z7042 u28 28),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3384⟩,⟨⟨(R u16 Z665 16),(R Z4824 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R u68 Z1854 68),Z6034,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2735 53),Z7392,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩,⟨⟨(R u53 Z1032 53),(R Z4970 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2023,Z6386,Z2023,Z2023⟩,Z2898,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4040 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R Z5025 u79 79),Z1114,Z1114⟩,⟨(R u112 Z2064 112),(R Z6486 u24 24),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z218 65),(R Z4492 u114 114),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1336 u94 94),(R Z5396 u109 109),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,Z6870,Z2242,Z2242⟩,Z3158⟩,⟨⟨(R Z487 u78 78),(R Z4751 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z7156,Z2581,Z2581⟩,Z3472⟩,⟨⟨(R u32 (R u16 Z772 16) 32),(R (R Z4870 u78 78) u114 114),(R u32 (R u16 Z772 16) 32),(R u32 (R u16 Z772 16) 32)⟩,⟨Z1924,(R Z6134 u31 31),Z1924,Z1924⟩,⟨(R u53 Z2756 53),Z7801,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4092 u79 79) u109 109),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1160,(R Z5051 u79 79),Z1160,Z1160⟩,⟨(R u121 Z2123 121),Z6602,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2953 57)⟩,⟨⟨Z301,(R Z4600 u114 114),Z301,Z301⟩,⟨(R u91 Z1388 91),(R Z5553 u114 114),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2316,Z6913,Z2316,Z2316⟩,(R u128 Z3247 128)⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4773 u78 78),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1765,(R Z5855 u114 114),Z1765,Z1765⟩,⟨Z2666,(R Z7236 u24 24),Z2666,Z2666⟩,Z3635⟩,⟨⟨(R Z914 u114 114),(R (R Z4893 u78 78) u114 114),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1969,Z6218,Z1969,Z1969⟩,(R u53 Z2807 53),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4166 u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1211,Z5114,Z1211,Z1211⟩,⟨(R u106 Z2182 106),Z6678,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z4674 u114 114),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u30 Z1455 30),(R Z5683 u109 109),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2412,(R Z6986 u28 28),Z2412,Z2412⟩,Z3351⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4795 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1825 4),Z5978,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2710,(R Z7340 u24 24),Z2710,Z2710⟩,Z3696⟩,⟨⟨(R u68 Z999 68),(R Z4920 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2001,Z6281,Z2001,Z2001⟩,(R u117 Z2845 117),(R Z3898 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4308,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5263,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2219,Z6758,Z2219,Z2219⟩,(R u128 Z3085 128)⟩,⟨⟨(R u65 Z421 65),Z4730,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1510 30),(R Z5729 u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u112 Z2481 112),Z7051,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3412⟩,⟨⟨(R u30 Z669 30),(R (R Z4841 u78 78) u109 109),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u68 Z1862 68),(R Z6054 u24 24),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),(R (R (R Z7634 u24 24) u28 28) u31 31),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3745⟩,⟨⟨(R u53 Z1043 53),(R Z4993 u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2027,(R Z6406 u28 28),Z2027,Z2027⟩,(R u128 Z2903 128),(R Z4002 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1123 u94 94),(R (R (R Z5030 u79 79) u109 109) u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u112 Z2071 112),(R Z6510 u28 28),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z2939 121)⟩,⟨⟨Z243,Z4502,Z243,Z243⟩,⟨(R Z1340 u94 94),Z5409,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6884,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z517 u27 27),(R Z4757 u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1698 65),Z5815,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z7170,Z2623,Z2623⟩,Z3495⟩,⟨⟨(R u65 Z845 65),(R Z4874 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1942,Z6150,Z1942,Z1942⟩,⟨(R u53 Z2760 53),Z7810,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4104 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1167,(R Z5055 u79 79),Z1167,Z1167⟩,⟨(R u106 Z2167 106),Z6618,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z310,Z4610,Z310,Z310⟩,⟨(R u91 Z1392 91),(R Z5564 u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2321,(R Z6921 u28 28),Z2321,Z2321⟩,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨(R u68 Z586 68),(R Z4779 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1789,Z5863,Z1789,Z1789⟩,⟨Z2672,(R Z7262 u31 31),Z2672,Z2672⟩,Z3647⟩,⟨⟨(R Z941 u27 27),(R Z4897 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1973,Z6238,Z1973,Z1973⟩,(R u53 Z2817 53),Z3874⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4182,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1221,Z5163,Z1221,Z1221⟩,⟨(R u106 Z2186 106),Z6694,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z366 68),(R Z4682 u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1495 u94 94),(R Z5694 u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2416,Z7010,Z2416,Z2416⟩,Z3357⟩,⟨⟨(R u16 Z653 16),(R Z4814 u78 78),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u4 Z1833 4),Z5998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2716 u114 114),(R Z7366 u31 31),(R Z2716 u114 114),(R Z2716 u114 114)⟩,Z3726⟩,⟨⟨(R u68 Z1008 68),(R Z4941 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z6350,Z2010,Z2010⟩,Z2859,Z3954⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4406,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5329,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2226,Z6775,Z2226,Z2226⟩,(R u128 Z3095 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4735 u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z5739 u114 114),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z7064,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,Z3420⟩,⟨⟨(R u16 Z707 16),(R Z4846 u78 78),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R (R Z7640 u24 24) u28 28),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩,⟨⟨(R u117 Z1059 117),(R Z4998 u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2033,Z6426,Z2033,Z2033⟩,(R u57 Z2914 57),(R (R Z4020 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4066 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1127 u94 94),(R (R Z5035 u79 79) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2079,(R Z6524 u28 28),Z2079,Z2079⟩,(R u121 Z2943 121)⟩,⟨⟨Z258,Z4518,Z258,Z258⟩,⟨(R u91 Z1373 91),Z5414,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u112 Z2275 112),Z6898,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u91 Z535 91),(R Z4763 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1712,(R Z5832 u109 109),Z1712,Z1712⟩,⟨Z2646,Z7184,Z2646,Z2646⟩,Z3536⟩,⟨⟨Z873,(R (R Z4879 u78 78) u109 109),Z873,Z873⟩,⟨Z1957,Z6178,Z1957,Z1957⟩,⟨(R u117 Z2781 117),Z7835,(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3831⟩⟩,⟨⟨⟨Z88,(R Z4113 u79 79),Z88,Z88⟩,⟨Z1175,Z5079,Z1175,Z1175⟩,⟨(R u106 Z2174 106),Z6638,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z329 u79 79),Z4620,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u91 Z1424 91),Z5583,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6956,Z2358,Z2358⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z599,(R Z4783 u78 78),Z599,Z599⟩,⟨Z1808,Z5870,Z1808,Z1808⟩,⟨Z2678,Z7281,Z2678,Z2678⟩,Z3680⟩,⟨⟨Z956,(R Z4901 u78 78),Z956,Z956⟩,⟨Z1977,(R Z6258 u31 31),Z1977,Z1977⟩,(R u53 Z2821 53),Z3878⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4222 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1231,(R Z5179 u114 114),Z1231,Z1231⟩,⟨Z2194,Z6732,Z2194,Z2194⟩,Z3066⟩,⟨⟨(R u68 Z379 68),Z4694,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),Z5699,(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2420,Z7028,Z2420,Z2420⟩,Z3375⟩,⟨⟨(R u30 Z658 30),(R (R Z4820 u78 78) u114 114),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u4 Z1838 4),Z6014,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2724 53),Z7381,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3732⟩,⟨⟨(R u68 Z1015 68),(R Z4950 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2016,Z6370,Z2016,Z2016⟩,(R (R Z2883 u24 24) u64 64),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4418,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1280 121),Z5354,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z6823 u24 24),Z2233,Z2233⟩,Z3102⟩,⟨⟨Z440,(R (R Z4742 u78 78) u79 79),Z440,Z440⟩,⟨(R u30 Z1518 30),Z5747,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7112 u24 24),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,Z3427⟩,⟨⟨(R u16 Z714 16),(R (R Z4851 u78 78) u109 109),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨(R u53 Z1888 53),Z6090,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2748 117),(R Z7683 u24 24),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩,⟨⟨(R u117 Z1067 117),(R Z5003 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2051 u48 48),Z6442,(R Z2051 u48 48),(R Z2051 u48 48)⟩,(R u57 Z2922 57),(R (R Z4028 u78 78) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4036 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1103,(R Z5011 u79 79),Z1103,Z1103⟩,⟨(R u112 Z2058 112),(R Z6474 u24 24),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z212 65),(R Z4489 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1322,(R Z5382 u109 109),Z1322,Z1322⟩,⟨Z2239,(R Z6837 u28 28),Z2239,Z2239⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u106 Z470 106),(R (R Z4748 u78 78) u79 79),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1594,(R Z5794 u109 109),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7126 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3469⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4857 u78 78),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u117 Z1909 117),Z6118,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2753,(R Z7728 u28 28),Z2753,Z2753⟩,Z3791⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5046 u79 79) u114 114),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6590 u31 31),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z279 u78 78),(R Z4590 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1379 91),Z5530,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2284 106),(R Z6908 u31 31),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u4 Z555 4),(R Z4768 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u106 Z1743 106),(R Z5837 u109 109),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2661,Z7224,Z2661,Z2661⟩,Z3613⟩,⟨⟨Z895,(R (R Z4890 u78 78) u114 114),Z895,Z895⟩,⟨Z1965,Z6206,Z1965,Z1965⟩,(R u117 Z2789 117),Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4120 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1180,Z5110,Z1180,Z1180⟩,⟨(R u106 Z2179 106),Z6662,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z335 4),(R Z4646 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1446 u96 96),Z5676,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2388 112),(R Z6979 u24 24),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3337⟩,⟨⟨Z622,(R (R Z4791 u78 78) u109 109),Z622,Z622⟩,⟨Z1817,Z5962,Z1817,Z1817⟩,⟨Z2697,(R (R Z7334 u24 24) u31 31),Z2697,Z2697⟩,Z3690⟩,⟨⟨(R u4 Z973 4),(R (R Z4915 u79 79) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1992,Z6274,Z1992,Z1992⟩,(R u117 Z2836 117),Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4298,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),Z5204,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6745,Z2210,Z2210⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4720,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1507 30),Z5722,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u112 Z2435 112),Z7047,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3385⟩,⟨⟨(R u30 (R u16 Z666 16) 30),(R Z4825 u78 78),(R u30 (R u16 Z666 16) 30),(R u30 (R u16 Z666 16) 30)⟩,⟨(R u68 Z1857 68),Z6038,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2736 53),Z7393,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩,⟨⟨(R u53 Z1036 53),(R (R Z4971 u79 79) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,(R u128 Z2899 128),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5026 u79 79),Z1115,Z1115⟩,⟨(R u112 Z2065 112),(R (R Z6498 u28 28) u31 31),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z219 65),Z4494,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1337 u94 94),(R Z5404 u114 114),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2250,Z6871,Z2250,Z2250⟩,(R u30 Z3177 30)⟩,⟨⟨Z493,(R Z4752 u78 78),Z493,Z493⟩,⟨(R u65 Z1689 65),Z5811,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z7161,Z2582,Z2582⟩,Z3475⟩,⟨⟨(R (R u16 Z780 16) u48 48),(R Z4871 u78 78),(R (R u16 Z780 16) u48 48),(R (R u16 Z780 16) u48 48)⟩,⟨Z1935,Z6138,Z1935,Z1935⟩,⟨(R u53 Z2757 53),Z7803,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4098 u79 79) u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1161,(R Z5052 u79 79),Z1161,Z1161⟩,⟨(R u121 Z2125 121),Z6606,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z302,Z4602,Z302,Z302⟩,⟨(R u91 Z1389 91),Z5555,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2318,Z6914,Z2318,Z2318⟩,Z3263⟩,⟨⟨(R u68 Z574 68),(R Z4775 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,(R Z5856 u114 114),Z1782,Z1782⟩,⟨Z2667,(R (R Z7239 u28 28) u31 31),Z2667,Z2667⟩,Z3641⟩,⟨⟨(R Z916 u114 114),(R Z4894 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1970,Z6222,Z1970,Z1970⟩,(R u53 Z2808 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4170,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1212,Z5129,Z1212,Z1212⟩,⟨(R u106 Z2183 106),Z6682,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z347 4),(R Z4676 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1473 u31 31),(R Z5684 u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2413,(R Z6989 u28 28),Z2413,Z2413⟩,Z3352⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4796 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1827 4),(R Z5982 u24 24),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2713 u114 114),(R Z7341 u24 24),(R Z2713 u114 114),(R Z2713 u114 114)⟩,Z3719⟩,⟨⟨(R u68 Z1002 68),(R Z4933 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2003,Z6282,Z2003,Z2003⟩,(R u117 Z2846 117),Z3930⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4310,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1268 121),(R Z5288 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z6761,Z2220,Z2220⟩,(R u128 Z3089 128)⟩,⟨⟨(R u65 Z422 65),Z4732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5730 u109 109),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),(R Z7056 u24 24),(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,Z3413⟩,⟨⟨Z670,(R (R Z4843 u78 78) u114 114),Z670,Z670⟩,⟨(R u68 Z1863 68),(R Z6058 u28 28),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R (R Z7635 u24 24) u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3749⟩,⟨⟨(R u117 Z1053 117),(R (R Z4994 u79 79) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2028,(R Z6414 u31 31),Z2028,Z2028⟩,Z2904,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4050 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1124 u94 94),(R (R Z5032 u79 79) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2072,(R Z6514 u28 28),Z2072,Z2072⟩,(R u121 Z2940 121)⟩,⟨⟨Z249,Z4504,Z249,Z249⟩,⟨(R u91 Z1368 91),Z5410,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6885,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,Z3211⟩,⟨⟨(R Z518 u27 27),(R Z4759 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u65 Z1700 65),Z5816,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7176 u24 24),Z2634,Z2634⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R Z4875 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1945,Z6154,Z1945,Z1945⟩,⟨(R u53 Z2761 53),Z7812,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4108 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1169,(R Z5056 u79 79),Z1169,Z1169⟩,⟨(R u106 Z2169 106),Z6622,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 Z2979 121)⟩,⟨⟨Z311,Z4612,Z311,Z311⟩,⟨(R u91 Z1393 91),Z5579,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2348,(R Z6923 u31 31),Z2348,Z2348⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨(R u68 Z587 68),(R Z4780 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1790,Z5866,Z1790,Z1790⟩,⟨Z2673,Z7269,Z2673,Z2673⟩,Z3649⟩,⟨⟨(R Z942 u27 27),(R Z4898 u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1974,Z6242,Z1974,Z1974⟩,(R u53 Z2818 53),Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4184,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1224,(R Z5169 u109 109),Z1224,Z1224⟩,⟨(R u106 Z2187 106),Z6702,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z367 68),(R Z4686 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1496 u94 94),(R Z5695 u114 114),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2417,Z7013,Z2417,Z2417⟩,Z3359⟩,⟨⟨(R u16 Z654 16),(R Z4815 u78 78),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u4 Z1834 4),Z6002,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,(R Z7367 u31 31),Z2717,Z2717⟩,Z3727⟩,⟨⟨(R u68 Z1010 68),(R (R Z4944 u79 79) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R Z6354 u24 24),Z2012,Z2012⟩,Z2871,Z3971⟩⟩,⟨⟨⟨Z175,Z4410,Z175,Z175⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5334 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2228,Z6776,Z2228,Z2228⟩,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4737 u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5742 u114 114),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R u112 Z2491 112),Z7065,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3422⟩,⟨⟨(R u16 Z709 16),(R Z4847 u78 78),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u53 Z1874 53),Z6078,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R (R Z7641 u24 24) u28 28),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩,⟨⟨(R u117 Z1062 117),(R Z4999 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2036,Z6430,Z2036,Z2036⟩,(R u57 Z2917 57),(R (R Z4025 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4068 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1128 u94 94),(R (R Z5042 u79 79) u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6526 u28 28),Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨Z264,Z4520,Z264,Z264⟩,⟨(R u91 Z1374 91),Z5415,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2276,Z6899,Z2276,Z2276⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R Z541 u79 79),(R Z4764 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1718,(R Z5833 u109 109),Z1718,Z1718⟩,⟨Z2647,Z7185,Z2647,Z2647⟩,Z3540⟩,⟨⟨Z879,(R (R Z4880 u78 78) u109 109),Z879,Z879⟩,⟨Z1959,Z6182,Z1959,Z1959⟩,⟨(R u117 Z2782 117),Z7837,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4114 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1176,Z5084,Z1176,Z1176⟩,⟨(R u106 Z2175 106),Z6642,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3001 57)⟩,⟨⟨Z330,(R (R Z4626 u109 109) u114 114),Z330,Z330⟩,⟨(R u91 Z1429 91),Z5584,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2368,Z6957,Z2368,Z2368⟩,Z3317⟩,⟨⟨Z602,(R Z4785 u78 78),Z602,Z602⟩,⟨Z1813,Z5871,Z1813,Z1813⟩,⟨Z2681,Z7284,Z2681,Z2681⟩,Z3683⟩,⟨⟨(R u91 Z958 91),(R Z4902 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1981,(R Z6260 u31 31),Z1981,Z1981⟩,(R u53 Z2822 53),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4258,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1232 u96 96),Z5183,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,(R Z6736 u24 24),Z2196,Z2196⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z384 u80 80),Z4702,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u32 (R u30 Z1502 30) 32),Z5703,(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2421,Z7031,Z2421,Z2421⟩,Z3376⟩,⟨⟨Z661,(R Z4821 u78 78),Z661,Z661⟩,⟨(R u68 Z1848 68),Z6018,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7384,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3733⟩,⟨⟨(R u68 Z1016 68),(R Z4951 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,Z6374,Z2018,Z2018⟩,(R u128 Z2890 128),(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4470,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,Z5360,Z1288,Z1288⟩,⟨Z2235,(R Z6825 u24 24),Z2235,Z2235⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z446,(R (R (R Z4743 u78 78) u79 79) u109 109),Z446,Z446⟩,⟨(R u30 Z1519 30),Z5751,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7114 u24 24),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,Z3428⟩,⟨⟨Z716,(R (R Z4853 u78 78) u114 114),Z716,Z716⟩,⟨(R u53 Z1891 53),Z6094,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2749 117),(R (R Z7699 u28 28) u31 31),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩,⟨⟨(R u117 Z1069 117),(R (R Z5004 u79 79) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u48 48),(R (R Z6450 u24 24) u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2928 57),(R Z4031 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4038 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R (R Z5021 u79 79) u109 109),Z1105,Z1105⟩,⟨Z2059,(R Z6478 u24 24),Z2059,Z2059⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z213 65),(R Z4490 u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1328,Z5388,Z1328,Z1328⟩,⟨Z2240,(R Z6853 u31 31),Z2240,Z2240⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u106 Z476 106),(R (R Z4749 u78 78) u79 79),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1597 91),(R Z5795 u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7142 u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3470⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4858 u78 78),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u117 Z1913 117),(R Z6122 u24 24),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z7797,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4088 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5048 u79 79),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6592 u31 31),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z280 u78 78),(R Z4592 u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1384 91),Z5533,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2299,Z6911,Z2299,Z2299⟩,(R u128 Z3245 128)⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4770 u78 78),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u106 Z1749 106),(R Z5853 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2662,(R (R Z7227 u24 24) u28 28),Z2662,Z2662⟩,Z3620⟩,⟨⟨Z901,(R (R Z4891 u78 78) u114 114),Z901,Z901⟩,⟨Z1966,Z6210,Z1966,Z1966⟩,(R Z2805 u114 114),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4126,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1181,Z5111,Z1181,Z1181⟩,⟨(R u106 Z2180 106),Z6666,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z4647 u109 109),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1447,Z5678,Z1447,Z1447⟩,⟨(R u106 Z2391 106),(R Z6980 u24 24),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3339⟩,⟨⟨Z623,(R (R Z4793 u78 78) u114 114),Z623,Z623⟩,⟨Z1818,Z5966,Z1818,Z1818⟩,⟨Z2700,(R Z7337 u24 24),Z2700,Z2700⟩,Z3691⟩,⟨⟨(R u4 Z980 4),(R Z4918 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,Z6278,Z1995,Z1995⟩,(R u117 Z2843 117),Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4302,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1253 57),Z5205,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2212,Z6746,Z2212,Z2212⟩,(R u128 Z3083 128)⟩,⟨⟨(R u65 Z415 65),Z4722,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1508 30),Z5723,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2444,Z7048,Z2444,Z2444⟩,Z3386⟩,⟨⟨(R u16 Z667 16),(R Z4838 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨(R u68 Z1859 68),Z6046,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2737 117),Z7395,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩,⟨⟨(R u53 Z1038 53),(R Z4976 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2025,Z6394,Z2025,Z2025⟩,(R u128 Z2900 128),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1118,(R Z5027 u79 79),Z1118,Z1118⟩,⟨(R u112 Z2067 112),(R Z6502 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z2937 121)⟩,⟨⟨Z225,Z4496,Z225,Z225⟩,⟨Z1338,(R Z5407 u114 114),Z1338,Z1338⟩,⟨Z2252,Z6878,Z2252,Z2252⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z514 u27 27),(R Z4754 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u65 Z1692 65),Z5812,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,Z7167,Z2585,Z2585⟩,Z3489⟩,⟨⟨(R u1 Z814 1),(R Z4872 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,Z6142,Z1937,Z1937⟩,⟨(R u53 Z2758 53),Z7805,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4100 u79 79) u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1162,(R Z5053 u79 79),Z1162,Z1162⟩,⟨(R u106 Z2164 106),Z6610,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z303,Z4604,Z303,Z303⟩,⟨(R u91 Z1390 91),Z5556,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2319,Z6915,Z2319,Z2319⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨(R u68 Z580 68),(R (R Z4776 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1787,(R Z5860 u114 114),Z1787,Z1787⟩,⟨Z2668,(R Z7243 u28 28),Z2668,Z2668⟩,Z3642⟩,⟨⟨Z917,(R Z4895 u78 78),Z917,Z917⟩,⟨Z1971,Z6224,Z1971,Z1971⟩,(R u53 Z2809 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4174,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1215,Z5135,Z1215,Z1215⟩,⟨(R u106 Z2184 106),Z6690,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R Z4678 u114 114),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1485,(R Z5686 u109 109),Z1485,Z1485⟩,⟨Z2414,(R Z7006 u31 31),Z2414,Z2414⟩,Z3353⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4797 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u4 Z1828 4),(R Z5986 u28 28),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2714 u114 114),(R (R Z7344 u28 28) u31 31),(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3722⟩,⟨⟨(R u68 Z1004 68),(R Z4935 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,Z6284,Z2007,Z2007⟩,(R u117 Z2847 117),(R Z3950 u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4312,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),(R Z5299 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2222,(R Z6767 u24 24),Z2222,Z2222⟩,(R u128 Z3090 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4733 u78 78) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z5731 u109 109),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨(R u112 Z2485 112),(R Z7057 u28 28),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3415⟩,⟨⟨(R u30 Z671 30),(R Z4844 u78 78),(R u30 Z671 30),(R u30 Z671 30)⟩,⟨(R u68 Z1864 68),(R Z6066 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),(R (R Z7638 u24 24) u28 28),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3754⟩,⟨⟨(R u117 Z1056 117),(R (R Z4996 u79 79) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,(R u128 Z2905 128),(R Z4016 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4054 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R (R Z5033 u79 79) u109 109),Z1125,Z1125⟩,⟨(R u112 Z2073 112),(R Z6518 u28 28),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z2941 121)⟩,⟨⟨Z250,Z4506,Z250,Z250⟩,⟨(R u91 Z1370 91),Z5411,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2271 106),(R Z6889 u24 24),(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R Z3232 u64 64)⟩,⟨⟨Z523,(R (R Z4760 u78 78) u109 109),Z523,Z523⟩,⟨(R u65 Z1703 65),(R (R Z5823 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7177 u28 28),Z2635,Z2635⟩,Z3503⟩,⟨⟨Z859,(R (R (R Z4877 u78 78) u109 109) u114 114),Z859,Z859⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u53 Z2762 53),Z7819,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4110 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,Z5069,Z1172,Z1172⟩,⟨(R u106 Z2171 106),Z6630,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z323,Z4614,Z323,Z323⟩,⟨(R u91 Z1422 91),Z5581,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2356,Z6928,Z2356,Z2356⟩,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨(R u68 Z592 68),(R Z4781 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1796,Z5868,Z1796,Z1796⟩,⟨Z2675,Z7275,Z2675,Z2675⟩,Z3651⟩,⟨⟨(R u91 Z952 91),(R Z4899 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1975,(R Z6246 u24 24),Z1975,Z1975⟩,(R u53 Z2819 53),Z3876⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4186,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1229 u96 96),(R Z5170 u109 109),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2188 106),Z6714,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4690 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1498 u94 94),(R Z5696 u114 114),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2418,Z7018,Z2418,Z2418⟩,Z3372⟩,⟨⟨(R u30 (R u16 Z655 16) 30),(R Z4817 u78 78),(R u30 (R u16 Z655 16) 30),(R u30 (R u16 Z655 16) 30)⟩,⟨(R u4 Z1836 4),Z6006,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2718 u114 114),Z7375,(R Z2718 u114 114),(R Z2718 u114 114)⟩,Z3729⟩,⟨⟨(R u68 Z1012 68),(R Z4948 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,(R Z6358 u28 28),Z2013,Z2013⟩,(R Z2880 u64 64),(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4414,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5337,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2230,Z6777,Z2230,Z2230⟩,(R u128 Z3097 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4739 u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u30 Z1516 30) 32),Z5745,(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R u128 (R u112 Z2492 112) 128),Z7066,(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,Z3424⟩,⟨⟨(R u16 Z710 16),(R Z4848 u78 78),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R u53 Z1879 53),Z6082,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),(R Z7667 u24 24),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩,⟨⟨(R u117 Z1064 117),(R Z5000 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2040,Z6434,Z2040,Z2040⟩,(R u57 Z2920 57),(R (R Z4026 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4076 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,(R (R Z5043 u79 79) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6570 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨Z270,(R Z4522 u109 109),Z270,Z270⟩,⟨(R u91 Z1375 91),Z5416,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6901,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,(R Z3237 u31 31)⟩,⟨⟨Z546,(R Z4765 u78 78),Z546,Z546⟩,⟨Z1724,(R Z5834 u109 109),Z1724,Z1724⟩,⟨Z2649,Z7186,Z2649,Z2649⟩,Z3543⟩,⟨⟨Z885,(R (R Z4881 u78 78) u109 109),Z885,Z885⟩,⟨Z1961,(R Z6186 u24 24),Z1961,Z1961⟩,⟨(R u117 Z2783 117),Z7838,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4115 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1177,Z5085,Z1177,Z1177⟩,⟨(R u106 Z2176 106),Z6646,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z332 u79 79),(R Z4634 u109 109),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u91 Z1430 91),Z5585,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2374 u42 42) u48 48),Z6964,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,Z3319⟩,⟨⟨Z603,(R Z4787 u78 78),Z603,Z603⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,⟨Z2683,Z7287,Z2683,Z2683⟩,Z3684⟩,⟨⟨(R u91 Z961 91),(R Z4903 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1982,Z6262,Z1982,Z1982⟩,(R u117 Z2833 117),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4272,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1233 u96 96),Z5187,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2197,(R Z6737 u28 28),Z2197,Z2197⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z387,Z4706,Z387,Z387⟩,⟨(R u32 (R u30 Z1503 30) 32),Z5705,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨(R Z2425 u48 48),Z7034,(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3380⟩,⟨⟨(R u16 Z663 16),(R Z4822 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u68 Z1851 68),Z6022,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),Z7388,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3735⟩,⟨⟨Z1023,(R Z4967 u79 79),Z1023,Z1023⟩,⟨Z2021,Z6378,Z2021,Z2021⟩,(R u128 Z2893 128),(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4472,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1305 30),(R Z5365 u109 109),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2236,(R Z6827 u24 24),Z2236,Z2236⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z461,(R (R (R Z4745 u78 78) u79 79) u114 114),Z461,Z461⟩,⟨(R u30 Z1520 30),Z5752,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7115 u24 24),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3430⟩,⟨⟨Z720,(R Z4854 u78 78),Z720,Z720⟩,⟨(R u117 Z1900 117),Z6102,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2750 117),(R Z7706 u28 28),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩,⟨⟨Z1070,(R (R Z5006 u79 79) u114 114),Z1070,Z1070⟩,⟨(R Z2054 u48 48),(R Z6462 u24 24),(R Z2054 u48 48),(R Z2054 u48 48)⟩,(R u57 Z2929 57),(R Z4032 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25615 ok25615)
