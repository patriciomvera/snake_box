import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s29063 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1035923580867362862) (lf 286725) (lf 286725)) (node (lf 97318524477583) (lf 1117005965339246644) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523155985) (lf 1022407286104293408) (lf 44535523155985) (lf 44535523155985)) (node (lf 2039929) (lf 6493992592248802672672) (lf 2039929) (lf 2039929))) (node (node (lf 783705509597364358) (lf 1135020364117164037) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94300641405253634983526424) (lf 1135026961187029046) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 124807186972732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162371) (lf 1153049058693939232) (lf 3162371) (lf 3162371))) (node (node (lf 6375612431) (lf 94565516607532) (lf 6375612431) (lf 6375612431)) (node (lf 4228325409) (lf 981896876469731404) (lf 4228325409) (lf 4228325409)) (node (lf 62129454227529) (lf 7969786150348663422988) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227973) (lf 1153040263674527792) (lf 3227973) (lf 3227973))) (node (node (lf 12416524455) (lf 981880382318624814) (lf 12416524455) (lf 12416524455)) (node (lf 6107537483) (lf 9372063002007264231514) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 8560136005003482988558) (lf 8523735087) (lf 8523735087)) (node (lf 3506545) (lf 1153049060707205182) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1368199) (lf 9060515892) (lf 1368199) (lf 1368199)) (node (lf 3288719401) (lf 7517012020) (lf 3288719401) (lf 3288719401)) (node (lf 6107586579) (lf 1022413883442593828) (lf 6107586579) (lf 6107586579)) (node (lf 9187586568371679461560) (lf 792721501521838112) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731956877) (lf 119855828041818) (lf 9731956877) (lf 9731956877)) (node (lf 9224227824150619963546) (lf 1144052852273938486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967054497) (lf 1044959921408114758) (lf 14967054497) (lf 14967054497)) (node (lf 3326221) (lf 7010591501604692099110) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 8043618180232095678508) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1035941170838683726) (lf 13624729795) (lf 13624729795)) (node (lf 1007725) (lf 1153029266142167052) (lf 1007725) (lf 1007725)) (node (lf 3244369) (lf 855785090444673080) (lf 3244369) (lf 3244369))) (node (node (lf 3959775243) (lf 1035923578652639278) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688581) (lf 1135043453861691504) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577312604388730732592) (lf 8191327224318187470862) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3391869) (lf 999907975236386886) (lf 3391869) (lf 3391869)))) (node (node (node (lf 109962438246534) (lf 126452897726518) (lf 109962438246534) (lf 109962438246534)) (node (lf 1466419) (lf 102260353220662) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 140752723427366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852565098911132447113276) (lf 7674692299359418548256) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1252047979033067538) (lf 126452897808486) (lf 1252047979033067538) (lf 1252047979033067538)) (node (lf 16980091067) (lf 1035930175722405946) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 140752723886174) (lf 811075) (lf 811075)) (node (lf 3506477) (lf 7674674293757002055728) (lf 3506477) (lf 3506477))) (node (node (lf 11275640994) (lf 9371873825534146887724) (lf 11275640994) (lf 11275640994)) (node (lf 12027736546106405347394) (lf 9298276019115222040654) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 2056431) (lf 6493974567954688507918) (lf 2056431) (lf 2056431)) (node (lf 3490139) (lf 8191327247407931654200) (lf 3490139) (lf 3490139))) (node (node (lf 90671650296583557193433100) (lf 9372080992216517935150) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936861435992506508) (lf 1044959917515800588) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 720660608948895770) (lf 2023651) (lf 2023651)) (node (lf 9060614149) (lf 140752387293276) (lf 9060614149) (lf 9060614149)))) (node (node (node (lf 9887652990688889487364) (lf 1144016568994218042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655847) (lf 113255469662262) (lf 3825655847) (lf 3825655847)) (node (lf 104576584825608357357895706) (lf 1022421581366280248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358887647) (lf 1153029267484344352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797005) (lf 783720896652492844) (lf 10805797005) (lf 10805797005)) (node (lf 69823216705591) (lf 9298276008120105762874) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 6936696424625011425292) (lf 128108608413863) (lf 128108608413863)) (node (lf 3277113) (lf 8560145030894435418160) (lf 3277113) (lf 3277113))) (node (node (lf 1035920284480454790) (lf 1135001672419770412) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286981) (lf 1135033558256894038) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 1153012773601722382) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 1153035866433257532) (lf 3424615) (lf 3424615))) (node (node (lf 8707655931444491223180) (lf 102261292744756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 124804099964942) (lf 114912858267791) (lf 114912858267791)) (node (lf 2040053) (lf 1153022670011826202) (lf 2040053) (lf 2040053)) (lf 94565516541957)))) (node (node (node (node (lf 9518817198302440800260) (lf 1144009971924451374) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 105015105904783) (lf 6711590964) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396576851988690042896) (lf 846764697520144416) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13872496543863466033208) (lf 7674584212968361459744) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 927837190347636870) (lf 119855827861590) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16644513960) (lf 136347495727158) (lf 16644513960) (lf 16644513960)) (node (lf 8523604059) (lf 1022425979815510078) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 6936804524210208047140) (lf 3547567) (lf 3547567))) (node (node (lf 6375563279) (lf 837764092583657516) (lf 6375563279) (lf 6375563279)) (node (lf 4094042145) (lf 1035940071327170636) (lf 4094042145) (lf 4094042145)) (node (lf 66528037642281) (lf 6936804511016068513804) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1153043562209460272) (lf 3162439) (lf 3162439))) (node (node (lf 15637749925) (lf 1116988373153005614) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 1135033558256894052) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 8191210130727875624974) (lf 16040911023) (lf 16040911023)) (node (lf 3473779) (lf 1153035866970128452) (lf 3473779) (lf 3473779)))) (node (node (node (lf 598021) (lf 9060614196) (lf 598021) (lf 598021)) (node (lf 3288702993) (lf 126451354222644) (lf 3288702993) (lf 3288702993)) (node (lf 1777875) (lf 1022425978070679588) (lf 1777875) (lf 1777875)) (node (lf 1040507) (lf 6936804522011184791584) (lf 1040507) (lf 1040507))) (node (node (lf 10805715085) (lf 1144034161180262490) (lf 10805715085) (lf 10805715085)) (node (lf 4094124085) (lf 918836586081779770) (lf 4094124085) (lf 4094124085)) (node (lf 17248755921) (lf 124808529150032) (lf 17248755921) (lf 17248755921)) (node (lf 3522847) (lf 7305766428382346068006) (lf 3522847) (lf 3522847))) (node (node (lf 12013854883) (lf 9371783753541599313964) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1144027563506188366) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 1153040261258608652) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 7674728341350577111096) (lf 3424599) (lf 3424599))) (node (node (lf 11611234443) (lf 981880383795314734) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 1022401787203895308) (lf 51132458639373) (lf 51132458639373)) (node (lf 958515) (lf 140747018567694) (lf 958515) (lf 958515)) (node (lf 3506557) (lf 8191327260602071187536) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2885787659) (lf 138546787041285) (lf 2885787659) (lf 2885787659)) (node (lf 3959840803) (lf 102262098051126) (lf 3959840803) (lf 3959840803)) (node (lf 1549287205854838808) (lf 1022421580829409328) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609606975676) (lf 7231979448788838760480) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3825475609) (lf 1135033558995271782) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 1144016568389910586) (lf 4228341815) (lf 4228341815)) (node (lf 1859747) (lf 5682236762817187397644) (lf 1859747) (lf 1859747)) (node (lf 3440943) (lf 1153022671488221232) (lf 3440943) (lf 3440943))) (node (node (lf 56628003282983) (lf 94565516886060) (lf 56628003282983) (lf 56628003282983)) (node (lf 127007486173379) (lf 1035947767908483158) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859755) (lf 7231844330904412749838) (lf 1859755) (lf 1859755)) (node (lf 3277149) (lf 8560289150480558047288) (lf 3277149) (lf 3277149))) (node (node (lf 90673421238059478307602444) (lf 5771804724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1022407284896333838) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 6789194537325686030362) (lf 1859795) (lf 1859795)) (lf 94567060111404))) (node (node (node (lf 9887797121270329483268) (lf 112157702848517) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655861) (lf 1117005965339246646) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 124806918537272) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310257855) (lf 936836689597956128) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12684845197) (lf 783720898934194220) (lf 12684845197) (lf 12684845197)) (node (lf 4228309039) (lf 927853680941187148) (lf 4228309039) (lf 4228309039)) (node (lf 8781695141208057757862) (lf 7674566187574735667212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473723) (lf 882802290162434096) (lf 3473723) (lf 3473723))) (node (node (lf 2751782949) (lf 9372080991117006307372) (lf 2751782949) (lf 2751782949)) (node (lf 7047159881) (lf 139646433362006) (lf 7047159881) (lf 7047159881)) (node (lf 16980484269) (lf 8191147080333092323342) (lf 16980484269) (lf 16980484269)) (node (lf 3211625) (lf 140750105575484) (lf 3211625) (lf 3211625))) (node (node (lf 1433647) (lf 1144016568389681204) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1022407285701640218) (lf 122609439695047) (lf 122609439695047)) (node (lf 8121147495) (lf 8191210137324945391642) (lf 8121147495) (lf 8121147495)) (lf 1135001673158066220)))) (node (node (node (node (lf 1335435) (lf 102263641554996) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 138546787303476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1022425977802244128) (lf 14027448521) (lf 14027448521)) (node (lf 141303956283577) (lf 7305658338692754096160) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3288473615) (lf 9060614230) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550665754) (lf 1117019159478976566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523604047) (lf 1022431477776384068) (lf 8523604047) (lf 8523604047)) (node (lf 3227913) (lf 8560118002699601379364) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844508686) (lf 94564711317548) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 1441185969645944864) (lf 1035940071998275660) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 136355080093896) (lf 828739303424589836) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375437) (lf 7674692312553558081592) (lf 3375437) (lf 3375437))) (node (node (lf 8560118009301034123428) (lf 9371783754641110941742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893198019) (lf 1135043453861691492) (lf 13893198019) (lf 13893198019)) (node (lf 1144045712428351662) (lf 891790797719519246) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375481) (lf 7969930297422576746566) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598057) (lf 139647037456436) (lf 598057) (lf 598057)) (node (lf 91882494582086001678942224) (lf 136347495825460) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2007237) (lf 1022413883576811558) (lf 2007237) (lf 2007237)) (node (lf 2089211) (lf 7674674284960909033504) (lf 2089211) (lf 2089211))) (node (node (lf 14027071633) (lf 9060614244) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860085) (lf 8043708259921224646714) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752388292816) (lf 140752723771472) (lf 140752388292816) (lf 140752388292816)) (node (lf 3162407) (lf 1153030367398641702) (lf 3162407) (lf 3162407))) (node (node (lf 55528894308389) (lf 8486421102795223040044) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758963909) (lf 9371927887421373104206) (lf 13758963909) (lf 13758963909)) (node (lf 614443) (lf 6493947546356924235790) (lf 614443) (lf 614443)) (node (lf 3227993) (lf 7674737348549831868472) (lf 3227993) (lf 3227993))) (node (node (lf 12550758563) (lf 1116988373153382446) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082885) (lf 846753702403866636) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 6493974574551758274586) (lf 811059) (lf 811059)) (node (lf 3408255) (lf 1044949469739319376) (lf 3408255) (lf 3408255)))) (node (node (node (lf 10403029131) (lf 927843786880041018) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 927853678659469366) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777865) (lf 124806381666352) (lf 1777865) (lf 1777865)) (node (lf 14093884496544902529118) (lf 8191210140623480274976) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3959644179) (lf 138547525812336) (lf 3959644179) (lf 3959644179)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 107598678076773038304280612) (lf 8190993956846249820172) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375413) (lf 8560136023695180660784) (lf 3375413) (lf 3375413))) (node (node (lf 10846928735012546469922) (lf 8486484153190006341676) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035941177416278150) (lf 1144034160575987798) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1941613) (lf 720654011879129102) (lf 1941613) (lf 1941613)) (node (lf 3375461) (lf 8191210156016643063868) (lf 3375461) (lf 3375461))) (node (node (lf 103915728511141) (lf 7516635188) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232104501263) (lf 846754801915494414) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 8191147086930162090010) (lf 2007157) (lf 2007157)) (lf 837764097751072812))) (node (node (node (lf 13758734477) (lf 1144026464598868044) (lf 13758734477) (lf 13758734477)) (node (lf 8120639543) (lf 126450683002934) (lf 8120639543) (lf 8120639543)) (node (lf 1126020317460381850) (lf 1022421581634715708) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099733975230) (lf 8191327234213792120864) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103364831690892) (lf 9297942734051098345516) (lf 103364831690892) (lf 103364831690892)) (node (lf 12819316910) (lf 112156897624140) (lf 12819316910) (lf 12819316910)) (node (lf 62129454243941) (lf 6493992581253686394892) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375425) (lf 8191246178216592326704) (lf 3375425) (lf 3375425))) (node (node (lf 3288670245) (lf 95663283404846) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 1035947767908565082) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 7305739393590442262542) (lf 7584211047) (lf 7584211047)) (node (lf 3457387) (lf 8191246185913173721150) (lf 3457387) (lf 3457387))) (node (node (lf 34637770711055) (lf 112156897542196) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1022421579353014298) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523800663) (lf 8191246166121964421146) (lf 8523800663) (lf 8523800663)) (lf 95666571755566)))) (node (node (node (node (lf 106501) (lf 9060401204) (lf 106501) (lf 106501)) (node (lf 8781505959233624260750) (lf 1117012562409111604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 941365585509941392) (lf 1022439171941974048) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 136904835801273) (lf 7010555469509138186272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5435957261) (lf 139646433148933) (lf 5435957261) (lf 5435957261)) (node (lf 105016045559963) (lf 138546787516470) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612367) (lf 140752723673156) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178765) (lf 6789194543922755797030) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 1144008871808253996) (lf 1319057) (lf 1319057)) (node (lf 4765294659) (lf 9298276018015710412876) (lf 4765294659) (lf 4765294659)) (node (lf 1117020816129196200) (lf 7010609501709550452748) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3440975) (lf 1153024871048380472) (lf 3440975) (lf 3440975))) (node (node (lf 3959791659) (lf 927837188266770478) (lf 3959791659) (lf 3959791659)) (node (lf 14698504331) (lf 1144040757645934694) (lf 14698504331) (lf 14698504331)) (node (lf 13577312605488510992432) (lf 936826793993306126) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3473785) (lf 1153035867104346182) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1646727) (lf 9060401206) (lf 1646727) (lf 1646727)) (node (lf 97318457409704) (lf 1144050653250650164) (lf 97318457409704) (lf 97318457409704)) (node (lf 6376071255) (lf 1022421580158320678) (lf 6376071255) (lf 6376071255)) (node (lf 14020088513050675347548) (lf 8560118000500578123808) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 450585) (lf 138547525812324) (lf 450585) (lf 450585)) (node (lf 8389107757) (lf 9298086856935755857978) (lf 8389107757) (lf 8389107757)) (node (lf 140751985574048) (lf 124809468690524) (lf 140751985574048) (lf 140751985574048)) (node (lf 3326247) (lf 999890383050342438) (lf 3326247) (lf 3326247))) (node (node (lf 88255274414891845003001860) (lf 927836087010312236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 1144027563506303054) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056429) (lf 7305604285601620901902) (lf 2056429) (lf 2056429)) (node (lf 3359067) (lf 936849883737489464) (lf 3359067) (lf 3359067))) (node (node (lf 33538393350181) (lf 9298194936729743179822) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724033677) (lf 1022431474018287628) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 7231844337501482516506) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 1153049061915164752) (lf 3539327) (lf 3539327)))) (node (node (node (lf 11476885643) (lf 102263641997370) (lf 11476885643) (lf 11476885643)) (node (lf 11363716797751741530148) (lf 112157702848566) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 52233044189267) (lf 140749300523056) (lf 52233044189267) (lf 52233044189267)) (node (lf 115457101795695841518534718) (lf 7674728328156437577760) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14698111115) (lf 1135043454599921784) (lf 14698111115) (lf 14698111115)) (node (lf 8523341871) (lf 1135009369001066554) (lf 8523341871) (lf 8523341871)) (node (lf 57731273252903) (lf 6051252709085342334988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522869) (lf 7674701315354766327856) (lf 3522869) (lf 3522869))) (node (node (lf 127005338443943) (lf 9371927868729675431980) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 138546787418198) (lf 5436416071) (lf 5436416071)) (node (lf 7584194605) (lf 1153011674090078222) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 7969885255928744820796) (lf 3506533) (lf 3506533))) (node (node (lf 103915460010125) (lf 918836583665713204) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929432590) (lf 1022425976594284558) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566565) (lf 7231952423892539605018) (lf 8389566565) (lf 8389566565)) (lf 927836090298646572))) (node (node (node (lf 5301723147) (lf 113258758176846) (lf 5301723147) (lf 5301723147)) (node (lf 3825639449) (lf 139646433148982) (lf 3825639449) (lf 3825639449)) (node (lf 191323345494106) (lf 936852083230507068) (lf 191323345494106) (lf 191323345494106)) (node (lf 17249067261) (lf 1044923081460252704) (lf 17249067261) (lf 17249067261))) (node (node (lf 6375612443) (lf 918828887084269612) (lf 6375612443) (lf 6375612443)) (node (lf 17047216302) (lf 1135019264605601868) (lf 17047216302) (lf 17047216302)) (node (lf 62129454243881) (lf 6936768482219049484300) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 8191291214212866113584) (lf 3547567) (lf 3547567))) (node (node (lf 7046832169) (lf 1144009971319865390) (lf 7046832169) (lf 7046832169)) (node (lf 15638077641) (lf 1144034160576069722) (lf 15638077641) (lf 15638077641)) (node (lf 8523735143) (lf 8560117990604973473806) (lf 8523735143) (lf 8523735143)) (node (lf 3408241) (lf 8560262132181328658494) (lf 3408241) (lf 3408241))) (node (node (lf 91277957943849737030778894) (lf 1144026463994478644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125265038) (lf 1022435873004388378) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 999883785980575770) (lf 7986667575) (lf 7986667575)) (lf 927837189810274350))))) (node (node (node (node (node (lf 548869) (lf 95666572230702) (lf 548869) (lf 548869)) (node (lf 105015240155279) (lf 1135020364117164084) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843434513) (lf 1022408385615937568) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 6789140497428692369440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 927820697673220230) (lf 1135020364855738446) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1515688) (lf 1144034160575987766) (lf 1515688) (lf 1515688)) (node (lf 6376087639) (lf 999902478013808700) (lf 6376087639) (lf 6376087639)) (node (lf 3227907) (lf 7231916400593078714404) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 1116987273641361452) (lf 221199) (lf 221199)) (node (lf 4228259873) (lf 9150566957436944203852) (lf 4228259873) (lf 4228259873)) (node (lf 62129454227497) (lf 792710506405560332) (lf 62129454227497) (lf 62129454227497)) (node (lf 3260741) (lf 999895880608481328) (lf 3260741) (lf 3260741))) (node (node (lf 15637749927) (lf 95664222945326) (lf 15637749927) (lf 15637749927)) (node (lf 6107553867) (lf 9372081016405773746266) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 1153024868229808142) (lf 7449731119) (lf 7449731119)) (node (lf 3359091) (lf 8560181070686570725444) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1630343) (lf 126450682724357) (lf 1630343) (lf 1630343)) (node (lf 3288719377) (lf 136347495727156) (lf 3288719377) (lf 3288719377)) (node (lf 1794259) (lf 1022418281489170468) (lf 1794259) (lf 1794259)) (node (lf 9445854497302006923448) (lf 8191147090228696973344) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805715087) (lf 1117012563415990362) (lf 10805715087) (lf 10805715087)) (node (lf 9224218816401005428890) (lf 918836584336949306) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17248805073) (lf 1044943973456347206) (lf 17248805073) (lf 17248805073)) (node (lf 3162383) (lf 8560118003799113007142) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 837764096207568940) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 113257214558286) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 8191246158425383026700) (lf 893003) (lf 893003)) (node (lf 3260753) (lf 8191210153817619808312) (lf 3260753) (lf 3260753))) (node (node (lf 11745468587) (lf 95665028513838) (lf 11745468587) (lf 11745468587)) (node (lf 51132727140421) (lf 1144052852273938544) (lf 51132727140421) (lf 51132727140421)) (node (lf 974965) (lf 8560262105793049591822) (lf 974965) (lf 974965)) (node (lf 3416479) (lf 8560289158177139441734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 7516635141) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 981886979388424246) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1022418282294476848) (lf 1777753) (lf 1777753)) (node (lf 141304224653501) (lf 8191201133424225517600) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270361) (lf 1117019159478976517) (lf 270361) (lf 270361)) (node (lf 16980091053) (lf 102262098280506) (lf 16980091053) (lf 16980091053)) (node (lf 811043) (lf 140753058463843) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 7969822198936891752496) (lf 3522861) (lf 3522861))) (node (node (lf 11544076450) (lf 981879282807259180) (lf 11544076450) (lf 11544076450)) (node (lf 12027736550504451858498) (lf 9372062995410194464846) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1958091) (lf 6789122473134578204686) (lf 1958091) (lf 1958091)) (node (lf 3539291) (lf 1153040264211398712) (lf 3539291) (lf 3539291))) (node (node (lf 90673421238059478307651620) (lf 102258474139700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062963875027697804) (lf 140752723214348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 8191075029336124031002) (lf 2023635) (lf 2023635)) (node (lf 139647037456389) (lf 140753058463836) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 9887797105876965343236) (lf 927853682484691020) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228309031) (lf 981897974504865846) (lf 4228309031) (lf 4228309031)) (node (lf 104576584816600607743361050) (lf 1022425979412856888) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358887615) (lf 8191246169420499304480) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894363) (lf 783720896786710572) (lf 12684894363) (lf 12684894363)) (node (lf 4228341807) (lf 9372062984415078187066) (lf 4228341807) (lf 4228341807)) (node (lf 131407143297191) (lf 7010483400919983849484) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 1153025970023153712) (lf 3359035) (lf 3359035))) (node (node (lf 1035923583082487942) (lf 1144008871808729132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028805) (lf 1144040757645852758) (lf 7047028805) (lf 7047028805)) (node (lf 8389500973) (lf 6789194530728616263694) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 972880879779774524) (lf 3457383) (lf 3457383))) (node (node (lf 8707709976289488486540) (lf 102262098051124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 1044959917650018318) (lf 131406606508239) (lf 131406606508239)) (node (lf 2072821) (lf 8560136011600552755226) (lf 2072821) (lf 2072821)) (lf 94567060602924)))) (node (node (node (node (lf 1138823) (lf 3624304645) (lf 1138823) (lf 1138823)) (node (lf 105015105872015) (lf 126450683002932) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540187664) (lf 1022420480244023328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 141303956300009) (lf 8560027928508030550048) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1187857) (lf 9060515926) (lf 1187857) (lf 1187857)) (node (lf 16644513960) (lf 138546787418166) (lf 16644513960) (lf 16644513960)) (node (lf 69825364418639) (lf 1022431477373730878) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 7010591500505180471332) (lf 3383707) (lf 3383707))) (node (node (lf 516111) (lf 918828887084285996) (lf 516111) (lf 516111)) (node (lf 3825606689) (lf 112157703045196) (lf 3825606689) (lf 3825606689)) (node (lf 108807751456828358694338600) (lf 7010591487311040937996) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227975) (lf 1153049059767681072) (lf 3227975) (lf 3227975))) (node (node (lf 12416589993) (lf 1135002771930923054) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 1144040757645852772) (lf 13758980291) (lf 13758980291)) (node (lf 17114718415) (lf 1153025967741452302) (lf 17114718415) (lf 17114718415)) (node (lf 3506547) (lf 8560262135479863541828) (lf 3506547) (lf 3506547)))) (node (node (node (lf 204817) (lf 136347495333893) (lf 204817) (lf 204817)) (node (lf 7583703085) (lf 1117019159478976564) (lf 7583703085) (lf 7583703085)) (node (lf 1728709) (lf 124805576359972) (lf 1728709) (lf 1728709)) (node (lf 1007707) (lf 7010591498306157215776) (lf 1007707) (lf 1007707))) (node (node (lf 11879456909) (lf 126450683117573) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 9150503897146556252218) (lf 4094124077) (lf 4094124077)) (node (lf 14564335777) (lf 999913473130086480) (lf 14564335777) (lf 14564335777)) (node (lf 3178789) (lf 7674701309857208188966) (lf 3178789) (lf 3178789))) (node (node (lf 12013887651) (lf 7600977387255553949740) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 981897975176052814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 140746884349964) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 882806688208945208) (lf 3490135) (lf 3490135))) (node (node (lf 11745452195) (lf 9298140893534214635566) (lf 11745452195) (lf 11745452195)) (node (lf 100344827939109294114947140) (lf 1022405085738827788) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974947) (lf 8560289127390813863950) (lf 974947) (lf 974947)) (node (lf 3539325) (lf 8560262142076933308496) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5033271307) (lf 138547525812278) (lf 5033271307) (lf 5033271307)) (node (lf 12550824099) (lf 1116994970222805046) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495359512) (lf 1022425978875985968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153060609606910140) (lf 7305766425083811184672) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 5972959257) (lf 1144040757645852677) (lf 5972959257) (lf 5972959257)) (node (lf 4228341807) (lf 981886980059775034) (lf 4228341807) (lf 4228341807)) (node (lf 64328477483045) (lf 5903597691702104670220) (lf 64328477483045) (lf 64328477483045)) (node (lf 3457327) (lf 7231970450385677025328) (lf 3457327) (lf 3457327))) (node (node (lf 56628540153895) (lf 1116987273641639980) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 119854284357718) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056395) (lf 7305631307199385174030) (lf 2056395) (lf 2056395)) (node (lf 3342685) (lf 1153043562746331192) (lf 3342685) (lf 3342685))) (node (node (lf 103915728511147) (lf 119852807667764) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784583) (lf 1022408384407977998) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859763) (lf 7010555466210603302938) (lf 1859763) (lf 1859763)) (lf 94561624227845))) (node (node (node (lf 13758472331) (lf 112159246647372) (lf 13758472331) (lf 13758472331)) (node (lf 66524279136309) (lf 1135020364117164086) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868874) (lf 1044959920468590648) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140203773386943) (lf 8191291205416773091360) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1319053) (lf 8043564137036567134252) (lf 1319053) (lf 1319053)) (node (lf 8523341879) (lf 9150512914241415659596) (lf 8523341879) (lf 8523341879)) (node (lf 9076843046387410583718) (lf 720652912367501324) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506491) (lf 8191237171017337569328) (lf 3506491) (lf 3506491))) (node (node (lf 3288670247) (lf 95661135921198) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 1135043453861691478) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 8560081961807954444302) (lf 15906480301) (lf 15906480301)) (node (lf 3309929) (lf 8560289152679581302844) (lf 3309929) (lf 3309929))) (node (node (lf 26941189349415) (lf 927853678659469364) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439694991) (lf 1022408385213284378) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147479) (lf 8560145018799807512602) (lf 8121147479) (lf 8121147479)) (lf 1144008871808172037)))) (node (node (node (node (lf 1597579) (lf 112159246352436) (lf 1597579) (lf 1597579)) (node (lf 8781442908838841073806) (lf 139646433148980) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 1022431475360464928) (lf 14027448465) (lf 14027448465)) (node (lf 141303956185305) (lf 747685505248051232) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5435957263) (lf 136348502523990) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124558541550600218) (lf 1135033558256894006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070927) (lf 124807723843652) (lf 14967070927) (lf 14967070927)) (node (lf 3260681) (lf 1153024869706203172) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 94565516623916) (lf 1318945) (lf 1318945)) (node (lf 1441185969377509408) (lf 9150621000632472748108) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 136355080093864) (lf 8191183108030599725068) (lf 136355080093864) (lf 136355080093864)) (node (lf 3440973) (lf 846777891189915704) (lf 3440973) (lf 3440973))) (node (node (lf 1400875) (lf 918829987267182638) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1144050653250650212) (lf 14698537163) (lf 14698537163)) (node (lf 62129856716849) (lf 8191246159524894654478) (lf 62129856716849) (lf 62129856716849)) (node (lf 3408249) (lf 936857580318883910) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740205152083657228292) (lf 102263641554998) (lf 9740205152083657228292) (lf 9740205152083657228292)) (node (lf 97318524526761) (lf 138546787516468) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154915823812) (lf 1022418281623388198) (lf 134154915823812) (lf 134154915823812)) (node (lf 2056411) (lf 7969822190140798730272) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 136347495727109) (lf 14027202705) (lf 14027202705)) (node (lf 68723570860077) (lf 927843784531230778) (lf 68723570860077) (lf 68723570860077)) (node (lf 122060287901856) (lf 1022439175700070488) (lf 122060287901856) (lf 122060287901856)) (node (lf 3211559) (lf 8191291208715307974694) (lf 3211559) (lf 3211559))) (node (node (lf 55528894341157) (lf 918828889500385324) (lf 55528894341157) (lf 55528894341157)) (node (lf 112163609419970) (lf 1035941170838798414) (lf 112163609419970) (lf 112163609419970)) (node (lf 109412288176133264657432618) (lf 6789095451536813932558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3277145) (lf 7969885253729721565240) (lf 3277145) (lf 3277145))) (node (node (lf 12550758539) (lf 1144009971320258606) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082829) (lf 1022420478901846028) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 6789122479731647971354) (lf 679987) (lf 679987)) (node (lf 3441023) (lf 140751447752784) (lf 3441023) (lf 3441023)))) (node (node (node (lf 10403045515) (lf 102260353220613) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 112155958018102) (lf 33538930286629) (lf 33538930286629)) (node (lf 2040025) (lf 1044959919931719728) (lf 2040025) (lf 2040025)) (node (lf 14093884496544902529086) (lf 8560145022098342395936) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6107127819) (lf 139646433361925) (lf 6107127819) (lf 6107127819)) (node (lf 516151) (lf 9371927876426256826426) (lf 516151) (lf 516151)) (node (lf 107598382910851810972958756) (lf 1152999579327774732) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391797) (lf 1153024870511509552) (lf 3391797) (lf 3391797))) (node (node (lf 10847144907794660253730) (lf 981879284283686956) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1035941177349128326) (lf 126450683117654) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194661) (lf 8191075022739054264334) (lf 7584194661) (lf 7584194661)) (node (lf 3391845) (lf 1153025970828460092) (lf 3391845) (lf 3391845))) (node (node (lf 97318390243469) (lf 136347495350324) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 1022420479036063758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389599349) (lf 1153018271965249562) (lf 8389599349) (lf 8389599349)) (lf 918828887084204037))) (node (node (node (lf 918828891648401546) (lf 113258758062158) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 66524279136297) (lf 7516897334) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956382669815962) (lf 882808887701962812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 8560262115688654241824) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270363) (lf 9371729710346070769708) (lf 270363) (lf 270363)) (node (lf 139650796044462) (lf 1035940071327055948) (lf 139650796044462) (lf 139650796044462)) (node (lf 66527500755045) (lf 7231862344203410636812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 8560181059691454447664) (lf 3408193) (lf 3408193))) (node (node (lf 3825541157) (lf 1035923578652360750) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 119854284439642) (lf 14027399365) (lf 14027399365)) (node (lf 8523751535) (lf 7674674275065304383502) (lf 8523751535) (lf 8523751535)) (node (lf 3539307) (lf 1153030369009254462) (lf 3539307) (lf 3539307))) (node (node (lf 91277957943850287122169894) (lf 112157702848564) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 1022424877887946778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800631) (lf 1153030366593335322) (lf 8523800631) (lf 8523800631)) (lf 837765197262700590)))) (node (node (node (node (lf 303109) (lf 119852807651333) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 1135026961187029044) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 7231916398394055458848) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 3288604689) (lf 139647037456470) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 139646433361974) (lf 105015911276699) (lf 105015911276699)) (node (lf 139652943790286) (lf 1022435875957178438) (lf 139652943790286) (lf 139652943790286)) (node (lf 3195149) (lf 8560081975002093977638) (lf 3195149) (lf 3195149))) (node (node (lf 1335331) (lf 7527109346167288709164) (lf 1335331) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 9372062994310682837068) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136355079848104) (lf 1153024868095590412) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457359) (lf 7305766438277950718008) (lf 3457359) (lf 3457359))) (node (node (lf 3020251147) (lf 9298086850338686091310) (lf 3020251147) (lf 3020251147)) (node (lf 1679437) (lf 9298276032309361573990) (lf 1679437) (lf 1679437)) (node (lf 111225344864161882050265136) (lf 8191291195521168441358) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3187075) (lf 8191327255104513048646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384593) (lf 119852807667717) (lf 1384593) (lf 1384593)) (node (lf 97318457409680) (lf 1144052852273938484) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401671) (lf 1022431475763118118) (lf 5973401671) (lf 5973401671)) (node (lf 14020088513050675347516) (lf 1153022670414479392) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 712729) (lf 139646433263621) (lf 712729) (lf 712729)) (node (lf 68723570810925) (lf 9371873833230728282170) (lf 68723570810925) (lf 68723570810925)) (node (lf 1859683) (lf 127558583386204) (lf 1859683) (lf 1859683)) (node (lf 3375405) (lf 1153049059096592422) (lf 3375405) (lf 3375405))) (node (node (lf 95119098552483) (lf 927836088755142700) (lf 95119098552483) (lf 95119098552483)) (node (lf 47834057990211) (lf 1035941171509903438) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941707) (lf 693632414114856974) (lf 1941707) (lf 1941707)) (node (lf 3391835) (lf 8191291218610912624696) (lf 3391835) (lf 3391835))) (node (node (lf 26941055082509) (lf 1135002771931398190) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1022435872064864268) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 7305631313796454940698) (lf 2007251) (lf 2007251)) (node (lf 9060122629) (lf 999917870841036888) (lf 9060122629) (lf 9060122629)))) (node (node (node (lf 13624369291) (lf 1116994971229945914) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950764785700) (lf 1117004865827602486) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52233044189211) (lf 846777891659677752) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358953199) (lf 882793494069411872) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14698373275) (lf 1144050653854679160) (lf 14698373275) (lf 14698373275)) (node (lf 1040447) (lf 1144016568390025274) (lf 1040447) (lf 1040447)) (node (lf 108203214782563847118798918) (lf 6125039685380314759180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408183) (lf 7969849220534656024624) (lf 3408183) (lf 3408183))) (node (node (lf 127005338427555) (lf 1144008871808630828) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 139646433263702) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 7010510423617259749390) (lf 8389501029) (lf 8389501029)) (node (lf 3539301) (lf 8191246184813662093372) (lf 3539301) (lf 3539301))) (node (node (lf 130303739076749) (lf 927843783054671924) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 891790799799894030) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 828747000005984282) (lf 8389566517) (lf 8389566517)) (lf 94567060389932))) (node (node (node (lf 5301985295) (lf 1035941173053407310) (lf 5301985295) (lf 5301985295)) (node (lf 8120639541) (lf 119853479051318) (lf 8120639541) (lf 8120639541)) (node (lf 191323345494092) (lf 1022431477239513148) (lf 191323345494092) (lf 191323345494092)) (node (lf 17249067257) (lf 140748226527264) (lf 17249067257) (lf 17249067257))) (node (node (lf 270351) (lf 94563771777068) (lf 270351) (lf 270351)) (node (lf 4228358201) (lf 1144026463994560588) (lf 4228358201) (lf 4228358201)) (node (lf 66527500755017) (lf 7010555458514021908492) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490115) (lf 8560226095687728234544) (lf 3490115) (lf 3490115))) (node (node (lf 7046897705) (lf 837765192095285294) (lf 7046897705) (lf 7046897705)) (node (lf 15638143177) (lf 9371981937213971415130) (lf 15638143177) (lf 15638143177)) (node (lf 7449927759) (lf 1153022669206519822) (lf 7449927759) (lf 7449927759)) (node (lf 3441009) (lf 1153040264614051902) (lf 3441009) (lf 3441009))) (node (node (lf 105015240155307) (lf 113256409186356) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781650092016033906830) (lf 1022439171539320858) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800375) (lf 8560289133987883630618) (lf 17114800375) (lf 17114800375)) (lf 95666572017710))))) (node (node (node (node (node (lf 548875) (lf 1135002771930857477) (lf 548875) (lf 548875)) (node (lf 131404458762415) (lf 1144027563506122804) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843418129) (lf 1022413883174158368) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164312) (lf 7010501426313609642016) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7600842263877932630150) (lf 1144027563506122757) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 2031801) (lf 126450683117622) (lf 2031801) (lf 2031801)) (node (lf 69825364451407) (lf 1044938474623098940) (lf 69825364451407) (lf 69825364451407)) (node (lf 3416479) (lf 8560081973902582349860) (lf 3416479) (lf 3416479))) (node (node (lf 516123) (lf 1135001672419278892) (lf 516123) (lf 516123)) (node (lf 4094107697) (lf 9298140910026889052236) (lf 4094107697) (lf 4094107697)) (node (lf 66527500738633) (lf 8191147079233580695564) (lf 66527500738633) (lf 66527500738633)) (node (lf 3293509) (lf 140749300269104) (lf 3293509) (lf 3293509))) (node (node (lf 11879653541) (lf 1035923578652377134) (lf 11879653541) (lf 11879653541)) (node (lf 6107521091) (lf 126451354222692) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 7305766415188206534670) (lf 17114718439) (lf 17114718439)) (node (lf 3391859) (lf 7969930296323065118788) (lf 3391859) (lf 3391859)))) (node (node (node (lf 204805) (lf 126452897726516) (lf 204805) (lf 204805)) (node (lf 7583703087) (lf 138546787418164) (lf 7583703087) (lf 7583703087)) (node (lf 1728707) (lf 846766896543399972) (lf 1728707) (lf 1728707)) (node (lf 9445854496202495295672) (lf 8560081971703559094304) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11879456911) (lf 1135026961187028997) (lf 11879456911) (lf 11879456911)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14966988961) (lf 140752723689542) (lf 14966988961) (lf 14966988961)) (node (lf 3211535) (lf 1153022670817132582) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 9150422824656682041388) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 1117005965339312206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 892971) (lf 1153030365653811212) (lf 892971) (lf 892971)) (node (lf 3342673) (lf 8560145035292481929272) (lf 3342673) (lf 3342673))) (node (node (lf 11611234467) (lf 1116988373153267758) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 9372081032898448162936) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 1153040261392826382) (lf 958563) (lf 958563)) (node (lf 3441021) (lf 1153043563685855302) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1006739467) (lf 9060614198) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 102261292744758) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 846773493613166640) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975724) (lf 8560136014899087638560) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 466969) (lf 1117019160485757030) (lf 466969) (lf 466969)) (node (lf 138551150198956) (lf 1116994970223034426) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 140753059471464) (lf 1892579) (lf 1892579)) (node (lf 3359023) (lf 8191183127821809025072) (lf 3359023) (lf 3359023))) (node (node (lf 11544101029) (lf 94564711579692) (lf 11544101029) (lf 11544101029)) (node (lf 12027736550504854519879) (lf 9372081009808703979598) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1958059) (lf 6936696425724523053070) (lf 1958059) (lf 1958059)) (node (lf 3195229) (lf 999900278654992440) (lf 3195229) (lf 3195229))) (node (node (lf 90673421238059478307651596) (lf 112155286749236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062962225558880396) (lf 1022401787338113038) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 1153009475872096282) (lf 2023603) (lf 2023603)) (node (lf 783720902222528556) (lf 1153049062854688862) (lf 783720902222528556) (lf 783720902222528556)))) (node (node (node (lf 81000834017446539126980612) (lf 112155958018053) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407855654) (lf 113256409186358) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 1022431476971077688) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358756543) (lf 8560181050895361425440) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269901) (lf 7527055302971760164908) (lf 1269901) (lf 1269901)) (node (lf 69823216705583) (lf 9372080998813587701818) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076870068535266394310) (lf 7231844329804901122060) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391803) (lf 7305793455477668479024) (lf 3391803) (lf 3391803))) (node (node (lf 1035923583015338118) (lf 9298276000423524368428) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973352521) (lf 136347495825494) (lf 5973352521) (lf 5973352521)) (node (lf 7315497005) (lf 6936768483318561112078) (lf 7315497005) (lf 7315497005)) (node (lf 3506535) (lf 8191327249606954909756) (lf 3506535) (lf 3506535))) (node (node (lf 8707709974640019669132) (lf 1116994970222805044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 140752723230734) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023543) (lf 1153024869035114522) (lf 2023543) (lf 2023543)) (lf 1116987273641295877)))) (node (node (node (node (lf 1335431) (lf 9060139060) (lf 1335431) (lf 1335431)) (node (lf 131404458745999) (lf 7516897332) (lf 131404458745999) (lf 131404458745999)) (node (lf 12396716465226405969936) (lf 1022421579755667488) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303956299961) (lf 6789149504627947126816) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1140973581) (lf 126452897726550) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 139646433263670) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 1022439173955239998) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 7674674287159932289060) (lf 3178761) (lf 3178761))) (node (node (lf 778255) (lf 94563771793452) (lf 778255) (lf 778255)) (node (lf 1441185969646010416) (lf 1117004865827799116) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 136904835915977) (lf 7231952416195958210572) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293511) (lf 7010609525898806263864) (lf 3293511) (lf 3293511))) (node (node (lf 15637815465) (lf 1144009971319881774) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 138546787516516) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 1153029266276384782) (lf 17114718383) (lf 17114718383)) (node (lf 3539315) (lf 140750642446404) (lf 3539315) (lf 3539315)))) (node (node (node (lf 335889) (lf 138546787024901) (lf 335889) (lf 335889)) (node (lf 7583703081) (lf 1135033558256894004) (lf 7583703081) (lf 7583703081)) (node (lf 1777861) (lf 1044959919126413348) (lf 1777861) (lf 1777861)) (node (lf 1007675) (lf 7231952427191074488352) (lf 1007675) (lf 1007675))) (node (node (lf 14026940557) (lf 126452897726564) (lf 14026940557) (lf 14026940557)) (node (lf 8389107771) (lf 9298077849736501100602) (lf 8389107771) (lf 8389107771)) (node (lf 17248755873) (lf 1022439175163199568) (lf 17248755873) (lf 17248755873)) (node (lf 3195173) (lf 1153025969352065062) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 918828887755554860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512800755716) (lf 9150566958536455831630) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811083) (lf 1153049057351761932) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 8191237175415384080440) (lf 3178841) (lf 3178841))) (node (node (lf 12550791339) (lf 1035923578652753966) (lf 12550791339) (lf 12550791339)) (node (lf 100344827885064449117683724) (lf 1022407284762116108) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 974931) (lf 1153043559927758862) (lf 974931) (lf 974931)) (node (lf 3359103) (lf 1153040265822011472) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1812062219) (lf 139646432886789) (lf 1812062219) (lf 1812062219)) (node (lf 12483715234) (lf 1135009369000722486) (lf 12483715234) (lf 12483715234)) (node (lf 12691900403601495359512) (lf 1022431476434206768) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054703804) (lf 7674701306558673305632) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5973155865) (lf 1144040758250029158) (lf 5973155865) (lf 5973155865)) (node (lf 516155) (lf 981886980865081402) (lf 516155) (lf 516155)) (node (lf 57731139018789) (lf 6493893502061884063756) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522863) (lf 7674692308155511570480) (lf 3522863) (lf 3522863))) (node (node (lf 56628540137507) (lf 1135001672419557420) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486430125394151096454) (lf 1117012562409111638) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1663147) (lf 7674566188674247294990) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 1153049060304551992) (lf 3318163) (lf 3318163))) (node (node (lf 103915460059301) (lf 6711328820) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523106831) (lf 1022413881966198798) (lf 44535523106831) (lf 44535523106831)) (node (lf 1728691) (lf 7231916395095520575514) (lf 1728691) (lf 1728691)) (lf 94567060127788))) (node (node (node (lf 112711552835723) (lf 1135019265344110668) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825655849) (lf 119852807929910) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967331868826) (lf 140752723574840) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9445881521099734106334) (lf 8560226086891635212320) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1548449) (lf 8486285994806401679404) (lf 1548449) (lf 1548449)) (node (lf 8523341871) (lf 9298086866831360507980) (lf 8523341871) (lf 8523341871)) (node (lf 9076870067985174806694) (lf 8191075021639542636556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 8560172052492199690288) (lf 3522875) (lf 3522875))) (node (node (lf 3825541159) (lf 837765192095268910) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1144050653250650198) (lf 14027399367) (lf 14027399367)) (node (lf 138554371571884) (lf 1153018271159943182) (lf 138554371571884) (lf 138554371571884)) (node (lf 3359083) (lf 1153043563014766652) (lf 3359083) (lf 3359083))) (node (node (lf 34637904994343) (lf 112155958018100) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 1022418280818081818) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147447) (lf 1153025968546758682) (lf 8121147447) (lf 8121147447)) (lf 1144008872412823596)))) (node (node (node (node (lf 1597603) (lf 113258757996596) (lf 1597603) (lf 1597603)) (node (lf 8781505959783715651726) (lf 119853479051316) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 1022435873407041568) (lf 14027432137) (lf 14027432137)) (node (lf 141303956185273) (lf 1153012774809681952) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 2214731789) (lf 138546787303429) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 1144040757645852726) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587355) (lf 1022439174357893188) (lf 17114587355) (lf 17114587355)) (node (lf 3293449) (lf 882795693092667428) (lf 3293449) (lf 3293449))) (node (node (lf 270361) (lf 1116987273641377836) (lf 270361) (lf 270361)) (node (lf 1441184869865881632) (lf 1135019264605814860) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 128108541313192) (lf 8560117989505461846028) (lf 128108541313192) (lf 128108541313192)) (node (lf 3457357) (lf 8191201146618365050936) (lf 3457357) (lf 3457357))) (node (node (lf 3154485291) (lf 918829989012013102) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1144052852273938532) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 8560181040999756775438) (lf 62129454063665) (lf 62129454063665)) (node (lf 3424633) (lf 8191291226307494019142) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1187975) (lf 112159246352438) (lf 1187975) (lf 1187975)) (node (lf 97318524526737) (lf 139646433361972) (lf 97318524526737) (lf 97318524526737)) (node (lf 48934106587207) (lf 846767996055027750) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056379) (lf 828750298540867616) (lf 2056379) (lf 2056379))) (node (node (lf 7674638256168252850316) (lf 136348502524004) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094074925) (lf 927843785336537146) (lf 4094074925) (lf 4094074925)) (node (lf 140752388292768) (lf 1044959922616074328) (lf 140752388292768) (lf 140752388292768)) (node (lf 3227943) (lf 1153035864956862502) (lf 3227943) (lf 3227943))) (node (node (lf 88253503491431971867082756) (lf 9150503889449974857772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 113257214672974) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 7010456380421731205134) (lf 1958125) (lf 1958125)) (node (lf 3293529) (lf 8191246182614638837816) (lf 3293529) (lf 3293529))) (node (node (lf 1417261) (lf 1035923579323858990) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1022424876948422668) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 6936696432321592819738) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473791) (lf 8560289163674697580624) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11476787339) (lf 102263641784378) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 981896874993221686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885001) (lf 140749300326448) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902398014) (lf 1153025968949411872) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6107389979) (lf 139647037456496) (lf 6107389979) (lf 6107389979)) (node (lf 8523341879) (lf 102262098395194) (lf 8523341879) (lf 8523341879)) (node (lf 107598678076771388835266596) (lf 6493947545257412608012) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424565) (lf 7231979457584931782704) (lf 3424565) (lf 3424565))) (node (node (lf 10847144912192706764834) (lf 9150566939844758159404) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1646665) (lf 7517012054) (lf 1646665) (lf 1646665)) (node (lf 8389533805) (lf 8560009904213916385294) (lf 8389533805) (lf 8389533805)) (node (lf 3424613) (lf 882808887232200764) (lf 3424613) (lf 3424613))) (node (node (lf 103915728511117) (lf 138546787041332) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364581849158054887438) (lf 1022421578547707918) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121131109) (lf 6936804518712649908250) (lf 8121131109) (lf 8121131109)) (lf 918828891043889196))) (node (node (node (lf 1171471) (lf 981897977524863054) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 136347495612470) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 1022424880169648188) (lf 68725718605901) (lf 68725718605901)) (node (lf 9408965512754617893054) (lf 1153040262600785952) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2214813711) (lf 94561624293420) (lf 2214813711) (lf 2214813711)) (node (lf 17047216314) (lf 112157702930508) (lf 17047216314) (lf 17047216314)) (node (lf 66528037642343) (lf 1153011673955860492) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 1153030368069730352) (lf 3440961) (lf 3440961))) (node (node (lf 7046766629) (lf 95665028235310) (lf 7046766629) (lf 7046766629)) (node (lf 15638012101) (lf 1117012562409193562) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 828740402936217614) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 1153035866567475262) (lf 3285391) (lf 3285391))) (node (node (lf 91277957943850287122169870) (lf 1117004865827602484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781587041621250719886) (lf 1022425977399590938) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7986798679) (lf 8191291202118238208026) (lf 7986798679) (lf 7986798679)) (lf 918829990555516974)))) (node (node (node (node (lf 565253) (lf 119855827861556) (lf 565253) (lf 565253)) (node (lf 3288719405) (lf 1144034160575987764) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 140752723378208) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 7674638256163890004000) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5436088337) (lf 1035947770123173978) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150620029098) (lf 1135043453861691446) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967054545) (lf 124807858061382) (lf 14967054545) (lf 14967054545)) (node (lf 3244301) (lf 1153018272770555942) (lf 3244301) (lf 3244301))) (node (node (lf 2617548835) (lf 7600896322462261133356) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 981897974504931406) (lf 13356277955) (lf 13356277955)) (node (lf 909421) (lf 7231979437793722482700) (lf 909421) (lf 909421)) (node (lf 3490127) (lf 7674701319752812838968) (lf 3490127) (lf 3490127))) (node (node (lf 3959808043) (lf 9371873826633658515502) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921925) (lf 9372063008604333998182) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577312605488510795824) (lf 8560226076996030562318) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3219847) (lf 8560262136579375169606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646737) (lf 119855827861558) (lf 1646737) (lf 1646737)) (node (lf 97318457376912) (lf 918836583665713206) (lf 97318457376912) (lf 97318457376912)) (node (lf 6376054867) (lf 1022435873809694758) (lf 6376054867) (lf 6376054867)) (node (lf 14020088513050675216444) (lf 7010609512704666730528) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 712723) (lf 139647037456484) (lf 712723) (lf 712723)) (node (lf 12685107373) (lf 981886979388653626) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 17181728860) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 7010591507102250238000) (lf 3440941) (lf 3440941))) (node (node (lf 94569275629730) (lf 9150512896649229615148) (lf 94569275629730) (lf 94569275629730)) (node (lf 56630687948871) (lf 1135020364117442638) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 8191048001141289992206) (lf 1941675) (lf 1941675)) (node (lf 3440987) (lf 8560226100085774745656) (lf 3440987) (lf 3440987))) (node (node (lf 33538393350157) (lf 9298276001523035996206) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886822541) (lf 124803965747212) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7674566195271317061658) (lf 2007219) (lf 2007219)) (node (lf 102263641554949) (lf 1153043564893814872) (lf 102263641554949) (lf 102263641554949)))) (node (node (node (lf 7453250302387237781643) (lf 1135009369739460666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716799950966136868) (lf 1135019264605519926) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104576584825608357357961290) (lf 1022420481854636088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358953183) (lf 8191237162221244547104) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 119859250946186) (lf 1144052852273938437) (lf 119859250946186) (lf 119859250946186)) (node (lf 34638576148527) (lf 1135009369001164858) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 6493974566855176880140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424567) (lf 855780692398161968) (lf 3424567) (lf 3424567))) (node (node (lf 783718705347707014) (lf 9150620983040286703660) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047028807) (lf 126451354222678) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 7674593210272011567118) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 1153030368875036732) (lf 3359079) (lf 3359079))) (node (node (lf 6936768500368374268044) (lf 102260353220660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1022431474152505358) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 8191183115727181119514) (lf 7852564533) (lf 7852564533)) (lf 94564711235589))) (node (node (node (lf 9961593105863934074890) (lf 113258758275150) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639529) (lf 119854284357686) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 972880880249536572) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 8560289137286418513952) (lf 17249050873) (lf 17249050873))) (node (node (lf 516129) (lf 981879282806980652) (lf 516129) (lf 516129)) (node (lf 4228358177) (lf 981896875664425036) (lf 4228358177) (lf 4228358177)) (node (lf 66527500754985) (lf 7231916387398939181068) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 1153035865627951152) (lf 3178821) (lf 3178821))) (node (node (lf 11342766245) (lf 927837185984872494) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 1135026961187209306) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7010609502809062080526) (lf 7449927727) (lf 7449927727)) (node (lf 3457393) (lf 999903577189875774) (lf 3457393) (lf 3457393))) (node (node (lf 97318524510351) (lf 1035941170838618164) (lf 97318524510351) (lf 97318524510351)) (node (lf 1712209) (lf 1044959918455324698) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1153043560733065242) (lf 16712130791) (lf 16712130791)) (lf 981880385338818606))))) (node (node (node (node (node (lf 548899) (lf 1135002772669693998) (lf 548899) (lf 548899)) (node (lf 131403519221903) (lf 119852807929908) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540220488) (lf 1022418281220735008) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872496543863466164280) (lf 7231862355198526914592) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 927837190414786694) (lf 1144027564110495822) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16644513960) (lf 7517012022) (lf 16644513960) (lf 16644513960)) (node (lf 6376087631) (lf 1044959920737026108) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 1153018272636338212) (lf 3514795) (lf 3514795))) (node (node (lf 778267) (lf 1144008871808237612) (lf 778267) (lf 778267)) (node (lf 4094107681) (lf 9371927886321861476428) (lf 4094107681) (lf 4094107681)) (node (lf 66528037642313) (lf 1153018271025725452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 8560289146082511536176) (lf 3342661) (lf 3342661))) (node (node (lf 12416524453) (lf 95665028251694) (lf 12416524453) (lf 12416524453)) (node (lf 6107521035) (lf 1117019159478976612) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 7674701296663068655630) (lf 16040911055) (lf 16040911055)) (node (lf 3424627) (lf 8560226106682844512324) (lf 3424627) (lf 3424627)))) (node (node (node (lf 335877) (lf 7516618757) (lf 335877) (lf 335877)) (node (lf 3288703017) (lf 139646433263668) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 1022420480512458788) (lf 14698569923) (lf 14698569923)) (node (lf 1024123) (lf 1153018272367902752) (lf 1024123) (lf 1024123))) (node (node (lf 14026940559) (lf 1135026961925505114) (lf 14026940559) (lf 14026940559)) (node (lf 1548349) (lf 918836585276473402) (lf 1548349) (lf 1548349)) (node (lf 17248805025) (lf 1022435876628267088) (lf 17248805025) (lf 17248805025)) (node (lf 3211543) (lf 1153024869840420902) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 9297996777246626889772) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1135020364117229646) (lf 1613893) (lf 1613893)) (node (lf 909411) (lf 1153035863212032012) (lf 909411) (lf 909411)) (node (lf 3408215) (lf 1153025970560024632) (lf 3408215) (lf 3408215))) (node (node (lf 12550774955) (lf 1135002771931185198) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 1022395190134030348) (lf 51132727140365) (lf 51132727140365)) (node (lf 958547) (lf 999877188910809102) (lf 958547) (lf 958547)) (node (lf 3473789) (lf 1153049061244076102) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1812045835) (lf 136348502523958) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 1035930175722176566) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1022420481317765168) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345131196) (lf 1153024869437767712) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 729113) (lf 1135033558256893957) (lf 729113) (lf 729113)) (node (lf 1564735) (lf 1135009369000951866) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 140754334580840) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 8560118009296671146032) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 1035922479141011500) (lf 1368103) (lf 1368103)) (node (lf 127007083520195) (lf 119853479051350) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859787) (lf 7010483402019495477262) (lf 1859787) (lf 1859787)) (node (lf 3244381) (lf 140749837140024) (lf 3244381) (lf 3244381))) (node (node (lf 90673421238057828838834188) (lf 113254932594740) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1062963875027648652) (lf 1022405085873045518) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2056419) (lf 1153012774407028762) (lf 2056419) (lf 2056419)) (lf 94561490010117))) (node (node (node (lf 9887797121270128132100) (lf 112156897542149) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515577) (lf 113257214492726) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 1022435875017654328) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310388927) (lf 1153030366995988512) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1548443) (lf 7600842279266732589100) (lf 1548443) (lf 1548443)) (node (lf 8523341883) (lf 927853679196356684) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 7305631306099873546252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 7674728336952530599984) (lf 3440955) (lf 3440955))) (node (node (lf 1384489) (lf 9372062976718496792620) (lf 1384489) (lf 1384489)) (node (lf 7047094345) (lf 138546787516502) (lf 7047094345) (lf 7047094345)) (node (lf 16980484301) (lf 7010555459613533536270) (lf 16980484301) (lf 16980484301)) (node (lf 3539303) (lf 1153040264479834172) (lf 3539303) (lf 3539303))) (node (node (lf 8707709976289488437388) (lf 1135009369000722484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 1022405086678351898) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523817079) (lf 7969849208440028119066) (lf 8523817079) (lf 8523817079)) (lf 1116987274648551468)))) (node (node (node (node (lf 1597575) (lf 102258474123269) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 136347495612468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448525) (lf 1022424878290599968) (lf 14027448525) (lf 14027448525)) (node (lf 141303956283625) (lf 7231871362397781671968) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2214731791) (lf 7516897285) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665770) (lf 126451354222646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523604055) (lf 1044959920871243838) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8191183121224739258404) (lf 3211529) (lf 3211529))) (node (node (lf 778303) (lf 981879282806997036) (lf 778303) (lf 778303)) (node (lf 1441185969646010400) (lf 1144026463994675276) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 136904835915945) (lf 7674674273965792755724) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 7231970454783723536440) (lf 3342663) (lf 3342663))) (node (node (lf 15637881001) (lf 837765193974366254) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 139646433362020) (lf 13758980235) (lf 13758980235)) (node (lf 16040714415) (lf 7674737325460087685134) (lf 16040714415) (lf 16040714415)) (node (lf 3252619) (lf 1153049061109858372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 598033) (lf 138547525812276) (lf 598033) (lf 598033)) (node (lf 7583703057) (lf 1144040757645852724) (lf 7583703057) (lf 7583703057)) (node (lf 2007257) (lf 140752723410980) (lf 2007257) (lf 2007257)) (node (lf 2072827) (lf 7305739403486046912544) (lf 2072827) (lf 2072827))) (node (node (lf 11879587985) (lf 7517011973) (lf 11879587985) (lf 11879587985)) (node (lf 33539064504365) (lf 927843783591706682) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248690337) (lf 1044959922079203408) (lf 17248690337) (lf 17248690337)) (node (lf 3309861) (lf 8191246172719034187814) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 9298140911126400680014) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 5903651735997144842254) (lf 811051) (lf 811051)) (node (lf 3211609) (lf 8560172056890246201400) (lf 3211609) (lf 3211609))) (node (node (lf 11745452171) (lf 95665028628526) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1022413881831981068) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 1153049057485979662) (lf 974899) (lf 974899)) (node (lf 3383707) (lf 999913472794525776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9597722763) (lf 139647037456438) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 1144016568389681206) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248486395928) (lf 1022435874480783408) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 2089087) (lf 7969849211738563002400) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 138546787516421) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9150566947541339553850) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 7674485122781442850828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309873) (lf 8191201142220318539824) (lf 3309873) (lf 3309873))) (node (node (lf 56628540203047) (lf 1144008871808516140) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1135026961187029078) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9224444023323630321834) (lf 7969714093854136991758) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3514795) (lf 7674701321951836094524) (lf 3514795) (lf 3514795))) (node (node (lf 95119232770189) (lf 126450682740788) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784527) (lf 1022418280012775438) (lf 52232238784527) (lf 52232238784527)) (node (lf 9224480056518695862450) (lf 7674638252865355120666) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 837764092583575557))) (node (node (node (lf 11611021453) (lf 1144026463994478597) (lf 11611021453) (lf 11611021453)) (node (lf 3825655833) (lf 6711590966) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331803290) (lf 855787289937690684) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 9445881521099734106302) (lf 1153035864554209312) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1548429) (lf 9150368781461153497132) (lf 1548429) (lf 1548429)) (node (lf 140200551866543) (lf 981896874993303628) (lf 140200551866543) (lf 140200551866543)) (node (lf 1908841) (lf 8560009903114404757516) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 1153029268558086192) (lf 3350935) (lf 3350935))) (node (node (lf 7046766631) (lf 927837185984856110) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1144052852273938518) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 7010591488410552565774) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 1153049060572987452) (lf 3391851) (lf 3391851))) (node (node (lf 26941189316623) (lf 981896874993221684) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491791) (lf 846761398985261082) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523800679) (lf 8191237158922709663770) (lf 8523800679) (lf 8523800679)) (lf 95666571739182)))) (node (node (node (node (lf 106663500660870) (lf 5771788293) (lf 106663500660870) (lf 106663500660870)) (node (lf 8781505959783715618958) (lf 119854284357684) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 124805307924512) (lf 14027432081) (lf 14027432081)) (node (lf 141303956054201) (lf 6789194540624220913696) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473613) (lf 138547525812310) (lf 3288473613) (lf 3288473613)) (node (lf 105016045559987) (lf 136347495825462) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114587343) (lf 1044959921273897028) (lf 17114587343) (lf 17114587343)) (node (lf 3326217) (lf 1153029267752779812) (lf 3326217) (lf 3326217))) (node (node (lf 270353) (lf 1135001672419295276) (lf 270353) (lf 270353)) (node (lf 1597507) (lf 1144026463994773580) (lf 1597507) (lf 1597507)) (node (lf 1117020816129196200) (lf 1153022669072302092) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3490125) (lf 8560136028093227171896) (lf 3490125) (lf 3490125))) (node (node (lf 3020251171) (lf 9298077843139431333934) (lf 3020251171) (lf 3020251171)) (node (lf 14698504387) (lf 1135033558256975974) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510992464) (lf 1153030365788028942) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384583) (lf 113258757996598) (lf 1384583) (lf 1384583)) (node (lf 797232803100295312) (lf 1135043453861691444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973401683) (lf 1022420480646676518) (lf 5973401683) (lf 5973401683)) (node (lf 2072701) (lf 8191183119025716002848) (lf 2072701) (lf 2072701))) (node (node (lf 221203) (lf 138546787418117) (lf 221203) (lf 221203)) (node (lf 8389107765) (lf 9150512904345811009594) (lf 8389107765) (lf 8389107765)) (node (lf 140752388227232) (lf 140752723837016) (lf 140752388227232) (lf 140752388227232)) (node (lf 3309863) (lf 1153040263003439142) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 9298077842039919706156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 47834058006599) (lf 1117005965339426894) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941731) (lf 7231817309306648477710) (lf 1941731) (lf 1941731)) (node (lf 3342681) (lf 1153030368606601272) (lf 3342681) (lf 3342681))) (node (node (lf 33538124898317) (lf 9150620984139798331438) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323589) (lf 1022425976460066828) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 7010483408616565243930) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 1153043564356943952) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13624270987) (lf 102262098051077) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 112156897542198) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1794139) (lf 140752723509296) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 7305793446681575456800) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12550627467) (lf 1135043453861691397) (lf 12550627467) (lf 12550627467)) (node (lf 516143) (lf 1116994970223149114) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 6789095450437302304780) (lf 1892455) (lf 1892455)) (node (lf 3473717) (lf 7305766433879904206896) (lf 3473717) (lf 3473717))) (node (node (lf 10847144912193109426215) (lf 9298140892434703007788) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 4899528773) (lf 136347495727190) (lf 4899528773) (lf 4899528773)) (node (lf 7584194637) (lf 1153009475066789902) (lf 7584194637) (lf 7584194637)) (node (lf 3457381) (lf 1153029269363392572) (lf 3457381) (lf 3457381))) (node (node (lf 130304812916909) (lf 139646432886836) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465358) (lf 1022424877082640398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 7010591495007622332442) (lf 8121131061) (lf 8121131061)) (lf 927836086473162757))) (node (node (node (lf 5301739535) (lf 113256409186309) (lf 5301739535) (lf 5301739535)) (node (lf 3825639465) (lf 138546787303478) (lf 3825639465) (lf 3825639465)) (node (lf 191321265094732) (lf 891816086956720188) (lf 191321265094732) (lf 191321265094732)) (node (lf 141304359002361) (lf 999887084515459104) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 4228128795) (lf 837764092583641132) (lf 4228128795) (lf 4228128795)) (node (lf 139650796044462) (lf 1117004865827684428) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454243913) (lf 6789194529629104635916) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522881) (lf 936845485690978352) (lf 3522881) (lf 3522881))) (node (node (lf 3825606697) (lf 1135002771930906670) (lf 3825606697) (lf 3825606697)) (node (lf 14564335817) (lf 1135026961187111002) (lf 14564335817) (lf 14564335817)) (node (lf 7584210991) (lf 8191183109130111352846) (lf 7584210991) (lf 7584210991)) (node (lf 3375473) (lf 8191327250706466537534) (lf 3375473) (lf 3375473))) (node (node (lf 91277957943850287122137102) (lf 1135019264605519924) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781650092566125297806) (lf 1022431474957811738) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7986798647) (lf 1153035864151556122) (lf 7986798647) (lf 7986798647)) (lf 927837185984806917)))) (node (node (node (node (lf 1171591) (lf 6711312389) (lf 1171591) (lf 1171591)) (node (lf 62125695688749) (lf 126450683117620) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107586627) (lf 1022408385884373028) (lf 6107586627) (lf 6107586627)) (node (lf 9445854497302812229816) (lf 7969786161343779700768) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5436219409) (lf 119854284357637) (lf 5436219409) (lf 5436219409)) (node (lf 9224227824150620029082) (lf 1144050653250650166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248805081) (lf 1022439174492110918) (lf 17248805081) (lf 17248805081)) (node (lf 3260685) (lf 6936804525309719674918) (lf 3260685) (lf 3260685))) (node (node (lf 3422855203) (lf 837764094462738476) (lf 3422855203) (lf 3422855203)) (node (lf 13624713411) (lf 113256409251918) (lf 13624713411) (lf 13624713411)) (node (lf 893027) (lf 7969849200743446724620) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 7969849224932702535736) (lf 3211601) (lf 3211601))) (node (node (lf 3959775267) (lf 981880382318886958) (lf 3959775267) (lf 3959775267)) (node (lf 44535388921869) (lf 9372081023002843512934) (lf 44535388921869) (lf 44535388921869)) (node (lf 13577312605488242360368) (lf 1153035863346249742) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3375485) (lf 1153040265150922822) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1646761) (lf 6711328773) (lf 1646761) (lf 1646761)) (node (lf 97318323159184) (lf 927843783054671926) (lf 97318323159184) (lf 97318323159184)) (node (lf 6376054855) (lf 1044959919260631078) (lf 6376054855) (lf 6376054855)) (node (lf 14020088513050138345532) (lf 7231970441589584003104) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 712759) (lf 126451354222597) (lf 712759) (lf 712759)) (node (lf 139100906021037) (lf 102261292974138) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 1044959923018727518) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 7231952435987167510576) (lf 3457325) (lf 3457325))) (node (node (lf 94569275629730) (lf 9298086849239174463532) (lf 94569275629730) (lf 94569275629730)) (node (lf 12027664488512367419458) (lf 1144027563506401358) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1958115) (lf 1153006176531857422) (lf 1958115) (lf 1958115)) (node (lf 3473755) (lf 1153035866164822072) (lf 3473755) (lf 3473755))) (node (node (lf 33538124849165) (lf 9372062977818008420398) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 1022439170599796748) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2056439) (lf 7969714100451206758426) (lf 2056439) (lf 2056439)) (node (lf 112159246352389) (lf 1153049062452035672) (lf 112159246352389) (lf 112159246352389)))) (node (node (node (lf 1155085) (lf 1144016568389681157) (lf 1155085) (lf 1155085)) (node (lf 4228325431) (lf 1144026463994478646) (lf 4228325431) (lf 4228325431)) (node (lf 104576584825608357357961242) (lf 846777893270290488) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358953151) (lf 8560172043696106668064) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1319067) (lf 1144052852877934716) (lf 1319067) (lf 1319067)) (node (lf 4228341815) (lf 1144016568390123578) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 6789122472035066576908) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473719) (lf 8191210149419573297200) (lf 3473719) (lf 3473719))) (node (node (lf 8486285992611741450374) (lf 9371981911925203976236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416069) (lf 1117019159478976598) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 8191102044336818536462) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 8191291220809935880252) (lf 3408231) (lf 3408231))) (node (node (lf 8707709976289488486564) (lf 981886979388424244) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1022435872199081998) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980582645) (lf 8560117997202043240474) (lf 16980582645) (lf 16980582645)) (lf 1035922479140667397))) (node (node (node (lf 113811198697611) (lf 1117005966346223694) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 1117012562409111606) (lf 8120639513) (lf 8120639513)) (node (lf 52232909938767) (lf 103360737542204) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885304) (lf 1153043561135718432) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 778273) (lf 94564711301164) (lf 778273) (lf 778273)) (node (lf 4228325425) (lf 8486484170782192386124) (lf 4228325425) (lf 4228325425)) (node (lf 66528037642341) (lf 7674638245168773726220) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 8191327243009885143088) (lf 3195205) (lf 3195205))) (node (node (lf 11879653543) (lf 95663283421230) (lf 11879653543) (lf 11879653543)) (node (lf 5302231115) (lf 1144034160576168026) (lf 5302231115) (lf 5302231115)) (node (lf 8523735119) (lf 8191201123528620867598) (lf 8523735119) (lf 8523735119)) (node (lf 3482023) (lf 1153043563148984382) (lf 3482023) (lf 3482023))) (node (node (lf 105015240155303) (lf 113257214492724) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434573) (lf 140752723329050) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114783975) (lf 1153049058291286042) (lf 17114783975) (lf 17114783975)) (lf 95666572132398))))))
set_option maxRecDepth 524288 in
private def p29063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1289bc169187d448e8918032a26b07f410182a4a26700cc8918068a263405c378512f88a6186a3b0c7610f2e1c62896c77f0ead44ae318863504060bda894c57909b51a463c786910065442e205910b0065449e3aa87970f4944960ff815e8f0b1e8c3c285b4a2471a6c3475121869e0fea88ac2cf2229447e42e82e110954476122824713a91b763cb86dca23717743c3c7970f0e16d2369c7a30da51cc63c787308d471e6c35151198bde15e41fb83f508fa0cd432c907709b5445e87786e8a22b0b2c4e051138e3e1a6e3ce869aa22302bc020510f856e0ab44f0510d889e1a4e01986930e65442e348878f0e4144267eb830c9fa318bc7e8510185264404232510786460d2a882c6330b160e4c33a85c308d5440e191831d08653f9615e8fe4a10f18c42c69086a2031bb437c8742a1ff18c42ff85850cdd43f631682e12131414e3199052a1f706640cf8134a1f318bc82950bda17a19ba394c7970e5143de211846a8e3b1d3c38e50f581660102879c6f90dd943c636f90ef8efe1d8a82bc62d05c2415a876c21d03e943ae3d686e30ca718a432985af051d424e1fe9092a1d3108c29d853908d5439e80b879ea1cb18b41649056a04318b416680d521c60a442989020a1c70b347ed505b897e416a870c5ef0af2194286fc0a5010543762a385c908e1436e19e84daa1b316f412590d7886643561978016a1a713c42cc50d185823f3e31a8fcea19f062c14550cd8c6e193c33f50cb87120efa864c37500813f2e1c68fcaa18f18d47e482a31f9a092c840500d8c6a192432585bd2019431634980329f9318d42a681b103663f22861c1890a31430616d8f7ea17f18d417786728d171a2c35d50bd8b8a0a7285dc5730ca142e63b88532a16f0cf47d250b58c4e17c432a507f8c6a1734125907f08e51e8631a87a108d942ce31a80db08de11b42a687a18b9a0a92342c6850f4142c61ff859ca0d718ac1c0856120d542be0d6854ea15b18d40d682ef0b1a19d42e282a4a15718d40d682ef0b1a0a742e28674a14b15ac85250a98c6e19fa853c1a7057a429603881e28e731ebc39c46578c52195a851c2c10c6a42862f18648a13f15fc32b50058c6a401284ec31121371e843d186f2a13317cc32a5097884a005a11dd04d0d8908e611d803b0471425606d863508dd424e10d859ca1230e541c88016a11f18a431c908d8d9a422e31485ef0af2194a26fc4bf09bd42261c4906ca10f0bbc337476d898a13240af47418d161db429946878d0e1d02800c56108ea121431490850c721e7c34587390f5a4002842c485070615fc31485a30b4e1944809845ca1071e8c39d5081873241fe1cb8016a0fb0e3c1c58016a027404c39d507b8ab21eb4345877720f308ac2cc5077a0be1eca83ac4c70992005a839c5f10916194238ac77f0e2941c63d087a30ef141be7ea8776a0bb156482e85990d8a1ebc3bb506d8ad640e2326c63505821932835c7b10d0a1cec3d6868b0f3e11d431c85a708b941a62b990678c52194a832c22b0b39418e0d68214a0c301c40f046cda09a1eb2344c6890d991b2626e86c920bf1e5c3b0505d832a087c0f9476f8ede14ca82dc33d09bd416603881e4a0af091c14749d393a602fc5075055833a091c14a4a3189e228c2328c6290ca1414e2f186449b9738640798dcaa0a3067411281f2a09f1ce4826c7af0f3d1b2e3bf86caa0971b2c3bf87b4a09300840ae85892051411e01986e10d271dd43495045863a0d32821c17d02460502712d0431c2e05ec712504382ee05e471c44e3898a138c2a75041824604fa81fc02306420e241a5503da072153c31980dc9ccb40f472f835f1cd9395e72b8e6506ae397a72bc35d06c6395a1f4c3e906420d2a81ec36706c6396281dc36b06da0efa81cc635034e153a818c1a3206140de0108181008140d6178858d05e911a6234854ea067068c2b5838d0a9d40c62c48212a05f008c1b88040a05b3a042ca8e6ea057131431885ff0b9d18561bc86150a311ab63ce86aca05305f4010812302c1409e010817f02c51c263cd8708a04b12d425881192047105402050218b66118a80fc379008140763cf868b0dc61e0c147852f0b69147e28f85250b6a0a3c80dc7870f2e1b9a80cc45309693fde211863309263fda80bc7af0dc5405631482470be60a547fa8652a0271a143d84fc79f8e11ca808c62905ca16040ce86571fea0a4a7f6c4bd0bba157c7f6500f84d20c3a806c53d0539402e2b490098c5e1932803c62f05861932802c29f054216f429e864ca00718cc1c68470a00318a42bf83830ca216b422e4fff8f720c447fec6890ded3fee06a82949ff318fc292828e9fef0e4c2354ff18bb6158c15d863a8dcb18a47f8868b0f3e3fa437286850f62195432b85a30a3a18ea7f4c2910b523fa27fac7b11fe71e8c3724ff18c521b8c3d682910b5e19527f7c245051d3fb609984d49fd709ec1874fe98526149431d4fe78c521ce439d868b0d0a1e7c3d886390a3a19427f2c1a705413f8e3148581032a194c29987b10edf1e8c3b74fe18ba6158431d4fdf8bd63f762eb827b0c113f6e31580d505253f6610e858105b20c343298fd78de23f563d787ac9fa7158c15c863e9fa3178c3264fcf81b63f3623885cd05453f2e21184709f9311c47e3c427002d144e0ce819911dd1446288803f0a25) (ReplayFast.packedGroup 6 0x1a5c019468f8d2a00ca346c68f00651a0e346803280131a0c00446ed8dda1be43dc8658a20f122417380d5052216cc31482930a6216bc29586590e771ec43d1873b08c9427e314909e851f18b414742958c5a0a52148c62d052118e631386388c83189c320463f8c4e18fa7f0c6271fc11966314865888c318ac23044658c56119222ec62b08b9118e315846289a312f426844d3897a134a26ac4bd09a9441600f916aa1bf007c86f50a78ad6429a87bc023220d3f9631a8fe4a1bb126488250bf8b1a42fa824c17d2091428631790a0a08b008c82250738afe41ca1f4c02307d141060be90408c2b063c30a415d804205720afc02102bd0586010816082cb00840b2434f80460d3a1a9c02306a50d36011834c8697008c1a5435180460d42338c6310ce119be318866e8ce718c4339466d8c6219b233ac6310ce9058e010816288df18cc237446d8c6611b2152c635054911ce319847288d718cc23544718c6611c27f8c63321ed19263178648825b13240964325898e0c92042c01f0109022600f808889db13142764087803e021a040c01f0101020e00f808289d7131427544e9898a13a2273c4c509cd139626284e4853b18d414e429f8c6a0a7a150c63505410a8e31a82a29f97189c7f8464b8c5e192a323c62f0c8d1916317864499eb007c8b74cc78c4e45a24b0c62722c51db63198fca8ec718cc86e459380421db20a4ca990b2605243b184ef21d646223b1c14912c21d8c8cc853b0a6a1dc23b1c03b0ec6146478549618a7214d42fd90eb0cda125c8cc87ad807614523b8c49722f245fc1f84763807625820a4ca8f14e605240f5d18f232905264c38a9b05da464454785f5130e15f43138a9b198e1ed43bf8763097e136c1769171029214ec29a90db14ce44643b887ad0f5e1e7c3a8855103d614cc8859192837306f40dc8cf4a327189c040804f150e17642678639064e0e841e08a588b272a3c5398a990b26464c0f6918f130e2a6c176919f2321464e5478a730bea261c2be84bf152e174c0f68a9b05da422c3d687b50f5e1dfc3c88763231246724becff714f907b64c38a73151e162c1a88a672332123419e803b1dea3e940b1866b1d6207b47b94593951e261c54c91930b2625f454d82ed232229cc8cfc98715360bb425f85f521161ed43bf876322e215f40f5919f150d442e045898715360bb442182f91eea02ec885519fa1161ed43bf87710f5a1ebc3a884bf0c4e156c2ec84cf211e14cc19383a106fa0efc52c497d8c6217ec3368497130e29cc547835114ce01ec19e8d97194a25f40444cc785da123c8b04593a3262a3c539898715322a5c2c985d300761444663519d8c0a10ec26d4cc78bea15f425f8cc7198a3c2c6618daf03de3aec26e81650eba00543d7834f0f223e9c8cdc43b0c0946664c38a73151e0d44533808700f6465e19e8d968d031a040045195a30e2a5a8c9d18f2311464617c8ee2a31f13bc8c6c4530c4543ae2fd90eaa313462c54b517f8102004c1a749bd8136027c71845938a3226f42c9804122fe461478581632312462a8bfd18512c245fc8c5ca8f230f13cc543517f82c6461c8bf814f017e2d728c3c2711d4925864b09185952e02fc5b2496182c614644b089871e9a3aec0f78daf014646061858e80a2170d6488549618a3225828bfc0bf1345164e2c9816322fe262454882251e1613c4544517fa2fe461c8c0517fa30a461c1308f4c998702044bec05500ae153a2c9c1632316164c78584f509fe2a122c9d18b0b2613d44be45938b2625f611289848b2708942f48fb90b26330c2e9897f22fe110c30287990f221dfc3d787630f5a436c26d897d087e3f1485d8497131945fe4bf917f1f7e042c086843b1f023f147d38351092e0be28c5c961230f461c8c4ce9d04c23b228c3d1850b2a098479f51859d76165475a51839b5e03d46ff49bd8a3226f28c0ce9b04c23b1a8bfcfbf1b5e10e421d8fc51f4e0fb41a849bd937a45ec8bf8f0b1d9213d41388a92a2f72dac05f8a9c937b26f48bd917f953245f605f8b66a2f708944dc898b09ea25861388f4c91e32584112822b11e125864dd821d12c126f64de8225174145e61fc83f706420d3a8bbc34f098e0c8c2e751758a92151c02e9074a2e7391c78c830b1da545c62bc84dca2df029c1ee916aa053068c05380ad042640a40f0516d8b72170430d516b80ae020a8b4c62b0c5a2b428b3c491091e2c9a8b2c55f0266070a8b1c62b0c522e0a8b0c57d0bde1962890c013072a4482312c1a7057a03840f146238c4616dc312515f88aa01028aec5e10846173a8adc037001a05028acce4b1a8e0f3472651579a92040c6dc51559b82040c6a8504d897e15f42fb814f09b91b8e313904c8d171a2c37151538bb2156c31dc6270c7545462fd9086a29f0b6c84646bf8efe1afa7ebcfd7061d45361348f269d43053c750514b833a439231ec6270c793fbe0ce8feea1d7178430e445f883a120422f504d8c764134875471b8efe1c6a8a4c4810ca1451e3d58ffd06194236313908d0c7545060999140a28b091412a5143849a173a8a0c55f097a177415a824304d2134489fc2550eaf1d5c3bf86d6a27b066415590e4a277068c0f05139848609a413246f78dee16d437c878ca2471b2c374501b86ca448a364d01b0b6907de2be85f7029e1b240fb46c58f5e)) (q (ReplayFast.packedGroup 6 0x40468088fc49ef7150c235472988763dea0f5c2c105e102f654780bd03d61ca454d8a73091e42dc8b0897d21c210748bc843b08a63ef2394c58d231e19b453985c322c2120c2468a7d226a299a0f5ca8f097e11f43948495092629cc54d8a670af243843da90ef03d63f4a394c47d151e29f43948a9b0af243843da87b321de1d54539916922032a5c5478a870baa13cc880516988fa43843d8908322d2465e54c85df22ff45fc06a8a49058219228bfc41d08ca0e048928a58a2d31ed489684530c4613bc2f0861f0b8610cc1938a870bb245a2394ca7d08fa02f454784bf092e299c1a88a7322fe15ec19e83830bea107454b8f37232e3dcc1778a4901aa119439f873d21de1ca47e986030881465e085810505fe365c6f98ef5232b014c86f519380a6020a8c8c40f07120fc28c7c58d231317ec33651798bea1ed43d990ef0e5245e43c5517f94e6299c19e857b0bea11f453e849b083a0e0c8a88a4901aa119439f873d21de1ca426d9179888213bc2218622a2e30e34235516f87263fc285bca67151e29cc1a890b6a2d7163433951698ab6133a8b1c5610c710f662b390f8817b02f41768a6707b244ce0a48a9a87b311f486d85c314e6120c89a8a7c85db123453940bd817a261c54783d92266103c52c82ed22c32a5c5478a870a2213cc7e2515d8ba61e5e2b084752242413c31c42ed8afa12fc24b8493153629f431482ed0f2e1ed48358a99070243e42a885690ee606544895135872611aa899c0bd130e2a3c533807b217229cc1a89196a173029c04350598e361cfa7f1c5670c950f6605e83fd130e2a3c25f90b915360bb42f7879707b2299c82c840f14b2124c53e906b07022a1c54c855d21f23f8c894c569122544962b38644a243107423a9119870211721ecc2ed0f2e1ed438d857d00f60f6419e8a72a17302f44c38a8f0bf642e4533910b8b16125c33650b994e617d41fe857d00f60cf41ec871920be42e426d50bd81fa355a5edc18502891dc60c6851487e70e0c22e4149891212440a4439da0da244a05ec0bd0ee20fcc54c839d17b643ec8c490bc873b02f43b883f315322a3c53989870afa2a6c31482ed0f2e1ed43d990ef0eaa446454b839d0c8a174488551198bbe19142b482388ee329cc422847d091e12342418a9b14ce29f42c59179072602943b843f3817a0fcc87d8a97151e44648c390bd94e62a3c7e29121067a42f2890cfa7092e0d4288cc5d3151e29cc4c3857d15360bb43cb87b50f6643bc3aa910ba30e44062fa919b09b543ee0c68518a1db123c2468a9b14ce43ae2fd90db8b1619b285ec49714cd42e627790eaa0bb1ca42204ca3814a021a1f9c0bd108a0fcc020818d23190fce057845309710e862a183f2817b29cc05e81ed891a120c0a4c97d14cd02f64228149017a2f6c54b8a8f130e15f40f685510ace15a42888a8714b2244c27981950742125c7e243a194e62a3c25f835114ce0cf47e9837f19460e820f6c845029202f45ed8a97151e461c0f64eb79d6e13647cf50119e96180c7de4fb1863a0d3a0f6c84502922a3c4c3857d03da299c03d8fb083db21140a480bd03da2f6c31784971f8a45e466085190076330a0f6c84503d93ec65478a73067a12fc7e987650e3a0f6c1c1905314f92f6e2ef85fb0c3a13bc5398a8f130e15f425f90f90a6a15442b385690cda145452c89130076065424b835114ce021c19e807b1fa60dfc5ed83a18ede1d7a05ec84502922a3c5398987153618a424782ed0f2e1ed405e90f9073b2a5c8968a8f0afa12fc2a885670ad214445438a59122617542798195099e1dcc1d0839d1f6102f682e898715360bb4539848f151e21140a485f5097e177c322853b0aa2159c2b48a5912263f8c1c0837f14fa299c05e84ef0c3a170c3248471054e033c80890558582292205ec19505da123c3cb87b50d9615f425f905500ea43b205dc0bb017a42663408682a0bb21140a4853521f1416617c8f7ea0ab18a488c5029803244ca80ac62d22013fe63138ff89987007c6614ffb846a40a27f7c00b22413f1e10f905c8a4318cc7e3451f8a42147a7f4c6271fd13f663148fd883ef12fc0fb4fd38bea436a7e6c63121791ebe31a8fcc8f4718b47fd479d85c240523cdc4bf22e11e5e31491608f2b18cc8ae478f8c6a44d23c6c62d1fdd1e2e25f91288f13008489247838316444222fc62908bd1dfe00d90fa8efb189c7e947758ad641623aec2dd20a91d4e3149098852718b414944cf897a133a26dc4bf09b504de00d81368273006c09c4135803604d2194c01d06510cae00e832a80cb006403240678032019a030c01900c1018e00c806280d30064034432d803a0cb232ac6290ca9137625f84dc8e9f1e8c3a946958f5e1a52391c7af0eb91c0e3ba87028d3f1dd434f470b8eea1c8a004c78f00111c063c787008d6b1e3c35a46f98f1e1c2a36cc6f90db11b0e37c86c28d531be4354431b8e9e0c6a395c74f0e551c5e3a787168ee71dfc85c476b8efe1df23aac7970f291b563cb86d48e971e5c3aa46ef8dde1d2a383c6ef0e0d1cde37787368e4b1bbc392470f8dde1c3a3a6c74d0ed51b3e3a686ce8d6f1d3435b46af8e9a1aba3a2c79d0e891bfe3ce86fe8d031e6c34046b18f361ac22dac78d0b691bee3c585b48d2f1e242da46958f0616d2299c7730a650c6e37d831a8067) (ReplayFast.packedGroup 6 0x9443c18a9b230e2a5c2f385d3204a299c8e28a72a04b02ec1288783153621142bf90010ca229643da87b10e361a148e4811905b647047bf891305ea0be485382330082114481251c9870639fc25b83fd01f60f5a8c3c0bb04a217f48c3884508a6186c25a84b10a1e02c402050e9a1d219128e3c38d1fe11e0e2ff85850cd9094623e82510f06125c2498a9b14fa29cc393917f8be217443cb8a59081e0e248e18a8713a2244c2ad82bb02663f2c3d3879f225a1afc7ea84d50ca20c9c29583c100be071a3c1c25108fa125c2498a9b14fa29cc2f8878322fe471654b85f122ba296420783892386244c8df85d30f621a148e051c38ad601c41e151c18ac60ae431d4fe79fce117429185290c721b34328478388fa094424b8a9b092629f453985f1017617f48c384530c3e1e0c8df517f953245fc3dbc6870f6e46fe16d86548abb1be4390444189de0cd4272425194ce09442208a9b0aba1c9c2e885bd14e641cc3d88685150e27442ad8fcb0c76244c15382b11492069c06d82a2a37b10ec79b50d1a3523f822aeca6708822a6c2bf862904a229cc83987b5237a2a648928a590c8a2a1c1bf855d0a7614f42b484bd0ee6244c0cc90d1149146f65338441153629cc83991bb8f621a147cfca870ab617647cf51b5884610ca8ccc6cd0c753fae2c484e48e5715b42a747278bc62a6237dc24505620c8a220c49504a10e7618e834a864718ec873829084a311f405d8a7d14e6126c87f82c704a217442f08a970bc62a648ae8a59150e27442ad8323236a105425c8f9f02261eac7fe82b71fd50c8e12880bb08fa29f4533838314e6126c2ff85850bc22a5c2f18a99083a2a1c25e89d122ba29642f585d10c5613148d8834b07d2004c191846501aa29248438285130e022413d807b1af50c8e39e86870f0e1ea41228fcb073a2922128c0bb093616142ff8a7d14e6107453383830c5611f48cc8a970bd61c9c54c85d322ba296454384bd0ab60c8c8da825109ca0cd47cf87a70f3e1c6c39c846501aa040c52483db210e160c4c34251866210cc2e68415097218ac27791bb04a2119406780d5149203ac151854d078109462ad84bd0ba61cfc39e8687225a1e1c3d484d10c7609444e84323a3620cd41a58323220640ac221824108821cac37d4727a33202ec24d85850bfe29f439391b50c9246ec272836d237146ee1bc91b981da12e28dac5850bfe0dbc1bd84e48e4f29cc20e862b0e4e46c4881834a8e4f29cc54b85eb08fa110c54384bd0baa46c419a834b08820c8c393902b04821e128d8c5850bfe13b427281830a35466624d80bb0bfe114c30d850f0506187a8cbc1190971461e22a850d0c354586342855b1f3f46a431d4e679cde399c1e68d5685db060c0ae40bd866610ca05dcf9f1fee299c1768a67017602f45478a73067a3e941b791869f3f29f47cf919914ce29f405d8a8f14e6465c8b0519d8e020cb28cbd0eb153643843d891b52106465a8ccca7d151e121c8cc8a97024229ca8ccca7d090e02ec05e8a8f08aa29cc19e8fa5230f0db42585101a10611727cfc48314e510461948707006502ee547847d01762a645398411092e124c54d8a7d0af243843da87b30f6243bc3aa908322fe177c880441194e611f45478a670af63e7c2088a969f3f2a3c533857b14e602ec54c847d017a12fc22a91990bbe2a6c89290e114b21ed432290ef0a6a14f47e984ef233a188a26fc2c105e90c6e2ea84ce817711f45478a730176137c5338497153615e418d44df952e11f4547857b0823048453e849515360c6e87087b50f6643bc3aa910082430cf42bd84bf230e1d947e940bb94e611f405e8a8f08aa466454d90e10176104424984b914fa41ac52c8389066203ac1e040bb88fa2a3c5399199153643843da90ef0e361edc2bc80bd08aa17d43138355097e210c533849b067a3f4c26f816f084617848d8843314b20c9c1b9836b0ac20dfc7cf8f990ee60f6c2008437024201e418d80baa36f1c8c3c851b188460cc421950ed9cea10ec73350b780a6020205ec0bd03db07b4539497d8d0a1e4a05ec97d017a45824bec0bd151e43b453990b723622a6c87087b1210646dc54c85df22fe25f28dbca8f21c242dc4be91b588a641ac52c91b3881e12c2876c0bd21da29ca8d8ca73017a2a3c875918f14ce0d444c3833d00f6364c04380a3226a398c0798df0a35f177c89240bd817a099c547847d235e2a5c2f491b1153643843d9875523562a1a8d8ca8f152e29cc8d1849714ce0d4419e91871f4d46be23e80bd151e29cc8cc8a9b21c21ec4342878314fa124c5338351067a46bc54c85df224a191452c85350a7a46728d7ca9b05b646a47b98f5d05ea0af448991a59f9627423c1c7b121062a6c539847d08ae126c8cb87b91ffa11f4133884520d6114c52c840f0972044c3c182db061e0ae415691a4a33311f424a849714fa466453351ad831e14528d5c5d509e6181a8d4c2b713a1469e0d382a2a34b244c8538a48a347063c28c51a18c72467e2ad8a86a33b2a6c23e8a730bea15e416d86590f6a43bc38d8a67067a0dfc26f83db028e01d403d89870426466e0c58282a33317ec2bd84bf067a1d947e9917989de45a622985e10c351d961c1841d0ebe1d94841871d08ca040c1ed4f79835a0a72376c2e70dda441a739ce7301fa3de289ac0530111))) (q (q (ReplayFast.packedGroup 6 0x952317c63508be18d4317920d241f279c1558904a41b18d4317920b856a0aa44935209809e01ca903c389238548163aa8606a407449c267520186ca32ba8ffcc9b187a136465a512b814a080c8958cc2a3fb47f44b282ad124947f615c82ab15c147ee2f7908b20ee1e2a8fcc19d03e93ec61b58fb0a3ef17bc84591ab23eb1d543d951f3823a04d28f8c1d3027d117e15c82ad056e23da14fc2a308be0a7a8f7c0a3010d47b62c3854ea3d7040c6a351e98daa095a8f3c53d0545479617781ad210e171415251e3853e0a842e285450cdd478612282a90521477e05f8ac2a3bb06b415251d9a18a47628edc5e70ca904861778120a3b31ccc22551d78bbe186a323c569057e191a8eac099081a444c03251d38ac218fa8e8c1a7057a0a728e7c0d5059a3fa61568fe8a39b04cc2ee84d0a3970bac3a951c98a620a528e2c5df0c3d46ee2f487868f470b8c0ce87a2a353068c0f151a7834608528d2c1a30a9d46860998254a25f17ec897519f8b1a0bbc33a500f856e403a8c5c2b713e5461e0c2823ca2ff0e0c2c183daa26709c430445338d1214ca878c04f002d07de03d81f6a11f17f4276506d8486176c8364987848e261a842c5f7029e41348788264a0db12fc2fb87869fcf0b7c56f4fcd83660a827bec4ef09cd3ae63aa8608952f01ec2c181f494cf1a543cf49878486278a3bec54d03c51b661c1807b0b060f5a222c247052107b636c85b482af06040b141498b6e16f43378545053904862c681ad1f9902ee05d8149024219e489941218292048405d815708463fc4236853b0726033c7e88a6701b60b0c5248913059a415487987b9213e19e454d4157829202ec53e81ed15360b6c33e8a970bce19543d88ff302ae3f442b38a5907023f9a0f6c1490cf202ea0abc2a70ef905260f680bb02422a640a4842308da45c48d480cf14b2158406d8a49059a1b9454d867b152e174c191824513a1052605d8121153229f40a4847514b2055c54d82db237645fa0abc67b152e174c0ab8a4901aa0ab416684450a4a148c80a841d14e5111616682ad01aa18ec191879f0b66405c39c90e3080f14c42324157952e174c0ab82a7057a2744142891304f647043d287ab0eaa3ff420384450bca17fc8c58606880f3c8c1778987044f08741864157a156261c0ab891304720ae410e8ece82af01c42b590a7034e1dd40c2823d082e04641e3842d0965052653e80bb1532052452c906b02ae19ec54d82db22fd055e54b915d14e5052605d8121153232e453e839b230e114c33d8fbb15360b6c7be908505f20bd453381e90712163c20783f7233e05248368faf0406082c847891306ca101c7818eb90e42089c35a8156a30f2a5c4e8828504f63d127cfc32f086526f624882db213d1ede15e91a688f303ec6d04445858e0b5c33a858d130d048605d88430242115c25384a3092612545338a73153641cc2f887b30f721d547fe8f9f152e461c31b82db234211e43a389d1050a175c13d87b70c12181c1868445088e05e44de8690a343048405d9187092a2a6c16d8f9f152e2744142827b0f6e3c4c26f8f20a30f02ec0908f9f152e29cc24a8a9b0926299c83987b10d0a2a642e98845233e18ec15389d105622924863c0db218d3e7e53984951536124c53390730f621a1433e8f9f153145861c691c2a253036c80150d18ad2401a82ac2ab03320a4a702c58f0a9d2a3e3aa86e68e4f0a6417a464d834e0a7212ec2cd0645048605d8a7d04ba0484393445f835a0be2090c5d10b6e11f42f08a9713a2048454d90d10bc22a5c2f38a870ba215fc32891610f610486543855b097a129c315847d092e19843328a7314ce0adc13d841d0bd60e0c090863b151e1e943cf87550f0e1ce4303824508ca13bc52480cf09ce3f948208913026603cc0828e0484bb29f423e80bb04ba2a6c22f864d14b20e0423a8a990cfa3f9e54b85e705b619543dc8ffd0f62420c3d986d513a2175c13d87b704ae0c3c2d980f308c91ede15382b522523f42326c0bb14fa097454d84a308fa461c1c48a730be219348548a990ace402416d82a70caa1ec47f9877da20e4152326c67d15320b6c85a91c30f62244c34291a488bf02ec53e825d153611f43be8a970bce117c52c838114e610743db845c88bf02ec53e825d15361df454b85e708fa29cc20e8fe7153219343db845e9fcf179c2e98fe6a30f02ec53e825d09351df6251847d0cfa2a6416d877d14b241ac8bfd0b514e51df616d847d210a299c1c48a73216a1ec4342877d2386244a842d085213e1b348d0425d8c5611f433d8679092e199454b8a9914e6299c2e9841d0bd60e0c54384bd0ab6274415b827b0c761e943cf86d50f0e1ce412e824508ca04cc52480cf1fca244a874c55b0bb218e2326c56701aa193452450c185824012812c055011109460d990968293176454340bb817609443c18a9b0292430405d82510f062a6c8128a7d0e4e16ec8b88a591fee17845338a9713a211b42bf85e70ca21ec406d868514920ac47f05025a1821c9c05d82510f062a6c86085e1152e179c2e8902521a3299c8bf8a72a18302ec12887831536052412890c114fa43448748a98a1a3430453e80bb04a21e0c54d9187152e179c7fb842314ce45c42bf8a590ca21ec434290d0a183094405d87831536471454c864905820bd486051c58176) (ReplayFast.packedGroup 6 0x4a4a9b5c2710c0d45162eb9144a6d30b2c898878c8db3121c36c53678586192a9b2d017051d4d8e28e852524294d860c58040a6bf1624274535d830a074c11f535b831a146a9acc365013e1a0a91cc567201110c604c83a5065a48e4034442b885610c42e75357809e486c2c78080a6ab031c348535382de13349a8c11d026d4d3e05383e523254d3629d83f6a697163c1fa534982f64d1e0668690a63b033498e5345803a1a429a1c0a5216d4d062a2854d07f54cfe8d88510a03f063480f405980b601642a743ab8ac20e0423a83aa8e070d7c1d1870306514cf615b827b22a625f48d552658556499281cc7b720724cee06b9074a67308ac8e09337a0e2167299ac2250b312cc61b6834c96532cc4594848716a12cc624684831661085e318858d0cda17042a7420f842e151410741f58aee07d2999d1d10ad216f480453318a7a4022997c7b11fe611126d0cda10876364a996c7a7225a135292ac55324a94cae0519192a65315549264fa980da06a402e479d833a1e727cdcda11f520f347cd530786be0c641e593068df34be41e586f8a64f1a6c97f4345810602041e481e906891d363a6850aa5e30d2c978834ea64b0e9c991c045011a018a990c11d02a14c7e00e835f21894c76301844ea6370db41f0834aa6330fb490d41e7814e079a91dc3a524764c5a0f3c3e1010507760ee853d03cd1c0e381844887bf0db41ef531781320e940315315874e018a989c3a725ff011c03146f98e421c7c37c869b25fe0d6419f5311831e0102987c42308e14c360c08282a6170dbc1a5530987460ca2983c43f067d40be0c4902ea6031a6c37f9300a60b108c23653038b1619ca980c3a906524bfe0028062a5fb049c12652fb8016010297cc3590796102297bc3a900c50c7e18f8332a5eb0ddc1ef52f386321042978c58709cd4bbe18c84d906814bb60eb823887bb0f741f3854ea5d7162c33a478d85520b2c3c652e98ba618ea329c2cf0332194a103c5f305aa09a48849066839307f4103854e8383070429281c8a5cf0dd428d52e580260212971c36b07da0e7280fc0b3203d4b86970830706023462970cd0905fa342a96fd2df188e0c2c62e52df860e0c2462152d98a924b6296ec01f006a086411e52db811e2f7296cc1e5245e078a96ac5951825401e2b485b9200d44de2788b129447131450f8a2309ea288264bd2d5192e0d7c6574c1f983e44dc61652d78142013c040522f899248425b2c4c516ca48bc5ab4a31946228aa60fc17502de307a96ac36706c63242969c095013a2ee2968d2d118a605ac61f52d182f205bc61852b786de4ada967c03b05154b360f78be2a59700fc14552c98b2a3142963c4c516a62d7c27f8b5ca3db154c8f652c5944213cc51452c389924aba960d0170da14afe1f0834ca57b331465b860318d94aee26492b9831205023a6c74d0d1d4ade26284c7069d4ad6019870706594ace3d88ff305214ac68218210a55f061c0a04cb38bba133412a4c9f993e10ec65952ad831e0a0a955c05120e94aa63a190f305214a9e19e8ca0a54b036400b52a38ae6179c83346938d261122950c12904991c0e3818732a53f35b41858d7aa53b0504821818909cd4a6e12581b105394a6627682ed09c94a5e2b581e4a4b3175492c507f814642da290c5cd20fd06ce2a681b10366148294ac41d08c91d4e16a875304e23ae675c87b2a52717cc833524fa49e1e42323c5df0c8d4a468cc865083db04cc0f64fd3897e3f4a947c5cd08ce3f2415243f38c72413c1f9528d8ed641e2945d1c120e241e2944c63912fa1812943ce1d1c9a0bfc71852858e461e7a941c7a70ed6165a83fc473073241fa8a4c5f122914a0627f8604a4ff43cc3dc9066a4fb13c42b89078a4f7419c295828ea4f3181c93bc7550ef5070e11581c2a28b09ec8a250798ab241e234bc7730d2d49d68fa9066a4e7125c3c141eda41a090c0f65271892a19b20a2c189028949be1218694a4db15cc1679216a4d70cf4839848b0f6a49a638d83d2a4cf03548f0526584e20b2489e9131a2620c32931c22b061949860cc828ea4bf19e487c525d824605728f6c5730bce13fc8f6906684a3173492282510545432e20790caa4a7494c3da474f8e9e1de2902d2050f65496e27f84d124ae181a92cc4ff099d495e3a78792a4ab13c426752538ed61662928c5c30c41493e7ea8650a49b176c158863aa49741bc328524981b61db28f6d06f0b2d40fe1a7834b207e47b2923c3890b1e469291fd23f0d050f1e28a908f0a350f061e3853b0781491612581b10545490e26c8152a483027439084090792486a1a2c4d902a60d1435cc70f0d7148fe358815103d2020291ec53d0a9a0f0a1fcc31906510e861d083f88d9f161433a42318d1e1b3c118523b865248e638386a0a46f00fc1414eb79d6e3efa91ac23d031606343115233831608f2918c5350a860f0a8d2c56b234948be2788b5ea45b405c915c6f1061d48a62ca8fc4a44f00fc11e5225a01e426c911c5550bb60adc31d52218a7615340ef52098142482230cc12702810a1e30c828687bf0f7c1a546ab82aa1ac4355521f84c204740aa521d808a01f290dc04f0142020a329cfd5202e194a90cc6f30de23fcc7ea8652a42f18b42d887730dd21ed432945b18b5616c490ad06724273fd41475211830a0502906c24304d2)) (q (ReplayFast.packedGroup 6 0xae48cc4065808a0234032545782fe08da857c6310b1a42baa2ac22b2261489e01e9226a8a718c42c69032a8a3126486d544f84f64dbaa26c2c10c953f2606d8fc8847708ec8e0544b9eda04346c15449859a499aa23c2cd051d109e1668292835f109c0d7854e844f0ae4113544583464292a21c38301aa0b342439014a8830b24960543fa7ea0f12a1cc27b28713de61778f78a4df17b4937543d8b0a13929e7c225279d50ee112943aa6d309ec9b4543b8aee1672a1cc2b50b5d50de0518cc2a26717b4899543584e2270aa19d3db05a6199471580fb1add50c60d191a7276e486c09181e0a37712fc8dd422785a2089a873c2f923a1407687392608a3f0ab431382c9048e17e428f901d0c7550a62b58071285150be20784b2a85b128c8e1542b8ad601c4906830d025e50a610d81e0a84b0d9ca1254278dfe1c7aa12c0992847444c03152518b764942a10c3670d21507e1349262a83b17f4272541b8b7a17143105419a1ce4702a0bc5830ee5411e8238280a82b09a412b54098042008c27651f98a9a078207ac2250aee50248fc80f506214f4e2b893d292eb25d410e89009353254c10e89a8a227444c2045413857a431aa08c57109ea17a426e5263a382426c931540f89ea17a4303539787fa4e5a931c2b924c550362ba8598a7f712fc9fd540b8726124c2375143802a450a0d7c1af0356005aa04c2cb033a0a4aa03c32700be0f02a02c2c90889500e2ba93fea803163c1c9854ea28b0aa48a24e45860a0c2c722525b9a1e0e8c68645af8ab204cc27f925b09a216bc89f53ff87fe165a9fec74f0b2d44c6155913124c14fee2fa87869efb051c7be53f9833a0894898828ea7ef16142ff84e69aeb3d140848d748ecb0cf43b28fd2a5d7125c9754e7d9cfa04346aa53f58a7615340f24d69871235a29f9c0ff061d49961159264a7e3486c078522da45a11129f7c1ab02b604b29f6c14709cd0e7e1cf859ca7d7103c9f4c3890785344679c83a51a214f9e1688310a7cb02ac03953e39c46041c6d84d4f821a353a6a2cd45021a390a9f0ca99044a262a6a8cd51021a39da9efc30727bb03fc07d8d7ea7b74dc471b810d1a854f666d981071c6d4f5e676810d199542c62ba90b0a7ab09c40a793b4a7a713d42cc53b1a76228dc1348a9ca76309c49d84d69881e0fda290c0fb1ad10a860d682a0836706cc29082a2974311b423785cd0a9a0a8a5c6cba1171a13cc5cb447389fe2e6a1dec5c308e50ed61da83bd0a9d477617791dca4b7154c92d53d18aa613fc92c874f0b311a5634a8750a6634cc415153cf8aee16629e6c5fd09cd4f2e019872508114f262fe86208e9b0d9c3a653bda77a28e41348a9ea78f13c45cf53c58aa613c493e874f23994f0e3918776a7830844107858f232535ae6b583d11de53b0e0c6823e9c3f3b0c17f83011c3d3cce7a0843f1e6545062799140a77f13d45c541458b12056c096814509cd3b0e76183031c654ef613d827113ad4eee059823e8f431e842a6846ea7732e045a1847f16d94ede10890df04314ed62f4857109ea13748db8606838b15640e253b3a0fa0f0a9d8c27b13a94ebe052823ea16b0b6c24790b4a75b0b5494953ab85b6122432a53a985b6122432b5101a292107424091010f614e9e83c87410eed4e9627f8553225a1afc3b59259038a0e942d046df84ca07cc36586de8d93091c06a841d0d92111287bc5f31faa405c833852b21c90fa687b83e908e14e8e8a9879f202e3f542ec855b06460a4c2d7852b20cd4e862ad85d909a14e7e27f936aa66b15dc99a539da73a4a942378399002d4e76213839708d54e6e1c68071273315ac1e2536b8bda4daa9cbc1130965408e20b9022a72b154c27f912d0ed649641d18596952f494c2f38305271114ce1c18533152d4e4e0d381dea71313fc902d2052545494e2b98553254613fc92952c1855204cc93092c122891a2e154855327121a2c93053918ae60ad41158206a71f0ab40ce915321ce43929c6c67b0bf619ba9c5c4f320994e26099819903854e1e156863b0f3e405c16785f321ca14ac8cc53658f3e14ac9b253858912035432b86550a5614a42d69014a7070dc41a550d3844a434a903c40f240d4e062ee84ff26f148462b592972422078a9bfc581044a3ffc32b5279a4f2166292bc55f0bba13fc9bc925723994df68fa92a2a3334664833537b89e24132930c245055e49829bcc26b0bda181a86cc5cd21b14db62aa936c8df3026437c52f386ae4bca96ec03725b91d4e2f387528ecb121c3b25177804645da93fc5f324fd10c61af8430a6930da49a453398aaa4ce299ac5552669194e1558652a6030254980526b8afe49aa2d8c5270b611bb624486ec9f8f15dc7e352998b0a4a62949c57325254c761b4931ca6670b0c99952ef86c64bba921c16f248546ae2f491aaa25f19ec897535d81564d729bbc3e521713ea61c78fa8a6eb06249734287831e0a1a8f9c16923e549662a99258a5b314dc96c4fd38af63f4a90ec08d243947c60c291f08f3717bc3cd478b8bde1e2a3c4c17f0f111d76316875ca6af02849ab525d8cfa46ba0bec17d24b91b3e2ff86cea6e7159c7e8439d86d60e72824c123209141161b59044a4ff0b8493f9056a53317fc94c405b80b603729b4c2a9044a4da29b8c0fb01fe35da9b7c2b7044a451c911536da332) (ReplayFast.packedGroup 6 0xa92a93c269044d54966be80fb1c79548e9ef86652a4303ec6c154a59faa1ce420e8481294a452282dc57b20b5547e2f792909d430ba4750551d85a6403a9b2c2d126dd4d8e1679363292a4d9431d551ba0825406276950109cd47ce13891f2aa3317a42f68a92aa2f35ec07d8e3aa3e7154c27f95188d57047435591f28f4718b43d154cf855a533aa54d405059a52a2a1fc56b287d505e20e80d508c91e8e24380d50706505c374873f2a2e1e8aa8cc2250aee49e2a8bc5b308c94ffe2ba93fea8af02941009456a6fb179c9be9280a7ff13fc9ff5515aa2a12a42558e7eaa2b3edc2568e6aa72b4e54880507b8ae641ea8fac5e7291a47d494051bf8bce46fa366c6cd0cad1dbe0ca876eaa27422c5235417833a505a9d1c2cf2745544607283c2aa1f1b348a9550d8ae6195a10fc21f03e9542e2788fd2aa13489ca83c0b3083154162419120a0af13c482b4227844e4702a81c2ad1fc154061b881890a35473e3a1868721e61ea48e752898b7616dc24a8f7b24e14a162f4855509ea4a2231cc55528224a1431c54ff8afe121432854fd85d6292a4cec5750aee2672a7dc7a70ed64cd25c8c4f509e22e42a7cc45329ef178430f54f58b160fc2a79c573091e17c432854f187e253be1b7834ea9db08942da54eb8726126423554c5a60a3fc407394c4a9d30ff48b054e7865e4e6a1f1c3e30a9d53961938432a9c7016406e4fd785b63f5c8ed54e180a60372a6fd1c709464582a6ec491213d536e2ec91c0958303cc7234a47958202fc52354d986f24c42a6bc0fb1b59535683794d0a9a709ec2eb8606a9a308ac2da537f85b24dfaa66c5e70ca153261bc91aca987177c3224fc986063c9a055c0ab047d07b615a81ec8f5f3f243d7479789061e5a702c1ad1c0951963439464a8330d841b283aaa70b0ab4a665381a83244f2369d38129a209c4a64843d24ca1b4c48353818c020a34a5e867f05924e12369d3810f261b4c2ea82472985534621e895b24ca2e3aa67c5d322661e4ca66cff30d0a4394a65c5250c75441e1739106a80318cca0054a18be252828e6c55f239944be2f0912e866f19e419b50b1824e4aba3d7c2c101b60a8c2de90b10f5d0d160b78344a99310f451a944112c544fe2af91cd026644fa9c2c2f5270952f616185691fa151462798b8e866f125419b864528a216dc2a19270866f125429a853b24e2170c235407986fe0ffc2ba83d707a601dc03c8336a6cf15a49b3543d8bfe50f20fcc6c703f14e2e1fe83c2a06b19b481a8670a1fb13d42798a20a16314ec80450578ae2165a47fd0e9250a4e2a344c68903f11a5625e86948b6b155c858443da97a23fc87e90571fa215a424494c905c223fc87e92a30bda091c5b989530baa0aac2da843d16955326a5e88ff21fa11f482b94c79fe2531629d8fd0a9830da434948ff8f623fcc89e94c111fe175405f894491ff1ecc12382710f623fcc89e94c10eaa1b54a618901273e23faa61c2a904ad09561548254a98352f42b490571fa152fe18e8332a3933fcc84191c8a97b0b843278601051a0bd433f93858c024e12a5dc5730b2d40ce31984c50b1240ca8e4d1c908c952e67fb8a02a96f150c1e253798bae4de2a5ac62d033215643b952818baa4a02a59c7550b6152c605f894ca95f02fc5a75385850a09c47935107a20e3fd49c254ad891e2d3a19bc337213152ae87987b90dd61a1c20e84810cb252962948464a9471534109549389ea3f4a82bd4a50bae0a9c17085ed294609c487b86f1061e415c29590670f623fcc0798444a0af415c93f90f30ae61ee4a4990fca94752942eb82a705c217b4a5187b10f723fcc7fe8445295309c4a53c0f3061d524ea498a1709022832a49c4230726524aa52c2a705c2091c2f685b10daa5294170824704e20a9c87b86f1061a0c3c04d85ed0b621b7413287552266031c2da843726d605bc1b4921508921a4c39a8001104e1adca078152a94b09ac12b54a3a546419c2bf89fea94315fc2458658a93f068c109479d8b021e72035c06b071e0f0aa4ec4f50f1545fe03d917ea92b4d8c8cc4fc789ea053c7e35451a92a19121dec49907260ef4a284f7d9efa09929b6c57326d94fb62c285ff27d9526e0d292b8a933155431c5497a3d21e92a3dd47b254552562dd846aa9270b84123846b08e211f406794930ca9445e0cc927e88830dfc2cb844107a51d763ae9117209940161609004a9273fd414a5491819e0c8aa47c4f509b552362f390baa917404c8a454898ae64522a43c4c50a223312a42c24504b5520e3ab825aa9030b9c930521585ca16040ce9214849f13441278606a8ff093c268547da02e1d42a3dc7b11fe64982a0bc383282d417682e87b2a8f315140f1527b9faa405c93d54778aa61dcaa3ac0a3010551ce06d87b6a8e3049c2e746e5859e1b92730c3091cc151be32986ba8f0f09ec2f38786a8db387c78f546b859a09eca2a500581b640145d086650c9216ec2de80db05461534238509b8afe0dfc90b4227a136089aa2fc2d928bd386670c80fb1acd51a615294678b8a19d2a32c7a922c5518e17c8f0ca8c31d54a0745b58c5216d2832c55920c9517e2c09066835f1d8c0d78470a8bb3f549514fd98ae615548cc4787856a3f622d8c6e70b6116d629785b50f0e43cc2d8c7b324f514be29785b0a8b7469416254598ac6)))) (q (q (q (ReplayFast.packedGroup 6 0x50c363896892b7137c22a895b2ab6132e33f84ca92b7257c95d85db048625041538455057a09a46118b8b12b6525c8a94b8b84d2176c931955896f713242638053002d26ce29f854904222cfc6474979851a257e134845505ea3182479c1f312be23cc4d984550992050c363897892bf257c15e894092bf07cc22a82f318c209a44bc44df88aa257c63084df12812d8eab38ec292bf2504262895f200e09a41608b62967f1314264818302c1250659f894118e12d8e4f48907144e44f43748a350ed649f24a0c2f508aa3174ab8802112812cfe29b8b3f22b620c47e888df05760ac4abc8860967f2cfc8038b63120e0aacab889e896c70ad4154957112512cfe59f8a3b055255c45724b3f856e5622533c5710b3107ce26284c903d205940f982f31872053c22a8c6112bf09a451741f38a92172c59f8a67054655740f9814f098a2e2c2e584550f6e28bc4af86c784d204cc61141f38b96152453382a3054e2cfc10d84c5099207a40b28455186609a416087b7120e28bc5138a3b032a15f40f995830d8d299e26284c903d2059453381e9098a315c99d4b3f83d2115459f8b6305f24b34624907f03de2f525b1c1e90a92172c17c82a4967f131426481e902ca299e17c8c389283098461b44cb8976114c8b644bb9732331222ac4550b8214fc2e585c70a6e131426484c70b7248dc1998283006e1d8c25d93eb22ee43c4a5544bba55a131491b84c7069a309c141818b24024b0c25d896109962a545c58b9f16f62d8c12185dd2ae610742fc8a6689974ab42629237098e0d34613828303161154199920125860c9c2658b6916b62dbc27885532446177490144cb8a9214dc5d184cb185a3284099833d20c22502265cba309e2132c59f833d18512e8e4b08b8f151a2e545bc92230486176c9fd44cb92c2132c2788ba315362dfcab9824327f5309e2628a27145e28d45028a1309e24a9a5d9cc871902309c6238bb318f60e9c0dd859523a9480614285372a9d2e76ac58c1097332e74262918528a22e62653d20106d20d9c6535201a40232d2ac7c35d06b632d2ac6c1bb2051562e60184d91835561eac38cc4a65b156c2ec932d21d1562615c82ad2071561e62084d91949558e1d49028a57f17242dc843298af213c466814f101111569618c5708a93fee0c593ba98af17242dc84330c2e0a1222ad2ad08aa2e3c617ccc519321334617445598ae1314264818b02c24ab42e085cb0b8e16e4ab1916d08aa45dc6628c99185e310465284d9099a2e2a62bd2ad0a7e152429b84c5098e331464c8c2f18ae13345c78b8b0b2a08ac1128cb112b626cc91b8ffb206e310410984d9257e3292abcc5490b9614dc15180e52af155665c79559146955c62a485cb2ae15396a728598ab0b0b4c4c6418f831e0a22a3ed1cd28fa4982648c37b031a145a09fc4c9027d2ed65da83a71921560e3429152ab030aa4572557f856e0ab44f450398a7e151c2e5853713d220c481c8906aafb03cc5fe557b975630140dd8c00aaf307943f6933aa67b17a499e53fba7f61e92abbc17f0b2554b61c1952caaeb2f1c5e7830717a5318e61984d918c50ee61dc8332aae717642a485372382454c15382b703be241a8a3d14722a555c699d82a2aadf03ac06f9174aadb0fb482253c7a78e2e523b1c4c9098e1d8aab5c5370b721912a72c77b0e9617242dc85d929ca133a964d2c9197555a60c18592aacf13143d6c03d0f5955962b8928aaac7521c5cec4c517391d8e9528762aac3039c0779174a77f0b045234b9da77e13fc2788b9ca77f13149df8b92aabf165462b52df81de0782605d2df1816301c1828c04aabb13240e8813f830a04fa96acc1b25aa3012aadc5c10b72114c31055598266258a615cc2b099a324aaabc61f06f61dc2aaac4f319894b366308c490616303261fd2cd187d554e2b192e8a69b14d49a64641a92e1902aa8c2ad0c7d553e33e90f8aa9b17ec33d9270a2c715842e984f52506458a7d7cfaf1b4e0f347d0554b8be20b6ca2c52858ba64a12aa4cfb71f4a0f346d6554786fe49aaa66c57f299955162788a46aa8716142ff9408aa7f215405f88328edf158c3b751398be60b5489c552790fa005a0d9c1b32a7e036ca93940b2a83123c2488b22aa4f2da42468ff7167d06cea9f84990365401606d940a8367550480281b3091a0cdc5b35095aa7a19b20d9d54101b606ca113c67b0cd906ce802848d01760bbc23e89a3112206cc11391850cf64252113c5d304e2089c15e8948a12b17ec33685432129401605d82ef08fa266443e80db200a06cc59e82bd13fe24ec2ed9526aa8354fc23e90b2aa7f2b0c2468ff7156954f62a18ff0aa7707246614385870a11920aac26102a954e63d88ff329014fee20e93faaa6f0ac488354ab8712103c1fa42dd8afa0b722c0c5810dc5472623a91629f9b12549ce4659810242dc7e6429589021074a5591c9052a1ec42958658aa6b1b542d8553386da0d3aa98c5f1091e196282dc5f520b512661c984991fe1119e2e184670cd954be9308ff5294154b62438460a8ef12f4a3b53a78ab24e9a9c3c4d50e961e948a94517898a145a909c5d9270d0ace0cc82b3059e1b8e371952d0b52484aa96d0670b461b8a949c2e1252554ae2aa863aa24713b4273832127050b7616e914b029e448c0f95529831204fa0d8c24b0362) (ReplayFast.packedGroup 6 0x6c57f90c50e66466c98e8c0695ff300c08e842d182a306c0668c07031601041b58c11173a0cc45f3804700be151c2e484c5182e11c41d38aff00c603c422d90cf0cf61a74153813f0d6a2c449bf924297374b0c6038c1b1736170426485b9085a2e2c60a86210c062ed48f8955d01e12ed696a918497374b0c2648b9b036a050a5cdcc07085a2c7a590c09720512c7e263837306660e6c1dc8bab182a2e2c5f3804700ce1a74398931c80fb013403e8c1c94631a7c39946a5899206d4a94957a80fb1b1c216807c8d470f84822407d8d8e01f4607823786ea02a203ec6c7046e12c45f2916d00fa02a41f692cb22da4af46528cb7198a10ec5b244df898a28c451140a98a8e14dc26380a8846f45b436382370a6e1314263837307720ccc9f584a5208a263458f8b212aaa2c9211bc2370b8214fc252866d027e12446604237885a08da225c4c50a2108de1e4807d8a8e14dc263807d01530ccc07583c280fb2f9408c921b0106010c1ba916d06aa00fc01c81192ad6131426480ed2ae24b640a092cb047e4af45d984df08be2e6a026c6c7009a01f4363807501522f320afccaf079a3282054c6c7085a13141e4904506e601d4252898d095e30b4ab780212b0e223203ec4c50792411460883cd1826131c1b9833307360ee45d593230d3a1cc41dc8bab011a00641b984c9085a30541ad843b26aa031c0b3844b02821804600851702ea306a026c6c7009a01f45cf8c1080fb1b1c03e80a90206037c5fa40a9898e0dcc19984c5081e411203ec6c700ea2f32026c0750d8e2ed45f9804d179a10b4054807d098e0dcc199839b26461a64351921d03d20ee419a807502be08dc06f9175006e17042dc828b095e186a11bc537098a310c635957718c64fac43d956e82bf10b4ac7807d098e0dcc199839b26461a64351921d03d21a6c0468019099208dc2c98141183e057a11bc16702bf031434640a980fa131c1b9833307364c8c34c86a3243a07a434e869b011a006403a84c5099207bc0548c3f02be06040b38c6b184610b465a40a986ba05e434680df077210b48ba8021018e30f203ec3b901be2ea408484a5177d01361ba804d011a024411b83b9184e2eba026c07d008a013411b83b901be2ea203ec0a9098e0dd4199839b00fa1a9434d8063046e30b62e084c50b7212bc2558511235a187a11bc0eb177102a62638375066607a4ab48c0f187607bc626818d0a8e14dc1e180a9238608da613c4c50ee1308e1ad9346981f0dd42e084c50b7214448d6842d095e187a5f9c4c5098e304c1b983b906662eac1cd8019008a0234031869d0d321a8c03e81e917e655a460181ef0ee230125f9cc1b17e610b460a4bf386ba4d2460392c3180205d49aa4bb597e62ed460b4bf38d8e01d41fe8bcc97af058460f4bb580ea0ff41ac86c702062ed45e6c0eb0a8e14dc26383c3066600e4ab74bb597ce03940498bab008a0e9ca114ba38cca126a5cfc4c51f612dee662955f19610ee6263837307712a9665c843f1939263664f8439087e326a363c6c717e6263406f8c0e931b2a9464a898d02022f5a552c98d17ae4afc25080fb181d263600f8b7b17e61b1e0798c0f1926151c2e485490b9614dc07580df01da11c41e28bf318ea1b1c151898d176a2c1464c84a7192a116c1568aa4960b2c1406a8aac9733132c59a4b8b803e2dea5b1c4c5098e54ca533c17f0402164a517c047012e01824dfc203216d26ce1d3806892f3151c29b81d512f1001e92184d9000e0d0a4c6c4af193125e61df920892bf0b544bd495b8a9214dc96f494198d630b41298c868d8f14dc2dc90088c27023c04d8bcc89bf0d5429b90f9230a17242dc843306e633142658b91221e2eca265c4f309e2461225dc0f312bd115600f8021043107ce2cc90712a5504fe0f982d3097604fc3638a8d027e2a842ad84550436131454a84ef097614443098a9b0ae2539225dc4bb08a904fe22a900716c6132c22a9007027e24644ad8a8c8997131454a84df151911562628a95151a07cc22a84cb09be31ac17f8c52899707cc163853f0a922cfc108898d05ae07ce26281f3152a2a3426584ef12f20a9c4a08aa10ab6454c3d3876b1366086c5338a9a9367152429b81f3151a250455084cb09de25e415391530f4e44b49d0812f25be07cc54689411542132c27785d9098a2a5448c95651535250626581f3151a132480389192a522d8c4d98941184126ce80381f3123208ac54d497983e6213c29b85b920122a84ab88a4f055a0bd463844cb898a07cc54a8a8d0996137e2788a9a899707cc54684cb1542401c48c84df12b730b44a0c13313ad137e80384c90285132e0f98a8d0ab6176426582a722a61e9c89684cf064e151c29b80ef19762f041e283a914bd132e0f9884f190e0ab4ab88a4e83e707cc26588f308aa31b41308c408977115426284df0a2212ea26fc5c1098a16e4aab861c83e7132c4a084df03e60af45b186c691e71314264817f02c107ce26581f308aa131447989910da626fcaad92270ee123ce26584df1282172426285b9058a08cc33f86c70a2a184c1ba84328d8f25e433f44cb91e6132c4d982f509960a34363895b098a40e45178a270bb2559451a497988aa556a265c4df08aa13bcaad84ef0995257e0818bc692b7137c51d86c789be250422a84c912f2256c5ca8ae5057a)) (q (ReplayFast.packedGroup 6 0x8fa3b4c2e7048a0ac4a4a47638042007c2a6854304311cb6247849110e51c36244849110e91b1e99183cd22250f8605383e08d4b0daca5f43e186da0f8420c4613814e0db41f092e50699152616d82cd132112ee214842f0b9d02a601680a901d603945f386b5097502a60548097011a00b402683270a8e14dc262811d0a9212ac5b1849d178e30146088c1718321d8c533843f07522e741e28af28a9302640168c13095a32c2285c5470a6e0f1214ac72d089104760268327257d02a60548bb7009a0c9c2e485b9256e10ca054c02d175602a421f843b023a2efa054c04d063202a45dc8093174e2e2c5d48295020e2efa14ac02d175600ac0268bbd0e0604762508bba815300b45d5802f809a0c9c2e485b9095610ca016c095011e00b49698ba70d4a4d3c07f8bbe805b02740168613009a02a4193897918f6022c01782fd191500be0278940805b184c479808f023a0a545b18bd9009a184c3b18be3099247c45e484cd005e00b45e584d90a921b1c28587690d5a3fec0da93528d8f1804142454997be2f8c2e084c50b7218845e78603170d0a56047811d16c62f6402686130ec62f8c26491f11792133404584c506ee23cc5e584d9115a4d845e782611509047608e801f255504fe2f9824705290476027861321be013c309876307ca1b1c08e80f917f90476264861323e2013c1e483e507c21b1c04580f914ce01342e0853f0a92172c2628beb17d22fd4977811d128213643868675054a2fc452386b7027e0b94921494184060202363c61301161b1c5fd476386f2309a363c0f70102080c64646139282184c35ac01f009e41d2026c6c7085a0132351c2b908f5185607d8bdc8773132496891f1183d0d1605289be80d74c9c346404d8d8e13140358375009a0ee43518514809b01ac36392bb06ea01341a28c27128218546278c2101962cfc35a816918611ad61ba8c27189e13147d886b518951856363806b06ea131c19992bb0a6e151c1e1898d0ec601346138941068a0e6c26280c31f62254430a830b18cd18562628615196d263626281670a2925464a881bb0d6a30a24a8d02906b603cc5fa830901f62e2c0738bd28ec7013403586c706ea309c4a092bb068a13145dd8baf175a032c0b88fb1176e1ad61ad807c89bf28c4224406b8d8e01ac1b984c706660ee42a484c909be01d435a814322b6558490846b5809a023c26286c71f621d8c06183b9068a1ad45e08bbb176e2eb421d81750d251ad636383b9068a013404784c706e60ccc1cd84c509924c8c34e869102ce2f5a26fc4c50d8e01ac7d883b9009a132435a8b8b01ce137c96c81428d6b013436383b9098a3ec43b189510d6a137c8ad91748d6b013404a80190d8e0dcc263833307360ee4264801f014e005c020804302ce1ad24a8cba717161a924a0c09b012a2eba35ac0c30d691d8eac78c9b06d2328235ac68d0d36018c352c0f31751137e1a28be317be2f245d38bd906d2032c0ba809500fb10ec349406b809a044c36385470a6e131c03584b30972137c07980fd178a2f5403e9511066501f629f854700720dac3b183f5174501ae363801f00d648dc03e45938cca4bac90d407d809a044c2c9807d09711a8e01f803700d5164e026811309be03ccaba80e71789137e07d804c868b006c00c8bac846f059c2c98c1e8153027496d407d97161b1c00f806b007e2e7c3b1804d098a1324263801702c255f405485c10b72188403e898d046e19945d1807f05f108de2e085b90c420d141388236868b30cc1318c60846f131411b8269145508de8ff843b04be3222054c5c10b72188426280a91522132c54440a981e61a9203ec4df16ca4b1c1358c6280d714dc263833300d641d2026c6c7098a01f40268237068a250435a836b0d4602a24a0c4af246e02a235ac6b5095e02a235ac9510992007c25680ed01d64b640a185c10b721884ab885372012131c1aa83730d6a25042538017008626345d98b65258e117c2798b5892a312bc05480ed014603ac96c803f047d1ad62e085b90c42329c26f8cb5197631ac6438caf18a62f040668177013e06f41d390288d4b2fe45fe860317d9137e2628a2309be132c27f8a28868b013403e86c7095e2f3211bc6c7009a08dc02684af00f9013603e804d0d8e2f1c263834506ea0ccc00f85470a6e132435290f107851a962638345085a30541ba8333073613141dc86a30c2a309c5d585151822301c60286a502ce0d6c0668b20868b007c1a28373014e1ad49b0842d182a131435186b514ce2e745cd8c01183617042dc8c070c42180c58f8b87026628aa35ac3b91756301404b85490a6e2e6c0f0957b1836131435184c706e60ccc1cd8c17014e30040ba85470b9210b45c58b1f17ce11c4603804700c640dc34e8c03173a1ad408e815312a207a422d937718310d1660d8b9b180205d400d8c1306ce10b460a8345180a4b5404f9355013e007c3908c17081a41d41d3804f17550d162168c151836170426285b914ce300c1a28c070c42180c1308a91096655b45ce4345803e304c57f80991756013c2168c15173630045338c03023a029460d8367031601041b58c1108760d1257fcb9b1802299c601811d014a10b460a8b8b1836304c1b381750036007c57f8bab009e031c91f826304c23034603820324652bfe2168c151836304c1b38c0102ea) (ReplayFast.packedGroup 6 0xe2c1924001838e07dc0008564867f15841d74001800222bc63182b7104d00a616a80ba8003155400087510f3e3174911881e80031b5c00e8019000219ec8978027235a0dd469088a501de3bbc0758e611ead00063918fd50ae21b0c0148001229222eca858881110a481c3f5400191323f549d6800109e220fa014c86f10ce13c4000cfd50ae24eb400040278bc2114c33d80038bf6187a000c7231faa000c0008029004e17bca7f914928be1e6c3c5833f0d720542389c019003608ac0e046c38d8615c42b083af0e2211d438a87a729320e0439c85a708ba122423e87170f021c4c44c867b177644bc8c784ef279e165c1ff87f68e2715841d787110e725412361c561075e1c4c3a58c5d115d02b605684188d830dcc20c456583ee178422981c70dae1b0c7fb91b5208a1594360847d092a1d6c2b885550eb2205c44c85db056e547a3acc759017e202a3acc2b70eb11d6e3ad88268ed3061c141475b8aca1b0424a847d0bb61d6c3e386d11faa4384469475b8eb60adc2ed87bd0f8649248a785610f7d1d6e2b28ff700321d6c42f8899110a431c19e80ef1a491d6e2bc85ef056e176c00d82db20ce1ecc36a920d1085159633d856511a61f0441385ef0af20b6c2ed876928b2215ca0987e08acb1d6c15382ad056e15923adc67b18c6207c3acc5550036176c91187a50daa48348a7884c8d87206c15b85db0036227c91187a50daa483441d46c197d2406231ec2ad059e419c3d88ff30d0a18f42d48ff88acb1eec863880e875b0b2c9fc41f7838e07dc15b882a83ef318c45941c78dae07dc0e394bd0fca461444088b2838f071c33e925d21f215a45f687dd0fa61f7c3a887591faa1c5c1d687d717761fac9d687ca838f2ecc43485650cfa006400d86c1115e428443b875b0d86071c0cc82c110ad21de00e8fed104d1b0600c801b0456070435e86bb0d821d2c38b87df075a3f5443b8bbb11764eb441f4869a4ba006400d8869176608ac0e086bd10ce1d2c3ef48a58032006c00e8e9726ba34820fbc1f711ad22063ef874f24f907de44a81f71776237436b88cf1fee22942bc91490f6a44b445b87df8aa61f7a0fbc6d703ee22dc27888ce875b006400e837f0aae0ffc1d641f7919e07dc42448059fa641dc83941f791021b5c16981f7100a22ac46e91fb067a2252455c67b231e225424a8765114907de169822503ed208ea9e954c8f9f528c9a543af803200741c08475075d1f1e00d82b12909135600d87c70fba1f3c2ee8245290613523efc01b003a13c426946d798ce231c00e85e30dae402485088ab0ad21f7c45f86791756232c461857304564f4236bc8230dae177445546d7854e319c463801b0dae096c12293be8daf0a9c63388c700361b5c35f94bd05821f7c5238199038622fa26ac01b003a177426a4c6798ce0adc4114c679156318e2ad9153224e3172630c495238d317600d801d0bb2135262bc2b7055a276203ec0c700f92ea662b8ba91dee0e947744ba987522ea262bcd0319fe0e8c67e4c4f8eca24ba626c8a7112e220c3b288c89897346c0dd8e9298474de461187908f0b12f42ee82430f093126366952a98870ddc87a4c41821642f23b7c6270edd30fe2a993fe985b154c6164bdd87fe2f7261ec6351c0930ee2ad92128b2719742c94c398a86448a355c1690d551d962bd87648c73174c31c4c198baa306261bc2b92aa530ce0b49320870b107c1c2499d8ae6267203cc48d00f103d617180f48d9318b436445338c5614ca618c011286105160d581448b5f175c2d74c2d8ae2434a12ac24504a930a62ee913e984f175ca1c41c38ab2070a611c5d724dd2a5e2ea8a96983f179c9024c198bce4e2260ac5d5273d304616a90f6981f00749794c0d80424b72603c37b031a44425e6c3a5268a1a740318005179930163428ff3048a4934292828e980717c49b14c019b5203ec73d4bfd90ba236421e884a97f733ac73483a51cb5100606580c90c1101de1bf840100ee0f5a5fcc023003e39ac6a983cd1cc528be207919107424d5c918471d8e3a1e020dec1bd145d01ae00c806a97eb345c69686031a512fce1af801d013a03243464bf186324c225f6c8cf0ad21f825f5c03d007614623b0c5eb0aea0cf427a83d389b61d841e94be981be4c125f3c35f06ce3e0a5f2c48b23e92f7ea489304888315d43b5871b07fe1102135c7550dba17b4135937904ca13bc9f64bdd86fe15d41e94bd980a63fba5ebc1990556511a5eac24304d6250217fcbd51caa0bfc71d4bd586163f22036c56b035201b40f04bd383ba078c0928140979f1ce480b9020979b00741d2835f08212f2e29a854503c92f2624b834a978f03ec6644bc5a9f6488a0f8cdaf1f0207c475d4bbf89de4fda5ddc5fb0cf6442a231c41d08c52ede7698d07037e3a1a5dac27b1e990b760ce82dc928317748d0455f8abe25025d9c2a71757177c33e864897530e9c7734581848a4852172c2ad05ca06742c04ba7856e46625d1c24314552e7e24e83c0973b1daca5d4b9b85aa08ac88493ac9717442432b4b6587fa52ea59fc5730b312c862b99078963f15cc83c906f27592bfe7ea90b494cf0e0423a9100946332cc7f64a2b897a446a511c21b12a126fe2aa863e9323041c6a9498da3d636da4bcce091cda133472c49518ad607824a0c4bd0e821aec8b248f38346))) (q (q (ReplayFast.packedGroup 6 0x302c76043919c3a2edc71841d58b160fdc1d08391069d014602881d5131934be07f8df499cf0f4479841d583aa34ea4c6c0e511ad01469f280510cf202ac69d88d68d93339c3644941931a25040858d2e9d07072411c4e7b81e603f407f8de89cc30a6c1264ce786164f6a66cd515020e36f214bc6310cbe0a5c2e7417782e205dc70144cd8dde11ea196c01d018a303c20893450d1a0c5c002869d0dfe018c1968cef19ce1334978904319b1386e0bc817102ee39ec7484dcd8b2a3452698c5951e5d33f600e86910d3a0ea497b8005082120ae0268cfd0b9e386c81480e7036a3b2c41581bf1d0533fe6e681071dd533ee7308cfa99ab03245d48e1b003a4d14208869d000a33540318cfe99ab03245e68d3119a9386e67e806b1b99340e66e8e1b1cca340c70e4e939d263bb41ab8ef29d270d8c1ae8ee49cb739ec72d4c0b981608ac18485cf0f7a3c5c41584cd1d113a3641581431d0b13242e74e7ba0862a3a730c35f06ce3bb272dc17302f63a1271fc3051c7d391670b85951c7138de183830b1d99388e72283071da1343e7888f3d1e523a346878f39018606fc1b18175012a558a190c321069521a643480dc8037006c266836325693856352831d207d383e1af809d268a0d7c1d192409c0f336470380991799336e5e683a319b60cb467784f1243d382e67293131b71381635681389bcf05cc0bd8e0a9b6348bc0c294710281359e1fe8e651c6a337c71c8db11c0638b41d3869d099a46726a4c7f707fa332c73280330d221c1c34e8d6719d635246f38bcd19b133ae6758bcd1cb5379e6f38d4999ca4c946a44de7899a0e8c1964dcf804205fc0204dc781f635e26d8ce3519be4c946a14d679cf235549928cee9a774f7c9b8421981fa35ba055c1d5047202ac162858d02fe06b417782189a6303cc66e4d2b9ada040c6e9452181f6148407e86651acd31066208d8b01f63952694c3a5262e2f3434e85032339349607e8de69a430d7c91d4cf999ee0c1c67c4d03818a2f3227cc5090a0613e45c34431899a10c241fc01f107d33ee77d83631dcd25164a080fd128933ce7138ed3060e3b22667c0991b9e02640838ef8999b333404a809d19fd333666e80991c3921be4378d41011a3372665cccd1996333a659ccb31a99332e04c80931995333e674808d1a99333604a809d011e333a664cec106023b62003c35d000d32de6e281031aad32d60868e6a9967042c726470982f60c043848cfa994f3b1c1808ee0993f03ec6cf4c9b803e02840204c998a4232566a0810d1c45148607f852090df02540478ccc8d93235c43780f90a4117e62fc86c88b430464020459f8b4214742cf41f38aaa174c0f94c939d92389c1808ee2991f35b407d8e26991b12846e981071e1123ae115822511d5322e29c854b078532268a985d9240523be115822511dd321e87f851091cb08944724c81926a0ffc49e4c71843631c263dc589281131d66fb80f31cdd31c68b98309060a38ea635c5192a860102633c3591f39318e011836b008125763de84ff09e22572048c091012e332a62ec10d1aad312e97d80dc980b08ac3de4c0381f636ba5f6c22b044a1f125f4c0ff1ed92ede1828e409767082c0be4b9d9c6e388c1828e42951f2a3c5ce817902d63a8a5ceca8f1d3205bc7634a8f82da05ec0bb8e9a946305eca10499584ea031c304499189fe51f24a2cdb701f634d24a0c10501e62632488c0f311af235c081899091af34bc0868dc2919703b432448c7918e232c69583a31a41234e33b85df0bf6191429a866d0942187c467d2ad0c35232e1d283a71f19231e7c48d2707523eca461d549079e0f2c6cb48bf99a60f3469248bb86be2f320dccbb70372312a3a0c19d0e8122de19280169167125c981440781aa1ce480b84071fb504fe06a813e915702c4a6c48a5818e10ec22648998b7a17342194885885a383c5f88e1287eb151c29f83f491030da406586928e131c241ae836306ce3b5c76a8ed9063a4bd407f8ede8e13030c04a80190d1a10b476e93011da9001e3588709000d21de12282a90bb6300a437cd3101f636c2434c011049904a6094816090cf455407980fb1a75215e72c83a919d12136829853b261d210e1b2844e907f0294020483b8712161c1fa41838042060c020482b824e050a413c4ef17391f8629d8535003e008c1fd42af855e1f823abc9410eae3fb240fc1bf099a1ef2407cdd31bee16546ff44558a7a14d422a47f7803a006c00c8cf28fd7409c09647e58be609923f0c24528fa498427786e90dce188c89686d504ce28c23efc01504991f7607d8d3c8faf277c1218a428fa7082467a854e8f97178c219415d8112021c008803b02b91f1e0798e2682af07a426b814f02ae358489a80871b8e028c0798e148f8313bc89747bf848a0aa414747bd928a02fc48847bb82f21a4a3cdc5cf08660c9c026478b8cf20f623c0d2690e7d1d6e99792928eb33f7454791e0886b17ac82f87552376136c21a86048e8315dc3a0439f8ae6066411582cf0556194c1c592170eee0e7a3a8c79f2aa11c8e1228a2a8e2f0b3c8338ff523c1062e0c5818703b91b5e2ab876b073e1dca361c2b118091ae61c0857322924e543da4293833252d437482928acb08ac10e8994875f16cc148438b833215cc115946f03890dd629a866c83ef01c49fa91c2838f) (ReplayFast.packedGroup 6 0x3ec6c342379cbe39e46778e391cae25e20fecccd19f6335418f8ec081d3329c181830b1e49006e22982850035015e2ca830b01d1006e02884a9085a015c229801b0d9e14440fe8bc7018608dc14b8e371a1d08de2888236852f333414b8e2301d303a445d8d14852f33341b385950e120a5a0fec42d00ae114c00d86cf095201440fe832d01ce054a196c0e708a60144254801b0d9e015c21681fd0a22302c11b80c31a610c7e0618ccd065a0a5a0fec5111a5e02ac6238e6501ce02a62088cd90b2a391464a897919dd0166193804d063e1caa02bc01b0d9e19e422884a900a210b4094805701ae0d249a1823903aa0af40d391d106a24a6c5e593f5181a173445b405780a212a42288679003604a405486cf00b2039c02b8d3a80b3014425484510cf2006c21683c1025202a43188239058a15b42c686750b8201642e28d3b003e515c0fe812d273a0372094c6cf01e204a4162805703b502a602884a9085a114c00d86cf0a2202ac054812906924d0c0eb81ce8693039c85541299fca42b411c40a9885a114c00d86cf0a2212a473280ab00a219e422880a901ce04a41a484039c9a38c417d8e40869306d43fb81d70862014c052883f018a373c1198e07010a0f241a48ceb0d221a3434787210dfe1adc2048cdb074e33921a4c09919c60bec67041298d9e144473283c10c6208e42b6858d0cea17142e08c9b0a22100c11c81e90156075c062801f28ae3a0c0fe812d21220d440948348880738b47148e391c06207c66f434981561fdc703868d0d1e00cc37f86b70e1e100c1a48c33110a3842201ce4b1ca24c1c7244129880a100c02d834914a102a6367867908a212a402880f1058a235c02bc0a5107e08cc04080870026015c050c34f29e9016e7258e5119c610fc37c401b8cf21144254805108a618c4331865f085e10a421683c10152028409480e703ba15b400d8511267e1314815829b00b5006e07381dd0c62006c177829b01ae173c83a8bed175d006e06186311842006c11bce1b09f208dc763401b83ba2634666801b10560c2c67d401b81d20d7c5e6801b1a2920ae6668e23003716545d4882b00362f3467841298cf203c4094851b02ce054c061895b06be33fc1858dd9020e3cb24adcccd0696256c5e68cd701f2344a4adc0f31bb10a5e75f8bcd19ed04a60948152846f386c72d4129999a030c09482ef052e013464b92c9046e2f341d18bc100362eb2094c0c30cbe18c41628c2112b6173c6058d3102ce04a45474c0b8d92302a698cccd069603a45e68dcd19ed0d2e185832d999a3352050c0a900a212a421683c1085210bc32f86630cf211442298631065a173c05080e7053607742b68bc7267e016e730801502560d2c2a78ff700b52f1e0ee8d2f188e39945e38c9b993639b25e3ce251c8a32542ca80c51c7e33f467740a188a612a4054832d085a10a4217845100a203c414b80a0865b131428892d4814312a4697865f19b20cb428d933f02ce02841e48411178e03149ec4bc786be1fdc675869108221c841d18408814318c4050834a865b34bc7328e250fee0cb472240a980a212a42168429085e197c228845326b6314c61080a9178e039c1a28d3a978f054c9ad8bc709f2302a5e3d35b178e33a610182f0978f02740ea8351128224449ed8d3701922f345e34c538c620bbc11c82bd01e24b6462940a9885a114c228935b09523994214842f00a2308405580a9068a332c0eb8e6919d238c472c8979818a33f20ebcd67018a3522054c42f0852114c228935b18420144254842d078219e498280f1058a06d40eb80a92a2a36f47348ce91cb225e422d83a915f902a6055935b1cca1fdc32f8663015210c4196c0c5065910c67168e391c0610c466f432d99d61a3434d8e0b07462f341968cde815302a48958cca999b026c6664d2f999a027c04b8ce89a07004c06e4cb589e213fc5484c9b9c823964674881f1c11314e14d85ce988f38946668d031c2d30869fb92a12055302e07980ff1bf52f9e1d0836f03a92ebe02681dd175e311c629881f18412e1e13d93da928b35540858e5292830d645f346c98a02141c27b8b868693097c1318e0c83b725144a041cf996a353208dd2fd0b9e4aec96a40ab8a22379c27c8e388143131c8a14051893e114c14280e5085a028422880511936059c254811b02a5014621680a109520144229839b00e2114433c8c9b243602ac0e78c0b0792059c9ec93e31c7e33641af84090e4203149a241cf80e20b1485692d6815708e4856820327b20b146fa8e3d020a36d2050c8d70cf21b240558d3a80a3039405084a900a2054e0798d2e80a3014405084511936059c216811b818603cc07f8def1c1e37e2074cd311d7d028607280e900a2114c22884a9085a486c0778c0b0722162c9048631003e326c0279075039e48841f883c902ce02849ec92d7018a07a40ed81830a22135c1a480170236104400e835f00661a3c39286b70812054c1d18e12882339740838db883b7059c7328c9503220564105834f062e076c00e83a30821076e72e810f1c91073e0ed81cf027642442a74c959c42165473c4c0b8722027c9f140e980a248242288c9b04664b5a028cc0b01d234ec60580e900a24f6c6a28305192937d622f93b09a6f03ec69b4bb79c6e2edc7884c0b80a21b2446b4bb786123b024c6ce371e52)) (q (ReplayFast.packedGroup 6 0x4a400d80ab012e0dd410b80ab00360c9425b4375803602ac04b8b89064b03ac094c42d003602ac3c18453012e0eec1ba8b89096e0f6419283910f061e24073943f025208e21c8c18522b6310a1bac42f085a006c0558783012e1c2425580ed11960c941e088c7118627aa196c6490c9616dc1ba4125820e3f1204bc01b0156025c90d812501ca1e22094d0bf17b204a4a25412581d6025e2168453003602ac04b83c10956105c14281252326300a092c3c10a161d241ec863101e21e240438cf5217e516a04bc01b0156114c04b812506ee2c2420c92cf1805049600d80ab096e025e2168453003602ac3c184ab01da037c982809709de0e440ee88e0812f114c06f80ed085e006c46584ab085a02ac3c18709176e2f344078097065a11dc4638c530d9216540928ed288ef011c7c783a925ee1a7435087010dde0ca423b831908b63e8a629c1071f6d2c261bb8b0890d321a47c94c4f81ce075a623cab90552280a1ddc37b21f50ece69d8bc0842f0ecc1dd8071047245ac0fd821692630c147a648c3918624c2607c56924bd300e64c93db06162f02433c5db10dd0846108813b10cd0e562c584ab17ce028c0408013072a53c24bcc9791cf92f0662e8e7e973f0d14101912b05e24bb48f34325864a45ac6514b89896e1144a834b7b8346148204bc097199d2bb604b80991df927ae57689eb056e512a584c0a7083124c67db810d1b3d21be2aa93372a550246048886e91c3231c0dc893090d30f446cc478991ae24442b6c0ff1bf9048647093e2815702ac0728121085a2e7a090c0ab01ca125c055801b0ada44d424a94e101ce04822b6c495085a114c24e801b0ada1324262853f0b824adc601866f16f61e24584922f16f515b62b68669178115b6214842f08a602ac00d86310b9e15b44348c868adb02ac2148631085e173c073801b21422e246238bc10ada19ac6074c478156006c5e5866f10d30a6c4344b89885e10a424e86310942006c6d88b88837f06fc1d28e9498670e9c1d18ce4984354847234b09918e30bcac38b08981f173c14d94e2981703f47714c0386f64cfa5e0c4a1003631025c4cb891806323c2ca8bc0926324c44958c4f12592f0664f8e6e815702ac24b84a1093a006c2168bc107812f666d780fb1d012ebe1c4934a8123026c0484b138ad6078a50fc5951f0127d621680ef0781219e2b581a503c11d2629a94b6846f098c1308f26815702ac250849708a603c44fa801b24360a1411b44f99b3e040c6fb43258406328a11bd517196e0c1ca9141d798e233ca055cbd908a611449ad80ef094210a42178bd9003602ac87f85ff18a60c92055cbd908a6433c07784a1092e10b424e801b0e1208dc31b94bd17b608e40eb8a1f040602aa0ebc4f9178e080c4338baf18ea075ca8b80c90e9108de1538c0b03a20af45898a1f19d202ae6659183015608da589c0a9118e2f1c3648ce900b6545c3d3827b21de2bac57b8b0d2a162c4a605c23923ca0b125e3cbc71b8a041472a4a1f943e394c0828dc497b3125c2298bd906f6302c28d803b0106004c985933e9817006c2508bac97b31274250801b101e03cc5c44bcd9a0e34b42ca8d26978f03cc07e8dec8e93027498f83a30e9211ea1f5c3eb2a752f0690d8bac976f3ecc78285951f852ebe8ab80f31a6d2eb665b80f301f634fa0fac22503e91f1e3e38dd29723143c0204b89a05a389a534c0f31bf1287e07e80f31bd50f0e1c48567078525e607d897880bb0e3c02e46e18bb64ce2084cf6b1bc604246c043bf8a6e151c1df4211a0fa435410842818dc20a024fad21b03b526366708cdd060a337a0ffc1ff047925e607f8daa92b74fbc1784941951e1a42470c0ff01e6374245bc0c9181d22161858d08907f4adc1fa440387124e620fec1fd080520ae1d28f548efb14ec3be481f8a6a51e2395c4ff09ea2c22384c36f06a1138e1348a68864318c49fb943d0642138a37cc56b07851b2618189f48cb706349d7401b895a006a290c58d042511ce115890304e223d2218c22b044a23821a5c2b711f10d266bc81031bbd0c962148c20863f14ec8fc4303a1fa13fc50f42fd9d8a37240848d628423005c84b832483fb0c7c78e82fd1e2107569438cc906160c0c78e41cf9ad63c1a0a9c4ff13e904a6054910f055a5512092c2b70151046e2aa928300b502a65c884731711016e2ed952a80a3177492a401b88a6006c02881870515014624f805080af004406e405180360144229842d02361b3c1c89043085e10a4254845100b62a3c05480e702522edc8218a8f0252030c208805720862a3c09490430d9e04940a98ff70b1607545ec80dd069242da092c631007602d40a0843100a6049494d865b04220374a75913482a7464c29041299cca0d2a054c4a908222a3c05481fd02a6030c02b40a988222a3c6238e650151016e33c86cf030a04a40a0883f01ce00541a78d3b27b635146a893d7039e0e9c17d805a87230dec861411b80360144318865f085e10a4746811b01e24b6436485ce8697104462383911c8a32542ca80c519de33f472f411b8c62006c32f842f0852014421684a91d1a410c07381d1057a18c408d92fd0b9e4aec64b92d101860d2c6988c648d930a6c97e4431828218647424411999a34ba00dc49f00350cb636489411f2e0d5c7c3431f86020c1c7a7429781fa) (ReplayFast.packedGroup 6 0x40ec1a64dbd99d241026ddc5e724ea18226c8cd911f5936e69dd803f2a0d098e1318ea49b2316547df49c78bce17cc4e34a9184f6292a477c8ef2309027e04f8692940325ac13d8988938f17bc54848699b2221a2271ca01138e138a6c8c3cb079e3642678cdbb1b723eac1b18f8497d7165420644e199e213845f54dbb86ca36ea0b2d1a72092083a042c16502c6004401d80848fd71fac0f04dbb86be0d9c7c54b9197224f326dcc36106d23e1a5c8c50d172115a6803856892bf0b3c4af4db784f646124d6c4f509fe26b2349c3650d2511361b2844c92eb10c44ba4569834e15a440f877d0a9d36d621d8f649b6327241388a0e9b4f4b148c24a01938e28026ccc03b05052f4e2b58bd29b1309a413d8a749b0f08949f34d818bce09ec12282cf24f648aa384c2c904d248b21a9c70906a535e687487bc8e57154c395424fa25a093a64fc41d193d35266a48b4a8b5f09ec2d74d6b821a35e239dc41d0e75359e4779259180935562b289329aa708744a44d51872a268a2d4c4f504e20b449ea85a9210935361388d4c9a6334c44e58271143134b62f88d2c9a9b0b441864d4b8ba6176c5074d499286281c9c88a6c86a7440c1a94d45a9aa41ca698c27b1a6134ee22984b29a731624a0e4d2d8be634b210ac589042934de27f87bc9a6702649e54d31943209a453f4d2f984e2ce25c6d1b7281d06ae936859d00be0df49c5417f82fe06349fb40b5835602d2054c0a91719143e0ac850f279907d60ce82cb03e918162e9860492bf0b644af4d2d8bce29d2692c5e70be22b1268fc40f096d10de2e984369a3b09ac3734437886e533a68acf5b08723d62687c58902b613b2558d0731561093e3aa85d70aa613fc1278a2a8a3f3f54a444437886e147a135c24304d5343613493649a13161c9e6461f8b8a187a67fc6870f52474a67dd10d1a3d172e7b384391ed911062ab844087a70cf41e945c18b82172a2b1d1530c76158c3de41f389ea07ca39dc3830e750afe15f900a99bb0b3c9598656973b33745ce4b638a7e2d8c1fd4cf98a9a51a267bc5c50c39152e2a58ee2999b333473d8e5099bb337478a830b1d9d33d6083810f1b6d33ce8c7923499e30dc40c14cef85ae0b34169897a8f374a3c23845cb8b72172c2e4879a99b333646df81051c9d33b60c5828a99d704146724ce983464ac2666ce7b199933966c481031bd1338ea368e1f1c9e0c2c76d4ce183f60bda0f3c1e700264c6a66ec309060e3b1266dc36306ae3e72442ccf90612221266cc0f31a49335e84b90d699ab362407d8e508faf2fec3eb43e3876e0f8a667c55b0bb24e1a666c1051b85332e2e18432999315ac3be90a5078a06a40d290d483bf077c2e7460f80523322305c60f0c16173a664cfe7017532dea58891684270d747c84049809601243b9412d825a0f1a05ac15b042501be03780b4994f179c9278606993f15cca4584649237246c55489d9272228f2391c62d0e45293e1668a4e856715542b982b29937158c15945bb8b76170c30d4c95834a005a649c5e11f3d32263438464990f042c6a94bb9809a0ea41d18bb898eb1b9c12dc6d50266096a632c5e7059e0914a598fdc84233ea41084c5d9a6603ec6d946c3859a1b0c379951c938f09c413d89c698a7007c01183a0989342441fb4c4385ae5612619c30b1e89300e8838a1697f7091c12289ca97e3561c45642058aa649e20e4d105039107ee0fd82050a9d2f9e6a880ff01f6369a5eccbd9020a042c69f4bd99b16040c6f648d791ae352c0818dba91af03cc07d8d388fbb244446b80ff0fb90b7611282dc97832f0407f94d69177026445d4b9f8ae63122363c3590d8d26ce9ee8d4483ff02644d9417f82fe07fa488c0cf122104fe170813e9713156c64448438196210a452c35b11492cb6243917e873f155c1cf4b2586ae2fc20b4c169243d2c2615693a28b0705a49a845338b0614ca1e9c57b07a501ae04a806a8d8f026436346418bb61902534c57122c506be31981ae943f03f478e49eb948e13c456c48e99c32042c07e8d408a97287c7ba454985ae1522161c2c3241114e629c854b078904b60c4812c85ff0bfc649436f86de0d32470c56b063e0f12465d1af0589215ea05910508dd1e267db92291e111cae9fe84d082ef05dc70081731c2d1b2649486d3123101fe395807e876b1b249dc4209864e0134106820907691b26364848509022c92364cb2d09162d322b6d06920de2cfa217c42f17f511de92d83a707523ca2217cc3310ad0eee7228e3087673d7c79d83071cd50e56112822b11d10e4673b8e6b074e33b2126c235046601020efd2fd049a04ac0ef437585360bd2180d081261d085e1d183a719ca34341808d1c8253492c2ce40ab8aa615643de4097812e03fc53440979b82041c73b4067803602ac04b812901ce436c875828500ce17042e2858b2606085c5cf83b2864b029c85b421780ce02ac00d809721d60a1462781298156006c0338125825204920c8d1811e9904a6079856c824b37140838e7e80ff44dc5864067812e126421680ab0036436c2db930321d61e0c2558be7072a007c051807f041642fc10180df01d6114407688cb00821444142880f0322019c1e088c7160a117c0928ed30b2a3d82033cbcd036a04ec00b8317008e0f044638067160a1a7462b87011eae3dbc1b18328812f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x258c59487bd15ae2d8ca358b93220e2dd25b1c9f1073e289a56bcad715b627844dbc5d705b615cc4db4b2988862ca45b18ae313a624945b8d39114952d8e5998c2712522cde16d937c966727644ef89e90d722772594c443059a2ca49be8b2d965a27e44838a130bd614aa596c2cd08864df44c889b5129e03543acc5eb0eb12ca616689d30d16259c883895492c7461459485d5165a46141668963180628d24b1c3412582258a596d18513c62b0c56f827b0b7217c475c91be809b019c8c28b29009a02ea594cb7315aa1ef45aa80d509060b340cc841d202a0e04585404d80ce12f42ea8b29141a285c02689e29653019c8ef944100ce2c7605f89489623112c05d49b592a6019c4ac452b89fe08ac94089b50f3214ac94649b784f636ea4dad281274a1e624d8c2b9238208ac84e49af817e02ea4d6c9ad099626d427f89b6935b26c44d689ae95d3539c0d4c1a919290ec61db83b10a9d2a9621d84391e6929f67a580ff1c7506060c093c08b7316e4534c489091e2d2a2a3cb290a8e12245944a61856e27124d4c271056e090c12b499b85ce53f2475c2ad056e278a472c8eb135115962b288e51aa9166e27783ff0aea166a4cacd15087e36d24c6c9ab044a2df245bcb3d044a266a41fd45d0eed151e248854687ab42e41068750820304041ea47d3864a2f02234c0a7232500b601684688f7700b4a1b41df805a077a3cdc02d19c10f8e01683e28c1700b430541fb805a07ea1f5c02d07d51e560168e148ea300b43e94721805a30f225dc02d09751c2601690888e0300b485746e5805a514a366c02d248d1ad60169400885700b421543dd805a0f7231cc02d207d187e01691a48c2b00b466145f9805a1e522e7c02d2079153e016854e8b9300b42e745c7867a2cb22e0c595062514de29b91848a170ab428545ad8b16312223cc4790b5916e65bf848316d113f630387bb0c1109f62f4827d09fa181a2d6cb6f09062e0a2a3c48f163914fe2ed85d913e114de5bf8a7d087a2b32264c5d329321e943aa87a70ed61554942863914d24f4ca07816b080a132228bc489037d11765c6845c8a1f15cc36689be88bb17a422e450b979e1d42264c0cd0d25131e2c284408297052c26e41c9994600b405281c8898b1daca014479891252b222ec571291d116e9ed89790c06116c07f8d4e88b711e4738444b84e246121fdcccd1cf633d21fccab707fe2aaa1fac491091e29821dfc5bd0c3d0ee66c48db0874b0d9c5f543a3855236020bfc03b02fd0e2e2408c9e86f70aa43844377819e33aa1b7c79b0f410d862128c92869b0ab4372434185523192017c577005d0ca6155838a816b162405a42df86c2336a161c5890a1d06fe23a906b2176168c1c085ad28ca11720afc35f1a5104762f68994815b0e9c0df407d86b601f2026c2df0bf100be1659050805b00b4026802f015a057c08e40ad815a0472017c02d009a0c9c01783be82bf12b42558dc50e4102b601684ad197900b64c6804d064e00b401080230a2e02b408e84a902be0e6c2858c1d07721c049618bf082bf02b4016811d0a7e00d40118547003e12741fd8039083102b6016804d064e0efc08e801f015a057c22583a30c2a304a0afc01f00460fd40268327077e263428b8caf17c60e8c0af8862815b00b400f802307ea314465c8aa510d221ca016c5c7015a55ac01684a90b8100b6056956b0b7214dc804804d064e0efc08e849f058600b422580ef177100b64c684c50a2201341938c97077e14fc2a38c1b195e00b419492b707e10ca626284c706de01341d1898d098a144419442c3aad6127c0268327077e263426285b90a2214dc8048ca9197232ec22583a5177a0b0c5f0883f079e0d042648c2a868326342628b33166e13d459a40ad823a0d042548c1d06f60fe408e8341009a0c9c2a38537098a131c05690cb069a02b420b804d064e142c1cd84a9093a151c2e4846b06ee1314955902302ce1c0496190371982561c5ff8c2f08b502b6254849d0a8e0ddc026872107522f0c05686b516c51c864c6844b290d1c06016804d194a22dc63643f9823a0d042548cbc8683047426284c729de0dec1a0804d064e0efc1fc8c1b18260e8c225c98d098a01fc58584cb16210fe61bd8341089600b402683f917720e8c95580f317ed0fe62a3853f07e21724235804d064e325c1df898d098a0ca46578cad00fe2bd4574847f16010ca64c6804d098a0fe403f8ca1197e0c6497c94270651116e22d8b70889700b41bd8341009a047424f8dc5009a0c9c64b83bf131a13146628cb100fe0fe64c6804d098a0e8c6e38b0b16221c84265870107f232821bdc98d08950d0608e8c17005a0dec62884b7256e32e42a3853f193a0fc465483cb19760d044c680670cfd0d060268319131a46141a084f31669314624f8cbc86f726342628c9106f631448d1830b18d1371e1d1840c9b8b0e8c6584dc3855220ba5f8c04d064e13146178bf0899313240ec8142931b114c08e445f88be482c90747cf8b1e1f3a442c8851319145e01c80370a2d1b26364896684c72a7c1648ae284bf097c13144698c6611a26d9c14103b9317608280fd1b65157662e80f30206350a205cdc71c710d061ac83410aba102a11bc2371d5937061ec8dc098cf0d9c1b28c669b83178c05e4dbf818e030c0628e3283c70774a4d81e2869b) (ReplayFast.packedGroup 6 0x1ae2b9855905560664194822b20aa070c186859d062205cc1b380c900d5191e59085b1a97a23e2240c2db044617c424094bd0b622c2c3de953920d116c612282a9044617c42d88723083a1d344998647125d1d362ee82a9048a31d4a404647844617c42b98717019e19f442644818be252f42ef85f1126a5204a9790f315d61ee432a847d090245bc58145df848a0aa42d886d50bae14ce13d8256876b276416d83b515562aa413d8c19154d0ed62ef90d11235088e16e8afb044627b41108af9076a19f457b8af505ba2bec13d8c1915e10ed61da822115f20b044f6936714a62eac4968af115ee495c57a43b593da2bd4551822115f20aa416e8afb0ae64d9c496911714a50b761108af90cf2294c1699367125a0b744c9853315ce2eec9398af715e63f1c57a42dd84422be41da82dd154514ce1108af90cf24d9c57a822115f2264c1128a5305a60cdc5778679125a08e40ca855918aa14ca1dac9ed04422be433c83b515ee17ec31bd4f90a574ab489743b5859a088457c8c0f125a2bc44c88af4844314ac57b8af50aaa183c55189ed048a0ac42ed83ad15f618dc11082cd0b1a0c8caa683b48a5714ac57a460f95ea0eb457d89ed0a562bdc33d915114a634344c9452b93da488c3d287550a560eb457d827b281e2bcc529853785a609aa295c5d915e114762e985e71fb10eb61d68af4885f0bac2f985db04860adc134842f0c76147483391e90f6510be175879f0f563f547fe91cb01fe403a1d6ca53275a1ec4342922313d90b7616082ef085d088e16a8a5284432be455182ad132606744328a53048e439437490170d961dac378852b04422bd411285770aaa0eb416e8d8703ea4cd42ce826d0192023c3a64221855a067487290170de21b9c3aa8d4d0ba6533c9b5811d04460884a60452b94a6264c9c78aa2885f27b421785370a5619ec7a94537856a0adc154892d15f22a8c33b8646885f10bc295c2d314a510be4f6842f056a0adc154892d15f24ccc551442f95ee27b413d82851e190ed606a8aee876713d43b2439189e630a2056c79f2a55017e20e8483080d013602f804d0cf202b4149ca9b042f02fc5b440ad88a6017c8c2804d0cf2127c22180ad05820a1410b853705260d042eb8ad715850a4e4f186d313a1085e982916f0e4e550430780bb04e23c8a056d4c7230a29a405681fd8bae175451040ad8ea602ea02fc04d0cf212b424f84a90bc64344229844300be02b40fe82c126e63f44a6387bd097a085c4838967136a253c27f862b083a308c48c42178a7614d43de8573042e0fc419a8b3712aa1a5c4a5421785820a1410b8b2d23e9085e1da8c81076507f647b8929124a09ec2eb85731b760b5448440ad80be013433c84ad093e12a42298293015a27a45718c2715b502b611585e321a20b049b98fd1298e14ac056839107fe151c77c90cf076502b629d8535269a0fc490486a501e210bc5d48345219e2f6c0fe92e1042e02b4415452b93f22c3c6138b1a872328146978b428527017c0268679095a127c2548453088614ac19a839105824dcc7e894c70a6a14ec14983f1136e1ecc9d6948920e6298a4dbc5f105821d544db82b527223f741da89f51c8603cc1c58381070629424dbc5f10ae6274c9408a1513f627c4a6a9148872314ac19a805f009a127c22984430722471c1498a2f136e1ecc3aa8a0f13ca276c5f289e0941f34949c88fdd149526dea448ab08723114c02f8d250a560cd40268679095a127c25485e321a2110c4db8ff707420a4c9048a0f0f661d541c889e5166627821c8cfdd15562b3c1c08481071603cc1c84a0f85b641a24dbcd250ae626dc50786511432122c1494a19956e309c5594a0f845615643da87b30ed61d542ce8fdd07f126de4ee89db1a8a2762295c05f009a127c2298443298a15cc1158559052617c434b89f5136e277c1609373142a14ac4f749f59432258e9c88a7e8d2f17c48a48481083a4172149c293141e4e4453a42938ae608ac2ac85e7052627741609373141227b4295c5d509fe4df429582fb24f10a4e613939114dd017e02686790bc6434422984430526017c16785730d2e1d66155855904560664194839f0ca649b490c80190eee012c18683111642167404a80c90ddb018c518869c8d2f15cc34b89551206252c15485f10dd91a5e369834111e9017e146804d0cf2178c86884530d92114c2f1804d0952127c33c82930d2e434422189f5227a1d6402f879912c6289c50985eb2501258e6138a8c80bf27d43ac913d033208ac15586bf038a017c1e18963151927d60cc822b0556110c37486e70d7e1d540e2805f078627d44b18a271fbe2d6a4faca3922ca2e4a3acd13d153d1a5e2f190d10eb2066411582ab0c5a1a5c5c08a3916862e4c1c185750abd1a5e0cc85590556178c868869713ea4dca34bc62d12c62de459c8b0f144e2d6c23f83830aea0ffc12285d7083a17ac65586968eb30a343644293809a19e424f85e321a2114c2218ff1260a45bca63837d019e0a9c1498b29120e259c3ac894e9653066411582a7059a109c80b86f1277a0c323acc2cd0eb10a4e16785730a5e0a4c5948b2d891e124449c4b29859e1d6c2b98cdd048a23d2026c5e30c92191429d804d01ce4c3a026c5e30c920b0415383d921a2114c0264ad789021d4c524496388862cb2026c443009a)) (q (ReplayFast.packedGroup 6 0x347414841b78aae534c93b9402811b3fdc1eb83d3011a182c03381b7092a07d494484b50962046436091b483eb0f5c62383d30552284424681b713ee0dfc30583ff1b8602347e684950cf628dc3b08ff1145a17fc20b86ce836f0f5c1e98dc308be0a9c0db86ff03e9182e1548a328beb186430543d387ae3fdc55c885d08be0a9c04681b715ba2ab41ff837f07a619ec57085f50bfe2b1c523848d0ec117d61eb808d092a3fdc42e82a708be06dc1e98ff10a862b7433d8ae115722ab41bf83ff1f9a19d455c8ac7091a1d8452384179872048c950895a87a72ae4556837f15ba0ffc24a8783158e291c24685f513d60f4a046c2f501190f5e15b82ad13ba02fc4e14215a9da1c7410a41b7836e06947e641b78dca06da10ac57506fe0ffc1eb41b780e2458420b90a5230e4a5a046c1f5056e0ab40468ff713b502360fa82b7055a55fc046896d08be0f244de87b50d3e1dac2aa8225287653a40db408d855a0adc22f82a703463fdc04689db0afe26f434f87b50aaa1dac381821513b91c0e8b090932889085615682b713b6315c0db83ff2a8e086c10a8a4683eb1a8c0fa82a9059a1a9ca5c845f03460a9c1e4857f0922023434f950d0f6a1dac508870313ee4584819944507fa28b410d926b0a461672381c3ff0b6a551c10d8215145907d635187030d4e25dc0fa8a032816033c3ce89d483eb1c0c4bb86a70d46445403d8a110d3e528482581f48e070aa435146ff85ee18cc1c6856b0f365112046d21b011a08d48ca9105261d1b1eabf95808d4f55fc51d46a3949a02fc56343e3905e0ab44084393872645bc319939b22c22ba41f1469f91d628ca347c2ad220d157e11c80048a5f541423a8cfe89bf125ca17443f87060c62155c491069906ae2b985590456066432982ab06521ddc0d54319855a03541d782cd0f3e3fa4a9586eb0b4e322218bc38d285a45c214bc1071ba90a1e14b8cb284a74dcc19941d9859a47820e9c1d317261b242af8a3883a719444cd87b50a5e52d44818473122906de4ed85b513b101ae2b982cf00d641e20bac443299d05b61c0838a827b16dc66540c1818235ec01b828281830304010886510190306006803702ea356409e80c103b2074c6c18305000903066698037001a05d46ac813d036a05b40108865018a36a40db8d5701be34fc08380b71b5a0304353869b03fe12946cf41b7836e0c1c6c141b7806e00340ba8d59027a099c0e8929e82eb094c6c180ed01ce355c0798d3e82db008c6cb843b087e36946d6849d1b3e008c6cb843b1b4a00846b0816d018a10b46c689930dfe22ec5f98cd301d6355a0afc23d000903361b280cd0d1d02360ee881f19d101a6046801920364c92025ca07091e2872021c379030500160258069000a2bb4143400580d2037c78281751e0212c40af80051dde3bf41b28dd300863bd40db80eb1a0e006402386c700c635b434e86a1003e028c39893550e4a22940b3840d0a12432478541b7874e0a1a021c06901be3c140ba84b11dfa06dc69583ed263251d46838043262906de03480df1e0a05d478084b102be3bf41b280c709bd001677e8365018e1c0c2248005063234ac3978ef526321a6c6838aed25ed057e77e8365018e374c21d8ef501d6341c5768047074e018c3508725036e10242068eef079234840af831727063c2a143c0eb1a0d06de97181031ad905d606f8c8c80d31294784810701be374a025ce2713ea341c4f981130f8e323c4f680ff1e124d3c77e89e500a626dc60580c318b231540738f051da60e9c034816702ea3c2c025873305160a1c30088431e0101a634890290e8e1a8a025c69f0e1601a4204840d00c606dc2ba804b274d05d60ba816f1d0e2ecc74e49f5822603943e349f38226313c3e349ed8032039468349e586b20d7c77a92e31ddd26de045809d01060f9477e49b5944a285423a89f0932736a46c68b251b3d0f3e1e78d771e760f3479a43cf879e35c41e58d72879f0f3c6734991954a3cca3bac991034e0af43ba8127057a069c3ba90a7030a01c44c985a120460cc41e04993857a069c3ba90a7030a01c431a902307820cc4216842b049a12cc25c865d21cd26460d382bd00e2484236fc14f043a065436f492f90fe224c3b288a28443120c110492d856e2872495c7f9100e20243fe90010fe924a606d83009237163433748f984562572432c2611ac10ef62c583bd08ce53aa415c4970fab019c25a4753892a340c5e44401855a54ac3d3879f0f561b2c80b8ffd01e909fe200827f061d101e17c8fe480d70e7c03543afa02e035416683af080d1d36a5e87bc8e471764a95455f855218b40cc822b0abd191e2ab94028b63402c3de451f817e088a240c58d2a9911ce15482cf04d230443ad86f1294d070e111822b08e624ac83987b10d0a070a239c22b1fee070c497851f0f3d070e0a98937244623e20b9cd63060e35920a9c2db02e60b040e181531756296c52b8c19297a494c1dac27b08e5054ea5e82230be2070c16d90690f6a1dac0b982c1076a10740a993910faa1ebc49743b5844617c40e182db20d21ecc3da876b02e60b040a982430769054e47c89f11756054c59043b58c5228ac9c887bc8387088c05f8a5882e70ed416d82230be212044f990690f6a1dac323848104460b6c4f985f120d21ee47fe87b11fe61ed43b586bf0b62) (ReplayFast.packedGroup 6 0x52f43f68831278a22f2143c4d70cf2125c24a88d911a213d4626424f81d20c1c253849f08fa42a433284970cc21254127892f099622d2127c03709ae00e428c800b001a003c1279527114222443b284cb1161093e2e9857109ea093c011801f1ce6251407d843b1b29093e00f888910e64a2c1c18319050e1f6c42a83ff034e0af416e8c0d2149075600f840a81d303a4183847d03aa19ec33e824f05b22304464888d29e61ec4342922310490b6601180210f8e17f427684eb0b0e13bc43e88830ff20b6499a906f2a19093e0118021110e23342c3908e83ab03a41838023004200dc01c81d52a860e84127888687430c1c0118021074221fc2c3851b09d10e86011802100160034007803700720e8412795268743179c23e8023003e52343d98755074220ec40a844329a50e8623e948d0f6a1dac1d088630aae0f44221c4ff10f10f46010801f167e2c849e7821b0fb240c43fc43a18046008401b8039049f161c1e384e883ab11f443d88c1118a125c46685e7291a1ecc3aa844303a903a618380e907a219ec12783a087a311f4466857f07a2231433e88c91182155441282b70bb64a442f9884087a323341e88443918213fc45643d188fa53343d987550bce0756a69882481d30c1c24f84a708fa0f44221851b2a8600d40118021003e00dc9af84eb09d20a2411e85b70a6a19fc80482c10a920bcc0ea8ce322b203a43018f1b079a35ba421c7e70f8b4e444e9451b806e00e428d44d98ca61ddc5904443908e02fc44943d1aa86008c010867d0f8e17f427684eb0a6a15142a1856f09de0f4446f88d510122f1441843d1806a00dc11e83c907a2110c40187f10ffe2c7c61d87c50fe6470c15e8fcf1255110e16c909f0f6a1ec4896876b0d0a4cd442288b10be630ec2ec93a122a62164a2c812f054e4e4c3f143d191a222e442582d5100e154c2f982250ad90f2e99a92230fdd0e86aa1888c849f129c23e801f2a86199433c849511922304462889d0c4e17ac0ed8383083a033c94a873f0e7a209412788ac860f008c01b83072a8619ec1d088c1118a006c446828b088620921d0c01f00460e84183884f006a00dc01c867b18d600841e5884310ca364c7578f9502de0f447cd80c701f6040c5fc8df101c21c740348d2287a3007c01183a1060e213c01a8037007219ec63583cb108621946c984ad01f6398a1e5c10d060e007c01183a1109e123400f802307420c1c4278035006e00e433d8c6b07a20f2c6ca889109ea224a1e8c0230042007c1e88d5d09b2363a427c0370cf6008c43e887f003621cc40a85c18516110e13d8990860f170445288d710a2213c44d848511762fe42598d3b0886224c2e985e7299a1ecc3d887550d0a1824445830722a522ee44d857f02264ea43dc8ffd1072547440c484f8b82229442888bb017e213a46bc85111be225c45dc4850706008c00f9073083a1ec484184651222040c2568da0914b170445288df114e4c1445d80db08a62ff2452c8a5111220f605f883c914b008c2e08851003e1c748e3930501b622ec256953f11ae1e7c7ea801f11d621c444d848d114a2fe41d380fb01ca3342475c2e729b9235e98280db117654fc22991c711ae21c4a8188da91af4c14011801f074221a6396886891774c1406f84b2914b007c0118d9b1f2a03ec21d95151f3521a606780db069a54fa428c01f00460e84443888310d221d4982872d019e036c1a6885090d3007c01183a1110e21f44398573001a522453387b110c61a1440a8fcb2652016c3ec8851054e01c40d3921090cb008400f84d91abe0f3475948438046007c7d18dab079a3ed23e3c5fd18f50f46011801f1f2e0f446ce479d8f9208ac41445c18cfa19e4026801f00460e8425985c10e5a221c246889a8b83044c3ce88911136224c2f391bf05b61ecc3dc87551ffa17048f6888a8b83206413d85c129a51e763ce801f00460e84005800d001e549c7cd843b1b26040c06f8df08f3b044c00f802307421e74443887f05b61f1c1538fd704f620523e3c023132a2a5c43c479d806a008c010801f006e00e438e8f9b018e10ec6c98eaf1f2a0ffc28d8fa30b2a05bc7788069047e08f4691935f00e201fa3cdc11306211cce011801f11ad057e01a803703d208940af467780ce17ec33b91c48e5f17ec33b91d68e3b21a47d7470b8922121c5c14703a7b21bfe07f80f31bb9085603d82148dcb09c413489d28d3f354c4d146758cf21e0a305c38923860ec4201417f82fe08f2262c5d70baa2892236d13113a9100e0388402882f23bc2af426ba6f64f0c61641f5a44609ac3d241b7892a11bc23685430b8649c2080c4952a7a1254080808d2a9a49c42e1828508da4ec478c80e314f9040624a808d0cf63fdc98291c71fe2033c1be8543036e2d0458c8ae1230a155c4e98a9d280a0dec374876b280602a42ab876b280613bc38d83ff0aea17fca1e8441066a04020dbc495238e3fdc0fa89e715ba2ae45568a4d0bda06dc27f8ad883eb12547f88543260a033c8e38ff70cf6023488e93b1082e17fc36782c705221ba4373876b0dba13140fa8a6b14ba2a6461f8a8a898b28cc50189f713aa155ca0185ed1ef9105e88e84171466280c4fb89d5145a155ca0284f5098a1ba220bd519082e29ac52e8a99152613d40db44178bae50141e9d1e90dcd07d612286cf058e))) (q (q (ReplayFast.packedGroup 6 0x2fc44640038ae207cc43785d10bb2000c45a41ef87c607bc154885c850f07ac005803705060a1c08088a7109621746e1882f01ba03541348dd4850f07ac03281ef006e0a0c00f8261108a20e403385cb094a3082130c0211d4e098478c420f908a2104406857110cd07be15b83e283d74d9c01a8037047e07bc0118021003e125c9819341065a14840f541ef80ca00d401c83d90831070e3f084188127024c032801f0182070c0f7849d01f639d20f7c0930386007c5e041c3803e030403284a5095604347de4093812601941fe88d51062176c3e1815f056e20240e186010f8e23342b8886f023608bc0bc84f7018e44320e1c831004600dc46d828b04f646f444d40e98046008400780370072530c6e08535078e16ea049c3d111a901ce17a8c4080cb024c07481f1006a008c010801f006e019403981ef047e0f2c0028bed03861f3c18341ef812603a4032807303e2057c18c88711012083c454847510623ecc15b922307fe3da43cf8887057a405c0f78861058e499a107c023003e083c44388c307fe3e64143889a8633024c07481f100ca01cc18c881324461e7c7ea93ad10690c6604980e900ca0c6403981f10666314c10781ef08fa0b1c0df950d08ab1ec43428359a4462072199c09301d201940f88073060f0c1c40a842f106d0c1e00f83ff060e037c27c431983e201cc0af87f50fde488c3cf8fd5063226f43fc431998a6083c23e81bf0ff901ce039936705b901ce0f880350016003c01b8039047e01cc1e5800503860ccc4634065812607c401a80370632019411f800504560f643f44065812603a40f8831907a20e6c00f80c1036a4d9c903916100e2470c453888306b20df424280650d4226f408186ef0f62420c23d846087a30f2c9b388de8633024c07481f102be007c0608023001a0c644048baf110e0f2c03881a301f648440768e66879700d401b823f0fda08ac0024319812603a40f883190046007c1e883cb0792126c46143d185b6003490380710e1a48f4a8687b124221a1415392230e4620821e5c0350046007c01b823f000a2fb41158baf0fb10d66011801f117e349a18cc035006e458411f800504561f6c05f87cc850f0c1c21d84a11f59083e2498c5283e3224405f884483df008c00f8763269503a604981ef079603a41ac41ef850e002c006800f2a4e019caa1828710f6003c006800b2a4e07bc43f84f5006e00e428c8873004600847d3843b1d6d07be143820f01d2550c1e5849503de22444468855111212fc18c87a30aa21554a61889683df007c0f881ef063107c6aa181f08797008c00f88c2863303a418c83cb0ff50c66074831907970d648c743199006019c1e887650ffa1254258420f90e602fc41b41f1817e2102074c20f2a8607c418c83cd050e115407480bf10e503a607480bf07950c660f8954305de132c4608803029e002c006800f06320a1ca9344cb85de057c0f88455817e1fea0f8c84503e20bbc0af87f088870b045d541f1908a083caa1803700720f343f884430cde17ec28c81f088870f343f895431082008c00f858b106e01ec0748d85067a0f2a107c20f08860b444224443841e0b1caa180370072110c28c82d103e3550c010801f108e07c44204443858e007c2fd866f0b160ba40f7883688172fb4002420f858e083c1e687fb058e083c1e68803050e1fe4aa18801003e0f443b287fd01b62f621e8c4f10ffd0f363b184550e01083e10782cd05ae1fca0f8c4f503e1083e1638631006a008400f8037041e1d8c22a858d11e6153a1e5c839029e2232074c0230042007c07443a19192201c0a7884a86b3007c0608035004600dc01c8495189613e41e681031be50c6600f80c10046008475883cd1d690c1e00f80231cce03ec0604287892e314a127cf3f079a3cda0f7c07b0181075601b8289003e211c372943281d3356c75483cd1d55024e18380e9049e0a1c049918501260c1c074824f08fa43843d98755105209ec8d588b081270c1c074824f050e11f487087b30eaa1ed487785ef0126075427a81ef100a534c40a41efa9a620620eac87f116a542c4494093806e03a426b8307049e0a1c01c851908fa43843da912d0f6617bc31484a70926024c4518893083a274c14588b50aa613c451585dd28fe0752049c307079200dc07484d7049e0a1c01c8519063211f487087b50ed643bc253849f293a504427a81ef27a6167c2ab855311160d641e5809308121c7c3a2847b01f639e20f7c0230042007c10d87cf07420f2c0f78807297a2fb21e5c01f0876368a1d0c2250ff50c6618380e9049e4334143c47d21c21ec426b84a70016003400786010cfa000414388d10632549c1d088a111220cf439980cf01b60d3442c43a18c0243843da90ef0e3615e41c18891100a0cf482d926b0d2e0f6c0b78367018e024c88643198d0a420c23e849311422244890886b240e22c4a6d87e2850f0a1c16ec897017e212a143c55508fa43843d886850f6a1dac2bc82870b320b74a01821b2446008400f83cb0f3a204ca4f854323850b7610d92230046008400f88150f9e0f2a143c47d050d0b669118814850f13c487087b10d0a488c410424f81d2093c33d867d11aa237c2aa889b1062488c3d390ef0ed622f42b880230042007c616950b09e22024443859904361f3a127c30701d2093c14388d511be) (ReplayFast.packedGroup 6 0x4f4a12ac245059e0aa4a9a825486df176c2b08ba683e715c415681f286b30d941b48f96869b151429e80a70c290cce1128004863306dc06f84b48007000c1c9430780061dd2180c00312510bde0018ae88353000c0d442e5800616b216ec00311550b660018b9085a3000c1b7428980064d82143c00319ad09860018cc88423000c108424d80060932129c0030601094600193b2847f000c2d0420f8006301a0f7c003262107ae0018fcc8387000c3d741af800606ba0afc003282504a600190228237000c9ce40e98006431a060c003254902f6001901e80cb000c12840418006432201cc00322bd00de00190d8806b000c84b40178006005a011c0030081008694192e8803f03fc6a3400f8ae604a2006c55320ad002e7de843b1f49000e007800d0006002c468882910ee2242005c003001a003c167828d001601941fe857303de00842aa86e30a3a0b94298801f13a61fbc3e38819104a17c4935863d102a103ca05881308ea2072010c003059e00d401090f30f7241a42f88896804320bc00182cf00ca0ff401180210f1a1efc4038525297613bc9af88c909e222e201ac7771822212a007c00d0006003c01a80370fd220bc9c8884a806f000c2b9806507fa00dca7988190dc21f6a01bc7b50f621dac342906524461f2201ac00f0006003446887e3112242d43d886851f9620a2007c00d001e114c0058065004600dc01a88d110b220a444887b7057a0adc2e289950506128ca7c403580721784229800d001601940118037006a217441788970f6e1714141884b29f209a4251899080730b6c00140358aaa002c001806507fa00dc00f881110321edc2f885c520d20a0c3da88270c41007e2aa80030ae601941fe80230042176c15b886f2332046c84682250be213bc446935f0ff5003e001864f001a19fc0058035006e0304145801f0f6e3f942e282c7001e001411e8c7b138e00e405d88d1085e20a201cc00300ca0ff42b990690f6a1dac2ce859f0aaa02a2007c00b0f6e17342de82bd00ca003c01c821b18e2429c25580bc803f00dc14580030c9e19fc005881110b609ec00f40c18006193c006867f006a00dc11f800500160a2c3ce801f0dca09ec423401f803e0304039c1031bc10036005804d0bc652f407481c30016000c03981eb001a057c419400d801a20343e6947b108d07ae422800d10b1070e2f1800f00720b0499882531131057e001806507fa15cc9d687b50ed6210c8f690650fa20b042d8400d851a10f48c287c5001903a6026867d01d1024e2b381aa80e7000c16382d5059e4304419400d8fa210f43f3400b800601cc005800d0cfa024c2f385f11125024e0328073001600340e180370cfa0a2c04984af0006007c9ed81eb041e123c0af420f8046007c9a0803705164f6c00182db0c9e335432a87b11fe6083c40e80db0d6a0bda0f5c00305b6019401a803908321cb432a87b11fe607ac107c0cf04f6478445180db10b507ae8e3881c838700d401c87e10ace10620afc00d0cfa033c0018893112222242f3857301b6215438b88188127002c039800d0cfa0194257804d019e000c01b8093081e054c1c0828b0006057c1c581eb1b6e20a20afc01f11262e1c40c409388ae002c01a80370072024c1608c4a812700e4032803526e61062006c065009a00d401c84b501c6192c7f181c28017024c0058897001a000c0af889110e6121440c82b70bb6075616d8b9e82bf003406780031112036c396820e801b000c032840f112e057c23a83ac8017024c067800300ca098406d800b081e003445388d102da21b2006c003001a228422a90b4801b000c23a94a510d61e7c91188128017098406d80cf0006193c005800d001e151c0ea828710ea52943cf82d92a4d0a1e00190730f621a14143838306b22282143c00320e61ec48419295107907563278547114e220c16d81d484c3000c0398065003e0984143872d05a2447c16e8cd509560a2216ec0030c9e0bd2168c86900050a260118f7108763dda143cff704c300d401b80391895075639d94a080e7075406d8065094a128c001864f003e01ca107c855069a225a0eac09300ca128c01a80370072312c85181d5041e222444b84750c1d083e03284a3094a007c060849d004603ec87641f18512075a0eac0650006193c207849a8127024c03284a50126019400f84a31801024e00f8be70006019425584af01263f04244872d02bf3fdc44440938046123c7d0843b1f75000e032801f0006128c257809302be2f9a049c09300ca235420788870aea000c25484a307fa20c40ea925d11be0adc2ed886f2672086c11287ed101215ac038915b227507ae011899083ab236c4188023113600dc2e0415f8126000c03284a3004612a444d803710e2057c454847511be19f446d85c11061057e032803500723fdc20c4093aa86000c0328037007219ec25184af0952146401b8289003e116c0ea40038126000c0f881eb2a8600dc1418035047a0084107815f1182211441488030bee0b4415b8269048615f40a786df1d3e0af43f1415f806e0a0c205815f057a1fbc3f882b704c1083e01088d1109620bc13488070742089474c41f185de0f32001c1eb05ba07c40f58287058a01941fe815f006e0a0c001820f0fde1fc43f982f105924532107c021003e2dea001c067054e550c10d820f0006)) (q (ReplayFast.packedGroup 6 0x2cea113c81f044d049e2f085c908521882084c2c70b7a173414d81270c3242c494e8189174219b485580f1095a12bc21986a507e203c48f7867b021226b4054845b00fe073c8c292c5056e0a5c78a41cfa6de0c0a03fcd3107721b943cb807f017504261a4810909c60c140e7421fa8ce1932107c48f0445082e22f854905e65492100c20116a252f46a4420188f22d442dc820104460b6c02585f314d9012e2b9836f009508065a882db08fa151c5178b510b72103c1c4820f0b0e082c6b4899f25ae01d41e186f908f208040ca8b47043e176411d420f866a2d248fd84f1168d082e2a3858f16a216e42b9820b06721c242b38a6d040211e45a385f30bb25162105c5b9157a151c5a8820b240e0802105c2b30356159c5a7420184021224247894284032564241894e83f713c42b641ef858a117c01241bb89da4e0c27341a583f608e20cec19d0afa053c826875d0ece040c34441838b7a33da0b4c62d0e81012e327804a82ab121c21f4137872a1a7a091c2e10eb503fe0388260814b0fbc05240c38c6a15a205bc35b06b102c60d287ea814b02941f5408f86d61e52023c25f046d010e1df85bd0b8a083c30e40338402328a018c3e70ea20d341ee4025804a00cc01280311ec2041c2528f6c8063010c6f28031004a028c0818d82806300c401284a1008d00c67b38365018e010c6f28f690062346c00c83a701324bfc34e86a10e621a443928167081a008c224844f087614247ae83711edd011e7b6802501be041c6f2404381be0092019c0df1bc900c607580258062391c06180251ed200cc68d8047085a12747ab88c71ec20d7c67e93010e3e102420680f318420f2411680431bc9011e72384b918424d3c0798de480672b040194043a32a3b4a019c0e51bc900c65f48e46804b02747b08095011e346c0128d82805706d41e34025a4360f947b680eb01fe391a00ec01d004a120400e80f31812041c2528c82804b011c604401d804a31f400e84c8804b31e40188c090066010c1b2802500560a52021c019093100ce0188c0900662f440818480806710e40198c82806331e407980fb01fe2fbc5e88c8318fe03945d8803100670074639843b25c631da018c0fd18de03cc5f780fb17a20d1462280ff013a0d9401285ab0a4e14b42d28019074e00cc18587250e1e1cdc20483a5006211341ed86070eaa1c62018c4c1097e10ec1a1401d803a130425e8031190a0d8c1954031803a130425e832b098612f4018835f06ae31e463b80bd188a011c604804301621acc81786ad184a04dc0dd8498808f03cc07d80ff17de2f449a78c82803b1c1435b8047181200741aa803106be0d8c63c8c85016e029c07d8bd0816f130c25f81ef0306316c0aa8c34803b011c6048707003a00ce01280f301f603f45f78bd118de0d14622809b006605ac0bc8171186a3214612812304160bb2021c4bf06be0d8c1ab8c79190a31dc058804305ba40bc61a8c5b02d23092023c6fd003a00ae26184c101d6037c5d88bef008e02dc3404025804a030c604402581be2fbc0158025098613040758c7f1762011c06380b718fa1a0434c92f7099310b4639449981d62ec2240c0df17dd11867a8810d1af911766728107021a34d222ac5730aea2d1220fc57124f1102e2c5870887e70adca69897d1fc10f6636386a684bb035412e43bd8906505a1c8cc2716fd0dfe956872e86730e24390404b8912012a0a6c6a525ce3faa069c0d30cf219ec1ec414b83ea1e94a308a4681a70e445dd839101a6291c16185fb050653e2069c40b0ac211541de84d70b1a0e448c4847d0c0200045208aaf157a17dc2bd8475225e13bc22e837f07e61e9c3cf841f08421c6c877873900ee13740a584db2a5a053419c80b901a6426222ec4750ac2169c88c873f0ed6500c561440b88160ef4563440b8722135c1de840b11a617ec56180670cee186ca6484b888ab12041c8440b8bc20e421dec58d07220ef4aa680bf14861f043b243bd817e28fa1c8c39107b10e4e27984f515a90e461c894bd08160e4c87c90a10aa20a9c1de80bf14890ef62f583bd0baa270c4ed89e311ee15d413884ff045649e21dec0bf121216bc5244391877a125c2058393206a16dc3c18a47297a19242888285054e0e4422a80670906404222aca4712462b544f1914101750e464908acb13be34c43eb839088170f8c1c9c393158e2b146078ac3123e2afc61389dc86ff47241bf8abc87270e4c55e847514822b1413882851e8d0f66351845b07260f6422a8abd0816472452387a513ba14dc52044558726115422dc5db0ba6274a22ac797017e290a205cabd10a62b0c23a84c887b32b143cb8ace87270dfc19bc33702010dfe240849906fe2adc4ed8393147d0dfe240837f158a29044ee839387ae3f843d286d507250dfe24089af091a0dfc24c83ff092a07ac7f883d9148e1d841f1c0bf14950f662ff83d182b630e21e6c45100450f2e4c780bf12f50f1e115855e82e705cc6a043038606274a1d6c22513590e8e2ab855315f90e8664c8341a7b60c144d942b181ba03c212ac12f20862efc9d0423181aa091415892a9252904c62b984d8819717542f382cf0552091413d83a306824b042c0927b04aa032c378879102620c34a69809b0a0a08c21c9c5db13510e2e2aa85d329260cf43af905f08ba1a143bd952b060a) (ReplayFast.packedGroup 6 0x41c24b91931b7e00ec01e84a30b26465420881ad0036163402993b70cf601f45e4831d09c236f43fb8cf1030202ec0a18e351c4a337c67e8e2c8287050c50f815b02f203f405f86931e3d01f6208818d02c250f40bb8143143e03f47908d0b1e3e3c6c00c83a700fa10ec111817107824dd47454177882238bc66f8e33003201f495c8176831b039c94d41818776050c50f859502b703f4792414381fa3af2090c32f0781041e04b801b01f731746eb80f31c55025e33d8284808b2394478852f026d00de07d8218803719940c08037003619ec1428702803700dc0c082ef0cca006c15e80f125ae1f7200dc67b1622006c33d8679276200dc0c082ef0cca12cc0ad8d310472025c3ee812108ea42e42078564806f060417786630cca19e433d8631095e12b408c803723de4b5c3dd8857010214ec009801107e20a1402281071a624ec41dc863105de1eec8f7853b07e20f24076853d090610743158b1105de08e496b82a30482116c44c832718c6059c3cb814311de17ac60286951acd050e77c8eff1a0a03141b280191a65011617782bd008a489c0bf834e820f08e408388f111de239408484750aca0f04631814302ce04dc2418f411a263cec747844706ca0264ac641079b92041c7624037895e060417786650cf219ec01b81bf031a04b611c828505fa23c42b2812d08ea4c14472418d82320bbc16382bd248a0194172922702fe08f40c68351050a073a0dfc037023212b4257818105de199433c867b037e057c15e93b1248a0194172922702fe0d4411b8223047626520dfc1810cca06fc982867b1a6106fe33d8b11006e044c16381be806f12b425781810cbe03ac01b405d84720bf44728137090637740818d76806f48f41e0805d0c6200dc215418181be06020dfc67b0cf24ec422d83b90dca26c43cb890a83030bbc0c086310cca0a6433d865f053606fc11c8285074106fe19284bb0965060614d829901b60bbc1838180834f17542f691f28303197c3328631097619e433d84b3064a05ce4d9828517ce4f6c69893b108ea08ea0add40b21721f72096cd751bb504266ed81071e8903de2fe84ea816b143401e85891a720b641a3815b002d024e5438093151a02d423e8109151204b454585d314de125424b8a7b14ca45740aa838314ae291418387bd139a30dc15c822b04f61e7c3d592630e723ff494a80f7062904b60968a5701261e2c546412d81262a3406185ff0b0a02d423e8495092e19e453d8a6f14ca0e0410a844113061cfc84383bd1489042605a8093151a042424a8a7a8213024c546810917762992084c093151a019c084837f0ced04260498a8d0cf6030c2ff8a8b02aa29148a89169130613bc5e289cc81872a1405a8093151a030c54484f5092a125c53d8a6f0eca2992061c0c301262a342fd8a85016a125424b8a7b14de29948bc87648187024c33d8a8c816b024c54680b50cf6019c8c784b5130604641128cf3000902d60498a8d151202d454585d3139a488c13d87a50f3e1d5480b940f150a17fc36782c726de260c8cf8a4523c2033c06a930514f502d65448093151a19e433a8a850a22273414284f51769024e05a94bd0f7a030c522839f0126295a061c0c30f723ff43d88685139a488c5458443297a2a243de827b04560ad416d830c8187030c05ac0b51515030e22181c3151229ec2f393aa816b02d453d8489037e295c4e680c30f7a0c1ca9b8a448187176c15d81d4816b3fdc05a80cf018629141558a64816b030c52282e7016a502c1fa82ad173e2a1a061d00502be299453787bd016a15fcaa540b58bb62732054d1c300e20c7a050c4ff040901be01d818080cb03ac022404b89c6121c6984045808a114c0374045816a011425981a7014201bc0ee804b0152037c032404ba836012a050c4b1008b01bc0508045018612bc31140c383ba069c02290b10097037c151404583ba410c037881f0142069c05a941b05461df4928846b03ba030c5898045053a033c16383fd025e18d417c949f03ce178409384330bca0c9c096810908f216e4048932d02e6012c5bc417387020eac38887150e721e9c2319223141104b65ce84790b72024423a8201009624b44ca41099cee30cc78140b583160a0a050c06f03ba06241bc81a70a2a2c4c02280a1096a02a42e6829d103e410c6d9812d07c202d417c40a9831218d42fa40a186f2062411f4091841e0884583407f836616e2037c045034e030c33f8ced00de171415180df03ad01be676804503ba030c40f807f20865404288867f00de009203fc81f03ba01fc821950080ff01fc02280c30152018615b867f004901160d380450b8a0a8c06f806080ff0c0c6d3406f92620012030c0450bf633b4022881f043e197c0eb4045903e087c0ee90ab02fa069c58980c30efa18d408482a3044e036c06b8ced01be54042888045007604ec85b8017084a17242e893db276201fc4bc4045834e089c0ee881f215605f4a8085110efa030c589821f02120a8c06f8ced0cda18d40da8db3002a10ac0508091110a097c03784a91b7e011472b8e9305be0c241858f0e808b00644a0869d00c201141a0817280df01bc1e684b284bf4bc4a77836d0965028685b9135064a00f4050423b8dca29849d842379a62138c23a871c839f0f3c0e78d6b1e91073e4d680a9039e46144ff8b35267a)))) (q (q (q (ReplayFast.packedGroup 6 0x19f4142801b006a01fc13d82b528c501fe0da823913a225d4138816a806b178c01a401d897a007415a8a20806b058c0b880bb247205840da801b0cfa0134804853500fe053444c8433028a4cc406b8034829b1a940a6815909d901fe09e86a500fe476c3d986dd0eaa4dac27784e9028e44e40b9c0bf141905c60b18161036a179c314867d149209c416a8171097a17548fb8a4702e60a144f1898703da0ad43c381330eae106c1e58e89064e1624a8d85b7009a10ca0b9c16102c629240b882a705aa09c44f18bd50da21b547ea86f527e6472a0b8c16115aa058e0b1827105aa30649c880bf141105ae17c8ebc82c70b6c0b1416180361b4c167816102c708ac929809282c3006c36980ba827304e40e0415b84560b6c92941518e9a2b2c0a8822b16e505465b982cd02a2497457e83a30e9a49841cf86e916f21dac5dd80670e5e166c5954151859a2dd413d91310e99052e0a582b5142a274c27f8a168297254c69b895482871c2c5978489168904de00d867e82430b343454101a02654c207cc58d230e2f2a04dc2d504e236ea03ec5110bfe540203ac1370009006e33d867900fa006c8c280bb05a645f4010c5ed04e2091c2e982ad086e533c9c286db0de61e4c132827f061a0c3c9b5816b0136223ca60401b8cf2006c03e80f90c5a01d408089d51016174c156855525d20b3420087a70f4a1e7c3d5896b21de1d547fe8121139e15c42f484f503e6504413e802104fe181411793590d261ac421a824902a104862ff8121139612547f88ff707a207aa090c2cd055a017c4e441018552175c13d824502021554a4b92e8820f11d42854101848a09ec2eb82a902020b3454080d507a6478203ac67900fa03e433d801b024204040a1807504e20a1408386ff29c24dc2083c37b01aa52ba03ac07d02860aa407c812104e20b2433d8285014206d423e84a30cca041c78e8f2101de01d468541438cf201f407c8121017e284207cc67b0cf201f48bd8555055a116c4e982450286097407c4143855a54ac3cf90170f563ff4164844501e6403a07cc2ad14fe0b3424a8bde814301f400d86790cf602848fe80f9153a2594164913d0456405c37893b1061903ee2ba906481f301f433d8679003602848fe80fb0592091c2aa814308b6240c14282c50dca0c8c36180f9020d050e22d938081f72454166845b13a64074a9540a181f6048415685d32a561e7c80b80a108fa12541d7890f17f62f5a050c1430332048415685d32a561e7c80b80a121c6109c06793051395050e09080a111e9048615685d32a561eac7fe879f202e52a207dccb724ca08ac16693b108d901f633d8679003601f404380fb15c2292c49282d313a61b942ed926281f719e400d807d010e03ec52682d3003619e452685ed04e219ec03e8087124e08ac142845f058a04044f381071e260c3462f801d15a2175c12184590ded03ee2e9845f2a561e943d587551ffa03ec138940f148e0b4c29b926311ed03ee48489c3045609ec18a80fd0619021e8ef8a4880fb006c33c867b00fa2b8452582d3230a116c4e986e52446343415b87a50f560f2c36a8ffd01a6068c906830d155604bca14407d803619e433d8631010e293405d85d30242163406981a3147a481c30f838f00e20a140a189c3058e09ec9db8147276a291c36784a301f60f04198807c8287174c03889c3056e09ec91187a70f4a1eac89687551ffa503c1868a4704360c7c12a8092824333bc1e5944f1385041e78a86651e1903ee253866501f5021e043801b23bd021e00d8679010e174c2eb89e6810f006c043833718c23fdc1eb952b05a61e9c083876b13b62764a7680a2810f006c33c808705a61a8c08389df13b21e5c4ee410784e2052c91140a381a60f2a043c01b0cf2481c35182d301461e4c34292232a560a9c4ed856b0bda09c42ba808700e2086c11291a90795028e1388c15281e27840fa8a468143488c15485db048a1e9436a8532812f4e5c188408781422782040c3930ec901f63a991b080eb07fc1d384cd0d4101569f881da80a7116ca95404b855a0b3402f841d28861e7ca65403d87060cf423f8781252900862aa8020806f15dc2ba896e803719ec33c801b006e00f4025807d1a620fec330865d092e127c23e8cd91fca076c03a805305420a9c58893b109c60ee41c1857508b654ac3d3871b08760f6a029c1db011208e40ae801303762c4427186e500a6089402a407d892a1e8202ac2d71b95012e025867b0cf2006c01b847d0946125c24a80cf16224ec42718d3107060ee494a86870f52015491189d280ab34c41c180cf07724ec42e9915d00aa035c07280e72536048400b4055a762088c94a823b209e54aa025c03d006e006c33d805521662c4403384b308d2012c66a80e705f626ca02ac67b006e2c4400d803d0cf2437403384b309be104c07390ab0cb205ca01ec01b094e12bc01b867b01be00f2029c0bb131626244c2838b12fd00f63d0803d00a6012c1bb845d021634f201bc0370cf60a1400d84a701be42b43d0803d1fca0172029c58b19f20fda01ed0ad0146021c040858b00aa51a201bc03d012e006c01b8d43021638aa01ec097003600f40298497226a03ea029c01b07f6025c01e801b00a61b3c0408325007612cc0b18067017602fc4d18ea116b900f601e90ab01ce041a01ec097093e) (ReplayFast.packedGroup 6 0x7be00c89ba83db00645a241eb803225a20f3c01915b9077e00c8b8283a700645cb41cf80320b120e1c01913a9070600c8a3a837f006450841b18032286a0d7c019120906ae00c8a2c834b006458a419b8032265a0ccc01914b9065e00c89f68323006449b418d8032255a0c5c019129904ae00c893e81df00645bb40c180322d6202cc01900b20304162842301ce03bc3b4847123360c7a060c60d0bf2092c180406f83620b441cb8399002d016600d801901d218cc30686110c2e108c8da806f0eda4c3c29d854d0a8648dc8cd81df00b101be30685f901d2037c07287df00323fdc060812b050636641ba919b0316464c037820a83030d9c1b4821282f3150c29a8631034a02bc07c41779a5a41a20b8d0b923de12e2088c73f0e861c6c35486d902220ff408984b882d74d3c99584b882c3006448689171226028447a82b724461e7c7ea8163123217c42b981610ca1058e00d814d004a039c8f24161891e24320adc57f2a1e4ea20acc01b01b606da050c8e302b2006448b80a1123224342f8945f0f621a1491188f482b3244c06688e282a31b94500414d803207ba0a5c019017e2a8203ac23900e905167ff865482734734049403180620f52099c1850c3102ae2c5860a809301243de409d85a60b6c52740638bde07ea024c063045615642b9809327224eb42f982d50f6a1ec42b686bf0ed61a148328367080a04cc15c8049137e1c4c5cd8197074e09bc13680aa80c7024c0998559045617cc16a856d0ae64eb43da876b20ca0d9c3dc8ffd0d7e4e4415c80490e262e6c188819b032e09bc136809d0d1a1a6c3568063027104ce0499391013300645124049845615642b98629163e2e6c9d685f305aa09bc3da91990d7e1dac2d28713038a419404c86d700921bb2055c68d1c0a070204dc24505ce0a4201fc5e9015500660998019050a00fc58890a10136039c09ace3b01e63782026cf471e7e0e9c68b403f8bc600fc09a8497009a04cc00c94bd224a19143248535028a03b407384b9007636e41458005029a10cc21283df029610641bc84e511f206420a5c019009a192407680e7029612e20a6c6c10297029c5d6414580321924892803f026a125c0268133297a19a414280ed097236e417f4135809a00fc00c832d01da12d2099c019007e17ec02680d78a5653da065c2851bc100fe01f8019009a46e4850403f8bc6013400c8649007e115c07684b501960f9424d40cb8032192407680e71759026e00c80ed214100fe00c90a3029a52f401f81450266035c0a282db026a179c04d85df142d026e0ad8a97013500fe01f80ed175500fe01f8019009a12e201fd4bd029a00fc0a280cb01af28744ac8ad302422dfa065c14d007e0514a5e83fd05b6035c099813523da227c0658a16828b054450a413382662b3a06bc01924ba00fca5e814d01ae2c044a98acd009a051206bc0d711fa2484239890e81af15cc1fe802b04564194002877727763f5432982c32a2500fe1fe814d003251342218551297a00fc5bc8a1d17020e444ac403f8582403416394bd004a052c01f80d712a60ad450b40d78ae620fc2cb403fa97a035c4aa403b807e00ec20c415388ee3444795414d80324284073884c828b0b3c1cf8b73055e285a09ac9d3230a2dd434589548267277c5658acd184e52f449041318472239400241238796033611c8332815713d420f401d864e0ff492c874f0b3d006600e8019003652f405580c9923202fc4a740ab8526025c6138093017e2d6a04bc9d7017e284a00ec019003619f48c285e3003a0afc4b382c126e6274c5c98b1b056a1774099809713a62a7c14293bd04861d5c1d48f12812f0ad411581c10d7a1b549068a9e803b19f48c2801900362b8c13194bd0d92274c9de9454803319f400e91850156006404b82c1019902ae00c8097297a19f400e82c11249025608a8279061d006616780970c860a9c33e801d230a15cc0a280ab03320ca40988653073e445c0d5921900321aec5868311061a459428085030192025482340ab828a04d4a5e867d003a461405582cf012e190c153857312aa24542f9927f1822048c2b681930a261ddc067895d0d6a16742c48c81071a06ba0a2d4bd003a19f409a918504562554477828d012e190c1538573003624542f9927f1296064c29886b5127a122c0e94135812e0a9c8834097a6e6025a08fc1331fda501c0e040d793a6258c8c240cd96e2274a04bc67d003a52f4066867d003a461416d809708fa54343da876b02a615cc1cf906501ae124c0e183f881af11f433e801d230a0b6ca86857304561ee47fe89d327220ad45c5831114fe0ee4079816c812f19f400e9185297a0b6c2b9801b298a013403f89d32a1a1ed43dc876b1ffa033411582b5012e4192066c94b017e245203fc48f0912080200ed4bd003a01fc58e891280ff52f400e87bd0cfa0b6c03f409b8f7a02ac2ea84ff09aa0b6c951925323da4df460c87b50f6208bc116827b225a3fcc47b84d1019a1abc3bf8135023e0a3a03fd253076a306200ec1710582007201ac0bf169500a605f8b54803b058c2f3867d050a007401481fd006a144403f827b056a3c5c05d80d7115e2e142bc908b09f6081c04d87b30452031c05f875509f9035e12182b504f6179c31481ed0eae106c193804d0f9501fe4e88a21145209c48fb403582c6)) (q (ReplayFast.packedGroup 6 0x3ac4e98bf5060636bc7df8fb91f8601a60638068810b0af429a866b1fca038407c862480cb004c033803f0036421c88584b500ca00ac0a980a08027004c01e803f0036421c8858159017600d44d78b5d13462c8c25f857d029e0ba41c1807b025a252418382230ac211d404285b302e60adc1348640825b06543b781f8810b056401f801b221626bc59182e500262d7405d8035007a11d488c873d025a05ca009c149003600fc8438013057a021401389af00e9054e05f80748293006c2c2803f210e442c0be93f70376062400a8140810b021414240138036161405d803f0f0643fc843910b02a64fdc27681bb255a0e7400980270112112c0a4855d02321294075817f07820bb20a9c01b017600fc3c19087221600f40ae930d004e112c0a492450aba4a6425280eb073a00940a983c123150526225812581be545a042c01b0c6d00f601f801b210e0b9c042803f0036421c8858149024a033c0ac8307007a035e05f8212807b123406b81ef04c2066c2ba841d07060ffc232803d0e7e131c12f40d7935e0b1c03380d702230a6413640d780f6123400d841d070604442324085807e006c04281fb00ce035a092c03f0036421c09287b705cd0496042803f0036114c2de8124829300fc00d90872216040c033817117b2006c01f910b210e43fc081806702e202140a4815723a208e414988e882af16f41df861b246e46b20a4c03f003619bc2a280e3053a0524092c8cf077d021601f801b210e442c092810300ce05c414282970109049601f801b210e442c092815709720b9c18382bd007700eca8481f082af040c00d803f024a087433684a52216421c8f7811902b2055c0bf8005044a095405f829482af08ec00282c50582069c0ab83b3044a097a0d3c255044e069c131423ba19e489c1a882971e8635ec8de824f046d087601f801b210e442c33582e700cb0c1c15e80652a1212c2092c067020702ec05f81fa807f006c0a8866905de00fc25b87d3024900fe06f815902a20bbc33482c7003600fc2ff85fb135e019c05f821d090637f400581031b5a184c258421d94fe09b44c0944f1395055e05f820a82a30be400d85c502a216348ee823b043a055c831421da656465417f415182a217148e8823882a3006c11d85c505f20b842fd91d1000a02143728151043a058211dc5fb0509063e79380fd1c75055e00d85c51ef20be48ca80e318810216793810b1af500fe2fd801b007e0bbc0428a7505a60bea042c5fb0546006c01f82ef0b8a17fc8e8890d128e2524169827109ea3c9c0c78f80807f055c2fd85ff00360b5c163803f047602141318a73289e2722042c271034e2c8c5ae807b029e02120d3c5a9034e2d4a01fc5fb0bfe006c16b866900ea09544bf89a1134a268c2e9827100ce155401f940f096a086c3c980650d0a0a9c97441578bca17ec2ff80750816088c0ab8255134226944d184f507e625c20abc5ff0bf6055c11dc23b14e9055e2ff815704c608042d481fa82af17ec1dc85fb0bfe01d420582230ac2174c0ab8a7114e6089401f41578bfe0b5c2fd82c700ea102c111815716ba4dbc50541578b8a16a4a398b4b08ea23fc5aa408582ae3a940428d7a85af0b5c00d85fb05f70a141dc8f2685f3006c45942d785ae0b4c4bf42e185c244d415242a3854606d42fd8074854717ec2e282ef1ef2477407182850772006c8b5801b05fe125c8ca951684d70ae415b88fa80eb04dc03a423b96be26948c2826b16ad07162ed85d913c106e63b586bf045614c42948383070e0714832942520f1069611180bf1479016631080590c35064654180bf16a105e612194148297052c0ff401988a6006202ecdfd020636b200cc0eb01da037c21684ab078212b425082f9260a0694142819123c6006403287b702f217143364019895a037c8f28067050a1284982805d0b8a006202ed10b162247bc02e4019895a037c8f291e30c6a128425d82a30cce14f43dd8b1100310646228823f09420bec11d84ab078212b417e8189118e06e40c842fd89560f0425684a1118e02443c48b111e9508ee25684ab0942433c1e088c7012208ec7a542fb80ca093420341a589560f0425684a105f612ac1e084ad00ce231c62b81a485f70b5403f88c71bfa315c15542f9895a0092179c0e9011906461a581908123024415d42ed83ba231c0dc893285cf0a4c2af42e5891a121c5a5401f821a007a170c1ad204902a62ba912d0ed613442cb940d025e0ff410d80a885bf034c5544045808a1592096c62720d9006600c812c828700640a1404580320112030c01900c108ee00c823a85bb006422a42d98032131216ac01907b1023600c808c85a300644da42c580322632160c019116d0afe00c91668577006423c42b380324f1a157c01908bd0aae00c8b0485330064a57429780324ec214ac01927c10a4e00c88f085230064663428f80322582145c019105904de00c813684ff00645ca427d8032237213cc019109109be00c8a4c84db00645404263803229da130c0191355097e00c89b884bb00644bb42558032269a124c019112908de00c8b2684530064501422780322daa110c019158d087e00c89e6843300644c54213803229aa107c0191541082e00c8a9c840f00645d2420580322702100c01916c107fe00c8b6e83fb006457241fb80322d9a0f9c0191679) (ReplayFast.packedGroup 6 0x4bc82184d10e961dec03e83fd23860f049f4877d26ea086c9fb93d3281a27f203ec9d309fe154c09784d10e961dec821872b001a167c2b78577043601f4a2293f712e5007627f807103ba50fc0fb821b0039024615d807f012211d40c8410b80360bd2039c461021e042c6bf406583121452021c5fb00ce53da015c1b504560014015806501ce010a032c073054e04640da822b029a00ec16d82d3041e01943d58ffd01fa0c52039c1b5045600148cd814d007600ac0ae81191e4e080c39380731af505760da802b0456001402180e70192009415a81c302b702fc0df4043829a466c021878f231a3b0c0578bac8087060c021865b1759056683d865682af15ac03881e2827304e40b0415381020b3c28e41518232099c013414f844202fc137412d836209a41364119829e02b4698803f807e019c01440ad829e04641dc8013058e0a5c22d803b025a017c05680288033006c00c412d825a50d44e9414f82a2053c0144151a77a124424484e31fee34c20a7d3bd052e116c04081d482930a9c179412d8dca2a42032cc3700c9005e1f680168247176ca0f411981020a5a031c55300c500fe00d803e820702048a3401f821e007a05dc5d305b102ae31880aa80ff193c03f40b781021c8a043c081137d00d604092e88053048c014803513c600ec51a4035824600d401d8086806b048c08c8029006a040c05b8adf0f4a1b545b4852f0206176c0148b17060e556490680ba82470b34096803501aa04640818a0d0bb609140918322825b046401a81030906017c3cf9153144208c4291924c81c302040ad4029817600d424481030102472c3d8868522a600a205bc10322a62e3a01ac035230a02ec08180e1169602dc21b8acc816f03845a58103006a461405d808102921e943cf87551faa02dc01d8b7e81c3053c0ac828d0366040c01a91850ba602ec06d80e902be01bc15382c7025a1e7c7ea80e1042d053e05d814f017e00d48c280bb158610f45b4414f806a461405d81030036004c63082f1007e05d416f413183d201a201ac14f0bf604c401a414f8176040c4d78b69085e28320a4c10322a62dca098c01b092a4252096c5630205048e2ad8b548233020408141058e523dca07cc2bf03da12340ff40e1aa1a476c8c240a5814a072200bc24b002d03367bf810b1b5903260408024818f476413b82568187036c03740b78ba644cc21c91ca808b038c982403f892a0c62019c033007e011423e916f16590116022803e80a7030c48f403f8066014c0644033806602dc0c88081128642d43d88685007d02de01980b70191030e05f8160816f1224022c7bd05b602042ec9153173e1e7c57f8948807f254c02d88fc806700fc00d8053010202840198239008a0012050c01b029900fe00d803f0033125c05b80191a3d00fe00d8081007e009400d80a0807f030c01f893b230a174c4a4804b0076248a061c01b0102030c0b184168187155400982c7007e0204974879f018624e402f803b1239030e00d803f0102055401d8163024502de24b91b2814300ec465403f807e014e0ac80690b1a056424a801b2a9a01d4067846702c245c40298223126a10dc0d2405382c202042b080d3280a43cc3d592e9017e014a01fc01b029a00fc843813081030f5c01d80a101020f5c15b82b9016e0c1c47e890712020b6c244950d0f621a146bc40b78142020415b80b713de27e424489c523961ec434290e913e102de15b809701020adc04280b7091241aa05bc2b7275617c42f989c88143028415c83d7060e058405f826a8143020415b808508ea147c4e24085939602fc503408187ae0a9c074407b81a601a6178801280cb3f2c4e94047808e29d403480cf00ca2b1411382ad280a43cc3d5805380ca2b1411382ad00a6461203ac01b036d01a600d8069036e2d32034c2271a96274c0328ac5048a089c15680d5059a0c8c2ad8b5680cb00ec023cb6d044e274c2178a7480670bbc0094021803620aa009c01b0026246c0a8858d271a00cc8c280bb05a602fc0fd8021158500ce00d801322d60be487f858d271a019c034816b178e12942888065006601d42a540338066433c0238cb5018501d6082880e80cb3e040828dfe8027004c03a8065006b00d405d401380ea004c17c801b21fe01d403d8b3b13322ad41718081033a02ea040c4ef225e2e6203dc2f9003643fc03a8085070601ec1e589a3239e0ef203dc2f9003643fc03a807b0142291c561876509de0204897918481430b8c06a8d8b226a37b2042c1f303f607bc0e981e70706171c82c83bc80eb006c03382f902e201a600d8bd901be3102032c01b092a19c433985c31ef5005e2e681c7002d00f66338181016e3eaa01dc01300ce00fc00d9087221600ec0328307007a54248cb9234807b00f400d8013007e421c03282bd004a0adc002822512d602fc4b840658056028411c80cd000a02fc6a8403b802600f401f801b210e00ac88581590076028403a82390262105c06682d3000a239c1d988ed03ea10c201dc01300ce00fc00d908722160c1c15e8065007612e2032c01b00260af4033803f2216421c03281710232129404280c7000a08b407581dd02fa540403e83ad176e36445e68daf00d23ee2063c03f0036019408c80850cde129401e8013057a009415b80672216421c0b8922702fe43ec867823d02ce))) (q (q (ReplayFast.packedGroup 6 0xc400b829b026e063a00bc29f054203c490d92090412013c00b870280630abc14281190072037c14f82a10292080c09b80eb0b9a16f4317804109561294018843302120edc01e404182320a147a38d171bc2001402681bd0d420204266403d81223d2a01cc03b055d00de0408161056a070a00ac20f04da098c0b68198802300a401f8039002a3fdc08d801128ea04dc01b815f01b603a402e80f9005600ca01bc015007204dc7fb811b002251d401b803f05e900e6411803901d2023401c80e9002a3fdc08d801128ea0bd40394039808a005201bc0cd021e04346c5403580361f5200ac0151fee046c0088083014e00be25b84b308a604da00acbc10fba036c0858014805b123c1314021805a00ec00d8021004a09bc15481c2804300b4013802f005200ec00d826f04da098c06a800b0906125c01080e31bf900b6013802900361554064802f005a00d43d580671ffa00dc0898021096a0a1408c813502d6545a01bc08100260b1c0a8830e805f00a4033802e804f44bc9568026805f006c03a849501c612d2005c067007600bc06a8487003600dc2588dfd0f0612d46818b3101c6002c01282a9037d00de06a803700ce006c0b580ad050a049201bc01b015a032a017c0d7046d00b60168047017e29fa016c02d00760f8c023402d808e004c163802d0102017c3cf805b13a5007e06a80d30555005600f8014804701bc02a81db039e02240528c30802b005466a401d80520af401d802300c20074016c20b017e011a00ec02d02be008c2eb8119003a04640168023005e13fc0af80ee805f141c27f85e70bae06d4244948d0f661b5436e87550c12024c12182eb017e1f9408e84490e6a1abc2c18258803b007460f82eb04d900b601d8023040e00ec0af81df051e083c2f6802d26f21e4c0ff841d0f0a09fa016c03b09fe09fa011c02d060e065c4e9815f004500b615e81370191008e01d81c1051606c40e182eb013230649be925323da1ae413a8273013d00762b98489194d005607e8c868007486c07281da800301c400e80010006005419383c10a72114c20a8042802b0054001821b005a0a9c183804b0aa6008c2778b89043e07041678b3f0ada1dec2d1874b099d008e0018001003a008c1198235007217841418620804700740118453005d008e00a8003043600b41538307009601c42b584ef017a470c1be93e9133a008a017c01d000600042f0919b0c41005601680030396086c00082a7060e007402585e100e215ac0da863100ce02ac00a922700860c9c01b8553008216643bd87790eee417c7f986850d8a454c10f825d045206fc01e802f2296542c35540438782226405980bd0512049a020c4ef09e2188419081ab148e25cc13382cb0205008e2a984bd1712166410f825d02d21dda00ac003003a08cc00d82830085000e0018001005a0a9c0258553003a01c42b5802303460b0c2c481e1028204bc82180150022343c27380b509de01041938ccf09a61d2c3bd86390c62322c5b281c08083100c0dd40238006000401682a7003a012c038856b0046410c0e68041080630e41e24041825e0c9c667825d007a13bc9e680f70a82023a01ec55309a61d3c9e7402380e2008a001c0710006008e4708951065e06a2001c01d000201c400185e108a61da4310400383121eb4032804106f20f02000c307003a01c42b585c30bf617f4000821b0046400c8e3838d05ee458400180d90b9e0bd49a781e102ca1642011c001043600742fe85fb0b7e00b42f080710ad6481c229835306c204f407680e7066206a40f0876900ca188c01e82110276008a01ed2070252126c2594001805a03b400e802d0bfa17ec2e285bf00e215ac903845306c204f419881a900022544126859101620ec4128400188a60d840d4813d0662039c2f085fd240e0d4c2fd85bf0c0201c42b581b5208607443b48dbf00020624108813b0c46008e12883b10946164410683fa800300041cd80230a2a04a40458a8f007a40a48868d00805b0c1c00e80710ad603fc2298361005a170c2fe813d0662466c0d4877103ca4844311818500220c5c11f82b0805b03fc038802d0a822f2c3a48133085500b62b580630846400c8e382f70059018e00e830701fe086c03e804b00e2018c4ef81b1143a0ab405b8b09059e1eac0678ffd0f3603c2031c307003a012c03e80ff0436481c14880710ad6018c05789e901c2276a057d207003a01f434781551409018e2a9821f03820b7411482cf090a0e0c84f80630f6a06ac3b594770b32064c27781e52086139a03ec5e100e217ec033807d02ae07745e981870c4101f603e806706c217ec03880af0c6215ac0d481e5030a04cc011842b082a0f0203ec06706c217ec18380710ad603c407f81a903ca484409980110bf20372025c099009601f450a94df019101f60258a150846039c801404ba40e27ec04c830702aa278200ec30713a602ec00e809913c2054c5138c61240e282450a804b13f500764e980bb060e13fc2a9815d003a01f409784d10e961dec0b189d3026e009416a895f152d058e18380710ad646a409b821b004a2cfc16a415d8aa6274c27f80bb00e20a9c0b1831b09a20c9c09783c111c20ff410d859f0ef61de43aa868502b9058e153855309fe1d2c89687a50f32057631d936b038501f62a989d309fe02ec038856b003a) (ReplayFast.packedGroup 6 0x882007c00702be0012003c00900161ec47f98111000e003c00a81c3027e087a00ac0bf289209ba007c1bf28920882003c0090c9e003c00587b30dba04440a187b50ed61c6c0028573060e00c400a81bf04c6092411b9139042a01dc2da864717ba08b41ae800701721a0a00ac38100161ecc2b986290be2107401c8241002a28ac05f81c2802b02fc049400f8012002c3d88ff30f6600142b98629001a044400781c304c651242f8841d04de0c1c0188381007209045158092801f04440ad800900161ec47f987b30dba1ed48968005017e512489c8221028e007418380310aae1784229800f0836169c21983270182133c02884ef1a120802007c5f30c522e8c060400d8c9e007a005c2db275a00b4a864005800a058400680bf03150016004857305b6193c006801f0cae1ed43b5906507fa1ee47fe86bf02b213bc00780050456002c00b82a717161c4c18882670226494425980151fee44a400c804c802b002408b81150ae60b6c0ac817b0cae1ed43b5906506ce193c096849b07924f2c0798014802f0024327800d003e08ac2b982db0036099c5c582b5002d006e004864f001603a4002857305b6003400f86570f6a1dac83283fd003612cc24d83c90456003c0ac84ef06ce1ee47fe86bf28360a7c0678dbf00422e2c389831102f6045c09693cb002b193c1cd816d002a4e440df4021856a003400b401b801600242b982db0c9e003400f86570f723ff40ac84ef001e001411581130626099ca0d80df053d005e0ad8036801f0014115800d00120b6c2b9813702ee1ed43dc876b1ffa419400783fd09710016115800d00120b6c2b9864f08a604dc1738005004a0a9c00f8657219e1ee47fe800f002e0a5ca8b400f82260a5c189400d80360f240048033001a0204115855505b615cc7fb807f173e05645c585a30bb605ec0a2800f102e281c08a811706ce145c9e5401b8012193c00d849b006608ac2aa8009003601fc16d8081173e168c00783fd028a044c017401b80120b6c01e8081173e17640244019a9a200c2006c08104560b6c28e85550ae642d424785f10f6a2e7c0ac8b8b001e051435f85db02f603141b381170e26431405f8280801700242b9800d0016326c019400b801215cc16d800b1fee0afc32b87b91ffa1ec47f987b50ed61afc006806b02c211cc0d7400d829e002404082db0016004423e81c5173d002e00482db055e002c029800d038a004e03f8b9e8017002c883803303190036025821e80170b6c2b987588013002401082d30056003400585550026176c91280f30df5004e2aa8021003600fc0a680010062041c40d8041004e274a005c009001a00ac0098021066e0064013800b05310036004802b029e008403d8031001a0004050400d81020b4c2ed92231a1a09a409187a50f560f2c01986d51ffa068ca15400980560b54004803b13d2488c3d3876b008a013c56d8abb29da0f2c32384ef07fe30fc0068ae3148e114c69c82c3008d013e56d8031008a2aec91187ab1ffa1e9c3b586bf225a176c42f8555009e00cc03880a909de13fc27885030a022b8c52385e108a617f43108267013a040c187822f022a40a417a8cfa809f08ac07d83fd023d011691187a70d7e44b47fb8191008a00c4903840f00662b6c115811e808b14bc564403b812e0b34004855500560b542ed82450646033c06a81910046032407682f5178d008e98783990a8614ec0088ff70c66129c17a802304a50026015827d038207f4009862d073600ec3b681912892035437486eb0d0e09fc25e8553024207ac90382dd03da050c1c1952d070a11943b9847b0842002201dc02b002607f416681c105aa033c0ec86e9202e1bc401d85e108a609fc2a981210bba07ac90381ed015213bc15985fd00b2188402b8267050e4abc186821b00d900ee80b86f10dce1b540fe82cd002604dc103814d26d209ec8a28071040a0c3409781a3144500ae015803b008a057c0c88307006202042aa84750c7e1e9c38a833f0f4a1b5415e852f003a18042298f6314f2284ca0c824305a648942ed8115022e031a022c02b010200ec0198025026e114c2f0804f00aa176c911812324c61e9c133912d027213bc9e4804480ab00ec04b404f8056020401d82c718860b4c0d689d724461e9c3d2879f0e72030c0c8804f019e29e4297848303724a52027c5db054a090412d8092805700ec0a5402580560092026c22904264e44095404ba72209ba023c5e1073a440c219938305064942022c09309e22a52021c01108fa00fc04e82f50a1e34641d38f4e80731edc8e880cf058e040494a40358946127408240138026052a00fc47d00220aea009c069004200fc14c8031007e04c40518021003e004c23e8483006a044c1bd81be802700fc00f803100260b1c09880a3004202fc01c874321e647840df403980620e0405f84650b4e06fc15483af0da205e2018c0390062147c52f40418bda09c42e98081048e0b249c28437299e1b6c379879304ca0c3c9b5816f022e220201cc51f004100c60148039006214fc16d803101022e7c01ec47d002100e6018808105b600f457e85d9007100f616d80310102122429f8b9e80734db452a40098e8e067c0d080088063147c0cc4017855e06b401e829d0c5e00e414281190062005c1a28285006204dc0eb403d855e18bc01c82850232)) (q (ReplayFast.packedGroup 3 0x3fdc32782f50062002c06480110946129c00180428017002432782f501da039c0118bc6800f0014004864f00161ec47f980070c66003c17a808d001a00c42b5916127360dcc00b80190d9a005412e914b043d00660048007001e193c17a808d001a00c4002856b22c24e6c1b9801705b6004400a839d093a128c08281be802f0e3400587b91ffa1ec47f987b50d960b6c0e1826f01ea026c3df8219019e064c35a846f07d200d4131400d800e003c046800900161ee47fe87b11fe61ed43b5871b05b6155c0068ff7002e070c13c8263042609bc04a85b517ba426c04d822d0676067c0688078802f056c00ac0bf08e6) (q (ReplayFast.packedGroup 2 0x2045cf85d90006024a000c003000e0204002800905b6002c0008b9f0912481c040800105b62e7c2488a628003176c000400b8012001c04082db0026002400380310a2e000c2ed89ca8007001c040800500120b6c21793ad26da1ec42ec8685010e000c00082d080070024003842f000a000400380090102) (ReplayFast.packedGroup 1 0x148009000e00040028081060e00c428b815f05b6000c5cf85db0109000e0048001000a057c03f4001800200f400482db000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29063 : (runProg 6 (evenMask 217) (s29063,get4 s29063 0) p29063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3918 := (m.poolC true [28] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h15 h32 h64 h74 h78 h91 h96 h106 h107 h112 h114 h120
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s29063 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1161,(R Z5370 u90 90),Z1161,Z1161⟩,⟨Z2034,Z6294,Z2034,Z2034⟩,⟨Z3052,Z7399,Z3052,Z3052⟩⟩,⟨⟨(R Z328 u79 79),Z4545,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1418,(R Z5486 u91 91),Z1418,Z1418⟩,⟨Z2413,(R Z6554 u110 110),Z2413,Z2413⟩,⟨Z3317,(R Z7488 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z5084 u90 90) u120 120),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u32 Z1612 32),(R Z5683 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2678,Z6824,Z2678,Z2678⟩,⟨Z3635,(R Z7681 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5214 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1879 53),Z5836,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),Z6999,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3831,(R Z7796 u64 64),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4292 u90 90) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1187 32),(R (R (R Z5404 u90 90) u114 114) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2102 57),Z6354,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3102,(R Z7430 u110 110),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z361 68),(R Z4636 u120 120),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1497,(R Z5508 u91 91),Z1497,Z1497⟩,⟨(R u112 Z2487 112),Z6646,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3380,Z7579,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),Z5107,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5720 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2723 53),(R Z6862 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3691,(R Z7701 u110 110),Z3691,Z3691⟩⟩,⟨⟨(R u53 Z1043 53),(R Z5280 u107 107),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1929,(R Z5869 u120 120),Z1929,Z1929⟩,⟨(R Z2885 u64 64),Z7028,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3874,(R Z7827 u110 110),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z4352 u91 91),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨Z1235,(R (R Z5422 u91 91) u107 107),Z1235,Z1235⟩,⟨Z2210,(R Z6446 u64 64),Z2210,Z2210⟩,⟨Z3183,Z7447,Z3183,Z3183⟩⟩,⟨⟨(R u11 (R Z517 u3 3) 11),(R Z4696 u120 120),(R u11 (R Z517 u3 3) 11),(R u11 (R Z517 u3 3) 11)⟩,⟨(R u78 Z1536 78),(R Z5554 u107 107),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6706 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3533,Z7637,Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z914 u66 66) u90 90) u114 114),Z5147,(R (R (R Z914 u66 66) u90 90) u114 114),(R (R (R Z914 u66 66) u90 90) u114 114)⟩,⟨(R Z1788 u3 3),Z5750,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u117 Z2743 117),Z6934,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3739,Z7724,Z3739,Z3739⟩⟩,⟨⟨Z1097,Z5312,Z1097,Z1097⟩,⟨(R Z1972 u110 110),Z6022,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2936 121),(R Z7303 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z3958 u120 120),(R (R Z7850 u64 64) u110 110),(R Z3958 u120 120),(R Z3958 u120 120)⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4420,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u11 Z1349 11),(R (R Z5455 u91 91) u107 107),(R u11 Z1349 11),(R u11 Z1349 11)⟩,⟨Z2319,Z6498,Z2319,Z2319⟩,⟨Z3245,(R Z7467 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z680 78),(R Z5057 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1566,Z5584,Z1566,Z1566⟩,⟨Z2649,Z6783,Z2649,Z2649⟩,⟨Z3585,Z7658,Z3585,Z3585⟩⟩,⟨⟨(R Z967 u91 91),(R Z5188 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1833 4),(R Z5809 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z6970 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,(R Z7758 u64 64),Z3787,Z3787⟩⟩,⟨⟨Z1125,(R (R Z5334 u90 90) u114 114),Z1125,Z1125⟩,⟨Z2010,(R Z6086 u110 110),Z2010,Z2010⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7352 u64 64),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R Z4173 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4252,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1169,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1169,Z1169⟩,⟨(R Z2052 u48 48),Z6309,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3075 u64 64),Z7405,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4592 u107 107),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R Z5496 u91 91) u114 114),(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R u15 Z2417 15),Z6574,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3339,Z7512,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z720 15),(R Z5088 u91 91),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 Z1620 32),(R Z5693 u114 114),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2684,Z6829,Z2684,Z2684⟩,⟨Z3642,(R Z7686 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5219 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),(R Z5855 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2845 117),Z7006,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3839,(R Z7807 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4300 u90 90) u120 120),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u32 Z1196 32),(R (R Z5408 u90 90) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6374,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7434,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4648,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1501 32),(R Z5528 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2497 112),(R Z6658 u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3467,Z7598,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z851 65),Z5114,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R Z5724 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),(R Z6877 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,Z7706,Z3719,Z3719⟩⟩,⟨⟨(R u117 Z1059 117),(R Z5288 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z5966,Z1942,Z1942⟩,⟨(R u57 Z2918 57),(R (R Z7033 u64 64) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3878,Z7834,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4361 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u57 Z1253 57),(R (R Z5427 u91 91) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6458,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3207 u110 110),Z7453,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u4 Z563 4),Z4704,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1554 32),(R Z5558 u107 107),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6715,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3539,(R Z7642 u64 64),Z3539,Z3539⟩⟩,⟨⟨Z924,(R (R Z5161 u107 107) u120 120),Z924,Z924⟩,⟨Z1803,(R Z5791 u107 107),Z1803,Z1803⟩,⟨(R u117 Z2748 117),Z6938,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3746,Z7730,Z3746,Z3746⟩⟩,⟨⟨Z1102,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1102,Z1102⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u121 Z2942 121),Z7332,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4128 u90 90)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R Z4497 u120 120),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u32 Z1395 32),(R Z5461 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2336,(R Z6518 u110 110),Z2336,Z2336⟩,⟨Z3256,(R Z7475 u110 110),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z686 78),(R Z5064 u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u15 Z1570 15),(R Z5659 u120 120),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2662,Z6787,Z2662,Z2662⟩,⟨Z3594,(R Z7663 u110 110),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z973 4),Z5192,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1838 4),(R (R Z5813 u107 107) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2788 117),Z6979,(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3794,(R (R Z7765 u64 64) u110 110),Z3794,Z3794⟩⟩,⟨⟨Z1129,(R Z5339 u90 90),Z1129,Z1129⟩,⟨Z2014,Z6238,Z2014,Z2014⟩,⟨(R u57 Z3001 57),Z7367,(R u57 Z3001 57),(R u57 Z3001 57)⟩,Z4184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4260 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,(R (R Z5388 u90 90) u107 107),Z1177,Z1177⟩,⟨(R u112 Z2061 112),Z6322,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3091,Z7416,Z3091,Z3091⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4608 u107 107) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1470,(R Z5500 u91 91),Z1470,Z1470⟩,⟨(R u15 Z2421 15),Z6606,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3353,Z7520,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5096 u91 91) u114 114),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5698 u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6835 u110 110),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3671,Z7691,Z3671,Z3671⟩⟩,⟨⟨Z1018,Z5234,Z1018,Z1018⟩,⟨(R u117 Z1909 117),(R Z5860 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2857 u120 120),(R Z7018 u110 110),(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z3858,Z7818,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4312 u90 90),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1205,(R (R Z5412 u90 90) u120 120),Z1205,Z1205⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6402,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7438,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4680 u114 114) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1507,Z5534,Z1507,Z1507⟩,⟨(R u112 (R Z2501 u110 110) 112),(R Z6670 u64 64),(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3498,(R Z7617 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z879,Z5133,Z879,Z879⟩,⟨(R u106 Z1749 106),Z5731,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2735 53),Z6920,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3727,Z7712,Z3727,Z3727⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5300 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1951,Z5989,Z1951,Z1951⟩,⟨(R u57 Z2927 57),Z7295,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3882,(R Z7838 u110 110),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4380,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1293,(R Z5443 u91 91),Z1293,Z1293⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z6478 u110 110),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R Z3232 u64 64),Z7458,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4716 u120 120),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u32 Z1558 32),Z5564,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2582,Z6728,Z2582,Z2582⟩,⟨Z3563,Z7650,Z3563,Z3563⟩⟩,⟨⟨(R Z938 u3 3),Z5167,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1816 u107 107),(R Z5795 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2753,(R Z6942 u110 110),Z2753,Z2753⟩,⟨Z3775,Z7738,Z3775,Z3775⟩⟩,⟨⟨Z1113,(R (R (R Z5323 u90 90) u91 91) u120 120),Z1113,Z1113⟩,⟨Z1995,Z6061,Z1995,Z1995⟩,⟨Z2946,Z7340,Z2946,Z2946⟩,Z4136⟩⟩,⟨⟨⟨(R u78 Z274 78),Z4512,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1401 32),(R (R Z5476 u91 91) u107 107),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2346 u110 110),Z6534,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3260,Z7480,Z3260,Z3260⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5071,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R Z5674 u107 107) u114 114),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2667,Z6794,Z2667,Z2667⟩,⟨Z3614,Z7670,Z3614,Z3614⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5199 u90 90) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R Z5823 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),Z6985,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3806,Z7779,Z3806,Z3806⟩⟩,⟨⟨Z1146,(R (R Z5357 u90 90) u114 114),Z1146,Z1146⟩,⟨Z2024,Z6258,Z2024,Z2024⟩,⟨(R u57 Z3011 57),Z7380,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4280 u90 90) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1181,(R Z5394 u90 90),Z1181,Z1181⟩,⟨(R Z2079 u120 120),Z6338,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3098,Z7425,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z347 4),(R Z4617 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1476,(R (R Z5504 u91 91) u120 120),Z1476,Z1476⟩,⟨Z2441,(R Z6626 u64 64),Z2441,Z2441⟩,⟨Z3372,Z7567,Z3372,Z3372⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z5101 u91 91),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u1 Z1663 1),Z5705,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2717 u120 120),Z6839,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3683,(R Z7696 u64 64),Z3683,Z3683⟩⟩,⟨⟨(R u53 Z1032 53),(R Z5264 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1917 117),(R Z5865 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2881 u64 64),(R Z7023 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3862,(R Z7822 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4336 u91 91) u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5416 u90 90),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u11 Z2196 11),Z6414,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨(R Z3179 u64 64),Z7442,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z499 11) 15),(R Z4688 u114 114),(R u15 (R u11 Z499 11) 15),(R u15 (R u11 Z499 11) 15)⟩,⟨(R u32 Z1515 32),Z5540,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),(R Z6690 u110 110),(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,⟨Z3506,(R Z7627 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z888,(R Z5139 u107 107),Z888,Z888⟩,⟨Z1771,(R Z5742 u114 114),Z1771,Z1771⟩,⟨(R u117 Z2739 117),Z6925,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3733,(R Z7719 u110 110),Z3733,Z3733⟩⟩,⟨⟨Z1087,Z5305,Z1087,Z1087⟩,⟨Z1963,Z6006,Z1963,Z1963⟩,⟨(R u121 Z2932 121),Z7299,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3886,(R Z7842 u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4408 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1312 u10 10),(R (R Z5450 u91 91) u120 120),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2296,(R Z6491 u64 64),Z2296,Z2296⟩,⟨Z3237,Z7462,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z634 78),Z4724,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1562 32),(R Z5575 u114 114),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2623,Z6779,Z2623,Z2623⟩,⟨Z3570,Z7654,Z3570,Z3570⟩⟩,⟨⟨Z950,Z5171,Z950,Z950⟩,⟨(R u4 Z1825 4),(R (R Z5805 u107 107) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2757 53),(R Z6958 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3782,Z7749,Z3782,Z3782⟩⟩,⟨⟨Z1119,(R Z5328 u90 90),Z1119,Z1119⟩,⟨Z2002,Z6074,Z2002,Z2002⟩,⟨(R u57 Z2951 57),Z7345,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4148⟩⟩,⟨⟨⟨(R u15 Z296 15),(R Z4532 u114 114),(R u15 Z296 15),(R u15 Z296 15)⟩,⟨(R u32 Z1406 32),(R (R Z5480 u91 91) u107 107),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6545,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨(R u112 Z3293 112),(R Z7484 u110 110),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u15 Z709 15),(R Z5076 u90 90),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5678 u107 107),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2673,Z6819,Z2673,Z2673⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z989 4),(R Z5207 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1863 68),(R Z5827 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2817 53),Z6990,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3827,Z7789,Z3827,Z3827⟩⟩,⟨⟨Z1155,(R Z5362 u90 90),Z1155,Z1155⟩,⟨Z2028,Z6274,Z2028,Z2028⟩,⟨(R u57 Z3015 57),(R Z7392 u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1163,(R Z5371 u90 90),Z1163,Z1163⟩,⟨Z2040,Z6298,Z2040,Z2040⟩,⟨Z3072,Z7400,Z3072,Z3072⟩⟩,⟨⟨(R Z329 u79 79),Z4548,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R Z5487 u91 91),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨(R u15 Z2414 15),Z6557,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3321,Z7504,Z3321,Z3321⟩⟩,⟨⟨(R u15 (R u11 Z716 11) 15),(R Z5085 u90 90),(R u15 (R u11 Z716 11) 15),(R u15 (R u11 Z716 11) 15)⟩,⟨(R u32 Z1614 32),Z5684,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2679,(R Z6825 u110 110),Z2679,Z2679⟩,⟨Z3637,(R Z7682 u110 110),Z3637,Z3637⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5216 u91 91) u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1885 53),Z5837,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),(R Z7000 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3833,Z7801,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4293 u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1190 32),(R (R Z5405 u90 90) u114 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6358,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3103,Z7431,Z3103,Z3103⟩⟩,⟨⟨(R u68 Z365 68),Z4640,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1498,(R Z5523 u107 107),Z1498,Z1498⟩,⟨(R u112 Z2488 112),Z6647,(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3382,Z7586,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),(R Z5111 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5721 u107 107) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),Z6866,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3692,Z7702,Z3692,Z3692⟩⟩,⟨⟨(R u117 Z1053 117),(R (R Z5281 u107 107) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1935,(R Z5871 u120 120),Z1935,Z1935⟩,⟨(R u57 Z2914 57),Z7029,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3875,Z7830,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4353 u91 91) u120 120),Z175,Z175⟩,⟨(R u57 Z1239 57),(R Z5423 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6450,Z2242,Z2242⟩,⟨Z3199,Z7450,Z3199,Z3199⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),Z4697,(R u11 (R u4 Z551 4) 11),(R u11 (R u4 Z551 4) 11)⟩,⟨(R u78 Z1546 78),(R (R Z5555 u107 107) u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6709 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3534,Z7638,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R Z5157 u107 107),(R (R (R Z915 u66 66) u90 90) u114 114),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨(R Z1789 u3 3),Z5751,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u117 Z2744 117),Z6935,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3741,(R Z7726 u64 64),Z3741,Z3741⟩⟩,⟨⟨Z1098,(R (R Z5313 u90 90) u91 91),Z1098,Z1098⟩,⟨(R Z1974 u110 110),(R Z6026 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2937 121),Z7304,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3970,(R (R Z7851 u64 64) u110 110),Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4472,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u11 Z1358 11),(R Z5456 u91 91),(R u11 Z1358 11),(R u11 Z1358 11)⟩,⟨Z2320,Z6506,Z2320,Z2320⟩,⟨Z3246,Z7471,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z681 78),(R Z5058 u91 91),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u15 Z1567 15),Z5585,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2658,Z6784,Z2658,Z2658⟩,⟨Z3589,(R Z7659 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z968 u91 91),(R Z5189 u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1834 4),(R Z5810 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2762 53),Z6971,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,(R Z7759 u110 110),Z3789,Z3789⟩⟩,⟨⟨Z1126,(R (R Z5336 u90 90) u120 120),Z1126,Z1126⟩,⟨Z2011,Z6094,Z2011,Z2011⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7360,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4253 u90 90) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1172,(R (R Z5385 u90 90) u107 107),Z1172,Z1172⟩,⟨(R Z2055 u48 48),Z6310,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3083,Z7409,Z3083,Z3083⟩⟩,⟨⟨Z334,(R (R Z4600 u107 107) u114 114),Z334,Z334⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5497 u91 91) u114 114),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2418,Z6578,Z2418,Z2418⟩,⟨Z3341,Z7513,Z3341,Z3341⟩⟩,⟨⟨(R u15 (R u11 Z722 11) 15),(R Z5090 u91 91),(R u15 (R u11 Z722 11) 15),(R u15 (R u11 Z722 11) 15)⟩,⟨(R u32 Z1623 32),(R (R Z5694 u114 114) u120 120),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2690,Z6830,Z2690,Z2690⟩,⟨Z3645,(R Z7687 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5220 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),(R Z5856 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2846 117),(R Z7008 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3840,Z7810,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4301 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 Z1197 32),(R Z5409 u90 90),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6386 u110 110),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7435,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4673 u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1502 32),Z5529,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2498 112),Z6661,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z854 65),Z5127,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1736 u42 42),(R Z5726 u114 114),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R Z7708 u110 110),Z3722,Z3722⟩⟩,⟨⟨(R u117 Z1062 117),Z5290,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1945,Z5970,Z1945,Z1945⟩,⟨(R u57 Z2920 57),Z7034,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3879,Z7835,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4364 u91 91),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1279 121),(R Z5428 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u42 42),Z6466,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3208 u110 110),Z7454,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u4 Z564 4),Z4705,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1555 32),(R Z5560 u114 114),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2575,Z6716,Z2575,Z2575⟩,⟨Z3540,Z7644,Z3540,Z3540⟩⟩,⟨⟨Z926,(R Z5162 u107 107),Z926,Z926⟩,⟨(R Z1813 u107 107),(R (R Z5792 u107 107) u120 120),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2749 117),Z6939,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3749,(R Z7731 u64 64),Z3749,Z3749⟩⟩,⟨⟨Z1104,(R (R Z5319 u90 90) u91 91),Z1104,Z1104⟩,⟨Z1982,Z6050,Z1982,Z1982⟩,⟨(R u121 Z2943 121),Z7334,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4129 u91 91)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z4500 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1398,(R Z5462 u91 91),Z1398,Z1398⟩,⟨(R Z2342 u110 110),Z6526,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3257,Z7476,Z3257,Z3257⟩⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5065,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R u15 Z1572 15),Z5660,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2663,(R Z6789 u110 110),Z2663,Z2663⟩,⟨Z3595,Z7664,Z3595,Z3595⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5193 u90 90) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R Z5814 u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2789 117),Z6980,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3799,Z7766,Z3799,Z3799⟩⟩,⟨⟨Z1130,(R Z5352 u90 90),Z1130,Z1130⟩,⟨Z2018,Z6242,Z2018,Z2018⟩,⟨(R u57 Z3002 57),Z7368,(R u57 Z3002 57),(R u57 Z3002 57)⟩,Z4185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4268 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1178,(R (R Z5389 u90 90) u107 107),Z1178,Z1178⟩,⟨(R u112 Z2065 112),Z6326,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3095,(R Z7419 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R u4 Z341 4),(R Z4612 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1471,(R Z5501 u91 91),Z1471,Z1471⟩,⟨(R u112 Z2429 112),(R Z6614 u110 110),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3355,(R Z7530 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z758,(R (R Z5098 u91 91) u120 120),Z758,Z758⟩,⟨(R (R u32 Z1631 32) u64 64),Z5699,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R (R Z2714 u114 114) u120 120),Z6836,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3674,(R Z7693 u110 110),Z3674,Z3674⟩⟩,⟨⟨Z1023,(R Z5249 u107 107),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z5861 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2869,Z7019,Z2869,Z2869⟩,⟨Z3859,(R Z7819 u110 110),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),(R Z4316 u91 91),(R u4 (R Z158 u3 3) 4),(R u4 (R Z158 u3 3) 4)⟩,⟨Z1209,(R (R Z5413 u90 90) u120 120),Z1209,Z1209⟩,⟨(R (R u106 Z2183 106) u110 110),Z6406,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7439,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4681 u114 114),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1509,(R Z5536 u114 114),Z1509,Z1509⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6678,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3500,Z7620,Z3500,Z3500⟩⟩,⟨⟨Z882,(R Z5134 u120 120),Z882,Z882⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5738 u114 114),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u53 Z2736 53),Z6921,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3729,Z7713,Z3729,Z3729⟩⟩,⟨⟨(R u117 Z1069 117),(R Z5302 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R u57 Z2928 57),Z7296,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3883,(R (R Z7839 u64 64) u110 110),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4385 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R (R Z5445 u91 91) u107 107),Z1299,Z1299⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6486,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R Z3233 u64 64),Z7459,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4717 u120 120),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5565,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2583,(R Z6730 u64 64),Z2583,Z2583⟩,⟨Z3564,(R Z7651 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z940 u3 3),(R Z5168 u120 120),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1817 u107 107),(R (R Z5802 u107 107) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2754 53),Z6943,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3776,(R Z7740 u64 64),Z3776,Z3776⟩⟩,⟨⟨Z1114,(R (R Z5324 u90 90) u91 91),Z1114,Z1114⟩,⟨Z1998,Z6062,Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R Z7342 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4141⟩⟩,⟨⟨⟨(R Z277 u66 66),(R Z4520 u107 107),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1403,(R (R (R Z5477 u91 91) u107 107) u120 120),Z1403,Z1403⟩,⟨Z2347,Z6537,Z2347,Z2347⟩,⟨Z3261,Z7481,Z3261,Z3261⟩⟩,⟨⟨(R u15 (R u11 Z706 11) 15),Z5072,(R u15 (R u11 Z706 11) 15),(R u15 (R u11 Z706 11) 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5675 u107 107),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2668,Z6798,Z2668,Z2668⟩,⟨Z3615,Z7671,Z3615,Z3615⟩⟩,⟨⟨(R u4 Z984 4),(R Z5203 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z5824 u114 114) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2808 53),Z6986,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3809,(R Z7781 u64 64),Z3809,Z3809⟩⟩,⟨⟨Z1151,(R (R Z5359 u90 90) u120 120),Z1151,Z1151⟩,⟨Z2025,Z6262,Z2025,Z2025⟩,⟨(R u57 Z3012 57),(R Z7382 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4281 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1182,(R Z5395 u90 90),Z1182,Z1182⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨Z3099,Z7426,Z3099,Z3099⟩⟩,⟨⟨(R u4 Z351 4),(R Z4620 u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1485,(R (R Z5505 u91 91) u120 120),Z1485,Z1485⟩,⟨(R (R Z2453 u79 79) u107 107),Z6634,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3373,Z7576,Z3373,Z3373⟩⟩,⟨⟨Z811,Z5103,Z811,Z811⟩,⟨Z1680,Z5706,Z1680,Z1680⟩,⟨(R (R Z2718 u114 114) u120 120),(R Z6847 u64 64),(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3684,Z7698,Z3684,Z3684⟩⟩,⟨⟨(R u53 Z1033 53),Z5266,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,⟨Z2882,Z7024,Z2882,Z2882⟩,⟨Z3866,Z7824,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4337 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5417 u90 90),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u11 Z2198 11),Z6426,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R Z3180 u64 64),(R Z7443 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z500 11) 15),(R Z4689 u114 114),(R u15 (R u11 Z500 11) 15),(R u15 (R u11 Z500 11) 15)⟩,⟨Z1518,Z5541,Z1518,Z1518⟩,⟨Z2507,(R Z6694 u110 110),Z2507,Z2507⟩,⟨Z3527,(R Z7632 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z891,(R Z5144 u120 120),Z891,Z891⟩,⟨Z1776,(R Z5743 u120 120),Z1776,Z1776⟩,⟨(R u117 Z2740 117),(R Z6928 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3735,Z7720,Z3735,Z3735⟩⟩,⟨⟨Z1088,(R Z5308 u120 120),Z1088,Z1088⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨(R u121 Z2933 121),Z7300,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3910 u90 90),(R Z7843 u110 110),(R Z3910 u90 90),(R Z3910 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4412,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1313 u10 10),(R Z5451 u91 91),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2299,Z6493,Z2299,Z2299⟩,⟨Z3242,(R Z7464 u110 110),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z635 78),Z4728,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u15 Z1563 15) 32),(R Z5576 u114 114),(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2634,Z6780,Z2634,Z2634⟩,⟨Z3574,Z7655,Z3574,Z3574⟩⟩,⟨⟨Z956,(R Z5182 u114 114),Z956,Z956⟩,⟨(R u4 Z1827 4),(R (R Z5806 u107 107) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),Z6962,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3783,Z7751,Z3783,Z3783⟩⟩,⟨⟨Z1121,(R Z5329 u90 90),Z1121,Z1121⟩,⟨Z2003,Z6075,Z2003,Z2003⟩,⟨(R u57 Z2953 57),(R Z7349 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4156 u107 107)⟩⟩,⟨⟨⟨(R u15 Z301 15),Z4536,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u32 Z1407 32),(R (R Z5482 u91 91) u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6546,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R u112 Z3296 112),(R (R Z7485 u64 64) u110 110),(R u112 Z3296 112),(R u112 Z3296 112)⟩⟩,⟨⟨(R u15 (R u11 Z710 11) 15),(R (R Z5079 u90 90) u107 107),(R u15 (R u11 Z710 11) 15),(R u15 (R u11 Z710 11) 15)⟩,⟨(R u32 Z1607 32),(R Z5679 u107 107),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2674,Z6820,Z2674,Z2674⟩,⟨Z3629,Z7676,Z3629,Z3629⟩⟩,⟨⟨(R u4 Z990 4),(R Z5208 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1864 68),Z5831,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2818 53),(R Z6991 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3828,(R Z7790 u64 64),Z3828,Z3828⟩⟩,⟨⟨Z1157,(R (R Z5367 u90 90) u114 114),Z1157,Z1157⟩,⟨Z2029,Z6282,Z2029,Z2029⟩,⟨(R u121 Z3026 121),Z7395,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R Z4220 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4245,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1164,(R Z5372 u90 90),Z1164,Z1164⟩,⟨Z2046,Z6302,Z2046,Z2046⟩,⟨(R Z3073 u64 64),Z7402,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z330,Z4549,Z330,Z330⟩,⟨(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R Z5494 u91 91) u114 114),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1443 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2415,Z6561,Z2415,Z2415⟩,⟨Z3331,Z7510,Z3331,Z3331⟩⟩,⟨⟨(R u15 (R u11 Z717 11) 15),(R Z5086 u90 90),(R u15 (R u11 Z717 11) 15),(R u15 (R u11 Z717 11) 15)⟩,⟨(R u32 Z1617 32),Z5685,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2680,Z6826,Z2680,Z2680⟩,⟨Z3639,(R (R Z7684 u64 64) u110 110),Z3639,Z3639⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5217 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1888 53),(R (R Z5853 u114 114) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),Z7002,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3835,Z7803,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4296 u90 90),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u32 Z1191 32),(R (R Z5406 u90 90) u114 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6361,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3104,Z7432,Z3104,Z3104⟩⟩,⟨⟨(R u68 Z366 68),Z4641,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1499,Z5524,Z1499,Z1499⟩,⟨(R u112 Z2489 112),(R Z6650 u64 64),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3384,(R Z7587 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z5112,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5722 u107 107),Z1706,Z1706⟩,⟨(R u53 Z2725 53),(R Z6868 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3696,Z7703,Z3696,Z3696⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5282 u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z5872,Z1937,Z1937⟩,⟨(R u57 Z2916 57),(R Z7030 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3876,(R Z7831 u64 64),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4356 u91 91) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R (R Z5425 u91 91) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,Z6453,Z2250,Z2250⟩,⟨(R Z3205 u110 110),Z7451,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),Z4700,(R u11 (R u4 Z554 4) 11),(R u11 (R u4 Z554 4) 11)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5556 u107 107),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6710 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3536,Z7640,Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z916 u66 66) u90 90) u114 114),(R (R Z5159 u107 107) u114 114),(R (R (R Z916 u66 66) u90 90) u114 114),(R (R (R Z916 u66 66) u90 90) u114 114)⟩,⟨(R Z1790 u3 3),Z5752,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u117 Z2745 117),Z6936,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3743,(R Z7727 u110 110),Z3743,Z3743⟩⟩,⟨⟨Z1100,(R (R Z5315 u90 90) u91 91),Z1100,Z1100⟩,⟨(R Z1975 u110 110),Z6038,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2938 121),(R Z7306 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z4124,(R Z7852 u64 64),Z4124,Z4124⟩⟩⟩,⟨⟨⟨Z251,(R Z4477 u107 107),Z251,Z251⟩,⟨Z1363,(R (R Z5458 u91 91) u114 114),Z1363,Z1363⟩,⟨Z2321,Z6510,Z2321,Z2321⟩,⟨Z3247,Z7472,Z3247,Z3247⟩⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z5061,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1568,Z5586,Z1568,Z1568⟩,⟨Z2660,Z6785,Z2660,Z2660⟩,⟨Z3591,Z7660,Z3591,Z3591⟩⟩,⟨⟨(R Z969 u91 91),Z5190,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1836 4),(R (R Z5811 u107 107) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2763 53),Z6972,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3791,Z7760,Z3791,Z3791⟩⟩,⟨⟨Z1127,(R Z5337 u90 90),Z1127,Z1127⟩,⟨Z2012,(R Z6098 u64 64),Z2012,Z2012⟩,⟨Z2999,(R Z7361 u64 64),Z2999,Z2999⟩,Z4177⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4256 u90 90) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1175,(R (R (R Z5386 u90 90) u107 107) u120 120),Z1175,Z1175⟩,⟨(R Z2056 u48 48),Z6314,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3085,Z7412,Z3085,Z3085⟩⟩,⟨⟨(R u4 Z335 4),(R Z4604 u107 107),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1447,(R (R Z5498 u91 91) u114 114),Z1447,Z1447⟩,⟨(R u15 Z2419 15),Z6590,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3351,Z7516,Z3351,Z3351⟩⟩,⟨⟨(R u15 (R u11 Z723 11) 15),(R (R Z5093 u91 91) u107 107),(R u15 (R u11 Z723 11) 15),(R u15 (R u11 Z723 11) 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5695 u114 114),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2700,Z6831,Z2700,Z2700⟩,⟨Z3649,Z7688,Z3649,Z3649⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5221 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R (R Z5858 u114 114) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R Z7015 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3841,(R (R Z7814 u64 64) u110 110),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4305 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u32 Z1200 32),(R Z5410 u90 90),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6394,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7436,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4676 u114 114),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1504 32),Z5530,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2499 112),Z6662,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3489,(R Z7604 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z859,(R Z5129 u107 107),Z859,Z859⟩,⟨(R Z1738 u42 42),Z5729,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2731 53),(R Z6883 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,Z7709,Z3725,Z3725⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5298 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨(R u57 Z2921 57),(R Z7035 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3880,(R Z7836 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4365 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),(R Z5429 u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R Z2267 u48 48),Z6470,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3209 u110 110),Z7455,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u4 Z566 4),Z4708,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5562 u120 120),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2576,Z6719,Z2576,Z2576⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩,⟨⟨Z932,(R Z5163 u107 107),Z932,Z932⟩,⟨Z1814,(R Z5793 u107 107),Z1814,Z1814⟩,⟨(R u117 Z2751 117),Z6940,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,(R Z7732 u64 64),Z3756,Z3756⟩⟩,⟨⟨Z1107,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1107,Z1107⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨(R u121 Z2944 121),Z7335,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4132 u91 91)⟩⟩,⟨⟨⟨Z264,Z4508,Z264,Z264⟩,⟨(R u32 Z1399 32),(R (R Z5473 u91 91) u107 107),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2344 u110 110),(R Z6530 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3258,Z7477,Z3258,Z3258⟩⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z5068,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R u15 Z1573 15),Z5661,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2665,Z6790,Z2665,Z2665⟩,⟨Z3596,Z7665,Z3596,Z3596⟩⟩,⟨⟨(R u4 Z978 4),(R Z5194 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5815 u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6981 u64 64),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3801,(R Z7767 u64 64),Z3801,Z3801⟩⟩,⟨⟨Z1134,(R (R Z5354 u90 90) u107 107),Z1134,Z1134⟩,⟨Z2021,Z6250,Z2021,Z2021⟩,⟨(R u57 Z3003 57),(R Z7369 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4272 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1179,(R (R Z5391 u90 90) u114 114),Z1179,Z1179⟩,⟨(R u112 Z2067 112),Z6330,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3096,(R Z7422 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u4 Z345 4),(R Z4613 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1473,(R Z5502 u91 91),Z1473,Z1473⟩,⟨(R u112 Z2430 112),Z6618,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3357,(R Z7542 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5099 u91 91),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5703 u120 120),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6837,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3675,Z7694,Z3675,Z3675⟩⟩,⟨⟨(R u53 Z1027 53),(R Z5254 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),(R Z5862 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2878,Z7020,Z2878,Z2878⟩,⟨Z3860,Z7820,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4324 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1211,(R (R Z5414 u90 90) u120 120),Z1211,Z1211⟩,⟨Z2191,Z6409,Z2191,Z2191⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7440 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z384,(R Z4684 u114 114),Z384,Z384⟩,⟨(R u32 Z1511 32),(R Z5538 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6682,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3501,(R Z7622 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z885,Z5135,Z885,Z885⟩,⟨Z1765,(R (R Z5739 u114 114) u120 120),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6923,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3730,Z7715,Z3730,Z3730⟩⟩,⟨⟨Z1076,(R Z5303 u120 120),Z1076,Z1076⟩,⟨Z1957,Z5998,Z1957,Z1957⟩,⟨(R u57 Z2929 57),Z7297,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3884,Z7840,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4388 u107 107),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,(R Z5446 u91 91),Z1310,Z1310⟩,⟨(R u112 Z2285 112),(R Z6489 u64 64),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3234 u64 64),(R Z7460 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4720 u120 120),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1560 32),(R (R Z5573 u114 114) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2585,Z6767,Z2585,Z2585⟩,⟨Z3566,Z7652,Z3566,Z3566⟩⟩,⟨⟨(R Z941 u3 3),Z5169,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1818,(R (R (R Z5803 u107 107) u114 114) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2755 53),Z6944,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3778,(R Z7744 u110 110),Z3778,Z3778⟩⟩,⟨⟨Z1116,(R (R Z5325 u90 90) u91 91),Z1116,Z1116⟩,⟨Z2000,Z6066,Z2000,Z2000⟩,⟨(R u57 Z2948 57),Z7343,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4144⟩⟩,⟨⟨⟨Z281,Z4524,Z281,Z281⟩,⟨Z1404,(R (R Z5478 u91 91) u107 107),Z1404,Z1404⟩,⟨Z2356,Z6538,Z2356,Z2356⟩,⟨Z3263,(R Z7482 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z5073 u90 90) u91 91),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R Z5676 u107 107) u120 120),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2671,(R Z6805 u64 64),Z2671,Z2671⟩,⟨Z3616,(R Z7672 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5204 u90 90) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1860 68),(R Z5825 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2809 53),(R Z6988 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3823,(R Z7786 u64 64),Z3823,Z3823⟩⟩,⟨⟨Z1153,(R Z5360 u90 90),Z1153,Z1153⟩,⟨Z2026,Z6266,Z2026,Z2026⟩,⟨(R u57 Z3013 57),Z7385,(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4284 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1184 32),(R Z5396 u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2095 57),(R Z6346 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3100,Z7428,Z3100,Z3100⟩⟩,⟨⟨(R u4 Z352 4),Z4632,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1495,(R Z5506 u91 91),Z1495,Z1495⟩,⟨(R u112 Z2485 112),(R Z6638 u110 110),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3375,(R Z7577 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z814 1),Z5104,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5717 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2721 53),Z6848,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3686,Z7699,Z3686,Z3686⟩⟩,⟨⟨(R u53 Z1038 53),Z5267,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1925,Z5867,Z1925,Z1925⟩,⟨(R Z2883 u64 64),Z7025,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3868,Z7825,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4340 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5419 u91 91),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u11 Z2202 11),Z6430,(R u11 Z2202 11),(R u11 Z2202 11)⟩,⟨(R Z3181 u64 64),Z7444,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z506 11) 15),(R Z4692 u114 114),(R u15 (R u11 Z506 11) 15),(R u15 (R u11 Z506 11) 15)⟩,⟨(R u78 Z1534 78),(R Z5551 u107 107),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6698 u64 64) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,Z7634,Z3530,Z3530⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z5145,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨Z1782,(R Z5748 u120 120),Z1782,Z1782⟩,⟨(R u117 Z2741 117),Z6929,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3737,Z7721,Z3737,Z3737⟩⟩,⟨⟨Z1090,Z5310,Z1090,Z1090⟩,⟨Z1969,(R Z6014 u110 110),Z1969,Z1969⟩,⟨(R u121 Z2934 121),Z7301,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3918,(R Z7847 u64 64),Z3918,Z3918⟩⟩⟩,⟨⟨⟨Z225,Z4416,Z225,Z225⟩,⟨(R Z1314 u10 10),(R Z5452 u91 91),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2316,Z6494,Z2316,Z2316⟩,⟨Z3243,Z7465,Z3243,Z3243⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),Z4729,(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1564,(R Z5582 u120 120),Z1564,Z1564⟩,⟨Z2635,Z6781,Z2635,Z2635⟩,⟨Z3575,(R Z7656 u110 110),Z3575,Z3575⟩⟩,⟨⟨(R Z964 u91 91),Z5184,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1828 4),(R (R Z5807 u107 107) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),Z6965,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R Z7753 u64 64),Z3784,Z3784⟩⟩,⟨⟨Z1123,(R (R Z5331 u90 90) u107 107),Z1123,Z1123⟩,⟨Z2007,Z6078,Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z7350,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4165 u114 114)⟩⟩,⟨⟨⟨(R Z304 u3 3),(R Z4540 u120 120),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨(R u32 Z1412 32),(R (R Z5484 u91 91) u120 120),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,Z6549,Z2401,Z2401⟩,⟨(R u112 Z3302 112),Z7486,(R u112 Z3302 112),(R u112 Z3302 112)⟩⟩,⟨⟨(R u15 (R u11 Z711 11) 15),(R Z5080 u90 90),(R u15 (R u11 Z711 11) 15),(R u15 (R u11 Z711 11) 15)⟩,⟨(R u32 Z1609 32),(R Z5681 u114 114),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2675,Z6821,Z2675,Z2675⟩,⟨Z3632,(R Z7677 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u68 Z999 68),(R Z5211 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1871,(R Z5833 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2819 53),Z6992,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3829,(R Z7791 u110 110),Z3829,Z3829⟩⟩,⟨⟨Z1158,(R Z5368 u90 90),Z1158,Z1158⟩,⟨Z2030,Z6286,Z2030,Z2030⟩,⟨(R u121 Z3027 121),(R Z7396 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4248,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1165,(R (R Z5382 u90 90) u107 107),Z1165,Z1165⟩,⟨(R Z2051 u48 48),Z6306,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3074 u64 64),Z7403,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4552,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z5495 u91 91) u114 114) u120 120),(R (R (R Z1444 u76 76) u90 90) u91 91),(R (R (R Z1444 u76 76) u90 90) u91 91)⟩,⟨(R u15 Z2416 15),Z6562,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3337,(R Z7511 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u15 (R u11 Z718 11) 15),(R Z5087 u90 90),(R u15 (R u11 Z718 11) 15),(R u15 (R u11 Z718 11) 15)⟩,⟨(R u32 Z1618 32),Z5686,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2683,(R Z6828 u64 64),Z2683,Z2683⟩,⟨Z3641,Z7685,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z5218 u91 91) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1891 53),(R Z5854 u114 114),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2844 117),Z7003,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3837,Z7806,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4297 u90 90) u120 120),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u32 Z1193 32),(R (R Z5407 u90 90) u114 114),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2126 121),Z6362,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7433 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4644,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1500,(R Z5526 u114 114),Z1500,Z1500⟩,⟨(R u112 Z2490 112),Z6654,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3424,(R Z7596 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),Z5113,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5723 u107 107),Z1712,Z1712⟩,⟨(R u53 Z2726 53),(R Z6873 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3718,(R Z7704 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5283 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z5954,Z1939,Z1939⟩,⟨(R u57 Z2917 57),(R Z7031 u110 110),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3877,(R Z7832 u64 64),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4360 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5426 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,Z6454,Z2252,Z2252⟩,⟨Z3206,(R Z7452 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),Z4701,(R u11 (R u4 Z555 4) 11),(R u11 (R u4 Z555 4) 11)⟩,⟨Z1553,(R Z5557 u107 107),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6712 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,Z7641,Z3538,Z3538⟩⟩,⟨⟨Z917,(R Z5160 u107 107),Z917,Z917⟩,⟨Z1794,(R (R Z5790 u107 107) u114 114),Z1794,Z1794⟩,⟨(R u117 Z2747 117),Z6937,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3745,(R (R Z7729 u64 64) u110 110),Z3745,Z3745⟩⟩,⟨⟨Z1101,(R (R Z5316 u90 90) u91 91),Z1101,Z1101⟩,⟨(R Z1976 u110 110),Z6042,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2939 121),(R Z7331 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4125 u90 90)⟩⟩,⟨⟨⟨(R Z253 u14 14),(R Z4489 u114 114),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1394,(R (R Z5460 u91 91) u120 120),Z1394,Z1394⟩,⟨Z2334,Z6514,Z2334,Z2334⟩,⟨Z3255,(R Z7473 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5062,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R u15 Z1569 15),(R Z5654 u107 107),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2661,Z6786,Z2661,Z2661⟩,⟨Z3593,Z7661,Z3593,Z3593⟩⟩,⟨⟨Z970,Z5191,Z970,Z970⟩,⟨(R u4 Z1837 4),(R (R Z5812 u107 107) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2787 117),Z6973,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3792,(R Z7762 u64 64),Z3792,Z3792⟩⟩,⟨⟨Z1128,(R Z5338 u90 90),Z1128,Z1128⟩,⟨Z2013,Z6234,Z2013,Z2013⟩,⟨(R u57 Z3000 57),Z7365,(R u57 Z3000 57),(R u57 Z3000 57)⟩,Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4257 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1176,(R (R Z5387 u90 90) u107 107),Z1176,Z1176⟩,⟨(R u112 Z2058 112),Z6318,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3089,Z7415,Z3089,Z3089⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4605 u107 107) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1469,(R (R Z5499 u91 91) u120 120),Z1469,Z1469⟩,⟨(R u15 Z2420 15),Z6594,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3352,Z7519,Z3352,Z3352⟩⟩,⟨⟨(R u15 (R u11 Z724 11) 15),(R Z5094 u91 91),(R u15 (R u11 Z724 11) 15),(R u15 (R u11 Z724 11) 15)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5697 u114 114),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2701,Z6833,Z2701,Z2701⟩,⟨Z3651,Z7689,Z3651,Z3651⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5226 u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R (R Z5859 u114 114) u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2848 117),Z7016,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3854,(R Z7817 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4308 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 Z1202 32),(R Z5411 u90 90),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6398 u64 64),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7437,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4677 u114 114) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1505,(R Z5533 u107 107),Z1505,Z1505⟩,⟨(R u112 Z2500 112),Z6666,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3495,Z7615,Z3495,Z3495⟩⟩,⟨⟨Z864,Z5130,Z864,Z864⟩,⟨(R u106 Z1743 106),Z5730,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),Z6917,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3726,Z7710,Z3726,Z3726⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5299 u114 114) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1949,Z5982,Z1949,Z1949⟩,⟨(R u57 Z2922 57),(R Z7036 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3881,(R Z7837 u110 110),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4368 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1290,(R Z5430 u91 91),Z1290,Z1290⟩,⟨(R (R Z2268 u42 42) u48 48),Z6474,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3211,Z7456,Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4713 u120 120),Z599,Z599⟩,⟨(R u32 Z1557 32),Z5563,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2581,Z6725,Z2581,Z2581⟩,⟨Z3550,Z7649,Z3550,Z3550⟩⟩,⟨⟨Z935,(R Z5164 u107 107),Z935,Z935⟩,⟨(R Z1815 u107 107),(R Z5794 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2752 117),Z6941,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3763,Z7735,Z3763,Z3763⟩⟩,⟨⟨Z1108,(R (R Z5322 u90 90) u91 91),Z1108,Z1108⟩,⟨Z1986,Z6058,Z1986,Z1986⟩,⟨(R u121 Z2945 121),Z7337,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4133⟩⟩,⟨⟨⟨(R u78 Z268 78),Z4509,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1400 32),(R (R (R Z5475 u91 91) u107 107) u114 114),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2345 u110 110),Z6533,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3259,(R Z7478 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 (R u74 Z695 74) 78),Z5070,(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1594,(R Z5672 u107 107),Z1594,Z1594⟩,⟨Z2666,Z6791,Z2666,Z2666⟩,⟨Z3613,(R Z7666 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z980 4),(R Z5197 u90 90),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5816 u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,Z6983,Z2806,Z2806⟩,⟨Z3803,(R Z7768 u64 64),Z3803,Z3803⟩⟩,⟨⟨Z1135,(R Z5355 u90 90),Z1135,Z1135⟩,⟨Z2023,Z6253,Z2023,Z2023⟩,⟨(R u57 Z3010 57),Z7374,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z4277 u90 90) u107 107),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1180,(R (R Z5393 u90 90) u120 120),Z1180,Z1180⟩,⟨(R u112 Z2071 112),(R Z6334 u110 110),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3097,Z7423,Z3097,Z3097⟩⟩,⟨⟨(R u4 Z346 4),(R Z4616 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1474,(R (R Z5503 u91 91) u120 120),Z1474,Z1474⟩,⟨(R u112 Z2435 112),Z6622,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3359,(R Z7545 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5100 u91 91),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1659,(R Z5704 u120 120),Z1659,Z1659⟩,⟨(R Z2716 u114 114),(R Z6838 u64 64),(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3677,Z7695,Z3677,Z3677⟩⟩,⟨⟨(R u53 Z1030 53),Z5256,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1914 117),(R Z5864 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2880 u64 64),(R Z7021 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3861,Z7821,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4328 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1229 u96 96),(R Z5415 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u11 Z2193 11),Z6410,(R u11 Z2193 11),(R u11 Z2193 11)⟩,⟨Z3158,Z7441,Z3158,Z3158⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z4685 u114 114),(R u11 (R u1 Z398 1) 11),(R u11 (R u1 Z398 1) 11)⟩,⟨(R u32 Z1513 32),Z5539,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6686 u64 64),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3505,(R Z7626 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z887,Z5136,Z887,Z887⟩,⟨Z1770,(R Z5740 u114 114),Z1770,Z1770⟩,⟨(R u117 Z2738 117),Z6924,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3732,(R Z7717 u64 64),Z3732,Z3732⟩⟩,⟨⟨Z1084,Z5304,Z1084,Z1084⟩,⟨Z1962,Z6002,Z1962,Z1962⟩,⟨(R u121 Z2930 121),Z7298,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3885,(R Z7841 u64 64),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4405 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1311 u10 10),(R (R Z5448 u91 91) u114 114),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2295,(R Z6490 u64 64),Z2295,Z2295⟩,⟨(R Z3235 u64 64),Z7461,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z633 78),Z4721,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u15 Z1561 15) 32),(R Z5574 u114 114),(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2613,Z6768,Z2613,Z2613⟩,⟨Z3568,Z7653,Z3568,Z3568⟩⟩,⟨⟨(R Z942 u3 3),Z5170,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u4 Z1822 4),(R (R Z5804 u107 107) u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2756 53),(R Z6945 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3780,(R Z7747 u64 64),Z3780,Z3780⟩⟩,⟨⟨Z1117,(R (R Z5326 u90 90) u91 91),Z1117,Z1117⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u57 Z2950 57),Z7344,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4145⟩⟩,⟨⟨⟨(R u15 Z290 15),(R Z4529 u114 114),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u32 Z1405 32),(R (R Z5479 u91 91) u107 107),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6541,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3291,(R Z7483 u110 110),Z3291,Z3291⟩⟩,⟨⟨(R u15 Z708 15),(R Z5074 u90 90),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5677 u107 107),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2672,Z6818,Z2672,Z2672⟩,⟨Z3619,(R Z7674 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u4 Z987 4),(R Z5206 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1862 68),(R Z5826 u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2810 53),Z6989,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3826,Z7788,Z3826,Z3826⟩⟩,⟨⟨Z1154,(R Z5361 u90 90),Z1154,Z1154⟩,⟨Z2027,Z6270,Z2027,Z2027⟩,⟨(R u57 Z3014 57),(R Z7387 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4209⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4289 u90 90) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1186,(R (R Z5403 u90 90) u114 114),Z1186,Z1186⟩,⟨(R u57 Z2100 57),Z6350,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3101,Z7429,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z353 4),(R Z4633 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1496,(R Z5507 u91 91),Z1496,Z1496⟩,⟨(R u112 Z2486 112),Z6642,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3376,Z7578,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z819 1),(R Z5106 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1692 65),(R (R Z5719 u107 107) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2722 53),Z6851,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,Z7700,Z3690,Z3690⟩⟩,⟨⟨(R u53 Z1041 53),(R Z5277 u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1928,Z5868,Z1928,Z1928⟩,⟨(R Z2884 u64 64),(R Z7026 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩,⟨Z3873,(R Z7826 u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4345 u91 91) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5420 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u11 Z2207 11),Z6442,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3182 u64 64),Z7445,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u15 (R u11 Z512 11) 15),(R Z4693 u120 120),(R u15 (R u11 Z512 11) 15),(R u15 (R u11 Z512 11) 15)⟩,⟨Z1535,(R (R Z5553 u107 107) u114 114),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6702,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,Z7635,Z3531,Z3531⟩⟩,⟨⟨(R (R Z913 u66 66) u114 114),Z5146,(R (R Z913 u66 66) u114 114),(R (R Z913 u66 66) u114 114)⟩,⟨(R Z1787 u3 3),(R Z5749 u120 120),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u117 Z2742 117),(R Z6931 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3738,(R Z7722 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z1093,Z5311,Z1093,Z1093⟩,⟨(R Z1971 u110 110),Z6018,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2935 121),Z7302,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3926,(R Z7848 u64 64),Z3926,Z3926⟩⟩⟩,⟨⟨⟨Z228,Z4417,Z228,Z228⟩,⟨(R u11 Z1347 11),(R Z5453 u91 91),(R u11 Z1347 11),(R u11 Z1347 11)⟩,⟨Z2318,Z6495,Z2318,Z2318⟩,⟨Z3244,Z7466,Z3244,Z3244⟩⟩,⟨⟨(R u78 (R u74 Z679 74) 78),Z4732,(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u15 Z1565 15),(R Z5583 u120 120),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2639,Z6782,Z2639,Z2639⟩,⟨Z3577,Z7657,Z3577,Z3577⟩⟩,⟨⟨Z966,Z5186,Z966,Z966⟩,⟨(R u4 Z1831 4),(R Z5808 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),Z6968,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,Z7756,Z3786,Z3786⟩⟩,⟨⟨Z1124,(R Z5332 u90 90),Z1124,Z1124⟩,⟨Z2008,Z6082,Z2008,Z2008⟩,⟨(R u121 Z2973 121),Z7351,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4169⟩⟩,⟨⟨⟨Z323,Z4544,Z323,Z323⟩,⟨(R u32 Z1413 32),(R Z5485 u91 91),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2412,(R Z6553 u110 110),Z2412,Z2412⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7487 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u15 (R u11 Z712 11) 15),(R (R Z5082 u90 90) u114 114),(R u15 (R u11 Z712 11) 15),(R u15 (R u11 Z712 11) 15)⟩,⟨(R u32 Z1611 32),Z5682,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2677,Z6823,Z2677,Z2677⟩,⟨Z3633,Z7679,Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5213 u91 91) u107 107),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1874 53),(R Z5834 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2820 53),Z6998,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3830,(R Z7795 u64 64),Z3830,Z3830⟩⟩,⟨⟨Z1160,(R (R Z5369 u90 90) u120 120),Z1160,Z1160⟩,⟨Z2033,(R Z6290 u64 64),Z2033,Z2033⟩,⟨(R u121 Z3036 121),(R Z7397 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4232 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29063 ok29063)
