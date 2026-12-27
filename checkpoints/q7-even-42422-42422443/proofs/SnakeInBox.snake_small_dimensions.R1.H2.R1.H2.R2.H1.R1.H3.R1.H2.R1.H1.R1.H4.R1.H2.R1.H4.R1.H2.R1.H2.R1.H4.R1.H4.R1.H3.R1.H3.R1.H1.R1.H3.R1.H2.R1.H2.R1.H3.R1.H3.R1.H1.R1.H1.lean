import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s38444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490079) (lf 8117450185926272122912) (lf 90117)) (node (lf 11879653543) (lf 9060515924) (lf 11879653543) (lf 11879653543)) (node (lf 56630687948871) (lf 981886980193992762) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 124809469689944) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1384601) (lf 3424599) (lf 1044939578966605872) (lf 1384601)) (node (lf 11142049619144025096206) (lf 138550143057966) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130306155323533) (lf 1135043453861691476) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177933) (lf 7969714093854136991758) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 3383707) (lf 8560280149878373056580) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 139652607492186) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 122055320952846) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 8117396136133673811988) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 918828887084204039) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 837765194913890350) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439179) (lf 936838889090973732) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020088513050675347516) (lf 1044957169407819798) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597573) (lf 3457327) (lf 7231916400593078714404) (lf 1597573)) (node (lf 3959775267) (lf 1117010364392734806) (lf 3959775267) (lf 3959775267)) (node (lf 7047028807) (lf 981896875664425036) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642313) (lf 855771899526119436) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3514795) (lf 891817192172601400) (lf 11476885643)) (node (lf 8781505959783715651750) (lf 12482936890) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920480632667160590) (lf 9298276023513268551766) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114734831) (lf 6936804512115580141582) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 12080685108) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759956) (lf 6862972516317008347180) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974708232082422267924) (lf 1022438071625023508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16980549813) (lf 999913476418306068) (lf 16980549813) (lf 16980549813))) (node (node (lf 1318945) (lf 927837185984806917) (lf 1318945) (lf 1318945)) (node (lf 8389107757) (lf 95664223191086) (lf 8389107757) (lf 8389107757)) (node (lf 1567303803656110156) (lf 1022420481317765168) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1720444884832141422) (lf 999895884634652698) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1155205) (lf 3522875) (lf 999895885439959078) (lf 1155205)) (node (lf 26941055082509) (lf 136348502524006) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638143177) (lf 963883575726997582) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 999906878811570188) (lf 909411) (lf 909411))) (node (node (lf 3154255887) (lf 3359083) (lf 972881985733853244) (lf 3154255887)) (node (lf 132503030849709) (lf 136353133035596) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125265038) (lf 1022398488668962828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 999913476015652878) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256777027746147745798) (lf 14362402902) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16577454231) (lf 8043699245025388494892) (lf 16577454231) (lf 16577454231)) (node (lf 135804653068487) (lf 1022407285701640218) (lf 135804653068487) (lf 135804653068487)) (node (lf 66527500640313) (lf 855771900197208086) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274378863047984037892) (lf 1135006071070359604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4094107697) (lf 1144009971320258606) (lf 4094107697) (lf 4094107697)) (node (lf 140202699579599) (lf 124809469427768) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162371) (lf 7674593220167616217120) (lf 3162371) (lf 3162371)))) (node (node (node (lf 598033) (lf 3260743) (lf 7674674293757002055728) (lf 598033)) (node (lf 103915728511117) (lf 11543560236) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679437) (lf 981902372551442516) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 7674521152677973508110) (lf 1859755) (lf 1859755))) (node (node (lf 3288473615) (lf 3408249) (lf 122059079794758) (lf 3288473615)) (node (lf 12148170915) (lf 16107044948) (lf 12148170915) (lf 12148170915)) (node (lf 14027448521) (lf 1022398488803180558) (lf 14027448521) (lf 14027448521)) (node (lf 974931) (lf 8117288049742616723476) (lf 974931) (lf 974931))) (node (node (lf 5973155865) (lf 16644104312) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 9298140892434703007788) (lf 16711622825) (lf 16711622825)) (node (lf 12691900403601361141784) (lf 1022420480244023328) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 16712016057) (lf 999900282412793878) (lf 16712016057) (lf 16712016057))) (node (node (lf 11342766243) (lf 112159246565452) (lf 11342766243) (lf 11342766243)) (node (lf 8338874188302428700867) (lf 9150566944242804670516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810593) (lf 1022425980218163268) (lf 1810593) (lf 1810593)) (node (lf 3260685) (lf 8117396142730743578656) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 7969930276531855818784) (lf 90119)) (node (lf 12416524453) (lf 131950321729620) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821735768226848774) (lf 9298276008120105762874) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 127558584352872) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1138699) (lf 3211609) (lf 999907980739133488) (lf 1138699)) (node (lf 11142328842320922066958) (lf 113261777895476) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8117504253868195217548) (lf 8855419057754612645974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 6493992582353198022670) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 3506559) (lf 8560262136579375169606) (lf 1543675923)) (node (lf 99517816152213) (lf 16912449636) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 1022401787740766228) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 7969840197942238478356) (lf 8389599349) (lf 8389599349))) (node (node (lf 119857170497674) (lf 94564711235589) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227824150619963546) (lf 8043699246124900122670) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 1044959919126413348) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549869) (lf 7305631313796454940698) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1204363) (lf 3277107) (lf 8560081973902582349860) (lf 1204363)) (node (lf 12550774955) (lf 1135026961187028997) (lf 12550774955) (lf 12550774955)) (node (lf 5973352521) (lf 1080976068271964236) (lf 5973352521) (lf 5973352521)) (node (lf 108807751488355205353373736) (lf 7674584201973245181964) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 122058542874680) (lf 9887652990688889487364)) (node (lf 8781505959233624260750) (lf 12483084346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 1080983764853375066) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718383) (lf 8560117990604973473806) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 12483338298) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308723) (lf 8043564137036567134252) (lf 12819308723) (lf 12819308723)) (node (lf 12618104419557713788998) (lf 1022405086409916438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 6493947550754970746902) (lf 8121147495) (lf 8121147495))) (node (node (lf 2617548835) (lf 95666437931054) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 963865984614711342) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053766861) (lf 1022431476434206768) (lf 139103053766861) (lf 139103053766861)) (node (lf 17114718399) (lf 999902481704517658) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1105927) (lf 3473729) (lf 8117396146029278461990) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 1135043453861691397) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107537483) (lf 8043744299713359953998) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 999920072951300108) (lf 811083) (lf 811083))) (node (node (lf 81605370723237347941498886) (lf 3375473) (lf 8117450201319434911804) (lf 81605370723237347941498886)) (node (lf 1080961229026328744) (lf 117661569302606) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 44535523155985) (lf 1022407284762116108) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177937) (lf 5903633724897170210836) (lf 16175177937) (lf 16175177937))) (node (node (lf 14429642899) (lf 819205) (lf 14429642899) (lf 14429642899)) (node (lf 1107986675349635222) (lf 8043708252224643252268) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9076798002144061571222) (lf 124807321698330) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496542763149099064) (lf 8117288050842128351254) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 99517413499043) (lf 102263507681338) (lf 99517413499043) (lf 99517413499043)) (node (lf 175925887434800) (lf 9298239972726016966702) (lf 175925887434800) (lf 175925887434800)) (node (lf 14967087265) (lf 1022431477239513148) (lf 14967087265) (lf 14967087265)) (node (lf 3514795) (lf 8560036935707285307424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 855787295105056816) (lf 79791760605869320014184452)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1135024762163740756) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023323630321834) (lf 6789095451536813932558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5435957261) (lf 3506553) (lf 122060287754328) (lf 5435957261)) (node (lf 1466515) (lf 119861129461846) (lf 1466515) (lf 1466515)) (node (lf 16174948557) (lf 1022407284896333838) (lf 16174948557) (lf 16174948557)) (node (lf 111830139851395718072385586) (lf 7231862348601457147924) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14563877015) (lf 16912539772) (lf 14563877015) (lf 14563877015)) (node (lf 1531963) (lf 1135001672419688492) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 1022431475360464928) (lf 16711885001) (lf 16711885001)) (node (lf 1024123) (lf 999902481436082198) (lf 1024123) (lf 1024123))) (node (node (lf 1384489) (lf 1117004866834595916) (lf 1384489) (lf 1384489)) (node (lf 55531042086981) (lf 9372062981116543303732) (lf 55531042086981) (lf 55531042086981)) (node (lf 1712289) (lf 124809469526084) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 7231970441589584003104) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 8117540257918819696672) (lf 548875)) (node (lf 15637881001) (lf 138547391594580) (lf 15637881001) (lf 15637881001)) (node (lf 927851487757353094) (lf 112156897607756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642343) (lf 999877191997177868) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812062219) (lf 3391835) (lf 999917876343930928) (lf 1812062219)) (node (lf 105015240155279) (lf 12080414772) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707854109071898083468) (lf 1080981565830103126) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 7305658328797149446158) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 11543085061) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 101716973625493) (lf 16912449638) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995625029) (lf 1022418280415428628) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 972881983049498644) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813719) (lf 1080958477495304236) (lf 2214813719) (lf 2214813719)) (node (lf 4094124085) (lf 9371864819434403758126) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 1022424878693253158) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980484285) (lf 999889287564787738) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597587) (lf 3522869) (lf 8117396144929766834212) (lf 1597587)) (node (lf 11745452171) (lf 131948912345095) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 1080976068271980620) (lf 14027399367) (lf 14027399367)) (node (lf 136355079848104) (lf 999895883695128588) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 112711552835723) (lf 3408231) (lf 8117450199120411656248) (lf 112711552835723)) (node (lf 7583703087) (lf 139650460008506) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 9298276025712291807322) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129856913489) (lf 882809990099271694) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 13691314252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308695) (lf 7527082324569524437036) (lf 12819308695) (lf 12819308695)) (node (lf 119311441748119) (lf 1022425977131155478) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 7305604289999667413014) (lf 7986798679) (lf 7986798679))) (node (node (lf 11208532131) (lf 837768495663366196) (lf 11208532131) (lf 11208532131)) (node (lf 138551150198964) (lf 981880382990008366) (lf 138551150198964) (lf 138551150198964)) (node (lf 14967070927) (lf 1044959919931719728) (lf 14967070927) (lf 14967070927)) (node (lf 2089213) (lf 999917874867535898) (lf 2089213) (lf 2089213)))) (node (node (node (lf 581639) (lf 3178821) (lf 999902482509824038) (lf 581639)) (node (lf 90673421238059478307602444) (lf 98967589650476) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698520779) (lf 9371909873022863589454) (lf 14698520779) (lf 14698520779)) (node (lf 1958125) (lf 999880490666328078) (lf 1958125) (lf 1958125))) (node (node (lf 783705509597364358) (lf 3482023) (lf 8117504244514963456060) (lf 783705509597364358)) (node (lf 1080961228892078224) (lf 131955220676686) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716465226540220488) (lf 124807321583628) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175145137) (lf 999881590580625428) (lf 16175145137) (lf 16175145137))) (node (node (lf 2214797335) (lf 835591) (lf 2214797335) (lf 2214797335)) (node (lf 3825639465) (lf 1135001672419541036) (lf 3825639465) (lf 3825639465)) (node (lf 1777753) (lf 1022435873004388378) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 6789149499130388987926) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 810740302977712260) (lf 927853682484691020) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 4765294659) (lf 7527109350565335220276) (lf 4765294659) (lf 4765294659)) (node (lf 1827025) (lf 1044959920737026108) (lf 1827025) (lf 1827025)) (node (lf 3211529) (lf 7674638256163890004000) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646727) (lf 3244369) (lf 7969840213335401267248) (lf 1646727)) (node (lf 8707655931444491223180) (lf 113261375242286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947084) (lf 1135026961187029076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194637) (lf 7674539167076483022862) (lf 7584194637) (lf 7584194637))) (node (node (lf 9731956877) (lf 3375485) (lf 999907982081310788) (lf 9731956877)) (node (lf 31339638579237) (lf 136353804124246) (lf 31339638579237) (lf 31339638579237)) (node (lf 16174948497) (lf 1022420479036063758) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 6936768486617095995412) (lf 2007251) (lf 2007251))) (node (node (lf 12416458905) (lf 17046757502) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281242) (lf 9298276000423524368428) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12765696388745191374922) (lf 1044959918857977888) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2072827) (lf 990896381693231126) (lf 2072827) (lf 2072827))) (node (node (lf 7046766631) (lf 963883579015348302) (lf 7046766631) (lf 7046766631)) (node (lf 918844288368394372) (lf 7896134307331279798330) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 1022438074980466758) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 8560136014899087638560) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 1044957170078908448) (lf 77978150488493595035746308)) (node (lf 3959791659) (lf 117656670486614) (lf 3959791659) (lf 3959791659)) (node (lf 1646665) (lf 1135019264605585484) (lf 1646665) (lf 1646665)) (node (lf 62129454227529) (lf 855766401967898636) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624254603) (lf 3539291) (lf 7674692312553558081592) (lf 13624254603)) (node (lf 105015105872015) (lf 138550545711156) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523106831) (lf 1117010363385954390) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927727) (lf 855780695753490446) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403111059) (lf 11678031918) (lf 999920078051573848) (lf 10403111059)) (node (lf 134702859460757) (lf 139654083887216) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 1022425976996937748) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 8117450179329202356244) (lf 7852564533) (lf 7852564533))) (node (node (lf 157232310468630) (lf 810743599364210734) (lf 157232310468630) (lf 157232310468630)) (node (lf 68723570860085) (lf 927837187461464110) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 1022435873809694758) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884832141422) (lf 855780696558796826) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 106501) (lf 3359035) (lf 7674728330355460833316) (lf 106501)) (node (lf 26941055131685) (lf 138547525812324) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 9150666036628746534988) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 8117414146134136815628) (lf 893027) (lf 893027))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 999917876880801848) (lf 7527046280383705464964)) (node (lf 7583703057) (lf 119860458373196) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1144050653250650212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510795824) (lf 1044939576684904462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 98966248267908) (lf 688133) (lf 98966248267908) (lf 98966248267908)) (node (lf 16577405079) (lf 7600896322462261133356) (lf 16577405079) (lf 16577405079)) (node (lf 119311441649815) (lf 124809469149206) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 6125039690877872898070) (lf 17114783959) (lf 17114783959))) (node (node (lf 1351717) (lf 981883683739484212) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 9371927869829187059758) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 936849884207251512) (lf 17114587343) (lf 17114587343)) (node (lf 2072825) (lf 6936714450018637217824) (lf 2072825) (lf 2072825)))) (node (node (node (lf 1630343) (lf 3342661) (lf 999907980068044838) (lf 1630343)) (node (lf 95119232770189) (lf 11543412780) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893197963) (lf 1144027563506303054) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 6789077437138304417806) (lf 1958115) (lf 1958115))) (node (node (lf 927837190347636870) (lf 3424627) (lf 999917877149237308) (lf 927837190347636870)) (node (lf 3959840787) (lf 14362001492) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226540187664) (lf 1022435872064864268) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 974965) (lf 6936696429023057936404) (lf 974965) (lf 974965))) (node (node (lf 3825410069) (lf 16107233392) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 9371909854331165917228) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865689) (lf 1022407286104293408) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114361) (lf 999895884366217238) (lf 16712114361) (lf 16712114361))) (node (node (lf 10846892702916925472774) (lf 112159112331340) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161584323) (lf 1080962874132299828) (lf 14161584323) (lf 14161584323)) (node (lf 1810649) (lf 124809066823768) (lf 1810649) (lf 1810649)) (node (lf 3326217) (lf 6936804522011184791584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646725) (lf 3375445) (lf 882809992380973104) (lf 1646725)) (node (lf 1433647) (lf 11677761582) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 131948912361556) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 6789122473134578204686) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715085) (lf 3473789) (lf 8117540277710028996676) (lf 10805715085)) (node (lf 33538930286629) (lf 14630568026) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 936826794463068174) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 999895884231999508) (lf 2023603) (lf 2023603))) (node (node (lf 1269787) (lf 810742494416699399) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 9371756733043346669614) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 1022420480512458788) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072701) (lf 999907978994302998) (lf 2072701) (lf 2072701))) (node (node (lf 3825606697) (lf 1135020364721520718) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 8043744288718243676218) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 1022438075651555408) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 990896382364319776) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 8560172043696106668064) (lf 155653)) (node (lf 12416524455) (lf 8926314580) (lf 12416524455) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 102261427306554) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 1044959922616074328) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1646745) (lf 3473751) (lf 7674728336952530599984) (lf 1646745)) (node (lf 11142328842871013457958) (lf 139649654702126) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 121509793800333) (lf 1144050653250650196) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177901) (lf 8117288046444081840142) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 3408255) (lf 7969930297422576746566) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 835684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 124809469083662) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 999900282278576148) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 927836090164428844) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 837765195048108078) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439131) (lf 1022431475628900388) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020088513050675216444) (lf 6493974574551758274586) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1138823) (lf 3522863) (lf 7969786163542802956324) (lf 1138823)) (node (lf 3959775243) (lf 1135024762163740677) (lf 3959775243) (lf 3959775243)) (node (lf 5436416069) (lf 981896875798642764) (lf 5436416069) (lf 5436416069)) (node (lf 108807456308923179341512744) (lf 7674566187574735667212) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3375461) (lf 936853188446388280) (lf 13624369291)) (node (lf 8781442908838841073806) (lf 117660227125306) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 119853613351002) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 855785093800067086) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 12080021511) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 124809469132820) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 138555110105268) (lf 999917874464882708) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 270361) (lf 927837189676056622) (lf 270361) (lf 270361)) (node (lf 68723570810925) (lf 1080959575597416494) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846287667276) (lf 1130506872374657072) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 17114783967) (lf 855785094605373466) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1220741) (lf 3350935) (lf 8560081975002093977638) (lf 1220741)) (node (lf 33538393350157) (lf 138547391594598) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 981897974504915022) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1007727) (lf 999913475881435148) (lf 1007727) (lf 1007727))) (node (node (lf 5301739535) (lf 3457387) (lf 990896384243367996) (lf 5301739535)) (node (lf 132503030833321) (lf 138552156323916) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 1022399588180606988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 999917874062229518) (lf 16175177961) (lf 16175177961))) (node (node (lf 10268893331) (lf 14630469637) (lf 10268893331) (lf 10268893331)) (node (lf 855785096216887446) (lf 8855355984270085161004) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976533143) (lf 1022408385213284378) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 7305631311597431685142) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414891845003001860) (lf 1144013270459334708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094107681) (lf 1080959575597563950) (lf 4094107681) (lf 4094107681)) (node (lf 1144036915530088654) (lf 1044959920468590648) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195139) (lf 7969741125347505913888) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335897) (lf 3293511) (lf 8117396151526836600880) (lf 335897)) (node (lf 130304812916909) (lf 131952938975276) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388921869) (lf 117654455763028) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 8117243010447808053262) (lf 2056395) (lf 2056395))) (node (node (lf 5435957263) (lf 3424633) (lf 990906279982235728) (lf 5435957263)) (node (lf 12148170899) (lf 16643981396) (lf 12148170899) (lf 12148170899)) (node (lf 16174948559) (lf 1022399588314824718) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 999887088138846228) (lf 974899) (lf 974899))) (node (node (lf 10268893333) (lf 16912449541) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 9371927868729675431980) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 124807321747488) (lf 14564384969) (lf 14564384969)) (node (lf 16711884985) (lf 8560117995003019984918) (lf 16711884985) (lf 16711884985))) (node (node (lf 11745435815) (lf 1080976069681348684) (lf 11745435815) (lf 11745435815)) (node (lf 1613893) (lf 98962892423220) (lf 1613893) (lf 1613893)) (node (lf 1777873) (lf 1022431477776384068) (lf 1777873) (lf 1777873)) (node (lf 3293453) (lf 999900283083882528) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 8117504229121800667168) (lf 155655)) (node (lf 15637749925) (lf 131948912214023) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 7896134317226884448332) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755045) (lf 5903597691702104670220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1006739467) (lf 3277145) (lf 999913478297354288) (lf 1006739467)) (node (lf 97318524510351) (lf 12080283700) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 9150566962934502342742) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 855774098683625486) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 3539327) (lf 999920076843614278) (lf 1812111379)) (node (lf 103916265447589) (lf 17046683748) (lf 103916265447589) (lf 103916265447589)) (node (lf 51133264076883) (lf 1022405086275698708) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131109) (lf 8117414150532183326740) (lf 8121131109) (lf 8121131109))) (node (node (lf 119859250946194) (lf 94566926286892) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224218816401005428890) (lf 918829988206706734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245001371) (lf 1022413883576811558) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980549853) (lf 7674566195271317061658) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1335435) (lf 3375413) (lf 6936804524210208047140) (lf 1335435)) (node (lf 11611234443) (lf 8926314596) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 1117004865827799116) (lf 7047094345) (lf 7047094345)) (node (lf 136355549880520) (lf 999889286625263628) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 9887797105876965343236) (lf 3506533) (lf 1044939579503476792) (lf 9887797105876965343236)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1117012562409209946) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 855787292823355406) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981044251920580612) (lf 12483354682) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416606375) (lf 9150368781461153497132) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713788950) (lf 1022408384944848918) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 6789095455934860443670) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885984291) (lf 1080959577006932014) (lf 2885984291) (lf 2885984291)) (node (lf 139100905971885) (lf 8855401021365870575662) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353229) (lf 1022435874480783408) (lf 16980353229) (lf 16980353229)) (node (lf 17114587327) (lf 972881983452151834) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 122887) (lf 3522881) (lf 999900283486535718) (lf 122887)) (node (lf 90673421238059478307651620) (lf 1135043454465704056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 963883576800755790) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 8560280119092047478796) (lf 811051) (lf 811051))) (node (node (lf 113809185431691) (lf 3408241) (lf 999906882032795708) (lf 113809185431691)) (node (lf 8855234388183685070992) (lf 119860592590926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843434513) (lf 1022413881831981068) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177905) (lf 6789077440436839301140) (lf 16175177905) (lf 16175177905))) (node (node (lf 963853893275631750) (lf 1089636) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1107989974287171734) (lf 9150512896649229615148) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076770979996205891734) (lf 1022424877887946778) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130793) (lf 999887088273063958) (lf 16712130793) (lf 16712130793))) (node (node (lf 99517413531813) (lf 1080966174076698682) (lf 99517413531813) (lf 99517413531813)) (node (lf 175925887434784) (lf 9372026949020989390894) (lf 175925887434784) (lf 175925887434784)) (node (lf 14967054545) (lf 1022435875286089788) (lf 14967054545) (lf 14967054545)) (node (lf 3547567) (lf 6789194540624220913696) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 3457359) (lf 7231970450385677025328) (lf 1187975)) (node (lf 130304812884109) (lf 98967723868206) (lf 130304812884109) (lf 130304812884109)) (node (lf 51132727140365) (lf 1144031961552699476) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 6936669404126758780942) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 3539321) (lf 122060556189788) (lf 3288604689)) (node (lf 12550824099) (lf 14362116182) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1022408384407977998) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 999889287162134548) (lf 2023669) (lf 2023669))) (node (node (lf 10805780629) (lf 17046683653) (lf 10805780629) (lf 10805780629)) (node (lf 33539064487963) (lf 1144008871808647212) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711884953) (lf 1022435873407041568) (lf 16711884953) (lf 16711884953)) (node (lf 1040507) (lf 882809990636142614) (lf 1040507) (lf 1040507))) (node (node (lf 2751782949) (lf 1135019265209892940) (lf 2751782949) (lf 2751782949)) (node (lf 97926090784102505085681668) (lf 8043699252721969889338) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999920078052524192) (lf 1044959921273897028) (lf 999920078052524192) (lf 999920078052524192)) (node (lf 3195157) (lf 7674692299359418548256) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 999917875270189088) (lf 286739)) (node (lf 1400875) (lf 139646903238740) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 112157031825484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454243913) (lf 7674512144379207122956) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9597722763) (lf 3440987) (lf 999920075367219248) (lf 9597722763)) (node (lf 131403519221903) (lf 12080431156) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1117010363385938006) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 7674593210272011567118) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 11543814188) (lf 999920077514702928) (lf 10403094675)) (node (lf 134702591025317) (lf 17046683750) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1022420479438716948) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566549) (lf 122058542579732) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214813711) (lf 1080958476085460999) (lf 2214813711) (lf 2214813711)) (node (lf 4094124077) (lf 927837186387722286) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 1022425978204897318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16980353213) (lf 999890387076431898) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1597603) (lf 3178809) (lf 999902482375606308) (lf 1597603)) (node (lf 12550758563) (lf 131950455947364) (lf 12550758563) (lf 12550758563)) (node (lf 14564270279) (lf 1117004865827815500) (lf 14564270279) (lf 14564270279)) (node (lf 1117024664621220008) (lf 855785093665849356) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 112711552868493) (lf 3424615) (lf 999907981276004408) (lf 112711552868493)) (node (lf 3288702993) (lf 113263388508236) (lf 3288702993) (lf 3288702993)) (node (lf 122609439662223) (lf 9372063002007264231514) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 936853185627815950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 13825064965) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577454265) (lf 810742497772208172) (lf 16577454265) (lf 16577454265)) (node (lf 122610110881991) (lf 1022431474689376278) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114800375) (lf 7674539171474529533974) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013838499) (lf 918833288956182580) (lf 12013838499) (lf 12013838499)) (node (lf 138551150198956) (lf 981880383124226094) (lf 138551150198956) (lf 138551150198956)) (node (lf 17114587355) (lf 1022420481854636088) (lf 17114587355) (lf 17114587355)) (node (lf 2089209) (lf 999920073890824218) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1171591) (lf 3195205) (lf 990896382766972966) (lf 1171591)) (node (lf 103915728511147) (lf 102266124582956) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 981897975310270542) (lf 13758980235) (lf 13758980235)) (node (lf 1941731) (lf 5903633721598635327502) (lf 1941731) (lf 1941731))) (node (node (lf 927820697673220230) (lf 3539313) (lf 999913479102660668) (lf 927820697673220230)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1022424876948422668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132506789224625) (lf 999883789603913748) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 1106022) (lf 3825410071) (lf 3825410071)) (node (lf 8120639541) (lf 8043744281021662281772) (lf 8120639541) (lf 8120639541)) (node (lf 66526426882133) (lf 1022438072027676698) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 999890386807996438) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 810742502000967812) (lf 112159112200268) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97322144410151951708749891) (lf 837768493582991412) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14966988961) (lf 124807724646468) (lf 14966988961) (lf 14966988961)) (node (lf 3227913) (lf 7969786161343779700768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187973) (lf 3260753) (lf 8117414165925346115632) (lf 1187973)) (node (lf 8707709976289488486540) (lf 11677630510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939107644646129676) (lf 6845923412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 8117261024846317568014) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715087) (lf 3391869) (lf 7969930296323065118788) (lf 10805715087)) (node (lf 33538661834789) (lf 138552827412566) (lf 33538661834789) (lf 33538661834789)) (node (lf 8855378520966094717072) (lf 124807321600014) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007219) (lf 855780696156143636) (lf 2007219) (lf 2007219))) (node (node (lf 14563942553) (lf 783720902088310828) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446215706) (lf 9372062976718496792620) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12765696388745191374874) (lf 1022408385884373028) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2089211) (lf 122058542596118) (lf 2089211) (lf 2089211))) (node (node (lf 3288670245) (lf 113258623959118) (lf 3288670245) (lf 3288670245)) (node (lf 109964384813188) (lf 8043708259921224646714) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859747) (lf 124809469542470) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 882809991307231264) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 7674593222366639472676) (lf 1138821)) (node (lf 3020251147) (lf 117656804704342) (lf 3020251147) (lf 3020251147)) (node (lf 4899528773) (lf 1144026463994544204) (lf 4899528773) (lf 4899528773)) (node (lf 62129454227497) (lf 999881590043754508) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10403045515) (lf 3195229) (lf 8117414170323392626744) (lf 10403045515)) (node (lf 131403384938639) (lf 139650057355316) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758551622) (lf 1135024762163871830) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735119) (lf 7674638246268285353998) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 11677319175) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 138555109113976) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 936830092997951508) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 999906879348441108) (lf 7852433461) (lf 7852433461))) (node (node (lf 157232310468622) (lf 837765197128482862) (lf 157232310468622) (lf 157232310468622)) (node (lf 68723570860077) (lf 9150512897748741242926) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 1022438072832983078) (lf 68725718605909) (lf 68725718605909)) (node (lf 1720444884832141422) (lf 7674638252865355120666) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 172037) (lf 3391803) (lf 8117450188125295378468) (lf 172037)) (node (lf 33538124898341) (lf 131950321729638) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638012101) (lf 9298276018015710412876) (lf 15638012101) (lf 15638012101)) (node (lf 1007725) (lf 999902480764993548) (lf 1007725) (lf 1007725))) (node (node (lf 918828891447050372) (lf 3260777) (lf 999920075904090168) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 13691027532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191291231262545068174) (lf 1135043453861691494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312604388730732592) (lf 999906878945787918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 1089620) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 8043618180232095678508) (lf 12819259543) (lf 12819259543)) (node (lf 135804250415255) (lf 138003608682518) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089207) (lf 6493974572352735019030) (lf 2089207) (lf 2089207))) (node (node (lf 55528894308389) (lf 98964972798004) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 95664357539886) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245099727) (lf 1022431476971077688) (lf 122610245099727) (lf 122610245099727)) (node (lf 2072817) (lf 855774099891585056) (lf 2072817) (lf 2072817)))) (node (node (node (lf 204807) (lf 3162439) (lf 6936804530807277813808) (lf 204807)) (node (lf 103915460059277) (lf 117659287601196) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504387) (lf 1135020364117360718) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 6936651389728249266190) (lf 1958091) (lf 1958091))) (node (node (lf 1187857) (lf 3539315) (lf 999920076172525628) (lf 1187857)) (node (lf 11289668610479358230546) (lf 14630469716) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12396716465226405969936) (lf 1022438071088152588) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958547) (lf 855771900062990356) (lf 958547) (lf 958547))) (node (node (lf 5972893717) (lf 16643981317) (lf 5972893717) (lf 5972893717)) (node (lf 12416622761) (lf 981879283612598316) (lf 12416622761) (lf 12416622761)) (node (lf 12691760790363645214744) (lf 1022408385615937568) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136905641238745) (lf 8560081966206000955414) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811084653856798556166) (lf 112156897542151) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 1116991671688134708) (lf 13624729795) (lf 13624729795)) (node (lf 14832836769) (lf 15235530942) (lf 14832836769) (lf 14832836769)) (node (lf 3178765) (lf 855785095008026656) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253521) (lf 3424597) (lf 972881984928546864) (lf 1253521)) (node (lf 26941189349415) (lf 11677777966) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 136347495743572) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 855771899660337166) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 3506557) (lf 999917877686108228) (lf 11879456909)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107619411) (lf 1022431474152505358) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 855785094202720276) (lf 2056419) (lf 2056419))) (node (node (lf 3959644179) (lf 837764092583575557) (lf 3959644179) (lf 3959644179)) (node (lf 105016045559963) (lf 7527109347266800336942) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350227) (lf 124807321780260) (lf 122610379350227) (lf 122610379350227)) (node (lf 68727329235005) (lf 999913476552523798) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7046832169) (lf 1144027563506122759) (lf 7046832169) (lf 7046832169)) (node (lf 56630687899719) (lf 963872581684478010) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076771388835266596) (lf 124809469624400) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 122058542678048) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 8117459193125526880288) (lf 286725)) (node (lf 15637749927) (lf 9060532308) (lf 15637749927) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 1135009369001082938) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 124809469722716) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646761) (lf 3490135) (lf 8117450194722365145136) (lf 1646761)) (node (lf 11142328842871013457934) (lf 102266661453876) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 130305886822541) (lf 1144052852273938516) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484301) (lf 999887087736193038) (lf 16980484301) (lf 16980484301))) (node (node (lf 7674638256168252850316) (lf 3441023) (lf 8560226107782356140102) (lf 7674638256168252850316)) (node (lf 93091568025196665124454420) (lf 16107044964) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 1044959917650018318) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 855787293226008596) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868939) (lf 94566926155820) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 7600977388355065577518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733373595) (lf 1022435873675477028) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050138345532) (lf 6789122479731647971354) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1204359) (lf 3309873) (lf 8117360116132747804708) (lf 1204359)) (node (lf 11745468587) (lf 119855693742170) (lf 11745468587) (lf 11745468587)) (node (lf 5973286981) (lf 9371927886321861476428) (lf 5973286981) (lf 5973286981)) (node (lf 108807751456828358694338600) (lf 999887087601975308) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3391845) (lf 972881985465417784) (lf 7453250302387237781643)) (node (lf 8781505959783715651726) (lf 119859250413626) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609573945543) (lf 1117012562409193562) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175194287) (lf 8117396132835138928654) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 12080701492) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 783720898799976492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1044959918052671508) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 999920073488171028) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 95666437783598) (lf 270353) (lf 270353)) (node (lf 103916399665325) (lf 1135002771931168814) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 104465416609840) (lf 14832853197) (lf 14832853197)) (node (lf 17114783935) (lf 999900282681229338) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1351813) (lf 3375425) (lf 6936804525309719674918) (lf 1351813)) (node (lf 33538124849165) (lf 138547525812326) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 1135020364117213262) (lf 1663051) (lf 1663051)) (node (lf 909387) (lf 8117540246923703418892) (lf 909387) (lf 909387))) (node (node (lf 5301723147) (lf 3539307) (lf 122058542907452) (lf 5301723147)) (node (lf 132503030833297) (lf 139651667968076) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 1022401787203895308) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 999920073085517838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118207768879251) (lf 14630821978) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287270054) (lf 9298077842039919706156) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9076798002144061571270) (lf 1022413882771505178) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164280) (lf 7674566193072293806102) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88255274414894044227608580) (lf 927843783054671879) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4094042145) (lf 1116988373153398830) (lf 4094042145) (lf 4094042145)) (node (lf 14967087321) (lf 1022424880169648188) (lf 14967087321) (lf 14967087321)) (node (lf 3293443) (lf 8117315077937450762272) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598041) (lf 3342663) (lf 999900284157624368) (lf 598041)) (node (lf 103915460010125) (lf 136350985551916) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 117654589980756) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056363) (lf 999881590177972238) (lf 2056363) (lf 2056363))) (node (node (lf 2214731789) (lf 3449251) (lf 122059750883408) (lf 2214731789)) (node (lf 1532083) (lf 16912449620) (lf 1532083) (lf 1532083)) (node (lf 14027448465) (lf 1022401787338113038) (lf 14027448465) (lf 14027448465)) (node (lf 811059) (lf 6493992585651732906004) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 16912523388) (lf 10805780631) (lf 10805780631)) (node (lf 136901614280857) (lf 1144008871808630828) (lf 136901614280857) (lf 136901614280857)) (node (lf 16711885015) (lf 1022424878290599968) (lf 16711885015) (lf 16711885015)) (node (lf 136904835801273) (lf 855787293360226326) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11745419427) (lf 1080976068271767559) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021443) (lf 1080962874132430900) (lf 55531042021443) (lf 55531042021443)) (node (lf 14564335777) (lf 1022435875822960708) (lf 14564335777) (lf 14564335777)) (node (lf 3326221) (lf 8560118000500578123808) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 548871) (lf 3162407) (lf 999913477223612448) (lf 548871)) (node (lf 12416589993) (lf 136348368306260) (lf 12416589993) (lf 12416589993)) (node (lf 118211393151171) (lf 9298086866831360507980) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 855762003921321996) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1812045835) (lf 3342681) (lf 8560226095687728234544) (lf 1812045835)) (node (lf 105015240155303) (lf 117659824472116) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 9298140915524447191126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 7674584203072756809742) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 1105925) (lf 8117540284307098763344) (lf 1812127763)) (node (lf 103916265447573) (lf 16107044966) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369477) (lf 1022407285298987028) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131093) (lf 999902481301864468) (lf 8121131093) (lf 8121131093))) (node (node (lf 119859250946186) (lf 94564711235591) (lf 119859250946186) (lf 119859250946186)) (node (lf 9224227823600260169882) (lf 8855355985369596788782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675210) (lf 1022418281623388198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980549821) (lf 8117288053041151606810) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3424565) (lf 855785095276462116) (lf 1597579)) (node (lf 11745452195) (lf 9060532324) (lf 11745452195) (lf 11745452195)) (node (lf 7047159881) (lf 1135019264605716556) (lf 7047159881) (lf 7047159881)) (node (lf 136355549880488) (lf 6936768482219049484300) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 81000834017446539126980612) (lf 3539301) (lf 7674728341350577111096) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 136351925076026) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 1135026961187127386) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144046262788145326) (lf 8117414147233648443406) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 83418980840614172431630340) (lf 13690830853) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416606359) (lf 9297942734051098345516) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419007622332438) (lf 1022420479572934678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800679) (lf 6936669408524805292054) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422855203) (lf 1116988374025961518) (lf 3422855203) (lf 3422855203)) (node (lf 103916332548268) (lf 9150548926545760272430) (lf 103916332548268) (lf 103916332548268)) (node (lf 138553297944780) (lf 1022438073504071728) (lf 138553297944780) (lf 138553297944780)) (node (lf 9408965512754617893054) (lf 122058542628890) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3547567) (lf 8560118003799113007142) (lf 188423)) (node (lf 90673421238059478307651596) (lf 1135043453861691399) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893214411) (lf 9150548944137946316878) (lf 13893214411) (lf 13893214411)) (node (lf 614443) (lf 855765302590472206) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3441009) (lf 8560172059089269456956) (lf 113811198713999)) (node (lf 1080961229026328720) (lf 13825245262) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 1022418279878557708) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 855766402504769556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253401) (lf 835589) (lf 1253401) (lf 1253401)) (node (lf 1107989973884518550) (lf 9298086849239174463532) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076798002144061472918) (lf 1022425977399590938) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130777) (lf 855774099220496406) (lf 16712130777) (lf 16712130777))) (node (node (lf 6641602578041397330052) (lf 1116994971095728186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175925887369248) (lf 9298276001523035996206) (lf 175925887369248) (lf 175925887369248)) (node (lf 1827033) (lf 990895278759051324) (lf 1827033) (lf 1827033)) (node (lf 3383707) (lf 6936768493214165762080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253511) (lf 3490127) (lf 7305757426680649449520) (lf 1253511)) (node (lf 6936768500368374268044) (lf 102266258800686) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 119853613269076) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194661) (lf 855768601125404686) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 3187075) (lf 127558248546408) (lf 5436088337)) (node (lf 12550824083) (lf 14362132566) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579089) (lf 1022413881966198798) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056437) (lf 8117315071340380995604) (lf 2056437) (lf 2056437))) (node (node (lf 12416393365) (lf 17046741118) (lf 12416393365) (lf 12416393365)) (node (lf 32439015923739) (lf 9298239971626505338924) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117012018962432152) (lf 1022438072430329888) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007707) (lf 936853186164686870) (lf 1007707) (lf 1007707))) (node (node (lf 3288670247) (lf 113258623828046) (lf 3288670247) (lf 3288670247)) (node (lf 97926681115941660810297348) (lf 918836585276473402) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 1022431477910601798) (lf 827491) (lf 827491)) (node (lf 3227925) (lf 8117414157129253093408) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 8560262115688654241824) (lf 548883)) (node (lf 3154485291) (lf 117656670470230) (lf 3154485291) (lf 3154485291)) (node (lf 963883583378350214) (lf 1080976068271833164) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 62129454243881) (lf 8117234002149041668108) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403029131) (lf 3473755) (lf 8560280138883256778800) (lf 10403029131)) (node (lf 96218744414351) (lf 131953475846196) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523139655) (lf 1144031961552814166) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735143) (lf 6789194530728616263694) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 11543830572) (lf 8560280156475442823248) (lf 12013707411)) (node (lf 134702591025301) (lf 136355548954736) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 124807321649172) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566517) (lf 1044939577087557652) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214780943) (lf 1116987274514333740) (lf 2214780943) (lf 2214780943)) (node (lf 8389107771) (lf 7896134300734210031662) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 936839988602601510) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9335178535360133824700) (lf 6789194537325686030362) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 122058542710820) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 136348502524004) (lf 12550758539) (lf 12550758539)) (node (lf 15638012103) (lf 1135019264605732940) (lf 15638012103) (lf 15638012103)) (node (lf 1117024664621220008) (lf 999900281741705228) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 774698310208405636) (lf 3457383) (lf 999913478834225208) (lf 774698310208405636)) (node (lf 7583703085) (lf 13690896460) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 136347495743588) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992464) (lf 990896381156360206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810731505810817156) (lf 13825515598) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416508055) (lf 9371756731943835041836) (lf 12416508055) (lf 12416508055)) (node (lf 122610110881943) (lf 1022435872735952918) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 8117261029244364079126) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476983971) (lf 927840488210939956) (lf 11476983971) (lf 11476983971)) (node (lf 138551150149804) (lf 8855419035764380090414) (lf 138551150149804) (lf 138551150149804)) (node (lf 14967038159) (lf 1022424879901212728) (lf 14967038159) (lf 14967038159)) (node (lf 2089201) (lf 1044957169676255258) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1237127) (lf 3227973) (lf 122058542727206) (lf 1237127)) (node (lf 97318390292621) (lf 112161729380396) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198019) (lf 9150566958536455831630) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 6124994650483552600078) (lf 1941707) (lf 1941707))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 8560226102284798001212) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 138552290541646) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 1022425976460066828) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 6051252713483388846100) (lf 16174948529) (lf 16174948529))) (node (node (lf 5972893719) (lf 16107044869) (lf 5972893719) (lf 5972893719)) (node (lf 8120639529) (lf 8855401020266358947884) (lf 8120639529) (lf 8120639529)) (node (lf 48934106603545) (lf 124809469181978) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712114409) (lf 6936768487716607623190) (lf 16712114409) (lf 16712114409))) (node (node (lf 810742502202318980) (lf 112155823800327) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13356277955) (lf 9371873829932193398836) (lf 13356277955) (lf 13356277955)) (node (lf 1826977) (lf 114361960783952) (lf 1826977) (lf 1826977)) (node (lf 3260681) (lf 999895885037305888) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253509) (lf 3293521) (lf 999902483180912688) (lf 1253509)) (node (lf 8707709974640019669132) (lf 117659421818926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 131948912345172) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 999883789201260558) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456911) (lf 3416479) (lf 999913479639531588) (lf 11879456911)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1022424877082640398) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 7674638249566820237332) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 810742494416699397) (lf 14564139161) (lf 14564139161)) (node (lf 11585104749883086422042) (lf 7896017207143898185774) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388745191309338) (lf 1022413883442593828) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056411) (lf 1044939577221775382) (lf 2056411) (lf 2056411))) (node (node (lf 3825541157) (lf 113258623975502) (lf 3825541157) (lf 3825541157)) (node (lf 112163408068740) (lf 9298086856935755857978) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731139018789) (lf 1044959921408114758) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 936853186835775520) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 6936768495413189017636) (lf 1204357)) (node (lf 3154468899) (lf 1080981567239487574) (lf 3154468899) (lf 3154468899)) (node (lf 5436416071) (lf 963882477289128012) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 999883789067042828) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476787339) (lf 3277149) (lf 999902483717783608) (lf 11476787339)) (node (lf 131404458745999) (lf 112162668904506) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 1144031961552830550) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735087) (lf 999895883829346318) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 11678048302) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 139654620758136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1022431474555158548) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980582645) (lf 999907978860085268) (lf 16980582645) (lf 16980582645))) (node (node (lf 157232310435854) (lf 837765192095219719) (lf 157232310435854) (lf 157232310435854)) (node (lf 4094074925) (lf 9298086850338686091310) (lf 4094074925) (lf 4094074925)) (node (lf 68725718605901) (lf 1044959919260631078) (lf 68725718605901) (lf 68725718605901)) (node (lf 210015244730486) (lf 7969786158045244817434) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 303109) (lf 3440955) (lf 6789194543922755797030) (lf 303109)) (node (lf 33538124898317) (lf 131950455947366) (lf 33538124898317) (lf 33538124898317)) (node (lf 14564335817) (lf 9372062994310682837068) (lf 14564335817) (lf 14564335817)) (node (lf 893003) (lf 8560136003903971360780) (lf 893003) (lf 893003))) (node (node (lf 918828891648401540) (lf 3309929) (lf 882809993186279484) (lf 918828891648401540)) (node (lf 97318524526761) (lf 13691043916) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 9298276037806919712880) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194345) (lf 7969885230639977381902) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838675991) (lf 1106004) (lf 5838675991) (lf 5838675991)) (node (lf 12819161239) (lf 837764095536480300) (lf 12819161239) (lf 12819161239)) (node (lf 122609976631495) (lf 1044959918186889238) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023639) (lf 6789122477532624715798) (lf 2023639) (lf 2023639))) (node (node (lf 55528894341157) (lf 98964972814388) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1080959575597547566) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 1022435875017654328) (lf 140202699612375) (lf 140202699612375)) (node (lf 2040049) (lf 8117306070738196004896) (lf 2040049) (lf 2040049)))) (node (node (node (lf 204817) (lf 3211591) (lf 855785096081768496) (lf 204817)) (node (lf 103915728511141) (lf 119858310889516) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698504331) (lf 9298239990318203011150) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 855766402102116366) (lf 1958059) (lf 1958059))) (node (node (lf 1140973581) (lf 3252619) (lf 8560280145480326545468) (lf 1140973581)) (node (lf 1482931) (lf 819284) (lf 1482931) (lf 1482931)) (node (lf 14027448525) (lf 124809469067276) (lf 14027448525) (lf 14027448525)) (node (lf 958515) (lf 7231844334202947633172) (lf 958515) (lf 958515))) (node (node (lf 3825475609) (lf 16644087928) (lf 3825475609) (lf 3825475609)) (node (lf 12416622745) (lf 8855419034664868462636) (lf 12416622745) (lf 12416622745)) (node (lf 103972048106303450790821912) (lf 1022413883174158368) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905641107641) (lf 855785094336938006) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10847144904496058220550) (lf 112159246549068) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14161600707) (lf 1144013269855010868) (lf 14161600707) (lf 14161600707)) (node (lf 1810641) (lf 16846143678) (lf 1810641) (lf 1810641)) (node (lf 3195149) (lf 7674674284960909033504) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384593) (lf 3490133) (lf 990896383438061616) (lf 1384593)) (node (lf 26941189349391) (lf 131953073193006) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 1117024657037197396) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 7305631307199385174030) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 3539325) (lf 8560262135479863541828) (lf 14026940557)) (node (lf 31339638464533) (lf 136354072559706) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586579) (lf 1022435872199081998) (lf 6107586579) (lf 6107586579)) (node (lf 2056403) (lf 7231952420594004721684) (lf 2056403) (lf 2056403))) (node (node (lf 3959644171) (lf 837764097616855084) (lf 3959644171) (lf 3959644171)) (node (lf 103916399648923) (lf 837765193840148526) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610379350219) (lf 1022424878559035428) (lf 122610379350219) (lf 122610379350219)) (node (lf 68726792364093) (lf 999917874599100438) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7046897705) (lf 117656804573268) (lf 7046897705) (lf 7046897705)) (node (lf 47834057990211) (lf 9298122885732774887482) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 1044959922079203408) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326231) (lf 1044939577892864032) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 999907979665391648) (lf 548869)) (node (lf 11879653541) (lf 131948912214021) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 9298239979323086733370) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1044959922884509788) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3178841) (lf 8560172052492199690288) (lf 7379454317793767374980)) (node (lf 11142328842871013425166) (lf 112162266251316) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8707854109071898132676) (lf 981902373356781654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484269) (lf 8560009904213916385294) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 3473791) (lf 999917877820325958) (lf 1204243)) (node (lf 101716973740197) (lf 16643981412) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569875) (lf 1022399588717477908) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 7231970434992514236436) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 94563637493767) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 918829987132964910) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 1022438072698765348) (lf 122610245066955) (lf 122610245066955)) (node (lf 114852565098911132447113276) (lf 855771900465643546) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335431) (lf 3227955) (lf 999895885305741348) (lf 1335431)) (node (lf 11611234467) (lf 1080983766262743130) (lf 11611234467) (lf 11611234467)) (node (lf 7047028805) (lf 112157031956556) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487591464) (lf 6493992581253686394892) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3424613) (lf 990896383974932536) (lf 1155085)) (node (lf 8781505959783715618958) (lf 12483067962) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 1144034160576069722) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 999900281875922958) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122323) (lf 12482723845) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424645268) (lf 7895990184446622285868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1022401787874983958) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 8560280123490093989908) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805772432) (lf 95666437914670) (lf 10805772432) (lf 10805772432)) (node (lf 139100906021045) (lf 963865984480493614) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353243) (lf 1022424879364341808) (lf 16980353243) (lf 16980353243)) (node (lf 17114718431) (lf 855787293628661786) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1613957) (lf 3408193) (lf 855785095410679846) (lf 1613957)) (node (lf 59927477723149) (lf 1135039056419192944) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302231115) (lf 1144027563506171982) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 999917873928011788) (lf 909355) (lf 909355))) (node (node (lf 5301985295) (lf 3285391) (lf 7969876248729490063420) (lf 5301985295)) (node (lf 797232803100295312) (lf 13825114190) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 1022405085738827788) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856689) (lf 1044957168870948878) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429659287) (lf 14630838362) (lf 14429659287) (lf 14429659287)) (node (lf 1107989974287270038) (lf 9371864818334892130348) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8191327264458147414166) (lf 1022420479841370138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466033208) (lf 7969714098252183502870) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 99517145063587) (lf 102263507550266) (lf 99517145063587) (lf 99517145063587)) (node (lf 3825606689) (lf 1144009971320274990) (lf 3825606689) (lf 3825606689)) (node (lf 1827037) (lf 1022425979681292348) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 999890387479085088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598057) (lf 3457357) (lf 8560118009296671146032) (lf 598057)) (node (lf 130304812884133) (lf 138550008840236) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132727140421) (lf 1117010363385823316) (lf 51132727140421) (lf 51132727140421)) (node (lf 1663147) (lf 6493947546356924235790) (lf 1663147) (lf 1663147))) (node (node (lf 3288473613) (lf 3473785) (lf 990910678028746840) (lf 3288473613)) (node (lf 1466531) (lf 17046683732) (lf 1466531) (lf 1466531)) (node (lf 14027432137) (lf 1022405085873045518) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 6789140490831622602772) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 16912449543) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424494424216) (lf 1080958476085936172) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14564384921) (lf 1022425977802244128) (lf 14564384921) (lf 14564384921)) (node (lf 9187586568371679461560) (lf 8117414151631694954518) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 783718705347707014) (lf 1117004866700378188) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 55530505183301) (lf 9298276004821570879540) (lf 55530505183301) (lf 55530505183301)) (node (lf 1777825) (lf 1022438074846249028) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 855787294031314976) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 8560226086891635212320) (lf 155659)) (node (lf 15637815465) (lf 136348502523988) (lf 15637815465) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 963882476215369804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273498665) (lf 7674485122781442850828) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5033271307) (lf 3359067) (lf 8117540266714912718896) (lf 5033271307)) (node (lf 97318524477583) (lf 119858847760436) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 117654590095446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523751535) (lf 6789149494732342476814) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422773267) (lf 95666437472263) (lf 999917878491414608) (lf 3422773267)) (node (lf 134702859493557) (lf 16643981414) (lf 134702859493557) (lf 134702859493557)) (node (lf 48933972369429) (lf 1022413882368851988) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121131061) (lf 8560136008302017871892) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983751221386) (lf 94566926303276) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 9298077843139431333934) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029675162) (lf 124807321796646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980484317) (lf 999887088541499418) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1335443) (lf 3473717) (lf 7231952429390097743908) (lf 1335443)) (node (lf 12550791339) (lf 131950321729636) (lf 12550791339) (lf 12550791339)) (node (lf 13490512069) (lf 1144026463994675276) (lf 13490512069) (lf 13490512069)) (node (lf 131957033337000) (lf 7231916387398939181068) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9887797121270329483268) (lf 3359079) (lf 7969876246530466807864) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 138550948364346) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 9298239996915272777818) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 999902480899211278) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645284720644) (lf 13691297868) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12819308711) (lf 6862999537914772619308) (lf 12819308711) (lf 12819308711)) (node (lf 119311441748167) (lf 1022424877619511318) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 855768601662275606) (lf 8523800663) (lf 8523800663))) (node (node (lf 3422871587) (lf 1135002772535476270) (lf 3422871587) (lf 3422871587)) (node (lf 1135011022429913260) (lf 9371909855430677545006) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14967070935) (lf 124809469362224) (lf 14967070935) (lf 14967070935)) (node (lf 17114833145) (lf 999913476820959258) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 319495) (lf 3457347) (lf 8117414160427787976742) (lf 319495)) (node (lf 90673421238057828838834188) (lf 95669054717996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980291) (lf 9298122896727891165262) (lf 13758980291) (lf 13758980291)) (node (lf 109412288176133264657432618) (lf 8117234003248553295886) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198697611) (lf 3457393) (lf 999907981544439868) (lf 113811198697611)) (node (lf 1080961229026295952) (lf 13825261646) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843418129) (lf 1022420478901846028) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175145169) (lf 7969669061156398088212) (lf 16175145169) (lf 16175145169))) (node (node (lf 1677910037) (lf 1089638) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 9371873825534146887724) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1022431474957811738) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 999889287296352278) (lf 16712130745) (lf 16712130745))) (node (node (lf 774711505958748292) (lf 1135009369605242938) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 175925618933792) (lf 9372062977818008420398) (lf 175925618933792) (lf 175925618933792)) (node (lf 14967054497) (lf 1022438074309378108) (lf 14967054497) (lf 14967054497)) (node (lf 3178761) (lf 855780696961450016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384583) (lf 3211601) (lf 7674692308155511570480) (lf 1384583)) (node (lf 8707709976289488486564) (lf 112161863598126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1080983764853276756) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389533805) (lf 7305604285601620901902) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436219409) (lf 3219847) (lf 7674737355146901635140) (lf 5436219409)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 1022418280012775438) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 999890386673778708) (lf 2007267) (lf 2007267))) (node (node (lf 14563877013) (lf 17046683655) (lf 14563877013) (lf 14563877013)) (node (lf 11585104750433446281258) (lf 9372026947921477763116) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1794139) (lf 124809469231136) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 972881983183716374) (lf 1007675) (lf 1007675))) (node (node (lf 3825541159) (lf 963883578881130574) (lf 3825541159) (lf 3825541159)) (node (lf 97926681115943860034904068) (lf 927843783457488954) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 843875) (lf 1022435875957178438) (lf 843875) (lf 843875)) (node (lf 3277077) (lf 999902482107170848) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548899) (lf 3375405) (lf 999920074293477408) (lf 548899)) (node (lf 3020251171) (lf 117656804687958) (lf 3020251171) (lf 3020251171)) (node (lf 963883583311200390) (lf 1117004865827668044) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 999880490532110348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3490139) (lf 855787295641927736) (lf 11476770955)) (node (lf 105015105904783) (lf 136351522422836) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139599) (lf 1080981565830119510) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927759) (lf 6936768483318561112078) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 11677319173) (lf 1044957173300133968) (lf 14161191059)) (node (lf 103915996881045) (lf 138554572243056) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1022424877485293588) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 7674728321559367811092) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812127759) (lf 1135001673023848492) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 8043708253324154880046) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810525) (lf 1022431475763118118) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 6936768489915630878746) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1089541) (lf 3309881) (lf 1044939578161299492) (lf 1089541)) (node (lf 1417261) (lf 138547391594596) (lf 1417261) (lf 1417261)) (node (lf 14027399365) (lf 1144026463994691660) (lf 14027399365) (lf 14027399365)) (node (lf 909421) (lf 855787292689137676) (lf 909421) (lf 909421))) (node (node (lf 918813498284261508) (lf 3506535) (lf 8117540271112959230008) (lf 918813498284261508)) (node (lf 7583703081) (lf 117661435084876) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491791) (lf 139646433280100) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577312605488510992432) (lf 122058542530574) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 13825531982) (lf 98966046916740) (lf 98966046916740)) (node (lf 16577405095) (lf 7527109346167288709164) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 1022438071759241238) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040055) (lf 999883789738131478) (lf 2040055) (lf 2040055))) (node (node (lf 8338730055520019054755) (lf 98964972666932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 9150566940944269787182) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 1022425979412856888) (lf 17114587351) (lf 17114587351)) (node (lf 16980582641) (lf 6789140497428692369440) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1368199) (lf 3260741) (lf 7674728331454972461094) (lf 1368199)) (node (lf 103915460059301) (lf 113261241024556) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 6493929531958414721038) (lf 1941675) (lf 1941675))) (node (node (lf 927837190414786694) (lf 3391859) (lf 8117540273311982485564) (lf 927837190414786694)) (node (lf 3959840803) (lf 139651802185806) (lf 3959840803) (lf 3959840803)) (node (lf 12396716465226540220432) (lf 1022431474018287628) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8892402629997261095088) (lf 6789122476433113088020) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 8120639513) (lf 9298122878036193493036) (lf 8120639513) (lf 8120639513)) (node (lf 66526426865737) (lf 1044959918455324698) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114393) (lf 855780696290361366) (lf 16712114393) (lf 16712114393))) (node (node (lf 1368103) (lf 963882479503720524) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 98962758074420) (lf 13624713411) (lf 13624713411)) (node (lf 14832836817) (lf 124808529952848) (lf 14832836817) (lf 14832836817)) (node (lf 3293449) (lf 8560081971703559094304) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384581) (lf 3342673) (lf 8560136023695180660784) (lf 1384581)) (node (lf 8707709976289488437388) (lf 119858445107246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 136347495727188) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6493974567954688507918) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940559) (lf 3441021) (lf 8560226106682844512324) (lf 14026940559)) (node (lf 29140480991253) (lf 14630551642) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839167571) (lf 1022425976594284558) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8117360107336654782484) (lf 2023635) (lf 2023635))) (node (node (lf 7969822190145161576596) (lf 810742499852582956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105016045559987) (lf 8043591159733843034158) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584816600607743361050) (lf 1022418281489170468) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2056379) (lf 999906879482658838) (lf 2056379) (lf 2056379))) (node (node (lf 7046766629) (lf 1080977169192976462) (lf 7046766629) (lf 7046766629)) (node (lf 112163609419908) (lf 1080966172667183162) (lf 112163609419908) (lf 112163609419908)) (node (lf 107598678076773038304280644) (lf 1022435876628267088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 972881983854805024) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 855780697229885476) (lf 1335429)) (node (lf 3959808043) (lf 1080981567373705302) (lf 3959808043) (lf 3959808043)) (node (lf 5973286983) (lf 9298122895628379537484) (lf 5973286983) (lf 5973286983)) (node (lf 66527500738601) (lf 6936696424625011425292) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13624270987) (lf 3318163) (lf 882809992917844024) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 113262180548666) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551566) (lf 9298239994716249522262) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 8560081961807954444302) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 12080021509) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 139654889193596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 1022435872601735188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114357) (lf 8117504222524730900500) (lf 16712114357) (lf 16712114357))) (node (node (lf 157231907782670) (lf 918829990421299246) (lf 157231907782670) (lf 157231907782670)) (node (lf 8389107765) (lf 981880382318870574) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 1022418282294476848) (lf 68725718556749) (lf 68725718556749)) (node (lf 210015244730478) (lf 8117360110635189665818) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 565253) (lf 3473723) (lf 6936768496512700645414) (lf 565253)) (node (lf 33538393350181) (lf 136348368306278) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638077641) (lf 9372081008709192351820) (lf 15638077641) (lf 15638077641)) (node (lf 892971) (lf 122058542514188) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 3342697) (lf 936853188714823740) (lf 1171471)) (node (lf 97318524526737) (lf 131955086458956) (lf 97318524526737) (lf 97318524526737)) (node (lf 8781650092566125297806) (lf 1022395190134030348) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194321) (lf 999907978457432078) (lf 16175194321) (lf 16175194321))) (node (node (lf 5838659603) (lf 14362001413) (lf 5838659603) (lf 5838659603)) (node (lf 16577454247) (lf 9297996777246626889772) (lf 16577454247) (lf 16577454247)) (node (lf 122609976631447) (lf 1022405086678351898) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039929) (lf 6936696430122569564182) (lf 2039929) (lf 2039929))) (node (node (lf 88253503491431971867082756) (lf 1080962875541815348) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044462) (lf 1116988373153382446) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612367) (lf 1022438074040942648) (lf 140202699612367) (lf 140202699612367)) (node (lf 139654890193136) (lf 6789149504627947126816) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 335889) (lf 3227975) (lf 7231952435987167510576) (lf 335889)) (node (lf 97318390243469) (lf 11543543852) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 9298276019115222040654) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 7305586271203111387150) (lf 1859787) (lf 1859787))) (node (node (lf 2214731791) (lf 3375481) (lf 122058945577028) (lf 2214731791)) (node (lf 12550840499) (lf 835668) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 1044959917515800588) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 7969714097152671875092) (lf 974947) (lf 974947))) (node (node (lf 5972959257) (lf 16643981319) (lf 5972959257) (lf 5972959257)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 12691900403601495359512) (lf 1022418281220735008) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712016089) (lf 7969822184643240591382) (lf 16712016089) (lf 16712016089))) (node (node (lf 10847144907794660253702) (lf 112159112347724) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14161633475) (lf 981883681659109428) (lf 14161633475) (lf 14161633475)) (node (lf 14832771233) (lf 127558584090728) (lf 14832771233) (lf 14832771233)) (node (lf 3244301) (lf 7969822190140798730272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646737) (lf 3408215) (lf 122058542809136) (lf 1646737)) (node (lf 26941189316623) (lf 136351119769646) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 1135039055815114836) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315497005) (lf 7674566188674247294990) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879587985) (lf 3359103) (lf 999920076709396548) (lf 11879587985)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1022438071222370318) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7969822183543728963604) (lf 1859795) (lf 1859795))) (node (node (lf 6107389979) (lf 918828890909671468) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 8043618181331607306286) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610379350171) (lf 1022425978070679588) (lf 122610379350171) (lf 122610379350171)) (node (lf 14020088513050675347548) (lf 999920073622388758) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11342766245) (lf 8926298196) (lf 11342766245) (lf 11342766245)) (node (lf 56630151012419) (lf 981886980059775034) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 1022438076188426328) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359007) (lf 7969876233336327274528) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p38444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd647687f491af23d446b86e8a4e349c4095927391121fae47787eaa4e310942b0526f80d202a4936c7dd0fa149ae20984c2a4d3015402b834ca4cf1c6446cc8e511b21ba23d0c72d0d2a1e842a552658e5a1a5425e87a187f21e848ee860091071cc429488830c01498e43787dd91de1f72930c101010d497e03481c124bb20143e8525b8b362bda92cc5610fab01a43ea888aa4af1f4c46e8870900f23744035255a24a0f22929c175010d06363ba877703170634014818aa4a308641cd8372a49f0b0435282a4a49b44b4389863d0efd48fe1b9923f0af1492e27f83dd081d49261a683450232059c0a5524783e606fa8dac457236949163ba86a708ae1eb437b858ca48748cc2c986690a0e141411582270069490633e83a10f0948fe420884d1131472e10c8221037d220647288809183193c35a91cb118121b6450886ca47b213442048b591a222d247fc2ad050920e647f88390f371dac3cd86e306dd48ee8b388f0a2df1dbc0bf912906e219348b75239810a0b4291bd1d90cd1470633991c0a37717bc8dd523581ea034a919c65f0dfe164a918c4010c0148be30486b6a45b18b4915c20d06cd48a626f84bca44f113424352258876021a890c777223e0e2c89082eb05da47b2911c7d500d1447e3bb8667046608d488f4837913e20da461c8c30c9d48863418457240d487e3b4872f0f3947a63bb870305d60bb48f48594a43b141401a48f38eee163c381838c8f8f1f1c479521b898e1ae290cc68309d212328e2c76d089219ec8e25217845e19a290ac2c91f41484e3bb822f07761aa41c286f90f59223e480888ea3b71db42ba85730c8a476a8b1c777030a11748b192108f3f1dac3cf52118eee08d40c2838aa41f1a6c3cf520d91e623d4423520b8d46464a3e6c76911fe240c3e687c711e22244905513d8eee44f2905c5750ae618f436d877ea26b04640c442cd8eee44d2164c2cd00fa0b22904c7770772446a2a6c77707721eb22a3c54d0dee151a903c6a30cd1481622c84550069480e3b5877f24032f848ffc76b0e5a1a543cd46058bde18128fec44d23912f6e3898bdaa3f717cc0f351f98f9a230432751f78c9e23c448088c0912f1a0c8ca826f0582079a3e4c7c9112d47d633d859d23e71dac8f8877f22b723c43e6888f11fe456a8f8c44b0d361dac36c86db0f3245942b851ef91ea22428f6c45d23d147ae051818323d3116c01a5165a2ca22428f3c0310311479605183df024200d28f1c3a90d0e09ba8f0c2b50d6d477e3048602a3bb22cc48251db8dc21e628ecc5f10be600d28ebc77705ca0e328eac72f0f31474e47c886791a2219a8e8c6b7239f23cc47a88caa05b07f40fb902ca39b448c46451cb920223228e4c6892325471e27c85990ae1471648187c7112223fc3e688f10b3a1dfc36d8570a3871a3c3cc51c1856a1ae28dfc22f05492f868d788fe9047166c5f047cb8f96208a459c8e5116546f610a82af050546ee2008604910722d44688882a37303ec16751b789ee14a28dac4ff0b191e663b58798a36705d41b351b1911e46be48088f0a35b1dac3d091ab050d20864688820a35720844688906a353036406b802900f6052a8d3c069106a1f5646387d4a34b0f542084327808a07fc0d881d0863b0c743798326816b010413080b4a34713fc2c751a1822e0454382519f85be0e128cec73d0295405635280bd016a1a0404c82310cd1403e16e8346a013403c80a842b2011403e2168429201d466e021816d010d46660d881cea32f0c8418e871f041618c28cac20103fe09ba256c4ad232a105420984a507aa121a8cac42f0862121a256c4ad07b5464e3bb82290cd1464602b8203010d04c60898130a31f061c0c48383231b162c334518b822605b40985189844a1a242a0c4510cd114f62a0853d0e09461e0b881a6a30b016421a8086a3070984168518182420104099517f84ca45ca8bec113062204c28bdd173016e1a24137517986f6061a8bbc0f9034d45d621f87610d9e18ca8b9c04101692016477880480030044004800100d2100c3e7885b91da216a8b8c4e7010d45be3738576a2db23c43e6883911aa0dbc32586e8a2d718e431f86e906de2364472883ca2d3044409b514d8eea16c48a6513389fe1dd4899859508b610428b3c901107145963e38902a2c71c0c2ca511da23a165289dc5ed0e3219e489d516185be0c928afc73d0e0945763ba84510b25456e3b5869b08961e643708570a2b31dd489951578ee21a1422887950de2164a8aac90b079a212e3e5884aa2a705fc1ba515185ca1c128a7c7850c7e0dba2ddc77509fe16ec8a6c4570b19452e3ba84ff0b76115c2ca51498e2a19f41d18780a28f1ddc1728384a2831dac8a3483b8ed645043e688f1227220ec3e38903228f1e743cf86d90c6e1e0289cc3710dba44e28a2c903228723d441d51418ed620e447f83710dc61e7289fc2d506dd44f6172822f070944ee0de85faa2730dcc31f8780a26f1dac44788910f9a1f1c47889030efe18dc3cc513585ca0e1a899c45709fe1652898c7090cf61e02897c70f06a61d1a896c76d09f2166c2b8512b87aa10bc1f951298eda05fc1b95127855a1a741e4879b224b2114891c90111fd44862c987030715447e2c9911d8a0a141c01a43db87b6105a88dc73b0f5918b603d808105a118ae31580850c59) (ReplayFast.packedGroup 6 0x49362d2858ca493083c317524789f2490e2258570a48316bc27f858ca47f0fa42fb5231841e18ca8e5c0f501ad12ee32d84baa38f0f54209413f827a04fc3e087c4a37b154c3a148bd889222f23d0c76b0f4146be3b59264a35b00e494751a98ed249ea8c1c775248545f63b7923ea29f1da48a7517b80a64b528b5c02324d53d261748f48910717bc4415153a4d2492289fc7692499225e02b8896a2731a748d650158082405288ec775223944ce020917a8c7718ec8b551278ed244e2480c76b224d23d63989230895b016425648ef80b244ca476c76f22a523962f792c691c71ddc94848dd8ede44fa46dc5ef25010a3602b828c91ab1dac8d748d1807a472a467c76f24a1231e01e9246918b1da492048c38d2646f245fc055235122f63b691c6917705b48be48af81f6460a1b9c76f06e517de2f685f6825300ec09446018bde18020e0c03d0381070e01e81c2837f00f40df43eb807e0faa1f6c03f07d902b601c80ac815300e405440ab807202aa057c039015d05060268140825b00ec09640c9809603220edc04f03b5077602781dc83b3013c0ec412f807604ba1f7c03f07dd071601e81c483bf013c0ef412b807604aa202c0510809101e028840688070144201440980a210223cec76b0f39180e2f78602914b23d445247d992021f62450c901115d1ffe48087fe90af231c42b4811918e2042404c8c710111f8646387e090e7231c45d4861918e21ca42fc8c710c11f5e46e87d690ab237442a47f991ba1fe23f6c8dd0fd9213646e885e90632134418481b909a206a442c8a1110921f6450887c90d32284434480191422002453c8d111850f4e46883d2913f2344467489b91ca238a416c8e5105921ee472887a90b32394453484390862162446c843117d21de421888c90cb210c43b485390862192427c89f1179209644f88249027227c409480b913e202a3e1c8ef0f8520a6477889a904f23bc42947c191da1f02406c8ed10191ba646d86e88fb32354374464f918a193a1e9c84f07a50b6e41482da8faf209c16d40698fb201a23e8c7d700d11f3e3e880688f8b1f3c03440198f8a00623e1c7c3003111ce1f486770e2e11cc0538275037217ea420c841109a242c3cc51df8d1a17bc8ef52d982fe0dc4373876b06e6193437186470f32224648188f5112215e2907c76b241d0dbe3b7836e86eb1dbc1ba43718ede0dc23bfc7690efd1e1e3b487868f0b1da43c251318ed244c22bac76d0ae915e63b685788ae31db42b845738eda15ca2bbc76d0aed17e62f685f88bf717b42fd52c380a64b0a91ac05324693e3626f8f8ca5571a04955524b80b2492a8dac7752369493e112924ea48b16fc922519d80aa467205ac0fb0169469602c91a4a3c708a48f152d78d3647528d1c7752345467e3bb919ea33307fc8cc518b8086462a098c043026145d61089174a2ff02548bf41e780ae079a209c0590825105e02c841688230164208440f80b2103a20ac05908290f6e02c83da8f5b1dcc3d6511b8ee6446a0e7c045039d16463ba85908b1f1dd42c7438d8eee0e322cac7750b2916363ba858c8b271dd42c951578b52455a05dc041017502de02080b6836f17cc0db43e18be20f8209bc043026d04ce021813281ab014c06a40d980a603628b4c04322d1052e02a814a81af014c06b40d180a60342069c05301a502e602080b8817b010405e4135808604d209cc0430271073602281cc83ab01140ea41d1808a07420e9c04503a50fc602383f087eb011c1fa43f3808e0fca1fbc04707ed0e163bb8384870f1ddc1c343898eee0e221c5c777071545263b491488f2b1dc43ca52c580a64b12013c045004d4a663419298a4671dd491951fb80ae47ea895c04722551f063e08018a5ab034404e92d3813e19a2968c06902521fac3e8457f8afe062a5e4cbc905620ad45964bc997920ab45b652cf882617c41ee8704a5931c1409192c8a59b198411a82330e0a4b2e280850300694b2633092c8a4e3056c01f9270a593197c05291d888bf00c4014845ea58f1a5430152c581ee128c961c09f01a54b0611783b705494afe029805705454af633c81bd04954aee2f9866103a209c2935c02d08b249aa95bd2b715853e36351844d097d3d26934802f0232079c1a6402780de009c0e84f1d9e42394424c8f1c9d073e347a481971d054ae6011802503114ade572859915fd4ad689188a2a5671c44958c21f255f1a7441cc76910714ab638886750f031da43c0481991a22062955c041008e13a424852a9889644b2953c4011be54a960638286a5471a8c27184c0a24b44941e547838ed21e0a89fc21f227d4a861298668a35f13ec2b948398f0246bc41c486b91a221aa94fc8fd253b212c1e452018ed248043c052718a3249c2297c52f0e094a6e16a8300915322a4468882ea533010402282c1044a09c294ac71f25294a5e1d88274a52b010c02282dd25292076480881ca52b0d7c191529383d63672936d26d00d14a46145829107194a3e034926d015d4a36352822f076e0aa2945c07300ee0b1a944d16710894a1e1728344a50b234445452838ee61ddc14883bea5031a5430047d391ba1f4c034527f89b2495e92b8068a4bb01a492e81bea4fb0c9c1a4527b8e2219d42f68323064206e41c785f90f0249e645388e511ed49de0b38086851b0a340f35275910e)) (q (ReplayFast.packedGroup 6 0x13408494538f9e1fac09554518cae199c246544f8ec20d9a92fc31102691ff642987fc898314641e883ea897712ec260482580a201347bc42bb8fa2209415d4619809e00f40d4925f03b6203440187c50c320702a26c3eb10861f929d8c0812761512e328865b091951263449380a88f210c3f95445908a0f2a92fc03d0c26182492f5443901a0762a20c1110265474633791d0a87f10843e9543d8cde1c541cf8780a8770b74a0444818caa199c13744758d0e1c843ca434b88ea1204334434386961be41a1543982b604242938140a86f0d6430581c2a86b13742075433823e1c12a18c109025550be16e8704a85b06cc0e8542b841600bc8d0831b03a11f8e032806100ce06fc40587f10fc650a6094800f0151507ea0f81bea84f044c099432d86720cb43825425821604aaa11c095016d50860508188a83f202c3f8541d8fea0502a0dc2e9006950663ee80aa83bf204c0ef5417812603c4069479ba246459c3cd54158e021bd41a454138ede1b7c453883f120e1e6a36fc6df0dca50463cc940fa28a0dbaa06c20703a147468e8877ea81708240e754098e6e0d12912c0472449501e91180690ff6214c0a080150805501627f8548a807226c3a2540189f613dc63853ff8c6e1e629fed2790bed4fee371836ea7f3038406f8fd0a7ef03b40718e76a7eb14645454ee9807600fc01e8ee889af07b40ef44d189a2018426b53f3885237f243ac84f10e94fb60d481dc84ab137c340844d0d46095425e84b927e61b5c07a829101a2024c9f64d999bde36642ff8e02a7e71d8410885c7090e10ec31853f18316048a9f7c51702554fb62e3848c8c531f444278628a7d7024c9f253e9886a18c29f2c29101a1320e33e87130f01095626f86a30d02095436b87bd086a2fa6108863097bb2f745f4871b19052f76386870f17b94f7e965854891b71cb48ff91dd11b5095626f8681089a1a8c12a80f527be12fa12ac44d0d02137c35193df097e4f94941833304a94f96148844d27c94f9e10f8284a7cb102c24593d181260342205c42f238d09561068059089a4f44206840b010e059c2a486f10e061bfc12a83f309154f8e39691ff25f24f8644d8904a7bf171c2da84aca7bb06a40df53db84be073a9eccd2505fe36229ebc391073a294a29ecd2d1ac206446a342558a7a19a425f825527a54f563c583f3090d4f4e14880f5058d4f46023804109154f3e3bb82e522bd4f360b78138a79708a41c453c98de60e2a9d7c2e5275d0bb6176838aa78f0e7c54a53c581f202f29e1c0f301ad4f0604a8188a77f026c0c44e7b832e39ea9dec2e5068d4eee3848782a5cb1c4c97253b985ca0ee41c353b78cee4dea9dac7e10fdd4ece16a839106e14ec603d82cea75f0edc9d6c22f071949d693a8140a7571c9c3ce4509824214240168188a753075c14353a781d2136c93180aca74b19ec3c253a38232052a7a4cf4903ce00ac0c453a1842a4d82971c35f25c54e7e48488fb0f3e1e7431b86d90efd4e760bf9127872a449a9cdc72726ed4e4644c87c9247a24249c8539980f604ca9cbc17904260e2a9cac1b90bf14e4e0de87190bf14e463cf879d0c8e1b8c1ba538f8d3a1e7a971c2dd25c54e363898782a7170b9c0f35389843e23b29c3c2dd06be0c7a9c2c22504e54e0e11282a4a703089433453698cf64da29bfc4f90ae54df635483bb0f594dee1f485faa6f3112c34f84a0a40b0df438247cba40a19a2327c7cb0c9d4dde3bf937597c21e729b9c6490ae14dc60498034a6df1c543898bd8a6db154c295536b8aa614729b4c67d1685135621584d4a6cf0b7c1c353658f9a1e729b1c7150f054d86063869f05093dbe0c88f6ea6bf1c243898c7ca6bb199c139535b8896031c34f849ea46f06140c18383246d4d6603f83f0a6af19342bc5355855a0f229a9d1b10ae94d46293910aa69f0b7c190534d86f6062a9a5cf7d032a3b0a9a4c2670cd14c2627b9308a68f18f43bf5345874e1e529a1c393268308641b9533f8d5619a299ec4f70a394cee1148384a4af0b7c38244d5a4ae135299cc7c912121e7299bc7270e1244da99ac6750e221dfa999c09d01b14cc6114919ea65f025c8b9532d839209ba995c4f926394936228924ca6530f641f853278cfa0e843c05137a26e15c431e8645264b1dfc991cbe10f314c76389859b227e44dc2b8890326394c864268870a63f448c2b8931d8c8a1e6298dcbe10f014c6643e88faa62f0f542075315832214aa989c78124760dc2988c7110cea22543e4928511f617e43c381b9071e0c72987c11923394c368f78570a6170fac4218068a613154c294530790da23d2982c8f50e86228645088de90ff1f1c43f5303916a23d2980c34f063d4bfe04d80d0a5fb1f1c47052fb842218ba97cc70b0c161d1245bc2110c6521b622584fb116222dc8f7886d110a15e425081970a594bde3e8881303b14bd627d8553225a14a44408892a5e705b409a52f1845e0e12977d2e70ae9210642092d8a5db026c06c52eb8c1648fe33b923ea5d3240c8f788bca5cf46c43c352e58cfa1e1a89fd1ef0f8e44fa971c71f06414b860a087f50f894b7e04d9234a5bb026c06952db8232061a96ac4dd089a12e2963c87d11554a4633d877ea51f1c24940c67b0b3a49948d8877ea4f7115c2d3858ca4d703dc06b526589f61674928c4490ae1) (q (ReplayFast.packedGroup 6 0x2a0c3978799120e2414481886b116a22043e39327149e1a0c98386390c7a19ec53784510b4a13a42438a7307c613dc53d88d9080223d4a568605094214b41e9842b03e206bc06180c5027d4c1e48187c7294252fa8acc5ef11e929aea678a83077245645358a7709fe29d428286f7299e2a0c48c891d223e1eb43538a7b082e29c420090e0a48705940a5511f8e0615ec2c4911f071929ae8ac86f7299e2a0ca758a6b11e2223c1b68a810896539a535c36d150219bca678a8329424c9ca1e8781149e29ac1c782290772467a8d8c77f2362490a8acd15914f54c163e3943ca5eb4c9c8e791e0a2b353b41b68a81260a29fca708a750e56456453b94cf15061a34308930729de538c395840125ea29caa77d4cf0e762a0a983c5ef0b7229c42009306a9db533c541873b299e2a0c8ac8a77089653ae53894e98d4e16e42a654e7a25a29caa72c3b907195386a678a830b6e533c54187b3299e2a0c39c94a114fe538453d868d0c220b941dc87ad0cba19641c293cf071e1e34540866f0f0223e447b88b5113618043a183f90aa2151230cc1f70c3153863948a7aa9a716f43d65305a99e1ecc5415303a3b245428dac6910bde18449825159a99e2a0c1dc94cf150646d48ac87b314fd45668ac8a75299e2a0c2d9930314e21a9c88d53038b66446c1b68a810cde16cca50865b0b1a29ec2cb85ef0c221dfc98188f8a2b345648dac68d14f54566a678a830b7a46d42c7859522b211445388a6f098e534a8dad4cf150616f439c836d249a2a0453794e5236a29c422394d30b1a1954333865b0f5a0deca4f866f29421dfc47c8867113e11c435c80a705560ad41398a4ea9a7533c54185bd06da2a048da8a71088e19bca5085970efe29cc47c886708de0fa453c51b58cde52848da94d30b2e5382a72d4cf150616f49268a6f0e72131ca71ca710d4e1532a70c6b5239e1dfa8f4c59508ba47a2a6fc4ff0a8953769918780a9b70724a4a54bf8efe1e0448194bf073e29aaa6cc58922414c7698e8a72a9af1cdc8a8549fa93e29caa69ca7b0c1229e2a4fc36d1502167c3c4949f14dd533e1b68a810cde1a3ca5094cf0f32240c3e3877f29a61e02a6ac6170e85534e481839f14d652fca68ca77265629caa67c72d14f553363e489090f3d21fe43f852aa2a31ddc8a854cb91361d0aa64c5af2345531e0f38344a98b115c25c54c38c121a348f054bf8f8e52fca509327149e530c53a872f05be484448e89190b2e44840c191d9298629d4482889b120e22d43bb8a730b3e29bc22891c90d165314a4a81c914f200d4282924d0b6229c4382873714fe29ec2f7860b11e95316a50871f14fe29e42a987430c1629eaa61c4ff14e6167c53794c18b5e4932a5fd4a1074a4c9c52747898b361206540836da9420db4390871d14f229cc5358a7f297e1ec43dd878b0f122a0c53e87270d1e0d4c30b866d0e8a239c942889f0bee17e435b86b523c20f8c1f481b9055613145278a6f0902121aa5fc78d06d952d63cc94b38c8e0dba287c82d11362364181850f0e8d0db63dc8a7f0f621eec5418a7d06da29dc2d394b529661e52a5ec7452977226c46654b38d1e1c9c3cc94b7296552e615a824aa5370d4c94d54b3920a226c483889f294247843a28a4f06a652ca1b6c7b914fe1eec53e94b70f7229fc3d88a830f7629f41b68a6d296a1a3c39394b923c2293c1d487950b2e16ac3cc8a7314de240c27c84492619478633991e0a9731c9ca3f54b58d1e1c9c3358687149e29e415a861728fe1ada1b6c7bb14fa1ec4541868f0f7229fc3938799120e227c1b6866b0d0e293c53c82b50c2e1ada1b6c7b115061ee453f87270f7629f434787991206450c1b6844914de16ac3ca838f25b10db63d88a830f7229fc39387bb14fa1a3c3cc89032286241444d94a106da1e54a5a8219149e0eac53583530e8a52de30b8a78a96b0e3ca57836f0ce60b5452794b3875629aa1b6c7b115061ee453f87270f7629f43478799120647bc483876b2942165c2d58a7314de13e4338857706da229c2f68a7886db192c1b688d6a9631d0428e54a3a7c21e62455d285112921a62fb846f10d222aaa50d4a329422a02a57c68f282552863dc94a0a95b100496b890710d6126aa55c6710d694a2694483c8a9531dcc39d942ea94f0ad41e454a584320dbaa51c71314e5528653f870d14e551f634787270c2e51f43cc549fa49a29daa4ec4dd244d526e1f1848ea603241c4829285113617e43a281b926015266a438906a92f16bc2a2549585be458418f816d0265229645288caa927500c48254918c2e17e4a468744a91f185c2fb548d914a2382a45d2852729522630485f6a90f227c35b54858dee1d9aa41c73706be403aa40c71507321e02a3fd1cd0f3151f68e686b4a8f71c4c3bf5479823604743a85435a86a0fc23a8c75b0ea21c12a3bc02f005205149ef5475a342517aa39c2fd037d51c608e811b0e0951be04980f122e602dca0b80d1289311343559448909b038c05587df109a1264201546d81e6069aa35d45b0f8951a628c9467821204b2a32c6510cb6122a248c4910caa1222a31c2eb04660e2aa30c41b07a204aca2383eaa8bf05ac09941db8bfe076aa2ec0ed10e2134c249941690a717fc0ed840910a62052a2dc80d03b209e40685459807203a43e254578a6e104aa2ac0e50072) (ReplayFast.packedGroup 6 0x18acaac556782ca5052ab1d5631a260be4686556385f60bf46bc55618102072c09c554b9abe35841e08d5c8aff552c2bf553188fe02daa14c5f119254fd60fb81f11ae54fc601f803d1af94f6621584271bc549760d4925c9b8f05b4a13457f8d0e1bbc64c87950bc21eec2bf4d638be20fd2696c0e501da335a633c7eb285115fe34386ef19321e542d586870dde32643ca866127e209d42bf826f041a319c0b680fb1ac5325e01481329927120c1fa4c678e0217c437783252ab60d9c0ba816718ce324624183f098cf1bd437f854b18ce34646928d071a2e347c68685270bea325c64986111921319e37f86ef0dea152c380832527b237446e38d2d1b8a372c29385192a62319a9ecd52b1bd6380c9ec93f4a7e31a1c3778c990f2a17749f85553807600fc68b53f1aa8a0c441778209046e4fc412f95592aa603b4a958d2519be055c6ef83311a7a042409487ef0fc202a40458d052abf03d414882cea7e355141888209008a15fc34386ef19321e5437f86610e0209ccaaf8057065e0cd4ab0838501e2024c05b91d90b524fc2aafd55f1ae235a46b38d5b1aba17fc3598b0caac319642f981e7065e4e0aa8bc02300d602da2bfc6870dde32643ca86610bba15fca8b826f2a770c44aa255178d0e326437787950bba15fc0b68661041a0d9c188827501f616ac6b1d541026515fe3438c990cb219842f985f12a2e1044042857f04e6358c0f3832f282e4e0a6b1c6870cc232642bf82730be2545c208842f0866106403f84170dde1e5437a86590dfe5584ab295691ac60cc4ab14d639b1614946b195532a7603b4ab3952b1a4955a6027804b19d5559e01d81571a2a1f52ab2c09301a95586a0b82a28aff1bfc2f89517082210cc377808500fe01e420b80590d0e32643ca86f50cb219843808771059e556c192825f2aca558415483b7066215242bf92c8aacb0cd4ab1c5c70a91545e34386ef19321e5432c865f2a2e08342e384bf01ea0b3cab0c2912a56377aa8bc6870dde32643ca866104e6171ca8b551d8d6654726c5cd8b1b6207b46ce4d8b83f607c46c5555faa5636c41e28dd0aaa754ac6fe55178cb2197c25f80f1012616ac05b4c998756545caa987630f76173464c52fb8da64beaaaec10b24e1555603e807b06cd554ea8b83ab0dea1bfc2f887b90f765554aad8413082216d4aa98548aab7020c0428366aaab0eaca8b87b90f761ec437a86ff2aaa152caa9c13b2aa55566a958d70aaab551ca9d834f2aa655542938af115da2bac9f18af4aaaf37e43598dacaaab54ac6fa5553aa8e54ac69e83311bbd3266aa39550992f323c64c8617192d5546a958e08a8fb19b4a3e553baa56380aa8bd5170bce54eaaa7c165034d345668a85191ba554eeaa7951707561e4c3dc87bb0c565544a9d8e02aaa331f4315953b1c0e349428b8ae306a62a2a63ec16b027131de63e8c770c1231eaaa7d5170baa3702609cc171826182c60855178f76545c3dc862b1b8654aea8a95292a55545e1d595170f721eeca9d554d822604daa9dd53b2a29545eaa68d7107561eec3d8951722d234f402181911aae04c4089806d23b2026c0ca8d04aa2f35c42f9954f2a2e07441039506aa9f2a545498a9115360f1c34691ff0cda5262aa6c7b92a971eec3155549886e5482aa3c2110c62020c1b355458be653faaa1d1671055550601480b6aa7f129c208553d8bea3592a9dc3532a1d54e61e38daeaa6f0c9ca0a553580a201346985533878e369aa98cc650c16318aa97c6f50dfe17c42a58549094a1042a96c4410c6154ae586860b160954a630886171605549e2f9952584160742a91c4a9282d54862f883f2aa3f213c3e8551d84fe0aeaa8dd14306dd24864908925010d247648c891d010d546623c843707e153de02194f6aa2f362469282fd1b8554565838b150c122c3aa89c16d02715446a888ae090870bf46c343ef80d2210c1f7551195be182456e550f952a2a4c3048a90aa1b240c8a18370aa1701c4037862eaa1353d43b355079b860f1c6d855058be2540e21c83f2aa03082413854ff84120742a7ecd5f1ab20bf468554fb9be638042938d38a9f308040f354f7822602548ec54f58106020431754f38d1e53c639387988fab1f542ad5321a642134aa77c1690a7253b6219856ca9d70f541f954e790ae222aa71c457097d538607d9172a9a30bac1198384a99f05ac09a549f8d1209d2a47c70b291d4c7671d9033048241d2983c74f0eb21c1247ad46f09190f4e07992fe818b120406283d314ed031647a8a83018a29d4397879d260e19d453c43d3818a29d447a83d2a3d311442d2859094d71c0c8f448698cce08cc11a911c8d4313ec2bc454d87d221a2062c54d15060db454080c514f61cb4350949f0a9a2a0c53d872d06da2a04a68836d150215345418a7b0e5a1a8406294a1249a29bc33d92028d4313d427f931d14ed15360628a6b14fa1a8439c854ca97f08240ea53238d364c8a538c8df1237448c9d540c594d629f41b687bd150229cc48d8a83018a29d453f8727265616bc53b4a4f8cea182c980491b818a16dc53a49178e6e0d1a47aca6b0f6a29f2062c0c514d629f43da8a830d2a29ea062c36d1502031453885b10b7229dc1e9ca8309f61cbc98e40c58a4a29ac53e8493018a1ed42e140c586da2a043b48a6b14fa528448d89170b66)))) (q (q (ReplayFast.packedGroup 6 0x9400e833928a641ac06d8087230a10fc836906f28c203a423095faaba736846d1815b02b241c482d95f9285714ecb0751978062014483681492c29050e018961b015a3d54012801d2856465c837843f0286021a8cbd42b066e02b47aa8ef12ba641c40b48441232d574e076815700c6041c014851928a60144025906d28f33a5cb0c9074a8573bc40568f5502ae0cdc0318107006201fc03d80db232e41c428c945300a2012c8368e9720ea150cacf5197815a3d546d08da328f2046c017856d0a7657e48cb81d0866f02b47aa8031083250ac836833920d61094211907120de05a429c95d509ca103a056c031066e41b419c906b015a1094211907120de574c83a436582e60404aea40ad866e41b419c906b086a3bc40a7804d0076018c012802f06ca58b403d80db0fa61f7cb138fcd2b7e04040798e2d20de3a5c0568237039d58b600e91852c5705ccb14cfcd2c4f10d401890750a66567cb12d5f71d2d0d961b29070ac47104c2928140ac4301ecadf81011c5a11a48374365866e41b419c906b086a3bc40a7804d0076018c01781d105de0b8ca3487ef2446465c00e80db230a00bc0e8843506ca18c2b0fc0e920dd5876293804d00c600a43f487ef10b6488c20180db0926030cb00542b88360ce48354337805e07441718ef1066e41c4220942b232d568e2e690748ffb05043fe8406a85711043b28630867300c4ae54337805e00c4b0d94390fee1fac0a7961d28d1018e01781e906723d5419b905b03ea07f480e90772b4610d4220843b20da41c4835942b1de2018cb0ec2ef03a150ae19b905b03fa41dc0fa901d03de40fc6d08da32855584e24980d2ab470cdc82d81fd20ee07d480e81ef207e36846d195a3285750ac19f9068ab470cdc82d81f5203a07a401795a303a158360cb8e96ac1705ccadf55a3866e416c0fe907705c6465a033c02f03cd018e293806700c651a428c95a2a9cf539c2ad4337866e40740f59612866f0ce47aa8063020e00c4b0683370e7a40fc0f890772c1e41c4b0a906d0a4e05043fb87eb2c160bbc1888ef128d2586eae5906aac2b10d4209560dac1a5852b0cc4b301a5585e2188412ac2b41dc0f89613a07e0cbc8345611890602dab06d60d2c15583e0ba87652c1d58366d08da328563bc401882ef060e0d7c1ae85030242572c7cb906b2c1a41c4b07c4410ad9583619c8f5500c600c4a3487e90fea50e4836819720ea10d4acf8e96ac1707a401781d0abfb06447e6433983d236846d195fd20b60cd419c903f03d657e480e55fdabfa07bc0fa903f064e4072930c025003a10dc930560988c2581e07c80b6ac0b1d74a38560381f245caafed5fd20ee07c40fe95ffa07e0cd482d55fd85de0444778806700c607a408380291b42368caff94710e3e57f4318560181a63a5aaffc11102361bac19c8320abfb01fc21a843f088210ec836906f20e241ac28c812d0fde215c260846108d257ee05b8e2cabf30474017830703a157de0ca81931eaa04647cb55f58a3257ce1f8906aabe30f5421783f0abdf03a423480aaabdb023405545c18e721704ade55eba8e2052aaf4c33b06821c12af3ce2d2a463a5aaf2c433081d578e6d08da3032a5786a378e96abbf024c07880b6abbb04440a555db86660ca438255d984164612413c7dd104e11b41f580110155575e04a9132ab43044cad0543f80a250faaeac01d004a021a189d1a102650c1e18983070e09319e3ee8c66aba710f42528533081d574602883d12615573e18381d0ab9b055ca12518b861a462a04bc097013219a2ae5c43b07e5514e01d9452ab9300ec0ad842928a5571e5538a9107322c22202c3d10bfe1012ae2c263059102b604584690159570e0b493a2ab8303c48b955bf808203e404344a3894612ac33455bd8d4e1eb246ec39111b956ee3848780ab7308643cd4475875611d2adac3d907e94ade95b95b52b6e167c55c55b795b656d62cd859d156912be25784b50cd10a2e14582930cd156ce08582fd025156c612080acab5f00cc0f342518102020c3194249849218fc12855ad8352013c3e787d1100a204c0df82ad03b1077602784210bfe1f4440981dcab5701fc03e83f32b5300cc0e855a78216056c28b95a58256568e939855a8a7f14fc08e814aab4305bc099559f8966103aacec1eb0352070aacdc4b325b9217e42f9223000e100aaccc42f09664c5aacbc43f0c5d565601f842524450c5618a9512ab2709bc13a80fb016d564633085f32ac602dc03e80fb03a209baac7c5271a7956368ca828d068d02be07280aeab0f026c8ec55638cc2561a6d9c05300d60aa41674d11aac635dc6d982ff1a21562e06f8cfa8aff1ee42bf5589a2461e72ac3c2752ae209caac2c6b31ad1560e1af9544ab031464a88557fa88234a29facd0b02b635aa63cc61118e531de44f8894987331e463b83e9187230ce3048c3298f3185c3058c3107d231e29ecd3d91bd6108c6fe5293a7ea4a4c6c4557585fe4f72aacc6d10c554f460af81571a3d326607893d08aff32642bf95752ab255fcabe8dc2aaff0f0c6e8957d8f7654aaabdc045008209d2abcc0e52aef02340545575aab215fc64c862b0da255ceab98db3078a367aab9c3c3078e3682ab8c5f3281955be0998320aadb03bc0708cfaaad70c841a3944182c65102aacc6870dde32643ca87bb0bc2) (q (ReplayFast.packedGroup 6 0x106403f802907a209dc42d8143080509de01f81111eaa05540a2c04d00c636846d18276815b01940b581111eaa009400e836502024984838808720d6055420c843f086241dc836852707a2045442880ad0a2a177c839411580ca04447aa8107283902b60328117022a00bc6d08da307da17d480e81d106220c6c82d87050e822b6439a8ae280cb051423c80ad20ee568c838842d00ca3bc403181070a8641ac28c927128a61d0402795fe8a8710b40318107232e514c028804b20da3a5c83a85432b31465e28b90730b8e41d2648c0ed01be0394af3906e828b05140148c911c5a41d4a918e9701be174c7e64c9181b6037474b80d3095241d20a2cda11b460514837475b8e82158229dc431094e103a23cc0ad20ee568c838842d00ca3bc4031810700623d54026847920d61464a29853b0a4a149c83a906d0abb1d6c218906f01d2038c7168e970966505a29dc12b283a1fa223ccf55009a02b483b95a320e210b40328ef10076018c9f4855d1f9a11e4648853a88f310b4a1593e9009a11e48cb542ba7d2013401d8063020e10dc83780ed25c111e628b9073085a00ec03180312bea0ce423084791c5a41bc0729459287e488c42d87df10e2222c05584db0abe00443088406a32f145c839842d27d201340318107006241b421795f1067211e4716919720dd4fa6026803b00c6041c01885250a4e41d4836842f081e1d6c24984a50fa6514c83788712bea4c8623084d28abb02b483b95a320e210b40328ef1020e00a401293e920da10bc9908e2d01f25844adf907302e2145c82d87410ab94c869f4906d085e3d5402680ad20ee568c838842d00ca3bc401d8063020e00c4a15905b02e2575406d80f30f9e514c74b87dd264150ae836842f085a018c08380310e821574afa942b0a2e41bca1cc47920e550ae02691968abb04ac939855ca7d33d5402680ad20ee568c838842d00ca3bc40318107005200c49f494390fee1fd43f5812b0a2e41ccb088e2d28b241bc21b84792be94fa6216803b00c6041c018807f01b603e4079943f28a638b474b87df264357d404584610155489623e80b6a32f5074a2c4c9181da1f52426cda11b46051607481448eb7103c252959f20de038c74b453b89da41ba299c0fd2a6113b601495f720ea3a5c25480f701a510163ab874d28e109de3e29459028b038caf08e2c80cb3bc40a6806502ae053c0ad81591f9a3d54838905b02323e5c0a28e2d011a101483584ed20da0f4413b906f06cb10f41b244ed9b42368c2198539066e58142b644059b42368c21c833728e21d740a4856c866f1d4c29d427788d257bc3ef885507d6146c19b41459de2053c7aa815920b6056c83881571f9a0174032814d015a41dc014802501f256fc2198439087a41b4835906f028658249908405066a40fa056cef1004a0514056815702b63f34ae99070815b0514012801d015a41c422095d31f9a09dc04380f12c4909de01295d302d23d54af18fcc815b02b40a28ef1020e00c413b812b0fde215c299846109da41ac21284c127d241b2299cef1232e051401882772a82018c08380db01fa572483744ed820e00c413b812b0fe621dc8cb8063004a11f483795c90852038c06d80ed1d2e156c9128fcd0a4a05947aa852720ea566483640ad828a3bc401880ad0ebe41c413bc5190a2e41ac839843b192102b605687611de2407482d831d05fa2a2a0a2c2770eaa3bc48cb8e2d2bf209dc299907102b61d6c083812b0fde018c01884ed028a2134a2995c92b2a107c837906b20da103c31a84df07e12136aea907101ca03a406e8fcd20de57cc74b475b80c6041c20c843f2c3e514a0a2c5251c5a57e40838ef104ee14cc838815b02561fa43fa84ed2baa05140a08f5489db041c0ad812b0fde465c031803101b65724aca906f20d618d427683f08a67465c0318107004a007401884410eb60fcc835884d1eaa053ca1580870ada036ca29841b20da14cc83a542b829e018c0b9962b1f9a41b420d9454909b11048cb8063020e009400e8169010e036c4269453083653bc836484d82323e5c046801d088200940b4808700ca055c0ac8fcd20b60d94b1080f32c1e41bc74b85250a7241b41e8884c84ef3bc46d08da304ee053c0ad81591eaa41c482d942b28e109de71695f91de2041c012801d025609dc06d80e501d203747e6906f1d2e10fc1b2808720e257ce0b2960b2be641b2b05cf550fd21fd4a1c55f38052515e25380d284ef38b4afc81071de2465c031803128a6106413b846128ae1094af954579de238b4afc827708c2465c083806328a6106401890712be6106420d842320da41bc1b2962887cf118420c83e72be509de8cb810700c6514c20c812b0fde1f8401480311b42368c0558011011a022c7cb8e970232048408f8f550e0a09dc838875128ae41b4a30841d20d641bc07b863507e2137c0694277820e018ca298419025600ec01895c904ee41bca9f906cabf33bc401895f920e21464b0d5197809a465c7aa55f99de200c422095f920e6146cafdc3f320d514ee29d856c8a6b15b429a9074abf3171483a55d38882582a19cc5192bea120c8354277883e5872136c26d0cae09da0a1c49309325802056cef102863f3405680312b9641ac28c851b20e20cde2ed9072815b3bc40568f552ba6465c0a18fcd02ca0cdc03181070052) (ReplayFast.packedGroup 6 0x18fca085253841a494aaf1c20704be0b42af0c43f0da648c218ac16d0629574e07e80bcab471a143ca4315862a0c4aa03c093282e217e35580d086cb1aac97f400380a2149ca03885f00060d92acfc08500fe0b3aaccc04d02aa1f4a0e0c1f10bea06a40e055418d460b3a969c23105364b4aa98c0f709524b72a75c6a30dae539e32a84bea7df042c0ad93eea91307f4a3cc1610fa5516634186d68eb705843ad4855807e21543e9800d07d5515607d8478a87303d497f447f81fa11fca1154378d5e13caa1ac1cf0066572aa19c3d707e13cfe79f81931cb550c605180a10cd150ae1708034a83b02c401a53e98066073a99ec6a3089a1a043345321a23a49860c18034a4af108c28a846729ce0faa912c77724ad46d607a917aa33b167c99e5197888e11ba81fc2b5264e3d568e786b89c5b0ac435b4da38be21bfc37a8545192310c420842a782d6069a14fc2a70cba0a7a441c6930509218e2f7868d23f12176378879490a7467c39088518cae1e52426c71529b90cde19b84868ffb031c74c475182ca1d440a585070b191226a7584888fe323e494285fa8f8715740cd475d8cda52223a9c0f325b91d460b285bd8a7e4e8c2c9455f89fe16f42c6455d9002242229ac02d006214140c3859289db03e423cc09522e5102639885532369100e337948087db1c24a6e43e78456029219ccec3221e126488343378d1245cc2484277a2464b5a0efc1bd20390516200860b1105050e0a79430815b467429f87048123488c445855e80c7102c25d401787e257c41eb84b8800f36846d18007010a02040568f55002e14940319071080a15b2031c0170a4a0cdc0568f5502223bc401d81191f2e001c0428063006202440a184792bea145c837846120e60ce471680e92bda1f7c3f287d310ca0144269827720d9024620f809120d9050e0568f55028641b483a833700a20444778810700c6514c64885d51f99050e0188007010a005c292841282571f74af64017815a3d540a4801709da41b205cc539082502460568f55000e0214018814520de024483b842d084e41c483585392869024601880ad1eaa05148378061066e044477881191f2e001c03e8063020e00a4102820b042240fc80e905b05fa02448388479025a1fbc3f0880927ba567411b83e72bda1094716906b08fa02e2048c0ad1eaa046c08e8da11b461d44a774017800e02140188017083657ea00bd075015a3d540888ef10076018c0288337000e024481f81ff203a080c82d81191f2e56cc3f7922300fa00a46488fcd002e050c2e9906e802f02b47aa81111de2018c19b87ef0fe220dc40487e910b6001c048903f0406416c0ff901d05fa081483b84090806005ca1b40918256416c19b80ad1eaa044477881191f2e001c0ef820b203a56cc00381df041640740d480911d2e01f401480d104f2018ca2187e883bf024474b800700fa00a406980d104f2124c03190770bfe10240ef88628257024474b8029000e01f4068827901a6124c03182090422407483b81a910a50246003807d005202440a1906f20ea174cafb8fcc812302b47aa8051066e0444778803b00c6041c04880170806217442d87eb0f8a037c0718fcd20de04ac23c85e520e102460288337015a3d540888ef1007604647cb800700c6024420484030bfe0f4483b906b0416084480e905b07da488c3f795b287db001c03e802901c603741f64091815a3d5408c8f970122014419b81111de200ec003807d00c6041c014885d10b61f0c3e283d101c6037483583eda0de48947164337815a3d540888ef1000e02040428da11b46056c0ac907120b60cdca38875d0a69045606980d1092609e442940ad800e02040428da11b4602b429283ed029e054c0aa8ef120b641c408a856c89db001c018808508250fb61f695a320e110f6090943287db02b4292804d000e021403180310a4e41b483a840f0aba567c24984a51d2e41bc21483ed1f2e044c778803b0fa61f7c43880072bee10f47e641178116045a1f6c0ad20ea149c8368031000e0214292959f2c1902b605683ed0bd23f3223cc007010a00c428c85172bea50e4835411781ba02aa056d06f08f205548388007010a02046d18da1029e3bc40a9905b022a15b41f68fcd02263e5c08b813b00fa00a439e80ad0b9e153a23cc4791de2044c7cb84ed000e01f401481972c0113b6426803108f23bc40a284ec8a87096433444ed8926044c7cb804d000e01f40318107005202b4836885f06c911e601d804d00c600c423c884d00ca488c835842b2b9641da23cc7fb020e050221ec5c920e610f4716846b011602aa21ec07d2642508a1f6c04d00c6041c018815103223e5c0898ef1007613b483780ed028a4b821b2c7fb02810c6e1a580b680cb00fc2119222800f019408981111f2e3d5400395fc84ef124c20741c5804a00740b7843d010d051620c84232bf5001e032816b000e57540898f9702223d54079960c822b1d4c3ae91a0800f001c2f39070800f01fc03281111eaa044c7cb8029000e41b4056c19728f1001e03281111eaa0554056906f020e149c08a8007283a04447aa81550832051208ac065015a41bc13b906b087641dc0888f550a4e055420c807f009a018c0838029022a221c40194591c5a45cc11b8c7d05de157c3a0905b062240743fe860b038909de0888f550a4e))) (q (ReplayFast.packedGroup 6 0x8a434387950de60e2c585866d05562f7458e8617210a06e42fc8859119a1adc3468693178d4216ac9809504e941ae10395e3059e56ac0818490a0bf19b430b905f291d2f2e2cc8bcaa0bf229435b4ef186d23bc41588a6c9de30ea411486870f2a1bcc1c58b0b04e602548f186f10dd615fc3dc8ef120be49ec3569634a0bf0c9cb06818903a2046410483489de302dcad595551de240761f48ac49de35a3c82f4e2f8aee22ac2fd4007800e2c7a5b9c0fb01792dbe328865b090d001eb4f8007227a0b221ebc3d707e92146342949c800f5a7c3dc885102f2001c2cb85c70b561e2c2d38b6f16320ad4b27969720e92dbe5b28b6f16e62d8c5a38bcb8e2e19b430b84f907d211245e585f6800f2144b4f8006994f329c2cc8c2e979722ac2bb4007800e1c84ab795a3006600ac01783f5017652540e38a6916321ee415a8b0b163a2b1430b83e9210a421c717863508d610fc8414007aa9a29a4b4b8007227a2f2a003c00720e63bc428d851720d641c42e685e308720fdc1f98685216e58dc0c44851ad3e518c3dc836910a216ac2d3901d05be0e2c109822f14d22c2c58c8b1d158a2c0453685ed0cda185c224876d0d26592a80ec1d316325a6453482b5203a2c2c0de8a9a90a35a7c9c982df0e4221441c55393ad321ee49c9569f8f720e9c1c79393963229a415a968f07922124942867316162c7454d861727255a7634986b69ecf3ab47f681951ecd5a6e28b8ef0a27b0edc89e51e7805a479ab4cca9b073a29a2b4bc39d153557ce33982151186092c0eb81b92be55a56034886509a55a4e03f96918106069ab47ca9b06a62c72b46cb1d15ea5a2e39596898aa61d1ab43c16f026932de30b8cb683bf0e740ef56858406079ab41c6a9241131de63b8576ad0303f423c567f8baa163214fc1d705420a7c35592dcacfb05a40a5567bacf60b4408185eaacf718b4b3cc0ff034d42c631690b10ad959de3948b12aceb083c1684bcb94d20ad41568bcaac6358c42c6523988d22b1265bc611196d42de0518095091942c603f92389e0342dc7808519216159ce27c8576ace3040c16848f391e6199c2c8521d8eee0e34382843d030a4872b37c2a1246a0aa2b36c2eb2c1a0e32b35d17301f217aab34c1e70685599e8a3865d22355996394868d0c22180c4508744acc719cc1265661acc232bc65e8c5d193e1ca4b2fc6972cbd598634696610e1a18443948603116622d446688e723c21d0c2a98b56acc332c462f8ca10e62597e200886d0c0959763b684f911ad596e040820302660c8a204c70d081159664348a6b0719595e17293af09fe0614282915303ca00d2b2ac6810d4611347c684b92b82594e895848aaca311343408f8d2b821232986d1d509f64c34481564fac1a55bab26c0950175592e8f091f91191568e2d595a2a917185c385866d293253cc1558907291609baab7c2df2ade044c8b0940b064155be16f9495039e0204104956ea65b089c996564985ba0724b1f564782ce052ab22c22f233d590e1589498813b4bb406c809d0715193e34f82ad042a193ab20c6171c5958fe11681e5036d58f695688f122ce448c388867526260dcc37186470f3158ee33a87110bf147b6228859085c71c0c17191ed0b2938b63498e2cac73117401a56378a0a116c2c6563588a247229a9c4490b3a4d4c99a5633839206da502ca0523b158c637f8668a2e313ac8b8562f8cda185c942889f291e119c35a562da9321c9c1e09624ac571a8c2d884be8c9f112c3279360ac531a0c114826eac4f5834a3156258c2e524ea4994f2a9331a3c33694f30c2e5262aa1c391037a0e5caa1929aac43085495e561f873a2962afac8f10c8e57d2b0ec229228d586e11286830cd158660bf879f0f3a191c32286e122f948be158922ea4171a0c22b920a8f871a7406387c30f31530627f94c0ac1f0b941c5540d8d12527ca068272ac1b00ac0178188a5df11242ce92eea97b52f435b54a58056089cac95237874608541579149257a206c47e439785aa0e5ca524c798c2e31e209fc04d027d46be3bb92368f4317bc3d046638bde46ba0c7c663031d000e20f8002aba3106cae841dd83e207726d9c06f1b654f5634293d4a59b1ddc96652cf80b24b3a944c391251152262169488a33b1c4c8ce503f8cde40fa716c66f1c5956e61c995b887db1c9c1f6482781ca209aac8c6532b2151de03a9476a95b1a6ca5654d98af6536236fc6410dbd4aee32992ba8eb710b43ad55b382b256caad8c0e72b6114d622d8534aaeb07acaba44c1883e1302a34c15528d1076e0f881daa8e707d4a39513f8b3644fa97cc72925f1582e21c856cabc703ecaf15609895249aa429c3a710a5573e10495ceabbb058caee560588760fc29eec1eb27b9523e336948eaac7194cab1525f82da497aa1dc35f2875456634b9158a7b7081c9ed53f981c64fe29fbc0ef27ed4da63379368a4f716c493d48e58e5a2392146c201051922ee02188ba915f08344574a6d818a29b2a03c0f1280d570604995c0ac0305aca13556581e2559298bc42f262d469621791a4a33301148cc418f887a028c0c755ff87220ac494455fd832a3a9aafdc39f05624a7ca1e55f98772451aa15c2e328554a6e387929aab4b056cad25289a5122372afbc1d706894e161609384abeb459c1b755f3864651041a455e78c6e) (q (ReplayFast.packedGroup 6 0x555497f8fcc95031ecc3d88b1b0f6a1ec41d888f506a65aa41c88b172bfe2a045e393b302f246525e3c3532bfe2a0411286a9072220f48b3882d108a4a6c1e481b9055609bc13686892bbe0ef49c148f58f622a621bac76f1126226446c923d0c960dd2287c70d0a1d20fe2cc8bc6890b1ecc3da87b1000e23d424282c9107e30245b88393043222de1de873b1f365ae42db85b318be328445b8cb0907f1ed416482ab0f620ef439d8f9b2d7216dc2d9883f180e2db462e8c9f195e0e4c10c88b7889650040bf917c907f0ef439d96b91f3616dc2d98bf517fa0e4c3398219116e13e40bf912922fa20fc322844b113e1adc3088c5a916f315c6468409195912163d987b1090a2c6a436c40110da4562242c00711ea1214b5487b1291a301240ec8b71dfa3c02242c7b30f622c6ca7c87b50f625aa458b87b1090a5ad47ca8a80890b1cec15587b12d565acc40e96b915022bfc56a821f090920763d896ab2d661eac3d482ab15022bfc10f84850d262c2456a866d0c2e41c435b80bf119220749f354f98f6a1ec416e94f92d562c5aa7cc73b031616cc3b994c1249a5a9409087a9030e454c01594f8ad575aac54056b98b7256f2b19c2272c655ab632a866704e941c62269070a32b0ef47cd8fa70b665ad247ac7b30f622c6c00388f52d5a1ec4b548c05877a3e6c2e685b70b665ad48ca8faa97fb2d5c5a6840916d12fd67cd85b90b6e2fd45fe840918095ade3d887b318121eac2e685b720f6154c5fe56ad91ea001ca46c18b272716cc7cd4f9f808a01041364f9da91a523a7cdc6a9077a446a47ac0072d5a23d43d883b30f6a2f24b5496b11f2e3c46788907491eb001cb5687b115021ec43d98b1b0f621ed458b96a905621ec447a8f95ad665aaa47ac21f0f625ad47cf868915fe11847cc87a90f5635143d88773090a23d42ec85e10bba3e747c18f9b0aae15640d2939309a6258c4b38f9510e20d543e948f595aa137422688f520e13e7e95b85ad1f3d5ad60bf8afe88c7118c35c56b38b6647a2788c7ab1e215ab600387b10f665accb568b1aad67062c2d987b50f622f241d98aaf20ea5ac61c98a66ad5b1ec43da8b17000e1ec454087b105625ab4b5556af805a00c40c356ad831616cc3b996a50f5241fab55c69305622b0cb4d8b08ad531ec455756a787b25812b52c18b0d121694228924d2c6204841158186a6db1cac9b656a389ce0fcab50c4dd2d3f1134246569b87d2417a2a0c6810a815a661d2913cad2f0e3c89e481faaaa461a003c0070f6a1eec58f4485a6c252448f7881e800f001c1dc8484acf7405c28b9012a15f11ac26d48b79e02145c28d90ae890b22dc155967b0d5212149c193310f664ebc04d82e50e76446c2dc85b303124b7408c9555068d59ee45b87b1162e0ac454048b78f661ec445b83bb0d52446c2dc85b715aa2bcc58b8b1b08122c42b30c3c32c9f3da40ca8eaeabfb48c47f14efd9dfa145477f5231abfa3d8245bc3b9116d41e611482df074a0e2a45bc48526621ecc3d888b72762567c915923120f2578c85548b7ac9e556c45b95e32101593e83c905cabc72c5c58d95ab8c222c42998c3a5266155be0c88f5ca92313e42258578a4371a4490d53ad83ae230a9c9cfa103220cc47ac51e38c221ada788c5d50b7216dc7e7819303223a6445f8f56890b1ec478883b9090941c626e84be9f9b419474e8331032a3d6265ccfcd0bc241cc7e685e72c025a6c8384485890a44f424287b10592299c58b8a810ce632e457f85b32ccd32e665c907ea16308bc1c4508790d229ac1c5507995320d4c58d4f1194ce0ad458b44858f623c442e39079090a5a0c5e45079ad060b22242cf110b8e12141bd907e9e2312141bf837b0f661ec478885b3030a4914843907917921aa49be82a50e724b7403f807b01e603dc2b685eaa10f0b24354937d2cde1ce410090b12cf541e6242837b1e2216cc83f4f11a10e1aa4904848506fe421c354837b1e220aac15081d70f621ecc2dc85b72cc22c42788d0870d521214904837b0f621ecc2e685b90b6e41e43169427162e2c6c56a8af316121a442a9905f21ce146c788507986f641e483e5087890a0dec3d882c9179241f483f907986f617348f3907b0a2a145c83c8ef307e6020ca1344858f6212142e39086a32b154c5795087876a0b7c717c3b9071a23ce32e9208890b1ec458b87b1076a0b7c6598bc9059238bc2d983b911e511de23b84850cd138be3d883b505be32cc5338a8115fe19cc65c83b920fd32e63b687b10f5616e46d2864f15a932ce1dd93ac978f13e48ca4007800e2f1c58f4c3da76259e25e3cbc7163111ce942886708e52f1e2bf868707521ee45e3872108ea568c2cb85a7227a30f263bc66d292130f611482df0716421463b81b902f24cc43bb8369210e509c190833322a210f427a8189012a09cc1558c3c98ef1c3438b8cb8987b31dc65c8cb3187a19b41f484491c5d31de65b8c76a32b11242bb508780f64ec4a118272978f0ea489e8bc69de3025c05b4bc784520ea43438bc70b56169c778906ba10a421c103906a98ef2c045368ac509f21a4c338844918ee1ada843c229210a09cca11807d20d758340e84ef18452583a5e3c7b91de24ec491583a904521a1c3ca86f307161bac5e3906b04ea03ec04a82cf232a0d2408c814b17bb53040c44bc78752) (ReplayFast.packedGroup 6 0x6be0d78e389c8b5904601499d9f36267271ec03b007e148a71ccf9b170532f600387130cde166c3bf88f7113613e447888f9116a227c65781af155132c66588cbc8fb30ac41e482db871e57e20d7c7690bde1a3430887290c0632e471687d9035e0d4c1aa810f03b2204416d4cbd995e001a65cc6110e521d125f8c5b90b6e491c5f84b37800e1c4c337859b0efe23c4447856f0ef216b465e8caf197238e47178b369c7316e49238ab29c5f05e464f4b379f362cdc1d982c907420ad48394cbd995e32c454e8cb98e2619bc2cd8cb78efe23c444788bc996305e411482e529c932be389866f0b36329e3bf88f1111e4dfa64fc2e51c5d31de3088e2c98b30e84a534c378772599a617c7130cde166c3bf88f9180f227cb208e2d0c22300a5fac2292bf12f2e0bf9490978f1a4435b4b718bde2dc21cbc2e72c7d0db622b85b10b21001e1cb800706da1ee458e4bc1846208b401a4bb9898e465a358c43d030d11be1f487170bda11242cc8671250a219c453923f0d6211ba5b5c45d08b650ac01a81c9063d2d9638f9386966b114465c48ad843e0dca424c519202120c634b88a6800f0e5c003836d0c6b1eec58c436d872e2c7a183c4ff0e0900c62d794de800f1cfc1cb86af0f7e2fd401880070b2e169c3c78793178e0c1c54d835305aa18d2183cbc705560ad41588a9b06da29a4112826f060e2c02003cbf5000e0e5c0188a9b06a60b545e38635996e0f2431a88470c7e546a417c70d196118d61e48849108e227c8a194b30d6d001e0188bf50e7e0e5c35787bf000e0ad44188bc7115a2cd45b583ad06a60b545b2882f0c6922b6158836d0ee21c342bf944915360d4c5dc88ad16012ee6a608ad715ea102458948ad996e22b447096770e8922b616a88ad16252e462bb864d06e52a06386968a91d713dc9b548ad8e1a2a02417c70d105e0c0c28b851b1f3a1d22417c70d105d20c615a839714d20e5c41888ac90571a44602430783724a6c183882a9063089439f83970d5e1efc2bf868717ea1dc45c88b4f17722b12417c82f10624a14475948f0a2a1d225dccb0b17fa2b5a5a7c6ab08ae19a2456c73f0d5e1efc158836c90370fa4a4746358e7e0e4431590dc80632fd439f83970d5e1efc5dc8030860f223c8b3916e80630e5c5fa8307006222b439f86af0f7e1a1439095a317821dbc3868cb70c6a086440d8caf0c5a19cc65b838f05ba2c2c2f68c7703720c8c0998029162602d4346964b20be1114a4d48d387e61242456cbf5072e0c1c018863504321cfc35787bf0d0a1dbc65b86730e1a2c2c2f68b130d1a1ca482f964b0a2a111464f481b96160d3c6038b128c6b2f045344031872e2fd41838bc10e7e1abc3df8635071e1c84357873f196e22b44698a69161622b465b82dd0d5e1c3439f8c77103606e43168323026600c41fa862b203a4402469c35b0c56425445782d11c9601fc08183f7222a48e488048ad996e29a4585870d16261a3439494c320be233428a94ca90371abc39f8617195d18d616e87210d5e1cfc61b831f037232dc40d8a6917960e4c10390dd05a201fc31a481b8f2a19ac32a870d169e0e4c10c88ad049630bc65388171036459c46983730d7605e426385910b62316263bc617115930de39086af0e7e0d3c1ad8cb70c5630dc86e839314d130de39f86af0c562d3c1c9907705a2040c07d90d51c7a11ac6178c37180f530ca5d92f8979729a41c9907297831cfc35787bf08ea2ee62d585a717232b145858b0102fe2f2a5b5c61116d50c1e15a8397060e29a2473c4691e3d0c4688684691c890c1e65e82b105560b7439f86af0f7e1c843438475075616ac2d385e1172206e41838321024a18ac585861706220f041e38ff0862319b438686170bf24a144738c7725f21b846038c36860f1c8416e82ab05621a1c1d584750b56169c3b88b91037215fc386834f06222c2c63b8bb90e4a56d41834bb9869e1abc386873f0cda185c2fc928511ce1d243158bb91e1e14648664bb9878a2b141f49002972309bc1928225024a2e445e08bb909f2301a65ec2b50e7e1abc3df859708ea29a265cc4dd0b621aac25c4b6388a2123c24385d101fa11e48f44b4f8b2e1c34ad18b4716ca166430b83e917fa2d8ca478b4f250a16ec4738b5919631cac8de4caf8c564252456c6730bf222b442c881b119a092c32386b6849b20641264c9f8c2e1d0c4739285113e523c35d83e3098a121a62ec333062930268398b731c71301e38683e9291e4b1c2914c05898e1ad25fec6910c2e19b41f484c7291e229645286b497eb0e5c0038ab097cf178c2f490108c93192446c4bc787222a6a5b8c73111b12cfea7784ba965b075c1a78344950317bc394965c8033202c00c48f585c258ca45bc5530a3d12163539070872f001c24287b115020ebc3d987b5072e302465e8be716e20e4410c82b5116e0b2483487ab20e90e5e3d88a81075e23d459f82d507222f1c46e839727662cb40bf939316c12f1e1a9870d0f6a1ec441e9167105a211418183c917923e6c1de85c70b9a430c28b90c0967f23d41a987b115020ebc59f839d178e2fd43da87b1180e2cfc15a82c91e212f1e47a8a810f622cfc1ce8353178e2fd63da87b1180e2cfc15a83af0f663e6c1de96b7245a425a5e3c7b50f62301c5408b3f056a0ebc3d982c91f2e41a482d96b71972))))) (q (q (q (ReplayFast.packedGroup 6 0x171c2dc907d0b362d7c9d08c548aef19bc5a988f9104215dc5af873b05ca4eb41a245778d260ac43378b5311e2223c47c88210b3613e439d82e5068a327c0eb81790aee19341414b538e261dfc993859b16bd2d2e0c985710c9a0a12411c7b30772208a59ed26309a529fe7cd8a7e90474cc441188f1111e2bf42cd8b3d0b72491c5694b3d8e76327cb5c817929222b4a411c66f0e261dfca1e8822967305e483c42db8f661c4c16d8b3914c91f66389932714c90b6e16d85b304520ee4b0e8f9b071e29b4389866f0f0223f442587d8933b182491f487f8e261dfc3d4c59f15810b6e16d87b315f90b6e33787b30e26166c27c877f11e2223c16d87a90b72491c59c8b4a8f53223c3a4cc9f02f215ca16dc7130cde166c3bf88f1111e13e411483b90ae605e48eb41af800e19bc38981af0e920d3c1a982db10fe267447c95bb264e0e3c55287a914a52c860d883488f5316cc92686f70e061bc43d4956b1509267645a889f133a16cc92686f10e061bdc5a98f9b113e22d43898b3d16424c9c47b889b172e2e0a59ec89f10422064716861105622cf45e983a12be52d4e2d9924d0dee1c0c7cd87a9068a075c59d8e4517051ea62d991e90ee61ea4b52499d913e2d4c4ce8b7e96a73e6c2dc85b717e62fe42048c00933b59045ff487f85b60d4c3378713133a21fc47c95bb264e2fc41e187ab0baa17342db85b31fee154c5a9487f869e0d4c16d899d0ef221fc2d994c1249a1bc438186f70a0e4df41dc9667068e0d141da814b288202041918b378362079a43fc8b5069e0d4c4ce8b370f561e8c2db82e5068e0d1409d81d716761c4c5ad8c87264e13dc395855310fd2cee34686110e52180a59bc89f16762ea444f8b3b2c82328a4cec99d11f22fb24cec66f0e2622d444f899d0b661694470838f074a1e0447b889b16ea2a4a4cec89f116a2cda16dc2db0cde1c4c4ce85b316ee23e45ca4b77a50a301c7cd8b7b10362e024cec66f0e262fac2cf877f11f22ffc942881a85b719bc16d899d11f22ddc2d98b89195d2e5e34686110e5218048f08743105e0fe42a88b491f362c9a5c4cb770b66227c1a783b90e760b941a39209193e196c5c492412b862eca5c4c5d917652dde44f834f0cde2ddc3d585cd0f461e9c2dc85b717660b941a38b89045e4ebc9d1807b0c5a4b741524b8996522e245cb82b524352ece13c82b11c5a0b243a0907a96ef227c3378b3b16ee2ea67cd8bb296ef227c15886930d720ee461184c70e765ae46294b3b8d1a184471691e11f362ca216dc3530cde08a416d88f911ee22d444f889b167616cc5ba83b926622a4a5bac7130d1a184439486011c5a1d0c41783f90aa20ee49988b491f362dd25a4c73929bd2cee337822905b623e444f88b506a62cde59b83b926622f7a59bc2290cde1a3430887290c0638b435b81d705562cdc35483bb05412cde5bb88f587724cc23a4c1af000e1c4c3a48b3711ea2ceca608b490e264c9c5294b3b8e262cec99388f7113632e460048f5966e1c4c55294c111ea2d2647b889b150232e45fd48f58b66493428391e90b4a1c4c5a488f529762a0247ac66f2b760e3ca1e963711ea391471c4b49a9822a8a47ac6890d1a1844b3286b70d6a075c15584c51f3e42dc4958a8511ea00d259bcb370b7216dc2d98ba90e262ce45a48b5308122d6a5d4c5b30b6e1eac33787132c3a0e3c3c088f711362a045744b37966e2ea25f8ce2f2b752ea633787131c5e392c3c04b3784521a2433787730e262cdc2d2845129822384b18838f0d521e0447b88fd1136212c5408cb90fb22ea259bc71317da23dc47e889b10962a0465c8c2f166d2fb6114866f05b52ce6993920d18b12cde5d98b37190d238611486890ee6114492696310e061ea41c24749835e001c47087490b8e17342e885b90b6e16cc5fc8beb17e6154c2cf84c722191d263a48f9b14d91d265f8871305621a4c59c8bed0c2e417c3a4851523a12ce634982b10e262fc465c969b180523863378cb10b6e16cc77e88e10f8e2ce411482da9dfb1c4c5408cb9190d32c6337871319622674725c8f711fa226c4258cb918b22982717c38f186d2676389877f0b3e2672658c66f04520b6c47e884b185e32be7cd80c4985f08a43ec42db85b656ea5f8c66f0e2623843e38b958efe2d062cf8a9c96731c4c3bf93270b3e2d0259bc73926f927164e285e10bba40324e2d1130bd2405a4ced32714a906be003866f0e26166c27c877f11f223dc4788819113e21ec4478b3708c238f46588b9517e20d541ab8c2f035e16e49238571138a32bc59c41af86ae0d54389859b09f219bc3bf88f710f638f4478888f113623e444f88b5103226745908caf035e15da657c2b507421934322844b2cc640fc8f080e90c425a52590cf9b16412fc65ca80070e2619bc2cd877f11e2223c47b889b150232e45f88e39000e166c389866f0efe23c44478b9511ee226c5408bf1196209e416480070e2619bc2cd877f056223dc44d8cb90ef22cf41d083b320e92e5665880070e2619bc2cd877f11e2223c27c8b95195e38bc3d585c70baa17342b88645197a47443a090e6997b0f1c7fc4b95800e1c4c337859b0efe23c444788f7113613e45408cbd0ae605e464f85b90b6e491c9d78b94997b001c2cd827905620b2465e87ab0b8e41f265ec0071c5e32ba658ccb11979) (ReplayFast.packedGroup 6 0xe261c6838905be0ed23fdc4d3283221ba142c59b26fd0a0e2cd9672835f000c55881af0b9a171c003866f0ef2000c3df8713050a267414185b1079e1e0447c88fd113e212c5af87fb07920d3c5348ac515ae11443488b5d0b252d7e389866f079e1e0447c88210ef21efc0c2873705ca1fec5348b5f227a0edc1da9269252a1c7c53f4b5f95ae4e845364b5da3c2181c4d0c6f12909267614281af0ba2171c0038003050619bc3bc87bf0e262b142288689090e12341f180b1133a1e0447c928513412d2e9d786ac94ff060c2c4930293432c2c2fb86091625267639b897112da0e3c1cf881529b22a6c0c1871f26050a0e142800700061ffc58087130cde1dfc478888f26fe0a0c0bc93af14d91ffe2cd8b008ff70ad45344285835e001c389866f0b3e1dfc478888f117a23e444f85d10b8e000c58085b1050a0edc54182b124362b5a142c7fb15ad06be0018ab10ffe0a140038713000626743bc87bf0e6e2b144d085a5035e29b24d0c2e5076e49a49d7818312da2b14b2b924c933b000c1428b008fff001c001866f0e261ffc3bf886391f24a1443148e18b06535a431cb13133a2c2a142c00315620a14001886302f24ebc54148638ffe001c389866f194d147e68a8dd8879f0e845344285800e1c4c3ff866f0efe13e447e884b11e2223c47c882100060ac4349937f02f220545a583cc85071c4c337877f11f2208447b887b11e2223c47e884b05621a4c44f8e2d0d724dfc431842b09f238f4923912d0c9a0a1414180e303e2134c43887d3079e05840ac851e90c7013c0258286902b0e7c1d08a9b14d241e455848118de61be43b347ff800e1de400187bf0e26165c2cf859b0e6e06bc5808ab112da25c45628a6d076e4ebc92681832cad06be3bc87bf0e6e19bc13c82b10d262c04b1b8ab112da25c44b5896f158a0b9422894c1249a47a43788507030a4c840d7878111f223f444f884b1c5a1ae41e483cd0c0e10ac0fe80ed069e05743b387d32b8621c41a384d306f6124c04e96608a3b193410e81dd094106be1c7839f07422a6ca6d8a688007001c0d780030a3a1ecc58a451d8a3a1eac2e385cd0b6e16cc16d83950e261e0c87388f10aa6223c8b3916f191114767cd851d14f91f9e0cb8ec48a3b3e6c28e82c906d21de41d9839514c60ab483a451d8e261f9c1ca878311ee21ec10f88f122ce0dbc37382d905ae22b40bc88dd11f24a142868afb2d662afc389867b046e2c1491f83e90c3e147429185fb0ab2507c09447e7843e0e542cf82db157e47a40bc8373247a23f4470450d872a166c389850d0f05000e00381af00061c4c1ca866f0f0223e445a88f10f661f9c2dc85b70b6605ec6458c55195645643048ca48ff7167c26390e28fcf1ecc38983950cde1e0447e884b11e2459c47c8a7f104221fa286c17b11e1142e3a1850d291d000e39d80070e2606bc1ca866f0f0223f442588f10ffe459c47b88f9113e22d4410876910fe05ec00187ab0b8e17542e685d10b7216dc2d987e70ff62be2001c1af000e1c4c1ca866f0f0223c447c882122ce23f4425887f1f36142c0018a7a8a171c4c1ca866f0f0223c447c882122ce23f4425887f1f361cec3ff889f116a23dc3b4859f0a1629ea24ac495114d1fee44d868d0c2232e42858cbd0d6d1f9e2cf90e721c6154c2638c48833b05e49d9417ba2ce223c1ca859b22dd0326333827080070e54389866f0f0223e441088f122ce23f4425887f0ffe23dc44d889f116a1da434686110e5232e459d860123a21ad4417874306aa0d5c02782b9078e131400184950932218c0cd819d044205ec0a081d910221fea001c41f07f2000c000819d017e032425d87e713421f4a285c89b0bde1a34308872919722cec30086b70d6a1d0c1a7835503ae107c15c83c70a16236416982d70692076409d881510ca134c24c819c90ff0ac434988ad27ce064c1e6464f8d1a478a0d7c7b3035e2c540d7864f15551f6604281e68c9f06bc00387d90c9e16cc7cd83b910fe1cecb5c88f9104229f45318ad10e930ab49d0464f8ef21d241da913d0772193a3a4c2df10fe23c444783b90c9e32cc0bc96830b721d22327c73b2d722bec164876914fa2d4c6d28a6315a219f43274b53855a298a5a4c7390b6e4df243fc713264e298a411cb5d055a2ed23ecc1af000e0ee499888230fb216cc99893c711c223f442588f7113623e445a88f11502482432d868b0d4e1aa41e485b30ed215dc5778ad1161a29b433d8447248217bc39491f90bb209ec43f48e1a55a2c1243fc60507f22d223ecd3310e264f1c16d878311e2223c3ec482386a62a523ecc22905ca0e340bc937f15f51d2657d949115a115de55f94c115dd0b6e2cd8afa835f001c0d782da879f0ac43498b4b079d0b6e3d98aad0f660b6c1a785770b660ee43a487d911f2208453f82b10d26208a3a4c5b30f6629fc3d9834f0cde1c4c15886930e921dfc47c882110471cec17283452d72075c9528ad28e931ecc2cb92450e922b4c47c873b05ca0d14063882127511d262d987b30e261e0443f838f11c115de16d834f0cde1ecc41183b916a623dc4788881111e15dc3a48bb70e760b947cd83472d7216dc09d8c55191632ac20084f70e6214b23a4c59b09f21d2427c85b9248e15cc5cd8b5b82f24eba2bbc7b30cde2d4c47c8821069e09e415882c90aee)) (q (ReplayFast.packedGroup 6 0x12743738b588ab3154c417860728b2178c5f383c7211d1276372822500061a9416092bf25321a0c003867b013a14343da839517a609e447b889b17d60da43de8713150212740bc81af0ab2171c2ec85dd0dae2e243928729193a05e427f914b13f72fe42a2455982f22fb224ec683046e23f442588f122ce23dc44d887b11f221ac1ca86af0e260f241e58373262603ac323864d0dce1b8c71e87470e8a2e242ab855903f6131427182bb00a2012c24e89fa8dcb000c3da86e515892d1e57a855321b11b965a3800700061ed404e839517a623dc43d88f9250a2fac38986e509ee2d665da8b0a8dcb000c3da8a83179e171c5ac8b47000e000c3da809d072a2f4c478916711ee21ec47c928517d61434389821f06de1b9c5da8c9511e2459c1ca821f0dca19ec47c876909fe452c2ca8445114e1a7c56b4bcf80062d6400387b5013a2fac28694c915ea154c1b483bf21ce17348754b59800e000c3da809d072a2f4c478916702f22d625a3c00700061ed404e839517a623dc44d88fd109623c48b3850d0f7a2f3c5a385af09fe2d640bc8bf30b2a17642ee865517f52f3e00380030f6a02741ca8bd311ee226c28687bd0e261a0c5e7817917e6171c2ec85dd2d1a2fee0bc84ff2296165432d845b0e7a151447e884b072a0f2415586d717f310d42084bf38e262fb6a64968c979f001c00187b5013a0e545e988f122ce2d664568a8290632d646288c9d0432111c4184baf880214a25b1c4f726d92d1e5408baf26aa2d621e7c8cf16b1027600187b51562000c04e86a50a1a1dd41178bcf079e13a434085a508a22d8c2a0848d0be248ccae594550dad0f3e003871300061ed45e783cf168e23e49428bec97e332549758c9c97db2b1458592eb16252f56b3781e523d52f3e001850d013a2ea611786a505824afc94c8775076e4ebc1508185030607948ec91eb2c352e0e0d88270813b000c3da809d1561270e27486810b4a0516228848c813b143400187b5000e1c4c04e814509d21a042d28451091a029c1e78a6d049a29a20a2c0070e26000c3da809d079e2d1c47c88210a1a29b45348215055a4d8456b84e30d4616c4a7180bf11fe1a64589409d8a1a0274228800309d21694341848d016202cc068962b29821ed45368af515ae13dc2a9869f16260514585409d80061a0c3de87b5000e2f3cb47809d0bba171c00380030f6a14343de89c30d062f3c5d48bd311ee226c389968d09fe165432d96771711270e286809d000e1c4c00187b50d062f3c5d48bd311ee20b44e1837b030606142e3896d12e229b48ec920b25da2b5c5bcc0c71d6d270e3de87b52d1e1a0c11485c722c6564c0dc957b0f6a2de41c582d314d60c044e14b798b8e458cac882290d061ef42c291930d8209cc05b95552139027600187b50f7a14340038683179e2ea45e988fd10962fac04e968f17d62f3c5d48bd311ee226c5408b7929922bd25bcc71306f65a342d790ea813b1a0c6e7920b17062de41a982e517aa02740638eac970708a484d955505ca484405b8b8307912fae2cf8ac497a744c45624bcf845241e41d2908503721c4c5628b0b0b3e19ec99a927926f5093633e9327055a085412688f8968f4c9c8988b468a1b000c3da850d160120563a185150bed1436003850d10292e6e5cd8a9a976b48fc1f494b0973723745414b8991fa212c47b889b07922e243a2481580061ed440a8b0097070aac139481580061ed455880070b36000c3da8713102a2ea43c188f1111e4aa40018b8317361ed45da8ad697372e0c40a80070e26166c00187b517521e0c478888f179e08a4172877709d21ef4351933d0dea2e6c1db93af0582493c04d818928b20464aa3834697371134351868109d22f4c2e385b5095a48645cd84bc97a71134351868109723e348958b9b09152ea61cf8a9a902b2e0c00180070f6a20545d4907917a52f7e39e92cc97a7001c389859b0f0623c444780030f6a2ed45e7d2a915ad2ed634084e90d461134b2a85c70b6a12b4b508bb3ab8212f25d4c0070e26166c3c188f1111e05e41424b9b816202cc06848158b3620540bc8b0b266a23c4447828496f32de41a98bce9707000c3da8ac500061ed45c18b00972f059c9154b83800e1c4c00187b5170619ec65b4b95812e02ea5c4c60705561b5a5c1c59f0b3630925c0c48d2d46123a5bfc65f0e09218e26e85ea82f708a41da400382f6000c58c42e385c20b8a0d7c02d006614d422d85c7223905ee0bd80070cde06bc1ca800310c62dfc5c0800700061de43df81af0e6e0da416e835f17060ecc9718b65288246641a44b83800e000c3bc87bf035e0da40bd83950e2619bc3c088f122ce23f442588f9104221fc4318a83252a59245c1817912e22b142d284510d1247a429a85930ba2141ca0e848c97071c4c33783950f0223c48b388f9113e22d4435836906e62b142d294c117062e241b64b838c8e2e0c58986b70c122c2a5c4c7750b621aacb524b8395ea19343238ad7162610048ac86b309352dfe389878111ee2b14a608af516fe2c4a5c0c2d51535218e1ca87130cde218c3c04b7f8e261da45b8c4f716e11b9632586e506dd2dee303899c96ef115c2c8417b800e06bc00187130cde0e543c088f102f62c023edc7c10fb52dd635990ec96bf159439a940496bb04ec0eb834c933b1cdc38f835f0ecd) (q (ReplayFast.packedGroup 6 0x1a0427486d6826b01ec09a529b8d82025a922c22f267d206e3e4881aa47f49b4abc48a78892229a5e9c77717a546263ba9188a47308ccb36521b872a5ac25a7c775169d15063ba8540a42f138cb15520d80da51da8fcc717276d1816396860499471c4c6514b5f8b5e2d7a45bc681116d0f3e3b883cea3c71c5c91f41b38366573a8dec04f28d5293e3888a4ea32f1c2c980411583e204528cac03d2b59137e26f84b8a2fb1314246516f950e1664547516595e6167c55b51158b664932880c08300f613ca431c5b510c543b6338921aa1cf0e5458f50e3885a1f5286ec2c128b10c061c88300a1ab0e4454c50d187aa0fc2866c68f0d6941ee305907aa18719ec33a8aba8f971a8c3e5509b88ae16c42ca50978ede1a7410f88a6a12b1c2ca6a508f91362fc25fdc77117f541ee38586770bf141de96c91452c3141a635282a2a0bf131c622505b8c22456280ec3690759405607787cea01f08941515003ad5e10421b5c7c705060dac3c14ff9818e4de27f8d5e729b918e627c863897f71aac1e748d78e1a2fea31cc59b11ae18e4320932484971c341254fed8cde1dfa7f4c20d23353f3603d82ca9f3b0b7c19281132929103620683e0981311442d48c091f2f1bc42c64f95805e061a7b8c21f1c89387e38692ea91af1da446b88d9120623dc70f4f1f8c221802788d16523a93c0634791d4980f1db43cc8905180e240a77ec4df2ca922a604a9606860b22a41824c098d0a302241ec69d043e504239cc4ff279d142ea18818685e3185c33687270e1a241c482850b250a226c2fc82f10e89192646c88930ae1142e30b85ed0e4e1dac3868907120a4a1444d850b11b10dd60bf876f27120dd441e86490af1157e39c865b0abd392e37583489c8b1a7c22391f8990f0e6c64392e49c7319741394e2f8d3a0fb222dc703193a116c2ca4e1fa7fe1dfa6ecd6372c7216326e6d12322ce52d26d2c69b0f31345630588e4997b1a0c13946058d2a181265bc39b043219f49574283a3de1f1c9a3828299630e6c6414caf8cda229a653c0f301a5329610082ca9947167c9484c9d85ce506a64ac3d72b6a1652645c3e92001322607b92fe813302ecb2680990b25205eadc8816990f48ec467490186a61c9c4804c59808e010c40e4c5590f623dc9484c5385ca48449dc83b90e7629fcb334c518e4e2eca617c77509fe1cf46174c49808a010c1924c2f8e4250ba2dfc5bf2b791ce639c94d2984b4ba43ce48fb9f9e3d5c0ca8e98903723ec94847c1a9e64ad440d42d985b20b5c3e08803037d308e0bf93910ae530262d48794980f23648f7937298071a8c26f86d68dd31dac3744c01ab12237a46ad33911a92ece34e8798968f137c5d98b4697ff1a3c33794dc97f7185ca4785150e852fce3ba86a5231124061ce89008dbf1c9c3b586de97e320f45f846e98c961ba446c923d17e32414a5a46df86a60b541c88bed0a1e192e32586de97db24149d54be782fe4e445e54bd38d4a485a5e7c67d074253725e0c6a52c352d6610082c68a0315242a386fd0dfe140c280805916b12ed60c2818323b12ebe15891d082f705ec1c64b9b8a0e061a5c4c4df2ca12d665e08668968f1a0426f969e93f73ad47b881951ff122de26f844d09151b9609d86e490630ea4b0e46e5869e403a371c553175d156618f83150649143634891e0893b0eec97843cf8d0e15fc9c0424d85625a720d7c2b1035d08b61a995fe835f1a4c35c409d8e721512003c0f322f5000e00380030f7a1ed458e40078a1a1dd400187bd0f6a001c04e8369072a06bc27486810b4a1144955848d014e127429a824d0d4a0f3c9198593012e150480a8507045a01ac01a43cf872a53042d2868109d2114424680a7093a0934352855911e2459c47b889b02f2515436b8607105e0f3a126c71314d2093454145598e264c9c534449d8b4a1a042748451090e0da429a849d0d4a0b04ae59458893b13a42d2868108a2123424383e329820e54389849d11ee23c443d889b22ce2a0c57a968d173622b427b8553069e0b740bc85210b260494378832104ca0c8a24ec395255a2c2a0d7c0030f6a06bc562424b89ee22da0d7c007013a000c28687b5072a2f4c47c881906d21ef43bc867b035e0ecc2ac849d0dc6171c2ec85e10bba092c1b4877907660e545a3424b869e13fc2ca845d01761cf42a285492be2510437283c714d20864125968f03720c72372ce1f1fd611a47f446e3893a156404e8369000e1de40d783b30cf6000c28687b5072a2f4c47b887b11f22fac3b488310aa6467486b85e30bce43447f68469078e302224ec179013a001c0d780030f6a0e545e988f122ce12722acc09d06d2001c3bc81af076619ec001850d0f6a0e545e986e511e2459c47b889b11f22fac3de87130ed22a042ac88310b8e1774b4684ff0b2a195435288f122ce2e24371836f043229a2418c36d2992373441845598006001c3da8179093b233c53441af800e0274001850d0f6a0e545e986e50d4a23dc44d88f9250a0da438986832532089416092bf16b206bc24e85c70bb2177436b8607105e48fc64a84ff22961cf44fd449d96b21274372800305821a9400387b5013a0e545e988f7113623e49428beb0a1a1c4ca64855917e12d660bc80070cf602741ca87132626001c38980030f6a2fac04e839517a623e494288f710f6) (ReplayFast.packedGroup 6 0x1c9c38386ef26ee1e742cb859f120a240c9c3914d157a226c3e38b0d159e53043728451255a1a04576817917a62a0406283c30f850dce3d0871f0e4e4cac14186750e0e4ddc3ce8907120a4a1444d88150c162be216cc71f0e4e0a0c5a293750f2e0da429583bf16ae1c7c3d086f10e422d145f6889b0e0e1c9c141860b0e8615444598d1525f207bc34a860107f220bc42c8e1f0c721e7448191430dd6288c59a85450b6a345497c81ef0d2a182c39386010c720bbc96c8a2918ae0ffcb5a837326860b641b84b35a5b23232511c3f905061c7c305872105de1c1c3788b2d183e288c3728b3502f2313c1b9934306e20ffc16cc63f04460b642fc4b2d8de21baca4b452b8e421c7c3d08b4517da2164393828316c22da42958b2d193616bca6090c5186a0c3c1f491e32152437c3a083f7087243a25b4c71f0e4e1c84596884119592cb644d88b30e3e0a0c37986eb1a2a2cb497c4b618d2a2d5e3908b10969b115c90b4b45872a1c1c39082830e3e1e84a088b6d27560e4c4838905250a226c5b491e3105e2d145ab94c116c22f9c5a685b51df92da63058b6896db58b41c98b6ca8231c7c14187210e0e0e54a08962d162d50461ca838f0e3e0a0c39086ef0dda1a0c9d58907116a504416082250d4a09cca3782a303ae345458854118e3e1c841ca93ab120a0da43d087270f2e0a0c1df9411158614ac57994c12d6a062c57f8fad17ce16d456a452b8a561c7aa08c907250a387c588452b8aa613dc29547a18e3e1c9c141907b26ea41ec1ca87a115414f863448486a6eb4dd4956507b8e422b923d0c72115ca4f842cb871f05061c1c37786ed20e62414481889b23de1f1c956838f20f656dcb1393272c5a296456d893b127a2b8483c82290d1213a40bc91e7267a42dc01a8ac70232112c2bc84fb15b22b7c38f872705061c1c37886eb0c161d0c2a887a0a0f70a0c38f907312061f1c9568907250a1c1ca088461264e58b452c8ae1291a06e483d8adea8232ad42cb871f0e4e1e74482889b0de245740bc845105061c7c95687270e0e1bbc376914d264e58b45638a5915c22f0406287c315be0f0c97c53e18e3e1c9c14187070cea4dda9e3c72729e64f8484a5073a7561c7a827c72f15e13ab65f0879e98f741cc756827f209d257e07d94228f531ea4571471f8506507c38f895f18f6240c3e393350b362b8a63dd41f278e47fc4af871f0f3e191463d92198b3644b43e4939e92bf257c38f8afc92bf526c38f8aad278e257ca0f871f15c6167ca0f82830cea1c7c3838c4da4062c3a4afc71f15821bc4a0f93c70506313448187c7266a165c8ae81790de64ab41c792110e0e4c9c483928528221a04377845117a619d438f82ef018a256c4af941d14ca453490c84e90e5e02cc19b941907c6031c3e1941b0bf617dc1e281a5034618340f59138989b1bc4a0f93c70e3e3134926548d845252329fdc79f0f3a191c9fd549ba83e0e5414186750e3e1c1c9e39201161d31362d885af243e483c6264b5d96ba14b2a46c68320f20e9484254858b36167460b52e7a552166c9735477920e4e3aa35d4cd248d507e390871f1635507657894c115812eee336859f07d22eec651541b8e3e2c3aa0cc71f15a5504638f8721278e1e5c3df54058e5e4caa9e3c71f25fb000c57151d389f2166c8d851af8c124562436c73110d9449e30490f69963567c08184f2979f16cc9be4bbba3a62ee23c3c59f23c649e43c3428385061c7c5834bb1872a22b491d95ba85070a0c56e4ba791ee226c47c88b50e521c1c37986eb0c062cb43a245418d4a150259cc39520ed14a622b859488130e0c8d79085039247aa1b5d1210b92421a141c409278e1c1c37880030e4e1a745d98bcf120a240c44087c719462c0c52f852915ee166c1b5828316722a9a31cc051009e1812294c729157653049268aeb0b6213dc2a9852908022b321b5c7290c7247fc1b5890297174bf465144098812000a371c68117a510263718409278e1bc41db8aa7160647fc48191430f8e4e74651912715ee2aec0bc86e58b4a4572204c6e3278e1bcc2048aa726624bc41c786e511e2448c5c546e59906297a204d3c70dca2e2c48187c71962328c37786ed16062aec57b8a5f29822fcca248aeb160a10245664b8ba3fe2c0a372c72726564f1a1b5c59b06d51b8e37893c717761c9c99591ff1762241448188810f8e328c5c5924d298216c45d38b9909ee1b8a295c7070dd6220444d852b0dca1d1a9ffcbb3228a22b29f3c17929214f1e3908b08a70f241c482928511364e1a9dcc727292538b647c889f1c594ede3da87970e42000c57293ad8b2e4ea456d86eb2d721c7c5708ae315ba2b1c30b8691275a16dc56c872b10da2b7a9d6c6170cde1c1c37986eb0f5a2b7c354872914e6590415888cd297a22cc1a795f716754ea637886eb0b66163432d87aca7431e5c0015389aa3e189a178c2f129e54e1e39388d6915722f445591f8a7031a9c25c537b8d1e1e7a96dc09b25b54de62198412a6e7026c0c3536d8e6a1d9a9b5d12527554d1e9da8142a67f00a40a5532586a61c3c3a253038ce20932980c7370ecd4bae3978bb2a5d31f1c99a52e585620f32966c79f227e240a963cbe11945497627f927a83d707ac92e52bf84c251528dac0f5236a550406b52538872011c02980f524a54abe07d82d0a54b)))) (q (q (ReplayFast.packedGroup 6 0x34844218dbea6fb0bf46c253758ec218aa99cc7931b594c7e10291faa62701fc03e862ea6231a3497a53098be2572a5fcc5f117f148fe346871123a148f607c82a6a4531bd43808291051e0d1290bd5732a9547de2f9825d23e7081c0e751dbaaae381a8e9cd712b0a35728ddc33d0549467624683f4a2bf35946698d4b01ca055c91f51378232561a88acb13163a184458c510ba80623da873c66f23e518168ff91dd0c09435e33e95baa193182446d417b82f60e1a863c65129cd41ee1da913ca0e70e8c490505f855a0ad44d5500b872a1e12802cc9d22bd3fc627d93369ee3444c762849922153c2e26e84ba9e1313fc6464efd8d460164029844d24513aae22394ac9c3f1a6ca784d1580da01c42b64caf832a401424c900a8cf32054384866f0d1e1c9ca7994930cf2241a40ac66f102a56ea656c0452bb123fe10a88fe991b015402c854e98e313fc39a8b7e98df1a24a4e4c6da3b21dd408787050a0a536c01a4c43a7422b82620c23523ad2fbe3438794979f04649df464782ce4e8a143d0c91e16146486b4281850e191c14048398d3a20e25d8c4e10bd52ebe34383a904524f243ca4ba783263ada472d1ff23ba23925d2c6d90f312e8e4168bf085b3182416c8906973f1b743c048698e6221a25bfc77516fe16525c8c4f70e5e1ba25c3c5ed195d2df607a82ce96c317b433a91f725592d4610c839b107320e45a886dd281d2d463cc86d910712c96337878091331f244848899247a4fea47ac20b039d233e7558fe7032a3d9244ac88f2246476a434c69723751c8627d872f226d0bb609b954d05d91c7e04a80348dcf4ce42ba4319874a0c62183c775060d1b6e37386e10db60e54376d5e71fe257d43c045bfa1ce2ac22b9c10f008a010c1914559821e156218cc10f05be312418c450d83fe596a26fcf090a36431a204c44d09bd0c3e02781ea821f2d840874283913e5902087c30f1542143438f907b050619d408783952b7615cc2df871f021e41ec2868395050619d4add88f10ae61bb420485ed0de244543da8c15191a2e8a376d3930b7f1ed4637457391f2227c286871f20f610241418675021e1bc4b2087a10b7e15cc5cf45bfa22a16cc44a45738e3e0a0c30b84090d22143408783bd174e31b2286c71f20f610241418675061e1c1c55083952b7623c44478395089605fc24e93128813043c204828320f619d438f85bf072a56ec47c889f0ae6043cb20850d18864e4c5c9450d8e3e0a0c83d86750b7e0e54add88f9113e5904539850d021d16fe1878aa08ae70a0c83d8675021e1c7c43488cf09f623d40bf85bf17260e54add88f1077a223c9db85728b7f41ec087871f05061bbc37686a70b724a3c2df8b51164a1c845c34b519f36043a47ac869061e23d408748cf90d20c3c08788cf11eb2df42868bee919f21a408788cf18822e4c2db8f9a919f05fc141907b0cea043c38f87070dde1bb435385b90b7e0e54add931311e21b9c447916722522e44109859d112a113433486891f362c9244acf9b170d21a61878aa1050641ec33a871f02fe2ec2390c44d09ba41c434484b928de594a2dfc39b119e48ec956450d8b723e6a24ec6e70af10e0e1c18868861f043c18784098f6a2b8218cc40920f10c3e3908ae5061e043c3578318861f1c7c375830f021e2f3c1418617093a4cd447c889f077223d42df8b250a1a2e4a187c30f15c21ed4087430f8e420c3c572449d8e3e1a4c14186170e0e2eba187c71f061e1a4c14186170d5e043c38382b123a20c661dc93ac861f1c7c14186170d5e0da408786f3112a2b6c53683bb093a4eb418783192622345244ac71f0506185c336810f0e421bac5d28c7107764df499893b70b722d4468a8c45056a32b444a4d15821e1bcc375937d196605e42db85b90aea15cc22584fb188132b63489486821f2d840878ae68f431a443d04c9b8d064e12646c76f1ee1321632884b8835707cc11c81ab037d315e33a91d2983f1a0427487d788a2169424343fd8fae478a09fc3fd027d10262049330980b199c2434bed80062b9a5f3c72b26112db60018c8496d303d41478b5896c3043c0014b57a0264f0c761464d8c9a47fa5a2c55314512cd61ca94dc94530fa465193192339288e40a962d25592056478912329e51f5e93c8ca28f43185c6024679913e0f0435b4663911e4c7a326d2b51c3d1806393839526e9155eb17930c86e7417c60c42d9a50a478a087c601102a1e84839890323de4dfc0bc86790e420dcc38f810f117a491c9d7907909f215c432284450c9a241c4108283018a2b0c56a8a6711fe13a43518b11017e182c331410fa0e61e8440a860106e60b6438f82830e421c1c48191ef26fe13e42b886450c7a17b4393876b120a23640879247117a241c44f928505de2c5c30b93c70d6a1adc2fc855701de134c0d687d710e1205640a90728c030dcc30091ff16ad18063008815920a226c1b987a10e422bfc588871f0e4e0a0c39087070c16236c417874307f22bcc2a88b2c8c03240c8f789051136241c942867906e61e8438f872705061c8438384f91622182c300467986e60b643908aae8c03205431e86790af205e483c8a668a574e1ca7943ff8cea1c9c1ff43738f420dcc38f82830cea1c9c38383ff8c1647fc4838905250a226c40a937686e71bc438f87a106e60b6455482830cea) (q (ReplayFast.packedGroup 6 0x3594075917702ae1d9440287eb078a374c6e2837b230a11e48bf82370afe35f41d882ef118e004c09451858eca040c6d38de71aca0f146e28dd306f603ac0ab83fb0fd61f74330865319a64dd40548c67001e0bbcaa08271075945de07e80f719a633d49ba808b0151379e2f484d68207135c97d8deb0eca049438085f30dde040c66993db257e35f46e2832505fe1b54a87410389ae040c6f380e527d5379e26b876507f61f746f380a9011637a667a95311bd1457e14892fe9bcf135c11b8de68ecb1d948af8d6507f6352c08584d70fd64a5c094476587f61f746a5876519a646148bb8da6a52f056cac9518581ce4dd4abb5177a2be3594177954509ae04043b286610ca608346f3857f0daa0b3c9d79296a2bf352c3b28cd309ae0fec3ee9579046e4dd46d38de7841a040c36a82d08ecb352c3b284d707f61fac2f285df1bca4fbc6f347659aca352c3b2819319e91d9626b95231bd1135e1fd8805007646146c8804f101e4bdc6d381ed22ee35940ab8dd3288609e413f8cf51932135c8bb91851b224bdc6d381ed009e1d9401d8cd326ea457a26bd2f71b4e46146c8803b009e0fec402880f03da45dc6b281571bc61d946e9944304fe33d413c84d70fa621c4976849309b1510e6f184d70eca197c32982bb078a08dc9ba8dc519a6570467a81931a9659341bd84870f260eca8bbc17125ee369c1fd8805230a364440787dd288645dc669547381f2461aa21d3750152022c67a93f181e6461a9bac5f3046e0904a058d7ca5ef374c97b83311a5d4056085953c901f378c2f980ef01c603a46d38cf519a6555c9ed95731b8a35f411b95748ecb10643b243fba30a0fea3b2cde308524f646f2876517d1135e35786b326ea37aa1fdc4d707f51fde07487ce89af0cc46e943fb9b22013c40787f700761bd438086fb0dde34bc1a6814f0212050429292f71b4e07b46f4901500fe036ca2192cf0f9e33d46f0827f07f6135a80ad3f1202a33d40ca8d64a8871bd438086fb0dde01fc06d80f7259e52143e753f1a02a359407581910f9e352ca988de32b3651ca80ac5cf0ba637946f1842920294bde97b8cf501ea0a4497f8d4b03224fae8c38d64a5ef06546b2926d8baa37a28c2c32f1ba52f3602781f10f9d07660eb9679069e559a002c00502ba05845e68d64800b0d3c0eb94152962076402181ef009e015408891d9011200148c28d7d27e206a497b51858be64f6c669803924da547a002c1d70e021bd41a7834503b2058c06d94431aca46142f48de3069e1c042f986ef27d60bbc00280e901c6334c67a93db2aae0c7aa58c4192a9637ac9ec85e3296507661a787c503b152166f19473883a3782a21c0df01ca33d466982910126036c0684bb78c1637aa419c4192966108405cc0b91bc11f1638086ef23ee0c84ab841d99a2e0564aa981ef03ae013c6be81a905fa0764407880d100a20cca588359176e081c3e2861d1bd54faeab8944327d63592a21cde301da05746be81a927e207bc02781d9101a1f1420c954b27b14fae5db8de328864fac17795711afa0bf463e8d16a88707bc02786f50e021bec3778083029a05cc0b581651bca345caa98d2f0852042497085250a4e546a9f5c0ff230a2edc002816117994b4608492d0a30b081c6f58741179b179c6f242078e7e5562002cde303de013c1ac8833106a20340ec80050352488c6be93d9083a011410391851bc12ede0f795911afa06a45e68da728862eda5e6c0eb01de561a5dbc80327d620ccac88d7d00ba07bcab58d65176e33d406e8cd3179a5384014835905de0bf4a678d16979b08dc13093dd05f237125dbd56b1aca200cac88d7d0352036c5db823728e60a9c68b4bb7aad6359440193eb01b6374c37f829123964bfc164909b2ae617843de88b70f762edc6f3948517994faeac88d7d01b60d4c9ee82370566369cac28d6501be03946e98cf527d6334aac2c73f2b0a33d40718de32bc237ac3a095938bca3792ac2d57319a603a4ac25591ab22369c07080e7078233d46698dc504ca5702ac8c5f323ee4f6c6e28cd3078603a4ac3cd652b0b17a46f1557381265382ab5c3c301be03946e28cf519a6555e04980b4aa97083c368862eaa8354ecaa28d1705de54f60ab8128aa3f47cc11b80a8aa374b3c6f05155a2aa47fa8ddc6590cc246ec98f551981be03ac67654f98c16182458a54dba9b653c60c8819319c553be35b91cf1649534e36894d2a9cf02040d354e581e60a9aa6dcd29032e339aa6ac0430be617c404d81130069534e9899674a99b52ec6f654b5a96a359a9f9d3f3085a10ac6fb53f3a7e6380aa65c5f12a3152ee6fe85ff1b2d52d66ad85ff1ae11fc633a87110fe24cd2a59c427085a3792a58cd7d2b3a3642a53ccd319b21464660549b8f260ed2a4bcd572aba3492a49c20d2ce152361869512a70f4e1c6b847878e2e1e1a97dc43f25f54ce6a209392a3e717cc8f94da1848209146d38da108da4ce2a43cccf1b8a11a46e447878cea1e1aa0fccc71aba09046ac541d839e0c2c139541b82e259e2a0cc27f1ab523fe41088fe9a4f349c67281951a7d504669e81911aad503e03f940380fa18c29e4c1f503f235d29dbc6f50dde1b3c3b353ad84e20eca23ec47d07e102e62f880b8a53f4a7c95653938dea1c042f98347051a50529c3d53d1ab14e165bf85ac9087) (ReplayFast.packedGroup 6 0x17cc0238093006a041c6858d691ae2135c6ac87011afa03bc6ae87651ab606a464c82790522364489b88e3075e04a43f4880d03b634ba1d7cd0b1ab20bbc17f94fd1ac20834457816704c20d9c3db83ae9b231d9437a8701069935f6aef8d7109ae35640fb803d1ad210ac6be922311161f4c4388461090654146b68d0b085635ac28b84db18f215826bec0511a5d3596a828d6a979b357c6b886f50dde15443a087671799135e6b884d71abe07f4aa48d6908561bd42f985f10dde54146b5876702c21d045e693db23e6331c11b83f5225603a42308d6700a246b25e6c6590ca6474c36b8b1489af35c4aa48d690be60824aa2953b039e0bbc1858d0b2a0a35ac0ad8d6509ae120caef44d7807608dc21586610ca6331c13980e918ce2f3426b8d5a9acb35ac6858d710cb2197c32985f31ada358c28b848d2a224f6ca2c48c7906651b221dc0050876124c8d288c72a4210dc2ea88089a9737f424c8df499a7174c66e48c7892646946b38499118d10ee21d8cd29a5f44ac6b34cd3800a55242f880052b9602fc32c865f225612f46698df4887702fc00286590cbe0fe421d93092a9212f46fe8cd3959e334c5664d178202069a67ac41f28f1231eaa48d688da71b4c924443b87f202fc32c865f098a12f421d80052a0a0fe42f88cf52b96231a67acd6b07f21bd437f8d290a96149c56448c7959e2b3437a86ef1ae252d43058ad3066a1d9a21dc43b101f17842ea8e048ff737fc2938d3688770fe420e8005101e1fec2cb865f07f2196405f84c5097a001432985f1159a2b3c463848d07e22acc21d846b19be334e304860b15a21ef456948c7800a197c1fc8659017e131425e88c7176f165c37f865f0b262b2c5678acd0be2572c5638d570b36182c56a8b698f722b4a463c65f07f2196405f84bd0dea1bfc3f188c70a962b242ea94fa918f541400247fb8cbe196405f84c5097a34fc3fd893729ee54144634a7d8d5e18ba463cd0b1ad6145c56347fb81c6331c045846b0ff5203e32f83f90cb202fc26284bd101e11ac2cb86ff08c2197c0bc8593118e17c41f8808300fe2b542bf80bd034e331a463c59d1595203e1fc841d01c6134c43887ed0cbe196405f84c5097a54142cb865f0ca6203c2468ab2901f203c05f94db1ad64fbca208d0a90c319d438892009067020ca90480f81f25a44a90447d8be210dc23e48099bf612646f947f582ca4e8a3f1c05502321c7a1fdc75f0c55070ea908083026500160028d17288234bc93681c31ac9081e37a86ff00aa01642a541d980a64dc20e1c0051a2e06440ca8d4b004e33d2081c2ef22d102e60409426804f014ca6a40138be2585a005c7dd2aed001600281031b6a04940fc81f51b4e1f146be4005800a378c0818db502b2002c6978109004e334c05c8129002603bc9c98da68173040c6da85f305de0bf417d8d7d1b8a09940e94027801634bc08480051bc6040c6da815901d2004c09482ef05fa54dc6be4013821201346f181031b6a056401d85f10fd21fbc3fa922308321074b118de0801700146f181031b6a0564092803b0e021bbc02a8027017220d43f781d9001633d402587cf100a0fec6be832305fa56cc0948d4b020e004c0df81c30e3e334c1208da715260d641038bb68e3f17cc2f880410e3d0fee0028de303b200ec01381031b6a05640058cf500961f3c3ee80b90fde015409286590cc2194c2f985f1008a1f146d383fb05de04a4083800f021600d46a5809519a602a411b88f5233237ac36b8d9105461acc13f8a7c87f7040c09287c51b4e012c6da8159007617cc193952703a636446f582372a39002e0028de303b202e43f7802700aa040c6da8159007617cc3f18da7001635f402291371a96042c09482ef05f60c9ca9381d31b8a36446f5823704ca2f3466987dd07f5002e05c87ef0fc6369c0028de303b2009c02a81031b6a056401d82fd2b6604a46a5800b002644dc3e78041100a334c12081be8fc7040c6da81250f8a35f4ad98d4b245250e20ecc1031b6a036c07780e301d203b46d38cf519a635940ec80931b220a3c06840b9800a378c40480b901de038c4078da719ea36443b2c20109af0a3c8fd40b9800a378c01381031b6a056401d86f50cb2194c377922300a2013c0258de11b2233d405c8085086610d48fd8de51bd61d9c14787411b4e1b5c3598b14817300ec0028de3004e040c6da81592446012c67a80511bc200243f088610be2104424984d909a6118405c80a92bbe334a05cc04b19ea013c6c88237056a2da46d34027883210a420e80b91bc9001608181250e021bbc00283230f8a369c6da83c709ad00160818db50bd23594a9980051a96042c0818db502b2009c09487ef101204943e28d7d0fc61d9467a47e38be6374c36a828d05220b246c8823727b91d962f48d65000a064c6a543fb811a039c0544027800a352c0818db507f60564092803b0dea1bfc38086fb0be617c437782fd05f635f46e280450f8a0744a93802703a60c9c1328da7010a37ac11b8d9119a6039c02795770fbe1f4ca1f88331bc254fc9644005800a135e2f48d64800b001406f8de8800b040c6da8159007617cc1e183c71b8a374c6d386d523ee4afc1468d7d19a6364417e81a9000a09e416482370fc60c3a1fdc1e903fa07e46f58da70da6565a081c3fb0fba135c0818da71bce))) (q (ReplayFast.packedGroup 6 0x1c0432985f303d211f40fd81fd03ee07c46cf8d771b1a073c8fb87c52882563223ecdc303f207d46d88d8926721f1208ac103118e001404894cb27e604547018dfd1b86040c0728039000a17c4a9083f5225601fc04284611bea014467a91ad10e2541c11b84db0d5e0b4208ac0050122532c08a8dbb0206039401c88c727e644ac6db8051287e21c42f8952107ea01fc0428461235a136c11b82b50d5e0b446cf41158206039401c86f50dde1d9c4638005012217c423e86271a3e0fd489584611bde50fc3ef81148fd33474a138d4e8c4f1d0400281030be2189a23ec1030dea1bbc3b388c7000a0244a6593f30be244ac23e87410c4f0fd42d5952b161e2c1c58d87b517da0f0c430447d9bde07f408180e500720014028943f0fbe00e43e787eb0be617c4a9083f5010a118405591ad001e08dc09481cf26f90c36895800481230014aa48090838718c49db862e822b02ac08b808d19fa009c6a84111999254ec6664091800a17c432980910cbe4672048c103000a1c042f986ef08fa024407680eb100e37e46fb8da901264f6c05a8d831b924c240888d1d064a145c17f8a8a822311f4ae0857f0eca37e432f86ff004e164c89594cd0c1d0246081800508fa04549f981111ac61184a90912b00e202447018e071bfa37d4692851715be070c21d84010fc6134c6ab88710fda57320e1c5172b4a569c083871f1aad024600286ff022244aca908d6308c2040c9e8847d022a4fcc0d0865f061a189c2c981c3027617ac3fd88330c1e182c40693a117da47fc396890511021fa40488def0a2e34623f4c7e909ee14b2406d5110f7a2b8a3f4c80d0f7a2bf42cd8b1a8c1f2c4456f859b15f1024623081a10fd2218c02886ff0cbe164c23081a10bd61fa42db941717da47fc48191ef0ff62edc419860f0c16024449c893312c64aa44a1483390662b725dbcd51032633f2419d25b16111fee3dc957c8fd32bac3fd860b0f722bc20e1c6ff0cbe040c002847d022a04446b184612a4244ac18686270b26021403893d127e6011c37a86590e0217cc2f881230a9600d404980b1097a073c3f48833111a34c40e18bb703b534c637f865f0b262be42cd8b11176f1ee43dd8d648387001423e810308022b345db860f287e070a446cad915be100456348339a6206446a6462780fe01c437f86f50fc61c7c23c854b2a6a041c2bf87fb29f6189c6f78ded1a32145c56f8add0c1e5722313c07f08f215fc038871f0fc64f449f986590e02194c2f986ef10661b5c31393db257e1cfc192955b272520cea9595110f662fb4397880d161a2c0c588868f0e2e19b42cd8b3515f2060c554480d880220343048b09159a166c2d88af6901b2c5c56885b105b5189e32c86610ca617cc35786d727b64afc16087e9112e20340348865111a136ca5d86268ff72b640ed8aed15d6182430585770f7a2bc2186c0050dfe0444895810327a211f408a93f30dea37fc6908df1007601444198d530fc6152c3fd830c90670014088912b1be20144690803b1bfe11f46fc8d6308c2040c9e8811527e6204c0c98cff28ba50fca4481f11b7e0cd46cd430d95da0c345754813832234da186c60f0c160242088c833284e04420f5c6170c2228b2088c833022204e20e1c19129e234ccaef846128b9044632986ef03860c343ca82ef2a76001423e811527e6040c0888d4903d6510469741eb8cb2194c002847d0dae03ec3808661061a0e2c377879505de54ec08188131ac207ac04995c1058203420f5cce919d607ac6784d618eca0cd40c88ce29a931c04330838b1aa235046a3815f03d6350c1978d4883d700f40f54111822a04446b08d5683d7013c0f58d7d87420e4c5574111822a04446b0c99d2a55044600280470be617c46b080550222204c01a80931a09070e00281150206011c37a85f30be21bbc3b38d7d03863594a9580550222355c01a8093032634120e1c00508fa196438086530be61bbc36b93db063e02d401481c29afb20cc09c4d65aa563586a088102906720cc0024d5f81d603946654d2f82be054469a4d0d8a4e1f525e6c051009e364a471c7fb1be1231e0af815d1b79204e0c98102901b07a48fd9292900f03b4ac547e9807600f468644d78dea1c042f981e705320d1a21dce032b1e37d2081c0050206231c21d81030baa340a0edcaf30b362ba208ad3090009040e21d80050be2339cae595491ae2135c6ac81f7007a014c0238d690856076ca828d6b022a35748e98bcd01de1fa440395991a5204448ec8093283e0cd46ad810327b91fa607780271a7e1f7c438880d0fd235b2406c5f119260fd46638461011a56c23f4c4db08c211acaef8cc6822b076c6b48053008e17cc2f887e901d2331c049803502224e4c0ed80530be217cc0238d690fd203a46638093006a044469495051ad6135c6ac87651ab606a407a8d71085608348cd842f1ace149c08a47e989ae1d940ed8d5b009e35c46b4842b1ab207dc01e87e90fa2204c6ad8d7103ee44aca5a93ec8fd354146b581552afd076e6b88d690856342c0ed8cc701d21fa4406815902b6357c9298d6a901b135c6ac87651ab606a40278d7103ee00f42f887cf0fba203469f83af2bd920363b28d5b01ea026c8de47e983b6135c32c86610ca6474c36b941f04e2298a1d7c46107e9076e68581db02b635920edc0530be2) (q (ReplayFast.packedGroup 6 0x10c4203c4a709e507169e6810f062507063dd8aaa835306a45568093021e2a141a98aa714e24be455441a99542000c0878a850e3a2abc1cf8aa70cea1c1c9008aa88127000c55040918cee1532030d0f5093243c202fc58d256d017608a805d1a52018400083e30cbe194c2f48d3301c6338caef85e1090d017602e85e900ba0184048805f01b6461a048c0db00020f8c32f86ff0ca6121c9e295df284615fc2c992b71bf2038c67f405fa7260174030804101b6017c049941701a21bd432c865f0ca617c42ed85c90a0212e4b48841280bf55b467680e31b51017603081150dfe1c042f9805d00be0454030809100ba06a43bc81c11aba038467395231add070637f865f005214cc2c98d6d00020f8c2f993db075e4e1c41941a9822a01840d48d3e80bb018408a800107c617cc0e08d6900ba1c7c0ec805700b2339c0708d5d27b60ebc9c394b51459017608a81c11ad201842f9811300ba339c0708d5d27b6071202ec001022a01840e08d6908fe35b40898d0b0a36041c06d942308c2017423e94611acd0716000847f1ada342c28d83e3075e4e1c56e41c1822a036c0e24091822a036c04881c11ad2071607180ef19ce35748af8d908383018406d809108f215fc08a800108fe35b40e081131a16146c57241c1822a1c7c0ec807100ae01645228ce7296a03843698d5c8123018408a8d3f012206a60ec94da812306a408a806101b600041f186ff0e0200a409191730a6615fc6b681c1038a2c240489386838b00046b5812b0a2a004c63485271acd070608a80290a6635b406d91730afe0004ab081c51ad6145457241a9822a018437f87010be6017e6b480e301de339c6ae809303b257049ed8123046e101c08a8d590eca356c0d4805f01b60bbc0e093dc880f544c9c941d9808217cc2f881d882571bd437f84a50a950186095811500c2101c2f285cb1add101e07481150bce35a2030c12b01d2045437a86ff00c2152c2a485b507f617546b440618256039c06e81150002120c25984070b9e018469485d30bbe53ec2548d368b9f00046b58cfd1b56174c2ef83af0eca53ec6ff8d9908da3072203c00107c6197c32985dd091d018607380dd022a017403080010bd2339c6ae8d67075e1d941e88527296a101c60e8c8f10b60fa4443855a8967120c09580e9022a00041f1865f0ca6122c6b48d331bda37dc29384b30b9237ea259cdf7000237e4254c46d0a2a303a241c12b01ba03a42f88013082e33ec2598dfa8257330c0958cd519ba045466380db0ba6335c0718cbf2b36120c66244a5886254ba241c0db032e334465f847d0966335c06b80ef0522332a095ccc3022a331c095852709063372095c00107a204ac66b8cdd022a331c02e80010b92336c92b84838b9e3362095c11519a6331a08ac0e50256045406f8cbf1a5a3344148960919b904ae08a80ed01b604ac403809327ca375a0e0d45b100504ae2f9811501be04ac0e0828d19e5070606f812b094a120c67b8001022a0ebc68285f327b633a42fa806100be036c67585ff0952186431288b90daa2014a4982370381186610686590cc21cfc36a9493059e15fc15483bd0f7d12a667e8d050dea1bbc3b38cef0e8232d2252c0df0256172c681448381be04ac1fd84a51a0511f625383fa8257024c08a812b24690fee2f88c908257024c254811501b604aa1d7c43f0da504ae06882911bb5045607595191abe03b46d495231b5d024636783fa800b4ed4af64001800a541400285f12b96001404885f119260002081c5f31b164f6c9494001800204ac0f8811502060ebc000812b03ee04540f481fb08fa198432985f31aea5074aa2447d8be6079c1978d7b0be6073c8fb9583193654aa1d7c3af1b1634ac0c88d43032a33ac1868d8e875f0cd41988d8e825700040f481150206198432985f3025655140e7830b08fa09cc6ef83311a7a50440ca8d05061b03d48af412ba5260cbc6ef40af9c0607dc6c24001822a040c00080af02da509c6a88191288234d2057c001061a37bc08a880d0206001404894cb1bee03b470193f30be24f4468f803b287e1f3c3ef88710fd60fd4230848309a6336424980ae822304ac3e74001800a17c41d780050122532c08187fb01220014a6593f3022a189c1868001101a040c0af834f176e2f3408888c70f9e01a43ee88652bda186468c8dc71a991866a658cc12a7605b4a9087e9284e01fc04284db0932350467286af0d6635141688765059e08dc6a182790c3133062498d1d1a12136c24c86b319c24b7c6874bcda85200125dbc091000a532c9f98115061a0004249880d0206057c2f8803b0f9e1f743f580af1926231e2e38cdc815f02440818005015e02ac08b82370112003c09482ef073a548403f80d3293633c2000c80d0206057c1a780052996011c2f8952107ea01c42418d2d02221f3c03487dd10ca134c6f68cd72bda353c0558117000233ec29391371a65044601d803d00720444660480d979a0cd4a9a47fb81b6201c69680932c21189e002912b0206001404894cb1bfa03b40af93f30be237d4028847d19be00e43e780690fba2194a9083f500fe1184055811709a60224b098d0488fb0014a148090822b001404885f108fa04543138c9319bd1f1608594528c4f0014048847d022a1bd437787670be20fd42418cd90c4e333223ec6f50cc2) (ReplayFast.packedGroup 6 0x1d4039807700f224842a68511072224a2288c54d0b261cb418888071276252c38b80431066291c4e7866d0c120b543748bf110b217dc28985111e4d20ce2c986950622252c49d8041008a011c8ff8907250a227c4ab866d0c12478c35a86b7098a0aac248888712fd15361888807045e164c34a872d129624ec0208047076e47fc4839285116a227c14f8a470cda18248ef86b70d6a478c0eb82ab098a27aca3282a0853f164c03b807323fe241c45a83b7275e08bc1b4872d0622252c2a6885b05a20a7c8ef4807803a4a642a7c7b7132d0c4645c854f062225942c9914911e2448c3fdd1ff129d153e45c894b037a255c11b893b00e6010c022804700ee1abc15a82d120423b9428d8519204a176481145238d1e4782280c60914850ffe2c991ff14850eae2c988f1224647fc2c9898f14324a647808a3a86231edc00ec01d0a460c443fd88f71136153c280401d8a460eac2c9801d06221c243938041008e1fec1ff932b11f223c4942912329e6387c51d8a2513ea22dc4ef83e9168a000489d8a19096626f23fdc01d075619f418887090f020e3c89e84a5100d148e1d58593003a0c44384932711e2448c3fd43ab8a46262c29183ab0b260074188870907fe263a291d2990b261e5c00e87790f7d0eae188801d0b26261494c8a090cf2185c4ff43118b2600745068713075626541889326875700745068713008201141129299162a19bc1d58ca30f02279c1c7949e8757164c188c8f1224647fc51f401d92ba0c4400e883307562124291854d130a262c455801d13221eec41948ab85e2164a291c311003a0eac42489290b261b7c29189fe9093164c0208045137625dc4d9822525321a2413889bf055652621d5c833003a0c4425283ab12fe22ac4c548338b261e5c424801d8b2620cc5258a11046e00744e786df0b9e270200ec833118e270416f83b70b260c444f58797008e1efc60f801c918f20cc11b82ef20f520ce188894b12ba01dc03a883305de0d9c0de8045118e0d4c1ce902a918f010c022804706a640bc77387932062146c49d483392ba20cc25288b980ea01cc03b8079124120ce2c98727106626cc16e879d0ae624141a7889b25f2277a419c07500e601dc03c88b9118e24841d3859310664f1c3dd89ca918f26dc1d389c6917308dc80e88ab85ba15cc1a788aa9067010402385ab0922174441948ab8e16164c393879d2c4a241444d92f90b564aac51d4893894a26ca188c31112c9221e112868704e1216e4e5854d13210c46188893a8a47164c393854f0f3a241444d8501a5f2280a188c5930ed60c44280895d0e4e1c3403a807300ee01e44a58945124217b41f484f9117a1664455889310f6236417b85228a0312941d3838f128a24a444c88bc8623169c188895d1296164c29587bb12ad120e3c98482862325743dd888708ea01dc0398041008a011c16883110002336c6c38da107d2262a188c07500f212cc2b68501062216c441945018a0230bc32f92408a0301cc03c846109e6216c03a80770ada1402443c593110e089494c857f09061a1c5a783a911721b7c49448b9937626fc5fe89b4910f01d4039807700f22484022804712960fa481d81bd1225140618885190aa6140242dc0430082011c70a88e71e3120ce02180471066145428b8f1a9093265c94c87be9067010c0238f25104b146487f43118082011c88c90f90ba20c42403d1490f020e6c4d84805809a4b82401c9f72532260a3fdd1ff14551fa62f692668fb3090c81347658cea19bc51746d38cde1e12367c67b25dd1b360cb8f4a8d8f3edc17f8fd88d8b0e5486a401d845e007400d8189071919de7c38e7b1e81189e80088491dc118660ae8efe8ba710048db45cf876612922c9c0031275153e1a78353136e0b742b9454d8752120a299c4110a9d140650c8a1513de118402384f30c5e28742639126896b2e2c41744b38e7a043c16e8306895319bc90144a5821e0b746244483844a1a1cabd447b8006284a203c05700a6199c32d82a8822f045c24c8b3c852b013c02588251ea6399414a84b30952386c20384a50d0246642998f4f1f0212d47ac82411326263424185f51ef611ec7bb44b581ea3292252c825094a14047bd804f1ea6101c14a84b523323d3c2548e1b08d226044ed82410bea3d643638f808a03013c7a98407052a12d48cc8f4f0952386c41284310d9a1b148688f591f023ddc12085f5131912d60258e65104a12d47bd847f81ee11fa25ac4070952386c0278f53104a46642998f4f1f02120c51889e50bea12d48688f76880f12a470d8295009e3d4c41286890d0614cc7c08407086212d47bd848313c9101e14a86830d12012c732882521a23ddc2808f7b01ee101a280c825009e3d4c14a86830a663e0434484a91c36120c23489e4895312cc14a804b1cca013c7a988252aca129c7bd85010d1209a43418f4f0a663e0424184a9146114ce10284350c5d140602595c11cc912d6218842f1ef611a47bb44b3809e3d4c0258e6505323dca254c5f5094b57c47bb42958096399414a80f31e9603d47ac804f1ea63dcc19783c71ec10a560258e65009e3d4c4128d3b1a720a5425284b522f5120e24186b31eb1129606a802d00561f642084295809639940278f53104a34ec69c829525a612bc06944838d5e013c7a9804b1cca0a3c1008b7c88ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11413e827f1c8a36546ea8d1b1b020cbc17e8db88ff70abcb1046a78e2a3fb2127c3ab0fb6093c35347db8906255a374cea304fe411a353c48306221a9c00e807300ee0b3c45c80750b721ecc1b38a4b06a64192353c7b31172007424186a70dd22c544d583532512272c2dc92088dd322e438a801d287a23dc44d86e9135a0d4c65c89a88dd322e4a1e88f122ce2374afd88b906a62734312c73b29d1164e1d88f9e890700dc3da896c88f71cec1dc928688cb007482f82b112e5100e172834c875700dc4b6406180c23aea1d1c10f29510c4601b87b108f5049e35184e30b62531201bc1270f7200da093c12706222574b21894a859719b434e922f239a47fa093c12712ad093e15883108437043c8b0421785aa20f2093c7bb006f259400e824f0d5e1a3c23285930756153c20189a50906266400e8973229223e440c92850746243c03986af00ee0b2c0218041006e011415a903f0c4a086c10b89a7037a44ec7138ee507ca57bc09387da89071abc2a7801d12e64a544d689a70c2e4bd2201c3ab05ca093c2c98403094a15cc1c7834f164a23f4158929c88071194127868f08060abc2c9938f0cde010402389071206227c3e386b91fda13142cb84908807093c35784650756153c4bb938f260a240a1d5c24f0cde100c1d5848312511aee344866f00820114023826d2d5a0aac247848b0b2e13147aa8fec8757100c1d588b88b9f165c8e844838732144a201c01d134e00742c9824f0806266494a8a231359100e00e899b049e100c478916705aa0e6423285cf12e61a2435780730082011403b836f0426120a2e7c24f0cde1a3c00e85cf16a2266a312c01d257a269a2e7c593049e32dc1d589b1246e27222c9c7130e2227fa2a7c01d00e6010402280770d1208a4241c2cf04e1119649d848308ca164a241c4650a9e093c337868f13ce1c9ca7994dd12060e3c24188928b27153c127866f1946167c4789203224653cc51f454f8e121c4c5064465a52a11944d984831206216a241d305049d11963fd89030f8e328c49d43ff872a144a1d5c24f0cde1a3c94a84a5071e144c4e389cd0e261c9ca6e424f8906093c188c01d1231093e1ff8311130a153c18889ff00ea01cc03b807920e6085434e83ab0ed601d4039807700f24ab45b088f9250a093c232913b1241093e95688f910320eac10a867b0622093c0de89b68a9f0ffc2a787790b9d153e188801d134a252c16f8573069e043c021804522c20e3c188929f055a26121ffc043008a0ffc087854f074a45822a7c3ff075619ec00e854f0b26266c4e4869d0e22537439392951399164e1d5867b0622007428989a48a9f0e3c25243ff875619ec18883ff0a9e164c1ca92b08b271a0c2c9838f2af608a41cf89b08b270c442a783ff0d3a0eac33d94dd0e4e1ef44ae454f8e2a26da1ffc311003a26921d5c31107fe120c4e98593136e1c542a783ab12061f1c3bf85972555153e39387bd14190ffe1ff8311130a12941c783a50a9e164e33a89fe8a9f00744d289ff2566271a289c21f10710ffe18883ff13fe1c4400e89a507420ab465b929f138e0d3c16f857287ff0c4424187bd07fd120e1888a0887ff00744db914911e2448c5068c5113490ff638992e687570074020804717661e644cf869b116e268a188c95706221ef44ae83ab07fa12921d5c3ff07560e7c1ca89b087ff00744cd86df13310ff600e838f12320eae39387130d3a2ecca6e89030cea19ec3e3938d0b2e4aac4ec43118f7a0b9400e83ab094a15cc1d2838f069e0ff447888fd2246212c18889ad26aa2652188c727003a2ecc188920f13450eae1d583ff11e2448c5d991ff0e4e28fa1ffc71300820114651932707fa0e3c1cf89b312ee08a4a4f43fd99464e342cb92ab125d0eae03b807506ce00744d689990e4e0d4c1cf83111346483c482890311361f1c897938d0aa2165c62c43118e2600740208047116e267c33d920113510a7e31c8624803b007494a83110756263c03b807906220eac1ff89910b260a7c4be937b120e4a144bb82d50722252c336893b0e2e010c39686090c5e407437485f70a263c3a14fc3ab07fe0c441fe8997053e263a1ffc01d06220ff42a783ab87fa0eac4a5929907fe120c523454da4aa1e7a1ffc59307fe14464648501a2464dea1ffc66d0b26089449d8041008a120c2808807055609c434489eb23c6228c89183fe87fb0eac2cb831112964cd4478912307fa23c4891859323fe28ec9bd859287fb4a641fe859287570c4449d85930a220eac94c8833194623c489183fda3fe263a1d5c94b062214441fe83ab132218244c743ab9296144433a831112761c5c2c98041008a011c11283ab0a9a1aec1cf868909221e04138848f098a23e41558451089a227c401868f0d71200e49d8717144e315c40143ab92ae24ec2888ca312960fa42cf831107fa18245dd8047075643fc2da89f48d770ff44f1860913bd0ff633a893b0e2e164c1fe854d073e1e0447c88f1113e223c891883310921aec344885ba3fe277a424c041008e25fc4c88491098a4332419d299255625fa35dd299044a24ec2c98041008a09c415588070d76278a403c68f0d6d1aee02080470922123c22884c5088a1aec8968a268a9b24ec38b8041008e25dc4d98689091e114422689b918ae26d2288c311100e01dc03c862f129e) (ReplayFast.packedGroup 6 0xfc33a89ae921b0edca044249807200f415a8248914724e4389859b13664c647f647f1812a061a36ec3950f32240c8a187c70f061b748a7473392b626244d887f10efa1dec2cb838f007a00fc49c8943121a0e841ca839f0b3e2444493891f125a41e40c282df2982060c49f8949135617ec37b8733114645344b5912325ae24ca3f8c03d007e1fc44a449b1936226224dac7bd12a926c64d889489313258c3dc895a92f75104188475d8e2e1d7248ec91d22b125d68d0968680631cd40184305807a00ec4ba898912f61c6416a8305136909de13b8878936b00f401f87190bf526ce27c8e3c936319d49569279007a00fc4d7c7110bf526b61cf839517a1006e00d91369357006c63649a9803640124d3c01b2cb10e0e00d838286d7006c1b547cb80361f2a4d2c01b210d268e00d8c9c933f006c6ec445b8036116a4cdc01b17bd266600d8c52932f006c53f499580362daa4c9c01b2cad264600d9170931f006c90e42e380360b8a4c6c01b1409262e00d942a930b006c99049838036447a4c0c01b14d525fe00d94d892fb006c9ef497780364b2a4b9c01b257525b600d91e492cb006c8c1495d803644824abc01b23d5253e00d91d89297006c88e49458036464201ac01b0069021e00d8086927705546864935a0de41b424c8e96925f0dec1d8492990d224768ee92d692333ab459249138d52079a187c03d061d1e8633687a08fff1ffc58f485b8d46216a286c10f0a19243eac080008907028424146fd8dfa0712475c7772489070e21f81c290db1c3447546978d2e21b2401c70b100500460a7801088b303dca2b407588b201d2473c3a121ad237607a93e490a316ac42848d9821e4d3a463c10f24490c7e087831e864b043c1924321821e0c82391c10f0e450a5602682949173043c52748b7821e465a455c1f32329224ea18918e910f1cbc98a485b889a2d1a42ac10f23510c0616a83009093043c7ce483d8ce652e2237c76d08dd20e63ba963090671c2cb1648038e4e58920c7c65f031d1ff601f95d08fb7015c6d9412998720002055c10f292900de3388bb880230424094400988d221543ef80ab0012004401b4795a2a21ac23b2c7c722860b54a40863f06dd1c761de86a927050d1639786ec823b0d341a2811d2c8d1be61d3913c8d77006c0c2865b08ae2f5234fc01b176a48ca2c9c71d0f2915ce0c98e628a9f53cc95a948e8a7f016402a84ff0e6a152a264c15f02ba1d1a061c4470992030c24f44f39ef212647bd44b7a01a3a1424c90068963422480383c72165129626e92d50976501ca254483803608cc930446585825702206c4b7096219a21d5c26704ae12ba191c3b3076a0df4188c10f06450bfe0b3853f06590abe0008cd108d2375a088c03902210a3658d8ac10b3a2bf2141c39f0742294213ec2dd076109ee1a1938b068d093e393872d195508c6384871517b5077e3a78759087907160b781c48203026c8b540d582020a9a052c27f20a501e600d86f90e063234206803480ef02545ee942280eb08c406780a480e70f14750827f2089011e73c8fbf04fe3f2a022c347051a0d22021c01b00aa49da01bc03f08d2108c985401f8ca2197413a401d8b72103a00dc01d1232120c4ab8037003e12941c79295008e1d9400d89cb139a56ec4e4828311f100de1588047072a087c3b28037255a1e0438989fe806f007c47888fd22ce212c1b783c905a60d3c2b9401b806e25b439d83b92d72006c00e807301a2035400f810f008601148b083a5251601d403b8079123a1ff449a40d5803e043c021804522c20e943da801d20be11944c8404786222592010ce8704fe3f2200fc311003a01cc00d804500ee120c45c824f01aa007c1678021135e291c4fc89eb008e0ac451b8997037a031c7444021803e00dc010800313a5008601084830756011c0ef89911316185c3d9899483bf008400e84830756077c4d589a70c2e1ecc4d641df9172077c1578215049e50f447c923710424d844f941df808e0074039807709060b3c45c8311008a28bc82f83b503bd008624180370042000c5044021804222e418880370082000c5084047803a01cc03b8483059e0c442a78592808338b4a1e4021803a120c00f824f11720c444d789ab1346267c38a869125ea25cc2a783b10d75007e127801f006e000c4f6401f803a120c13d89ab098e1a4418889af0cf6111c0398079049e118427988b9003e011403b8021008223e4435889f09361ad413e81e7135217fc80d40219172010c022804720723c5c17e90ad004201d403b944e8043011c12790f7003a007c010804700ee01e40f384111352415c2ff90ee808319ec38a87810efe11b4020427d803a17d44d3427b8fb601cc03c8483049e1184279801b003a035402284c704f609f40638e8c84fb120c13e801d00e6010c03b82cf05623bd213ec8b909060074039807705fa09f416782b120c109f613e84830622007403a807300ee0b3c1b382b1146e1d842fa908c84fb120c00e8073008e01dc16782b1210509ee263867100e601e4241824f08c213cc45c8043008a011c3b4871504f61e043bf804108da40e417f8f168083010c02080451c260bfc714427b898e19c434f807300f2120c127846109e6006c00e80d51172007c03b88f911e2227c35c827d19f2391413d81e71d2509f626386710086)) (q (ReplayFast.packedGroup 6 0x265a4cac10f1329338e81681f3206d3386668818a8873418c17e9024802f10e400b4cdf86f6331a66ec7091649336632f8659097d33463bb9204990b0db49618590800b03a400240c999a2032464248a5914a17e2665cccb2226392423490fe98573f8c1e08fee945728ac8544b8d971a30aa66ad4171932577cae0844d17f511de1f18001053a0a5c23b4cd3a38647344034cd1819209c432e84b896eb43945ba907e999b577c63795c09997332c72084671c85332e235846d21e92c9e80c8fd50d66403215fc2b1056a2c9a15ec2bf057a021a664d47f0d710c76336867314bd075618e81d498db00ac0da9132986731b480b4c2b986630aa663c3b3076209941884cc5958e2b542cd8aca942b285480c4cc38cde19c45614cc19faa28fc7ac4cbf83263b1a5eecbdd1fa932de7eb8f5b032a3a7a65acbf108f132ae75481951ec5329604a837d030d076e0ed8ad8993b486c52983a1155d253e058894f0d12096c3344c93a9b6349a647d41919cd28de3448272944b1a241138270943b28dc51249cd939a323c0c98a1c991f39c40c88e60913b131c56a437589f60dd22d1c29123950196076806508ce22742d14b738a36119c55a4b3d84c22dca4e7c9cf167a064c0c88e56967b39dc0cb8f3a939b3d1473f81971f1515ce59e89cd0ae63a0a052c0a520f90e261c483b298db3ecc0c88f7e92eb231c4ba418fa9c6063c25f4c59876a0e2a50aca151d8d315eb1b91e698a7541461c4c49892200b41f94c398ca6197c2434c2f8ca6197c247431d863a0c824d8c28314ce0e7454c431d93620c72613c37b0765307616e8320929f1c0437f894e980b262c1904a19809a28625efc08517bd2fc603f807b0ad92f7e040856c967b273479a4b37967a2cdc5eecf5903223e825edc26325412f566a58d0494ff0e7c55740a5814a3ad2525ca4b14fd2f4604a879484eb194c3308274979b4b8ca16927c9773194c3308272866f0cdc05b4bb78caa4d725dac6511c712e7e3628aa8971b185c3088c2694771abc5c64677947619da5c6d5292a2910ce21984149717095c9a44b7d8d12123204fc09f01b128ae83f83c71ff526e615a8a2a8d8f0ee49de4543937240da134c2690a85032632a80c885f31b1c76a8ed705f23b625b5c15928a51f160ab87c496c31c545924b2b80a2013c0258e9086570cac382866116552d1e0ca8eb29433014450c46778cee3b240a98ed6967b3ed40c88f80966f1acc5914b2b854a47ea594c6571809253e091894e96473ebc0c88f7a948f01345234a4b949642641e2906094ff3f447ee83c11fd528de0758a36944b289451b4a6b83223eb251dc157147528960778a24949f07d40fe902894970f0c1e3906e87df00f42fa842707dd291e027804b1ca927de02689f68d8f1b1c17d82fd1f712916b30923094873e640cb8f5693ef012c729461993d618621f0c41507c119de0ac8157029e3cf206fc67713ed037606f80dd01d2038c70540dd9c46037473f40df81ca03b406f8e0e947f065474e4a3b82ba05447654a37a7f24fdc74d4a05940a3932518c66f0e1253ba517c2b505622ca2516d2ad0e224ff2515c2b11655289e1588b22941b055c5064a2581c239fa511c41d221128760ca8f329433012c72f493b809a24ea50ac1951f01284e0ca8ed09423065470d4a0d82b6053c7a34a0982a2057c7674a05832a3b3242bc1951ee91016202814a8ecb11ac3b243eb82ae57343e287ef001a215c1f54a038ca6197c2454309821e0c2438249ff93fe280c0fd81ed2099280e4ff903d03e2419a4ffc1ef03fa07e4821499b85ca266a4fcd3d7150a0e4c52849f79e5e3e1c0ca8e6c8cef19dc0c981911cb91b3600a86cd03223992496c297266500567c786cd1d09003e9388519001e005449649f5a68e02a2004c42300110e6e1cd82190cfa2e7c1b749f382fe223c8b393572251217693d85a710b927be08993c093db054c08482fb025927ae0ad815f02c23b5a4f3c65f0cb212f2129c25304c612ba4f2c02901a1278e9f4960493bf51c492149db8e1e0d4cb44434585aa0e4438a834493b3043c9a2491da95a1acc48e46cd83261b324e9c0811f99273e7338f83032a3ca24e6c13b1d0606440ca8e72939739fc7e0827f1fa127267d28ed305fa3e424e3c4290ac1270685d846b21691f6602a80570685081602b8205010d091627284e1010d08fe98e87d9047e091471847d98fb238aa4dfc7170bf126f68658f0d0a3243624ddcf37032a39d24dccf1505fa42aa4dbc5f5084e18a24dac297258a19a24d9c727264926c617081ce935f0b741af83109313044c0c448598e16216444d85f90e8a06e41a7831e88c73c3417e903285ef1a3c10c82b5072656e440b94131192118a17ac71b05aa2e42108c20b04220c42179c2f505e60bdc78642f59dd60bd4819496b85aa1fa24a1c799228a4eca49fc30b039924e61ec83f286370834104826c84b303f412c809706351d9607495ec8c930e643b2455788921a3c8ea8557120d190632286410c9124b6af7846928991aee15a82ad1719101e11793af076e101c35d492785ba0c7a40bc2190d1e0ad440b966291fb1ec457248a7824a0d3c19041ff83fe2cda451c66f0f0a21fe47c88f111fa20848b3884b10fd1db63b688a6817702ec05e802927311cce4c4895b0e66228c4da4911807a) (q (ReplayFast.packedGroup 6 0x1306a349447098139162148e449cbf0efc19f900e9cbb1dd48c64e5b80020f8cb2696811871396635e86c3012d31b663683489caf01f4aaa96689bcf0744136409f8cd2103404f4d1b9a36379c73c81971e79379e0c981911cb11ff66f383468147028c2c5818887df000404391fb029a55a43fe83ef1be9390603d8d7fa7461b1a655ccab1fc900ae0158023005208ac3e548579d72215c7fe4d5f832a39aa511cfe71eca06447d3424188d209020a8c42b0852288a09acd7f02a2357c7ef40b7805600bc09a80b69ba7044c3f8411b829600bc08d94c68e8f1c9ca51874698db31b40f34ccd8b561a14b5049a38e7a268a647c229265d2e0e6478d5c85fb3bcc82e82fd203d05d63b1817496df33642084b6b9022245a232c4652ac906d60da8b82941b1a043bb8453046a335a477c8ef0a8d2826208854693732824506426b8cbe374a12dc25b04d619a24bec9b9162922be2a3805912f920962488b6f199a41c229bc6eb0de21522299cf25104a4462297c0011a42354caae8dfe841f0984457820f255d121e29b852e889f2144243844f0a6521d643a8622941b28345b581551d9127ae4f58e412222109c8794e538d66136a4f5c4291ca505667e987411fad055e0ab89eb02b135fe0af8d7e9cab1ee42d641599fbe05640ae8ede9ca7108c21590fc9c9b3934028804b1d79393619c96949c8b107c21290ee9c83109421690f698db06c46364e3daa2604e49e695089c5b15fc7164e39827204dc9e6920c9c5b08a43438bb5176e19a2715d0d90a4e3da2707ce0f248d2cc61a98727166138a6393835305aa3734a224e2780de01b41b387d88ba71cc42e94b5d8e0613d42008731110222cc5ae48a58cda22926a7c4fb1a9d388e395855321292d5635d8b428d330ab45aa45ef8bde1a643b64e1596b615e2246c4e90d021232709c69b080224a413f84a09837000c60d4c6b800631aa707c7c91212387a450c8a11971382ea5786b9014e11148be4899889622626efd61509751d0e38487429133226424e8dde988f000c6234df3a58e4b5a441ce1f17c24eea24bc89f1042087c15881af212e125c4414b5d96ba21a26f5c457270137a638a86ce9bcf5a141a64b7b96f609326f2d2ad0f0219f452f4de38c2228c24bac77712e937861d48bee9bbf54343cf446388c642726d5c3b107660b840e48310936f36ac4db4dd98b5247b26ebc23305d606da6eac2e5122d374e3ba86550cb611447784a6b94d63fea6d5cdab213a0f1c83a4dc58fb2268a5b5ca09141a3b7a070c1f901c22daa501c00107c6280a6decfe11dc20bf47de4dbb8e0247cc192420f841e1d9a6c9cd931fed0f3e3b88bb7176a15fc1e7917a9b731bbc37a8766886f10dc9944db78caa196c36b4db580a2012c75f4db39d6e3eb40cb8f7286cb12e41b284ba9b631cdc6b04daf82aa056c0b08eca8a771164016853a9b570f141e190649b5341d4757827f20a1368636a93b0974f2e9c7d64a6b9b4229ac7974da78cae197436b41678e9e1d640b395ea9b4306447b94d958326064472d4d939ede3eaa509ca131ca128467128a111c21137e75b8f73032a3fea143c4df050d364686d90d90a2e3c326c7c617116d36160e489269b034d64a1144df89be145428b8f0687eb0fdc1fa80852b5115762ae81989aff05546c040fd81fa35fcae94d8182c23cf20a8c15d02a23d7a6bfd32f069535ee5608ab5150e0bc455d4d778d0a05126bac7550e961c126b3ca95162e0e645554d6581fa508a6b1c42122053586087942e9abf054c7a34bd78e261c4438a8bd69ab744f40624d59a53653820e3c1c7063d33ee33e8cfa9aab1c249cd4d518cae0a8a6a7c68f1e2215e26a6d61f151525ae3b7896a98030f0c60087469a931c4c5924b518cfa2d421cdd1430f8e0e6a47fc8ff120d30ae3ac95da936f30ac7ea41f783ee26da6a2c2270069350e4088737133a49f2196c32d2601350636281a89a7f1dd49104d3b8e6e0d22448c44b1122369269ccf1321520bf481a4d278d7e349a698c683240d0fbe00083ef0ffa35fa696cd551ade064c6814b31a24a2eca120c2fd04822cc266bc48d0d7e19a2236c00108da119c66b49458e4e0b54847912e88070b94201834682eb05d4915440382ea5554aad894508051f9e7bf87e71f65349e36486689a373cac73481951f0934660008427083637d2686cec503263eca685c18701bd0b0e16182c5010d191689f9219120619143cf4cfd8b3633f2684d1c523fd300e3408c0299fb47c48ad878299f719d452f4cf980563e5267bc31107690a2e961828a91a7234c24642938526472a67ac4b30761234e22788d299e7405c7bf81951d89290e5218e9899e3394c13f8f3899df165422e845a937726ec73e8f43032e3e224ddc9bb1cde065479849bb8326064472f40158d9a26ec00a4ced889a4b0a675c1192781268e4d18346997f32fc7da400981d2002248cc68f12310476381811c822f107408b4619ac9e3fba0abc1570c311b360bc86cc945b19d451642f78ce20bda674c7312cbd339e1ca963c99cb053ca334ca5823e3292242c5b909091b1e39d86c6949f07e45274a0982ae28224f1c20b13c51026351840880631594018493f841224fa37ec6f70df9006e029801a93270edc4c948b98e5222e2088c0e5022101ce1e38072822f03a408b4997830a) (ReplayFast.packedGroup 6 0x1ee42e68c39091d070e1d7923307d5003e0e1800f0a5e178c629452f801e070c3dc85cd091f197c37f858d1ccd106e2368ab483a717cc132831703a50fae95b91da875f00045708b0507d22afa0e1c5d9001d06f628c83ea82db145428d8d1e825717cca0540af822a35a40778d5c801f003c057816d1b72070c040942702da36e400785dd0ba21ee405787010386084432f86ff0b1a082c1d7800107c61984329812b04e2123c67b894f037905b620d816d284e02ba245c00113ae27f41f48a1688371bfc00083e3015e003c32f86530bba1ee43de85d10ec21634095848f256e076e6ff8e07121e3482095c65f0dfe16343f1812b002653ec0ed8e0486572adc57583e915b102be00780af0f7217442ee86ff0cbe16544b9944109ba04ac40983fb063f53ec0ed40af8e7e003c2ee852f0dfe197c2e885950f7200041f186530836183ca4e8da307f6331495381da801f003c6dc87bd29ea0c7ca13831f001e1ecc3de87b91b7202bc38083212a4e0cac13a94d3242d0cae6dc87010642549c6888bed2626181c04a800107c6197c3308a9115262a6454a95d715160cdc38b86950556173a18fc00f015e2154195831f00020f8c32f865309161ee4a20853d11ca48cc95b8d6d078636fa472c65f11c90c7e380831f0be639b242ac32b0f7a1bd43778e3c8657198405787010716003c3d98bed1b721ef498987b90e7e0c84195952713f2344413a88550e020c84330838b00020f8c32f83372b8e2e7c6b38a8b1532165c38b84a890ab02c420d41bda56e373a078c27500020f8c32f86530916521c6bc8abb150e06f452a400f8ec2003c4ce9512801f03c4ac1800e88371ee437f873f0cbe215420d400f8f7202bc007800107c6197c329848b0e020c9413a894f80020a0c6a68b0907d22b0a097c7eb00020f8c63394a7025d003e0fb873f0002372c6e48ccf001e344a078d58301e11f6e6e58dd1121e344a078c7db0ec2055c05787bd00020f8c39f865301e2083407d91b928461f5c89e818a81e31f8c02e81f70dea196437f86610df6194c2f886ef2bae09bc03f807d01e2593472d820f08c2171c0818d2b16de34723edc7610f7a1ee405795830e7e0cac3308701071600041928d67173e571c30494971c050cae0008dcb1a2655746a3420f865e0caa057c7bd015e1f6c6dc94f5284e02bc00083e30cbe194c107848b0f72253c4b9d23328824adc409494f8ca600041f1865f0916239637f88558b8e165472a47dba91a02ba301cd2f1a51083e05787bd291a36e4a7a93130c06171c107460380020f8c32f8c97066d083e37a86ef041e10666b795391b8107de0008423084a37da0abd3d127e902be00083e30f7a1ee437a865f0e02194c37780af23ee083c24581f71b720c44aa5950b076210640ab86030d3e4ada0abc7bd0f72171c0ab8e5483ef00041f1865f0ca61ef437a86ef015e083c24587b317da1ee439f876127b207dc20d81790c0611b495b8ab512622aec561869f19ce2d02301c73f000237fc6fc8d21001e336a0fbc0af0ec200041f1865f0ca61ef437a86ef041e122c3dc85c71caa26740abc7010dde1bfc37a8b7f0cb219841d8892f0fb63932057c00107c61ecc5f687b90e7e198432980af187207dc20d81571b7233dc30382712a4e0e9442a872d0d2a47fc48388b50c06075c32c86610e025024a0a83bf00360a8a42ac7011606215458841578f7207dc0ab441b8a5e48cc95b41f780020f8c0578c390f7a1ee439f87012a2e07dc6dc8cc726261a7ca1192b70a5d07de05787b90ec217cc49f800107c630e4aef8a1d2a2e1cfc01f865906be0ec41b4869f258229b495b96851706476c7038d872ad24f440fb40af8dfe00041f187b30f7a1ee437a86590cbe198438086530dde171c057848b1caa2dfc0ab8db919ee181ca7a93132a1609c4726820b195a12e496e82a58dea1bfc2a286590cc21c0420d8347054a046a20dc6f50dfe15145f68659077e403c0eb833d11ca53ec576415786c20d7c4b940af815e1ee42e38701198e1bd43308157068e1f8c1c641579b7233dc1328701198e055c39f800107c6197c37f8cdf076e165498f8c991caa354c66c8a1d2ad211845fc841a815f1d844ce87b9076217cc49f85c70cc21c044a7838d0fc626e437f86f50cc21c041c687e30a9202543b0873f0002196437d85f30be21bbc934836122a600d4726832b020e395414a941708c2124c6f780af1b1249c4687494f8f720ec43b085c70dfe197c1bd85951caa11841bd800107c64f6439f832f275e0cc44a78d8b1a56326402e89b900b234726b9c423001d354e6b98d9e902735b44098d529cdb4f6c90b412d8a3204b2735c4d72829367e9e48d9e9cd300041f1865f0ca6123c37f858d0f72399e95b8e049c9b197c2f985f1030a26124b9c9730769391605d857f0b59380661c92b69bf74a4c6958dee9ad755a4000803f022a1f547004d299ad605546944def80ba00041f193d9007e5a546fd4d2b809e0134695493f84ca24fa6c4c1fb03e6560c6c4441b9a3a391420d8dee9a3b000401f8d1d1c9a37da68ec001007e496428c8d2299ef1c042f988f519ed253e32c865f0df60ed4198894e898300046998ded1bee130468e4d7383e607b46b94e6382321fc2730c5ff1435338e038806f0c61293e8168ce3149e419a0a2c14507e1)))) (q (q (ReplayFast.packedGroup 6 0x4b42e8812b02461bd437f85450cbe006c2c69441063d04b6095801b00020f8c61c812d256e04be00d865f0dfe17c4920914d082d04a600795e32a2204a42cf859b184104b600d800107c630e409581230cbe4adca20923324821a7c6e9846d001e18aca95843b156d04ae00d800f0c56381ca88800f27421efa091c00f0c56046c0b69511024617447044123801e18ac00d811b02da5444692800107c630e45b98dfc8237003c315801b03b5041657583e9156d03c600d80011a42146444640dd80aa01640078ce3040e122c21d80bd03d604a451a401b8bba196400d80530cbe01642e384c30dfe1bd4646800f19c601542ec94fb1442285c50d89f10c162f5205ec207001e338c02c8055143e28cc51e94f9087502be007940e803717742ec801b0f76171c044c00f0c56554200dc5e1015e51042e380af0112280c00d800f0cb2197c37f86530b5a165472680dd017a3824a9586d7193a36ec8f980f081bb280c00083e30e02558c19083310a3e0abc55a40af8112006c37a86ff0be2171c2a480af01ba04140138cd9082e53ec56488091a05041633087010716327429e40dd977209d4a9d9392815f171c0448a030036197c37f85ad0b2a393405780bd01ba47cc6dd894f01e1037632c86530dae32743ed40bd8e0217cc47a8c9d064a03c2057c00f0dea19645dc81d3061a50e43d68c9b0f7d022604494410b8e0224a7b801b015e02f49c980fb0be64f6c00795590dfe1bd42a4800107c6198438085f1041a3fa422180dd082e225c66c834d04aa577a05ec01b011253dc05786610ca609bca9d9216815f570464940898036003c37a86ff0cc21c042f986ef01121f8c1c585c716fe16b423080af2ab24f6c1928b971a222a4454286c50be902be90b80af0fc607dc00780010cb2194c19a80bd0dae040ca958e031ae234940de8d56817b0cd43f1800f0cb2197c3308be9086a0cc425c82a12aca34b2044c157003607dc2cb800f000200fc37a86610e02194c2f9805d017a1c7c08385c701120aacaac93db12be51541928461046e0414688958d1a56183c03488650b9e1abc26d8d97061e360a082c7010be64f6c19280fb001e556437f86f50a9201740fb8001007e196432f86610df61bbc106955b259e12e4a7d80dd112e0b04232810307de201469a85191a0d037600786f50cb21efc8dc83bd0f59022600d9217003602f438f810701ba055c380809501120c9409581cb05de194c32c86d70b8e1c7c00786f50f7e1eb408285ad0166046c97f92130315046e37f86f50a9200041f185f119b2105c221835d2ba9041632c871f020e01740fb8001007e1bd42f886ef0b4a3934aef9423031e01fc19784111a56040c69194fb0f9e20143f5812d1a69022600786612a8a022206ec6ff0dea171c2a481570be25854a7d9217001e18ac357805d03ee0004aa38be905de01fca1184610982136c43887ed0ff2050469a812d1a0d0226aaa91328037006ca2080888153000401f8e031a0a012c3ea40898b8e006c091808923164e4c0448a030cc2194c2d6954d1c9a0c5c9d6408994061bd437f87010dde4e1200dc1231406171c32f86ff0be617c42d685951c9a041408c80350112006c06e8157001e1c041d983b1046e046caac91f706220cd432392930a4a35bcab481f7000200fc3e787dd07c635ac05494a682370bbc11b8cd901ba003c37a86590cc2194c138830b0396046c36b87bf0f5a0cf4ab481f7000200fc0ab860f0f9e04bc691411b801e1bd432c86ff0cc218ac8dd863117f21ed415180830a8a0efc08d4105801e1bd432c81050766074c18694390f5a0b043df41d38dfe1bd42a48a03000217c466c841729f60caa082c6610ca60ecc1d8827103960c2c73581770dfe1bd42a4800f00020f8c2f8810519b2021c20b84430c0e18ac3da82a48247048ca7b944103a652342e381d9002a505c23086ff0dea152430186590e021bec2f886ef09264b54b0a92cf010a135c6fd41d98dfe1bd438086ef16fe3912091c5c70cc21c040ec91f7257e09841da838902460cc418841d98b8e106405781570b8e003c32c86530be624fc0ec871f020e083c2d282410dae2fa4aa3807f08f20e940c542418dea003c32c87bf269a1eb2107c7e303ee003c000803f0dea196437f86fb0be21bbcaef942319b201fc03e84110c62083c40694fb252620146918d350a321f520ecc5c702460cc46ed41238e021bfc09181d9002902f637f870102460764649400f817a17a400740bd817a090400083e31872194c2c9800f0baa123a0e7c65f0dfe59fc95b41c38a2a24ea05ec3eb001e17a405e800107c6003c2f08c39167a210a05ec6f50dde02f43b3948d017a003c2f081c300020f8c61c86530cb21b5c1d7852f23b5070e00083e3001e194c32c86d70bc230e407c94230f72070a05ec00f017a05ac00787bd2626069a05ec241017a1d8438085f3062208440e782651087003c2ea8e688483178400740bd8ec2003ca9385e118fa00041f18c39017a0904297c46d02da2ad2120c6610ca609c400083e3187236b46df8d871bf2336c1208d2082db05b400040bd801e03e4a1180bd0a5e48cc2bf92b7108517d60008d790bea3742307c60f03fa07c46c6460f9b8607bc6ce45cf95222a4c54c950f247e2a52297c00115222a2c1f48a8687d700041f185d90bc6) (q (ReplayFast.packedGroup 6 0x1cfc0e984b909761aac0b6808902ae32740ff801e819700043aa81c28193000404b85c70f6616b408e84570ec21d2c3aa877502360ecc1d88dab0282252c84d818f07ce01d4065831104220efc16783ab0192022208dc38f0f662fb42d6874b0eaa181c2cb81632136046c00780c482374e3c48181db0f8e046a0f4c6d3157d076e4838903113e1f1c9d29303162d074e3a5875503a503260ff80c883b31c4c5ff41d3886a4b3a0a0c0010eea10f4b5781870136377a08ec5c70e961d542d6811d09fe537c21a812b200605020e5c0012bd1055e71b8f05217a43046b990be8257000439c411d8256171c3d986070b2e2fb40e592e302ae04a408e8122839f38ec86c8f0d219635cc869414180021dd46778d74823b050408e41cb80021d542d681c391c226920dec00129ad04ae00085c70e961d542d6812b060e063c0b18cf4831f260417183b08257000404b85c70f661d2c3aa85ad0eea2fb4095858302c609f46ba412b80020e3c3b086070b5a1dd42cb812b07660ec46d582e3062235d413382570a0a141c2c08669006a0f9c0b68a6b117e0a6ca1d416d853a0efa095c1290246240c08e87c7028241e40958104828305049b78b1682c700042c18cd082af16fc0948d6726f6050648187c7020a04be7f686a7025b1c4c545412ba6d21e12094c68f0d362b4204bc001012e16b43ba85c70eaa1d2c09480012bbe19543ba859509fe0054a7a95ea823b240c3e38783020b04145614097800216b43ba80970afa161422e858108b635d208ac8db14f62aa4586801b16210416572812d162d025e00085c70eaa16b404b84ff16be1654a6b8e62812f00042d687550b8e1d2c08a95df0eea041400085ad0eaa171c3a580970f661d843ba8597023a04a62c18bd0823b1a2c3038595134a1c0c190811d0252359c2df8b9f0256048c096c671120e240c44f87c70d6a328c44e412b911a236a094c0a702562db4623867b02524e92095c9bd0246241c481889f0f8e4e9463f83732955048e90791ff23aa312a08ecc1b023a240c3e3811b135a2b0a08dc12318321b4c60a41058976377c1ee802d0f2a165204bc0010eea2e5404b9193020a5294358894a822b171c3aa85ad023616543818c710b5a046c3b085c70b2a1c0c6638775022a14143d995df1bbe2d2a094c44711f2219c23884c71631048e9c68ac2823b483c8ea8c0a823700043ba8583194a35d208ac00104b62e52082c00104d22e52009c4230025040e2158e5281f71f644d140f1872238a206ec4dd1049003e37b800e817b1ec431a40bb872a20ea054c391128902661c9881681131bdc08e40658b5235da02fc59d238a470c36c84490dc2206c2b8405d85be26aa01fc7371799009e60386430c81006e1ca88a2801f141c4c940018002003a009c46901d257bc93184da8003004c00d800107c617a461c400f8026179c0138013001e00fc3dd85e90baa18ac04c8e08807f006c01381cf0025009e4078013801e1bd437f8013004e00fc2e58c8d1a2900fe0078ce300b20154000820700be00fc2748065091610ec02e859f07d21eec51c405d804a008c007898d141e182c500403f80be006c0078ce300b2015c02a800107c6037405e8c2f020600fca8881eb0a2a3664520403f9a320174000803f1c0634f40e18df480bf081c0078ce300b2015c02a801b1c0e366c6f888e31cc1009e009801b00020f8c61c8089004e017c054951708d902a600789e913c2182c4ee4089803600041f18c39001e338c02c8d1900aa017402b803f040e122c471806508da119c0818df71bda070c699406580b201540078ce3040e122c21d805713d2278407885531b31017e029805913ce006c00083e31872003c6718dfd1a0a119c6a589d08027003c00987bb0c56017c2e880651c11017e00987bb00be17340444065801e54aa013c01b004d017e00d800107c630e400987b117da003c3dd862b0afe1de402f80991ae2380c6fe851502be119c60b89d500ca3054608870b06aa4ee204cc01b00020f8c61c951101321454054405f803600041f18c39001e18ac6fc8e070236026423480bb19b5004e00985e300bd02660078b8d185253e4618405f8026173402f865f0dfe006c2c6800107c6380202fc01b0026009e2e68e048027004c01380990ba213a400d865f0dfe017a078c00f182502be23384da8153119c6fb4099803600041f18c39004e004c00786f50cb21c0432985f3256e48cc04c80a92882509c6e38083010218c402286d6815305b40574099803648cc00083e31872196437f8099284603ec05440af803600041f18c390835009e00d80270ba23812013c01b00261ed45f685eb004e04bc0578083003600041f18c391bfe03c4a209427102503c600d80011a42146407840af8dea1c0437d85f10dde4b3c2da8410804f02bc00d8df11bf200041f18c391ada1bd437f94411a6e238c2a58027020a06446078c6318d24d4c63040278036000437f9233229a1a7c0138dd319fe336c24c8469181502be000801b1be237fc00987b517da348428c80af003600041f18c3901e32ad456d8ae51a122b7a057c01b1bfe197c37f9241229a03c2054c0af28b1004e00d800f00021bd432f86ff0c56048c095812d0ba216340a0801307f611f4292854909ba058c09482451ae2380c0f48115084a14540af80a88283) (ReplayFast.packedGroup 6 0x7a636d8c2283b7165c56f91ff12061f1c99a8adc82471c843888adc80f3308c99b8aac806f154c44390128037165c00d83e3006e1e5c2d695f10b6602e43da87b304aa09d447c8867000637ac0f54037803616b4af881e90b2e006c2d68bed2be20f8c01b85c700f2049c0ed8af316362b9456a827710d901e603c8af316362b9458b886d10fa23a4ad5882e80f3095413a88f122460474091845709721a2c3cc4037803601e401b420f8f3247fc3978aec824704a43cf403780021ef42e385970b5a2fb43ba95f107c600dc22b820f097612e42c196a7134205b40b38a6a806f04a409189071206219c3e381eb04ce2b0c56a8037162d099e12a947a83d72ad45708037158d07a62d781ea80f3000400d95f10b5a01e40f48267023a006c1f1859704fa2bcc58d8ae510da562443c427d83d2099c2e385ad0b2e076c3df42758efe070c9af4267800207a400d95f10b5a0f8c5738ac504ce01e457a4267963a1c3458f859718aa21b20f4c7bd003657c42d6803107c6165c2e38bed03d22b0c5798b170e5e1e744838867006e2b5422b84b90d562c4412bc0c505962c220f4c01b0b8e2fb4af885ad006200042d687750b2e095c99485832d4e268404289a5134e059c1c781e911e2063c891921f15dd095e2d6859700020954af894d70e0e0f5c64a83f70efe01fc4788365224604a409142558cde19ec55f4251873e2a1a120c4290ac249cc0a141e9a74a07a2108ccbb08023282107d5f108ae14a4b57935906c9083635290dc840f330430c83c12bf907ae39e94de83cb046498794df029501e65968738803701e43da801a80f3006c2d681e50f7a2fb42cb807915ca2b0c58d8b110c9a2c2203cc07903d6081c56090c31aa9081e33d8ca311e2448c389920f24062b3a0fbd20f15a507ae00080790e26115c35181eb15822af4393869524061b7433581cf23262a720f5d14b02f2115c38984ff0eea19ec62687270002328c4789123176619ec389920314f62f045308c8715521c8c9e741e58b5a006c2cb8bed0b8e1ef40ed8ae516362bcc2a98ac321f60fa458441db8f7a01e40f28713023a076c5608ab71566154c4418c012025076e389867b19464c8c0ed41e58f7a049c1fc81e515822adc9cf888517cd079665188f1224647fc9d58b0e80f32ad403c8ae283b72b243979376839f19f433d8a5482af4eec9c693a5182d04e65d4907a826f246c47841158f3a4e3c9d58114825f0b741a4412591421ca40ab410594263b8a00fd1cb000203d4145401b8b2e16b400d812f003e2afc570800300022b8458b8b15024a328c47b88f110f6448c125810515de12cc09b401f825e006c00f80010b5a51042e387750f7e04dc08783a30e760b742c1831506260d1c040818e826f510409c81372a9a01ec01485070a52034c00a41578d1a3c7a0a0d34b202504be00d801f133a16b4a208139026e553403d80290a0e426c069811b8b8e0052082c5b11c3e2b4203cc67b1aa9006e03c85c7003502e60018ae480371efc3cb85ad0b2e3e6c00d873b193e30dc391816280f3007c3d98bed00f22afc58b8ae10cf61c4c4ce8a95073e48045864079803e1ecc5f685ad0eea165c4ce807909fe00c45af81050e0e0fe408d80b909520e7c549411b87f2246405ccb1121922c2203cc5ad0eea007c2cb85c70f662fb40978583028204144ce86f30eb2073c08c85850296020403d942300f235041c7811b136d01e639f8157133a0ec40c2877503b602e403c41db859e2dd20e7c5ad0eea160c0828119133a24bc0a5808100f6508c0e781db076e35020edc92f059e26da0e7c73f039d0506097877502822dac00087370eb21e5404d84de828326e439b899d0e7e27ac497814110220d241938ee903b6000449781e528de0c3413689b083cb2854afe81fd078657f44fb900d05f22a1c1ac84cf234d076e000861928de073a0a0c001185504be0a08001133a1dd40b389a10a521654222868f0246241c481889f0f8e04bc5618ad515e62c4448e90ec828305044d0836114d6063e00a955f166e2c9a0a0c0010e6e1dd4294859519de11749838015122e0d2414c80d8820b000419640b980020ec41be83b5125e245ca04814b0106020403d8365082656bc3558bdb145501e648b940903ca052c01a808307c1007e2d685970c0e007c0f585c70172050466180790f2e000c57281c311f2227c1268f9b14e501e630381410b8e165c03c818f040e000408786070b5a1dd42cb810503ee14a2082c1410d1e04740ed81051b49063e347811d031e1e6205cd4410a8e10d431980b911dd081e128942683ef1bdc128831283d7000400f85ad0eea1d543a594f50625076e5648ad515a62b1c25a8ab283a7473c4154105920604143e381c39fda1c4c3848ae2831f2414481889b0f8e04bc58d8ae5105e2bca0a0cb15157e2c5c57084b515dd0476393904e8237060cb0e94d1227a59a44e9814a822b1cbc5d640cb974e3fea00fc01f0c5503267cd87bf0f2e006e0018a7315422b8400d8ae4812f0ac45704079963a2c7c57a8ac5096a2b9a00fc0010c0e16b43ba85970b8e1d543a587b3023a115c00f94df16be0c1c8a583f928e2025c03c8187013612fc355811517d901e622b916305d601e204bc00106fa33d200fc5ad023a115c04b85c70f661d2c3aa87750192032c0a0909b0e06))) (q (ReplayFast.packedGroup 6 0x14c02a84df002a1efc0c3838106be34ea02cc05900a618cc951893700aa146400a86cd257200940118187008225c4319805900ae014c02a928d12a607a439680c70f8614bc75f837b080229144a083331e1118ce28c804112e2014c31992b9169a16bc49b894112a6487c34f87bd12c11a7e482888108022f9c49e463392a61a6402089710e5a18cc4a085af128e4cac49e463380a618cc2008b4d126d1a6602c805300aa26ea319c525008225c44a385c31dfa24c493287c9121247fc4a9404180821ed44ac40418f66258438489530e52184403786af00e218cc346866f00d6015c02a869903d20b3c1588041297a42043d28925069e04ba34cc7b312c21c244a9861126222454346805700a61aa4112900f05520aac1dd8de3072a24aa345c39314c519a634c8baa8cc70ac40f44661889a198203cc10f131601e2113c689044e0272330c6890139197e38d8b708b931b14557839f072a2a1224fc69b018e127a297c49301b22de210cc5c90a5d02663478673056a0864adc83930132232470546599fea2d1c7b6445388a600a411580b10869194e0fc81fd0d6d190e7e78e9903263e62320cf6903223fba29ec015288214f2088c68f0222478231ac4491a9d183e21481610fa100ae341802a89e713cc73246038ae60dec7b3439d987e30d46068b8f0e5a1f0a141c39d05062a6228cc06d00d6069a030c0611e3a146419c412395ce2b640918ada8beb15949b645f3a496163a2f8cf3f1e5900762db801c8b9f3efc74781951ea116661ca887f164913262648357079511ce5388a8088df1664224846f042611ca24fc49f10d651da2e5c1c50641044617b81108b8b0e546a445bf97de297a2d6c68d1bc507d674a83c31d2d044634786730726086404c82b5268620f41e486b9079a07d4215815d022116a66c794f28b27009c2f545858bda185c460448189f627ca0f4c1e915064e8453941e994da12041ca81e914ea487c48187c7255a29e20f4ca6d09020e54a508a7303d229dca608a6f0cf64e84541920114f507a6539800314e61e2453681e90901006e3c985d90035160e57d8b1920ee2aaa2c0c70f0aff0d4c3a3457d8896353a2acc11d15ea1cac58e454dac862a422a5c54b29f22f0c30b8bc48a972efca5b8bbc845708ac6a245418a823b1428b8ec28a8359ec0c98fb10a2e3eca29ecee31ca2064c769452f8b8a009a25dd379097514a6785885f25a9147e2ec80268a170a940c3441b8a12106a27ac69d0a99032634180c889af43a486f85191e25130645e87c912124dea25aca2f104500de35d8a2716a9009e00d87b100361eec00d85ab0b4e1dc42cb802703162fb43c585c70f7200dc55c8afb15b62bf43e08af6806f00dc0bf907718463e3c7d683c309ea0a847d24037953a2a8425a8aac804f006c2d585a70b2e1e2c2e3878f17da1ee43c984c1157e2ad455c8ac126f613e4393870d120a240c013888123de0b4c9bf8179006e0e2c4cd8ab68983135c11484c115f62bf4a458af689af130457d8a5d15fa19c415a872719a6184457c44c189821124347937b261a240c8f788bd24a22b6427a826689874954a7944c195c22c5425ac727184912ce71590ce895f138c277873d0822537a254caf115822b8c6f98ad2853b49ac14e83ea894703dc96e401b8bba006a000c0011cb900ae000802a8933000472c409f8002027a003c001000d121e000848684b7000412d448f80022832245c00112e9059e000816686130004184447d800236c2238c0010a8111b60008d5888d300046ba40fd800203f2233c0011a4d11960008d3e88b7000469844438002358221ec001260d10ee000850a886b000466b441b8002338220cc00119a1103600095ea880b000477843fb80022f6a134c00104d10fde0008b8a87df000420243eb800226d21f3c00113bd094e000825284b3000412c42ff80020bfa0efc00103bd0f86000840c87bb000437143d780021bf21d7c0010965071600081c4875700044d4430780020c1a1d1c0010ab10e2600091b486e700043e5434b80022f4a196c00117e50cae0009430864b00048c4431f8002317218bc001131d0c560009448862700045a7430f80022f0217cc00124150bae000963485c7000499e42c18002231a157c00109450a96000843c8547000425742a18002576a056c00101590a6e0009470851700048a8427d800251ba13bc00128e909d600083a284cf00049e7425780020d2a0f5c00122f5076e00091a0838700048e440c98002464a062c00111250276000866880f30004382401b8036169403c8aff15b64e842d2859716020274478912323fe2be204ed33515ed01e603c87970172165c03c809d0b8e1ed43d980c8813b01e431287970b2e171c3da87b325fa1c240018ac715c219bc0e191b111f213d427d886b15b22d2404e80c507f23fe203cc01b0b2e01e458f8ae509f2076c6118aae83b72b9458f85970b8e076c58d87bf0e4e07ac7078ad483d70004340844d0d463e3447591fd017e0314533869d11fe2eca0edc7bd162e1a3c0ed946b15a9076e3de8b1709f22c4439686631192095c00087772892299ca618b0880f3165c5f681db04ce13e40f5807884cf006c5f681db0b2e07ac3df826709f24cdc89f890303ed099e0008681089a23ac062869d259907ae3de913f2656240c396937b1619) (q (ReplayFast.packedGroup 6 0x21411595a318120f3c11580b30bc6139c27595a30de21bac2d58c09089a03ac3dc846117da152471c8545028e0524895844f175e087426b824f077e150415e80b4889f01dcb069421281902ce2308bed0f7216ac226822b1812568c357859301d6132c343856311a6159c37886eb0ee209f40598baf01960efc15e862b147632fc59340b38ac61a1c2d588d30166479c03b95030232113a265c085079f14ac10e424f9e4a3c6c2f18f230a2a0872115c22b07520e3c07587b917da1a3c3b5879f120a240c44d9143079e132c83b864b15b62a3c57e824f05aa143a265ca85155a2aa43878cb8845711442d5858d0a0e58dc34386af045611840428839045b08b45c0444d8b561a1c22684510aea37642c683a90bd242dc5cd444d8b5603ac3dc846117da021422695a30bd2179c10e84cb0a571bcc347876b0ab21e644838905120647bc2958a9715fa2b4c58384f9089625ac5c38579272e06a2295c52915122a442958e0f151d14a63478799120a226c17889db15d5132e37886eb0a6e15140a3912b034e02cc248444d87520e3c0d080eb0f722fb49bd89031216450c42583cb079f0f3c96c8a8506a62ab21e7ca8f06a62bf2116c0b104ca00d41cb86ac816b1a1c66a83ce810b132c66680b3016202141168ccd016202d41d480b30ee20c541df818b04fa07a415886432a9e290a116c8510b6249742058528810b137466680eb0f721abc343885d2b4602141168bec810b1bcc37580b1016611343b8831504520e2c8f3818927aa0464042955b2b3e31b2116d5a301d61ee43b88315035207a42a6822d0dfd15362a68a968dff2c1c1658b0e8aeb3e5c5f744cb899603ac54344cb85de2b143dc8d7a83eb07d473b4401a6fe15d42248ab48153281c5058bd918ea02a45fb430186260aee39e8442843b2ad42d58281043a0aec52c847515150aee2d5868501322a8210ec21d15c50a0657185ab0d0a2764545821d86a6200c56e41dd8aca164a0ddd3611ff2031c265821d03ba0a02012c68f004903ae2ee847481531c2c393839105aa0d4c07880a92a86085c6e6830102be211446f81bb07924c94075861d05750f0659c8ada824b19bc384905b080222c445981250f8e233459283c10c9d0c0616a839117460c0237ec5d51f351bbe38a867b073e5372371c6e315ce1ed42db856515c61bbc5508adf1f361bee57081e9056223f4346c68d072a378a377c56515c61b8c57387b515c216dc5a481e918f22b8434982b115c630dc3d8838f14622b92371c56515c6154437786e311be448c37a46e38e4e1d0c37146f5a3fe2b7a371cae50f761b8c57046ef8aca2b8c56e860b15bd1b8e9e38adc8dc308c459246d7885210b488246d38cba195c07b81ea83cb079435846cd8aca0fbe0b483ee8d770ea489e45dd8b8e076e2ee85e10bb2164a03cc1db25e5008e01180788433008c10c44538046114a2c9c0230b25006e011801a8457008c11540278046009a28fc0230a3d1ae60118cee8587008c16142bd80460af235bc0231809091601182448907008c241405d804601721d5c02307551ac601189a68633008c18c438380460e0a1b5c02306d50dce01183728d53008c4d246a78046267a352c02313351a7e01189988d33008c4cb463380462652007c023001d17be0118990862f008c18b453f80462612291c0232b7d14660118982875b008c4bf4313804625da168c02312d9085601189648237008c4ae40878046255a038c023129500d6011803480df008c043406d9c36065c708406b8d1e332202ccf7d032e3b0a02bc763136d015639788d480a718449dc4049842a17ba020c10f0542249a012d5b91192148a011c06d00d6069c01180410f7225a2011c05900d6014c02a806f12c2008c49583b7077207a44b8869d0e4e1e644838821004a245428c82c7055a1d2495c8cc10b6224da012c02312560b94024804112d208a41c592b905a201b402b805500de11d45f783671c95008e1b4807107220e4c4928915008225a4024810f17de0094011805300aa061c08d407180920164029805500e225c43d5861880e30da44b08071069e0124012802300a601540c385f126d604be6ca8d5e80e30da4024806d004a008c0c3807102663072024c059004a008c8bc804112d21a640248961025e18cc1d687af008225a4343892b071e01644b883bf044a254c39686951082251c1898937080225042b2853e8c670164020896907520edc28cc91500d6014c02a806f03d20b1c15689ce825f01244b0805700aa1cdc1af812e80930154029801500b201243d58970809301044b48071074e24ac02493ab120e240c48587931032227c8a1884b08ea245408887bb12b101c639f806d00d6014c02a806f00e224841b383531a350166036806b034e0164012802300a601546854059808225a402980550a32037c02c89590c66214c3db8e268c674ae4168c0410b4e25a202cc04112d220c4035806d034e1abc029805500de245416882b511f5010602c8959008225c49bd89030f8e18cc49585c5127918ce319805912b201044b8937b12061f1ca1e892500d601b40d3805300aa01bc83c891505a20ad44e7463380b201043bc87bf12b225c49bd89030f8e50f44928633021e4ae42c481bc8c6701644ac804112e24dec48187c7287a2494035806d034e1de402b80250046) (ReplayFast.packedGroup 6 0xb6457291f515b61bd42238691120e21ac24d83f900610b6602f83cf06060b621ffc28319450b6633882d90b3e1c4c5dd920316050b665848b1105b24dea1e7c30301220f3c02f423b80be024418183a7079e0ffc11d8af287ff0e9c02f830301220f3c223869126f6241c481886b0f8e126c651888c879f2c7c5738bbb161508ee7558b108123177404841d38ce2074c651409181221ecc109c79725f902461d3805f060602449d08adc8123118404892b70c2e1c2c22386910ce22ff43d088a52c5e2b9446681b911f21da445991310b0a0e3c109823b14b20f3c56c905b15bd0f3e920844f0caa4212048c6170e16111c0488ae5266a473c3d0437180d62992181c7b900be0e9c11686910ce24dec483889f14761ad2088c78d0f26044217bc06b14b104461c787b900be0e9c17b822d0ef2111c348806b26f6299448180eb1bc2450c54b8aad05aa0dc40bc8b0f0e5a52b457894c91082044217bc38f00be1a441d3867105ee08b49bd8907120a22d444f882d21da1ad415b82b90c2218840ec83cf01d62a4c078c7270e1e0d4c16a80f10dbe250c3e28302879f01ac53042f780be0e9c11686910ce201ac9bd8907113e1ad43088a611bc22aa214fca5d00d62c0202fc05f15aa2da414f8ad705ee0a7c02f8ad515ae03ac1ff8a88853f017c56a87970459017e14f8ad300be132c56b83cf0d263e6c0f443cf879e0e9c14f8ad30e1240fc52b867109962b5c35a88cb0f8e44c41c7839517ea2a7a1e7c29f079e2b4a265c3cf0cf10a7e14f84c78b3e2b1a14fc7b315ae4dec48187c7266a2b3202fc05f0b66017c2638ad7053e3c02263c5af1591017e565805f15ae131c2db8ac8898f4a043888acc874f131c1d38003158d113e2db81db23450eee141943c874f131c1d383ba853f240c3e3829e8777131c56a8b69098e2b541dd8a89045a0ffe393937b120a226c99283cf8c2e2b321ddc4c715aa08b42638ad501d60bde17b8a56874f0a0c14fcca3158d0a0e28088f085032b544348b108493501455041d98c722542088cafd0f722bfa035c3ff0d1e1e5c0358845099e448c3cc91d505021562035c3ff077601ac57981110e5a2bb2088c3ff03b22b62035c68f23aa0e9c17b81110d1e475448187c7120e22d440c8673056a1cbc035842b074250f495683cd079209240d181a503fa0d6441a8873053e488a088c9032286241c44f882110320eec1ff83a70c0e0bdc15a823712ce2c6c08883cf155e132c26b899d076a2a641418b09227a113a26bc77707dd132e1728737069237540eb83b7118607a20ecc3a103b10eee3dc83ba889f1fec0f443ff874e28ec1d3844f0c120ffc3dc8b0887ff1a3c22791ff120e227c8e088b50c72242c42589030f8e20641d386130c2a0ffc30382f70ce60ad43bc83a1240223148aa824907921c1c2cb81a3034a0d3cb4a85f508c22b4c2dd828c889f0e9c30382f7056a1a3c587844f09962c441d085b5099e0f341e481a1069e07742fa84c50e0e40fa267c68f108e21143e39123174a4c9a265c2f70f722c3a227c3ff159d113690791ab0e910ffe1dd83a70c0e0ad4907890312161f1c42587b9079e17d438393271612182458843cf846e0d3c1af828307910eee51d83a78ce60ad4288880685ef1cfc33982b50e4e28ec669422d8f622fb20a1c517028508ae01282f68133141c01a4025804a2bbc3dd809904562bcc0128aef0f7a0474116832d074e2ba2116caa315e607a41ff867515d502665798aa314b602645a8422b95e62adc57587110cf62a8c1ca822a81331a54576402581322a34551802503d208b45798391042e1ee408e402581322a34551802515e20a041c8871512310bc62ee836c804b0bc40128a8d057b1c3c1a993b8804b026439f82bd004a296a1d3d32b15b10c66175831885ef000c56c402595e21a3c08e82f715e60bc401291e11546233437c889b264a2a3217bc2b50ce6239c47c889f0c9e2bb215ecaf10d762bcc15e8af50cf20bc63088aec857b1c241dd9331151a50f41a988f7113632e457642818f722bca11cc239120e4dea127d21100b908e611c809915d619b41d282df0eee227c1af8737227a172c5bd81e884730264575866d074a0b7c3cb8af10ab216a204cc09915e608b63378aa3072a2b64389822ba4022bb204ccaa301d6296c17b8ab70d0a16ac04c42158bbe009a0e8d62703a1002e00587ce816b1eec57080b507522fd42ee80b500ca085410ec68707522ebc114906a842b03ac05acadd016a1ec457340b595b61ee405a41f7874e0b7c42c40b595c61c2c10e85570c2e19b42f6868f29e64f1c2a793b9120e10940b09285113e1db42ad85f90d6a201c329888b099e08e44c395948167061429f406580ca53042d580eb0f7211845f6808501662a5c57e8ad303ee240c8f79143016a2ab41c892d8816b16ac3dc8baf27ce0a02059c0850d0e53cc48191ef01660ea41148baf02f20874a458af729222b32059d4f3120647bc10e80b305e22bdc5668bcb154d02ce5478a8917962a12032c0b301d61ee42308bed0d1e021435780b5042a05e42ac821d0f32241444d8065045614a45488e231519019610a81830ba201940588215030e0ea489e86ad05d5085622885ab0d0e1b948ab82150a0e1414116422b952e250c55640b58166118404285c2816703ac3dc846117da))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed43b980df0c4a4cca06fc2c90196037c17f84e720b914ae75381971ec114a616484e71981147e214959882eb05d42f5450f8a620aea284cb231ef643940ca830d1d8113c63a684ef8ec6172a170c7df2bd9071e17081c68697117401a42078d7a1b0c04e412b829e1422037c5d10bd21b2436a812b00de2364aee820701ef1ddc96280f7069611b2037c4f109de01ba1aec2df10920e2a1adc027248108d63bb8373046a00d2095c2df021e1ddc35282bb0256589c1c582d108cd01be1ad835d00dd1426026803b25a101de08c80770fe9140600781bc821b04342f485d51c850436280810d032e01342f0817102d605cc04085d51c2e39247238e351c2238fc28b83891c6207e407795c88a0305942ea8e1a87134a0c9e9955f05221a0c1c444e1892610447b844cda412244c23d44cb8d12234a244d45116fa316223fc6511aa110be0c5875301364534090818686370cf48a341d19dee3bb413f8e4e820308a4b07805701f208a445495d728e65804b4988d90bc217a462b81d10d120fcc3eb40578202179c0808057085d06ce2ed851e82030c6c136847f085e04041af81d0820311fc114826d063606cc1c585dd117628dcb498c5707e210bc3bb843d02022edc5da918701e612fc9258ccb156a0184559447f8202164a18dc101085e11fc18d859288ff09b4a6893312676379c105881086370c6c83c960111b10dae55c8ac5156615f455f431b84da2edc18d81d181ca074218dc5dd064e0dac2c6924107021bdc3fa8348820317a4266842f045232f451b84cb176e2ed4136831b13420e1408087350a8a0b042a4847f22d2403c013858d00c64adc0f4848918f50e164ce832682032edc21784cd0636268411480270b1a0e14270826d176a20441c58101226a350a1c2c229099a10bc18d8811071632f451b826d22024e8c6a1431b885e08a465e8a37099609b418d81b3070a0e2c198835f227a0d8c644824509d6018c1cf8618899b09b4105843f045232f431744899e4a0bec85d41ef83f207bc820442f97ea08a465e84cb0f7d0fae1e28ea08517062c284828a8247048c572428397d62c7a113cf6b1d6206547f9412d9c1a38640ca8e2081bb1824669408580d62972031ca8b00c62a3c042859b22de2a64280850f0a562a6a042c063151e13e42878a9b010a2a242258e0f0ae22a5c3e487bd12124dec54a40b580c62a3c0428a890a1e2a6c05a8a9901ba439c54a87bd152e383c54540dd816a2a640318283151d02d654580851512018c547850f1536483c48191ef016a165c22584f90af205e45d78a5100d6140205ac50f1536018c0428a89151e483c48191ef248e02d2042c50f1536037454a8085150a04b454c806b14a21a1c11487b907522a44a458a96825b018c547812d044e0a0e2cd8a8a844f037454a850f15360a0c7f64085844e037454a8063151e143c54d937b1206450c3e38085152e1ee49ce8a98810b143c54d937b12061f1c0358a510e7e021454c86c50dc1089e06e822715321ee42878a9b152e1c9c54a937b1216212c482889b00c62a3c48f892315220fac385855728fa4f1c3e0883305720adc26684c90fa9089e06e8a950ce2143c54d8063151e16749bd8be1201503763dd8a990f7a2a5c545850f15361c9c031932b151d018e21785dd00c614a42ee914d0a0e16c4b1b836d08ae1dd43518b4d013600d406e8a87044e2e2206ec52901ba2a2c2ee85bb151a154c2178a29152110be54c85a70a5249ec37887bb152a0db40bc84570a1e2a6c035937b14a2240c6f08bef17f6450c542838f115a07a206eca9701ba1ee454c40dd8a6e14fc031ca950a1e2a6c29485bb151a3c0448187c708ae1dd42d88a8b19462a1c26e80dd094a10bc031827d091114de54b87bd0b4e2a642878a9b152a169454583ff150d14a629b8a870a522a6401885008a6f14a454c850f153614dc29487bb153114de54a852b80d6019452845298a562a34a6085290a6e14fe3de8a968a6f143c54d8a890e4e4c8c5438ca3151514ae54485291516143c54d87bd152e387c2a989051102174c5494529952a2a240188a870a1e2a6ca608a8d25ae241c45a8a93235e2a4228ec51d2271143e3cb8003151514063dd8a9486cf0d9c915820904dd13ae5618031162d139e0f4866316a5135e08782a1183911b606b86a303d50afe15f8668815f108c057443b8d9611b20c6c18d087501761d2805c8167021c05944cf96ee17ca081c0ef0205132e3bb8e2c89170f5c245441f883e1b5a255c6650da5121638186b8842b175c10a42e985d200bc08c87fc84b31bdc5ae40e18096038207ec25901f90fae54a8a971536526454841db8d121dcc242827d0b72076cb504301872e0c02147c28f2395071639e81c4855f12ac1f586d3055d05be0b7960a81cb01f4a73400988d60394004882710de0adc26d400b856e0ad4005444f889e577203bc0f900ed126e0b2946c889f0aec8b443cf82b600ec21487f6800b0014a1243a788c2278a16cc20b286908ee5028eda83a7137c13e8e3e826f0a3ca1c4091826e239a02fc59b14b100c618180910062017c34883a70ce2074c58f8b1b26f6241c44f95ab0d69074e02f81d304764dec4838903113e1f1c3d08ca315b908ee0e9803107fe2b8a0e9c09115ce00c404886af00be44540e940318606017c1d3823b079e) (q (ReplayFast.packedGroup 6 0x522c42e8303157503ae08f8a5f01d620cc0a240eb804a047c52f831d0e4e0b742d44025823e17743c880f101d6276452987bb004a0524078801d01d60e3c08f94f3120a226c83b829f075e296c417861114c1052607880eb023e2962078c14901e21eec0128aaa81e305241c780630e1e0d4c34794f30afe130c9dc8907120a10b415c82b70c2222d44168aa903b203c20a5ca5f063a1c2c30b830529e65264a3e93c71006241c48182b9056e0d4c9429143165e25e42fc860f101623440df81ad06dd05263c6811f0f7617746f0838f14c6297c0a2d4f31216212c482889b120e22d494287270e1619b430b949928fa4f1c26493250bf20ae421488ab16762cca09fc70b0e1e2f9208fc06b0f76009408f806b0381049604c914c823f01ac3dd8b0d00d61c9c3dd85dd0f721a5408f812513b219ac3cc8905160a54ac0fb412580c624040f4411f80d61eec37c8a95160a0d4c9f140a3801e101c2c640718146189c7ff85171db900a60178029054a01c208bc77705ca0e2c32b865d0cce07ac25f40df93de044c04a86f723020bb403d805d08f1035e00e87be817b11442d2868901622e02054c70305ce047c35340a38c4e145428d8ede812f1a6c44c40258bba007439f80a30f7e043c07580bd15c200941c783932b4616fc5a1864d16cd009600e873f0f7e028c0758025012d02968ff8ca8804b007439f87bf017a177405180eb15c20da41d78a63004a1c34393847317221e741aa82d712aa2414481890b1102226c8a1884b17ce2d8c4179341084206440bc817d079a0db4159813f15a1028e00e873f0f7e02f41b48a950dbe02a2050c73d060d025e1b4868b0b0502061ca87090ede18ec8b695ba803b1e5c0018009154200742db8f9b03d21e5c00187b50f621ecc5728ae10b321c2410940378cea2c1200ec797000600243da87b10f6608ac04080a10146007458d8b1715fe5ad43088697012e2b5200ec0090f2e000c04080a10146062c11587b50f621ecc00e8275014a0ef401b40a5872a1cecb5c808903ae0294674848115a62b444788cdc814b2bf457d8125159500761ca873b0762018c32488b1003a07a41de8fa702fe2bf457d905b2d722b2a00ec71505aa1cc41ba801c814716cc7cd803681431e5c0018ade812f00240c587b50bba1ec42dc8f9b1f6607a495b82b103b64852040c0090f2e024a01bc7b50f661e5c37d92fc803b2bec57e82b10d190026004834f0d8e1ed43d8873b077217743b9801d006e16cc9d48f9b07ce10349d88a2a806f1ec42ee83b900120d3c00e847b0d8e0b9439d877301021e9c01b823303fe14fc659403785ca05ec08c8037277e028c97892c107f60ed2040c3b90e7600241a786c708f61ec42ee801d1f36327c01bd3a301023d2200ec47b0d8e2d242db855f0292510491c9209193e30dca1084cd03fe1944675820104e20c8a004c01d05be0ee499880090baa179c2f487b50bba1ec43d987970e76189437e9209193e30dc15f82c90ca213b41c7944b18ae5a4c07280370ffa58340a280030087332c55a403798ae10440b281e51e924adc05284e10a962e645c98b850f0e2e7200ec0090baa1ed43d887b30dfa482464f8c370ca2039440f8c3d076a1334363847b00ee06d2004c03701be553406f83b90012035c02187b50bba57f47cd801d04521cec23d920903fe194404b93b104024e8c2af8f48812f315cafe811920fe09c4675855f029659f404183f3103a025c0f4401d8142002600493af0772010c7ed80d70f4e0ee4004822f055246fc2e680430f6a1dcc00e862d032605dc08c81170635064e06b83b90b6e010caee821a822f028c1fd401d808616dc6bf40098ba2173406b804307721ed42ee80df1fb616cc2db821b27465774041814d276233ac75190a72146429477d905d0852145c719846b022e0024850909f07aa007206fc0d700860ee47ed8fa303263a8a06bc0430772037c0f085b90b6e22fc97680d683c30afc64f40df81be3e6a0e9c441087e164a06fd3af1692010c2dc8e4125b9035e7d1956f1fb5010e01b87b32aaa0b94312804301ae4b746594043806e1ec417283b9008605ea05cc51728a5010e01b87b30f6a02e491683b900861e9c8df85b30b6e0b9439d915304063d2205cc043006e2fd41c780df05561ed43cb800315c21ec43d9879701724bf42d68ade81bf16dc3d9862505ca0ee4114838d0c8e555496e871d014e198c47d40a78f6a310a021c03701421ecc1dc911b0cba19443da8f9b193e0b9439d95550bba1dcc62b80430abe02cc323915303c20c9c1678271014e074a021c2e92aaa556c0c4960d012a1ff45cb95010085028601b8c370f620ed201bc03701be028415fcf9b0c4a4bb2119c2df12f5028601b830b01be0b7c1dc87b5014225ec1dc93310f6a1ecc3b986471f36143c164859322ea14da050cf9b2662028201bc30b01be0ee408787a30b6e16cc01b841a84373a8c0ca8f5c81430b2427388fa806f1e8c160810f0ee60a942d985b70b7217441dc93310f6a17743d887b3045e02841bf823326660b2401a821b07b2577459488fb179225f401b84b5251e0afa20dc41b233d0c2e1dc80df0a7e07fc18587a30b6e0224160430b83fe23cc8cf830b08f514fe7cd83b92c8a2d2408787a30b66106a29bc4e72a56420206fc3b905be0e346599331021e) (ReplayFast.packedGroup 6 0xa060128280863700942754139804a04e218bc0250d890c2e012839c842300941084305804a309a181c025125d0a36012828c85ff00943ff42f5804a4592173c0252d690b5e0129400859f009495b42c9804a292215fc02514990af60128962857300941d942b7804a313a159c02516350abe0128c3a8553009462f429f804a2bfa14ec02514cd0a6e0128af2852700945574275804a2b92128c025162108b60128ac28427009458b41e5804a259a0edc025163d06f60128cba836f009462d4167804a30fa0b1c025171d05060128c34827f0094616412f804a2c22094c025190102f60128c4480f30094391400f817a1d3c3ac81bd001e01e42c4841880f31d6400781bd00f21eac0974079804a1dd400781bd017a05041bb8379087a141c282857b0b0e174403c8129076a09940588035065e06da094c025091101e609f80790eb21d3c0de80bd02820ddc18387bd071e2adc60d872f02522a1a09fc0790f7a009423081db17da13ac09f92c7241d05063ac800f025e06f203cc5b1001f1d643a78775037a02f40a0837700f210f4198837b0ec6003c0b891871a2e1784b4987bd06da47a40798591099e50cc0ed8061027d003e1bd80150bba16445bb845d001e03620a0c775037a02f43ac874f0d62106427f816706fe0df418b81630ec60d8c1b085010112084c01281b123160ed41c787630282461ca0d8d1701f207a43de8a25036a431c5bc81da828307940a081050a2e1ef42c985ef048a04fa109c3d31912164a0dec025076202f20c8ce251c36064470e419381ce49ba0a4c025076104be28c81bc817b007401285dd032617243ba874f0eb21d8c03c80bd025e17540318bed014208ac3fa84b322560a1c550834515c904be012874f0eea1d6405e87bd032601e42e48763025e164c0a485dd0ec60d8c1b0822c829317743ba80a9087904be012874f0eea1d6405e82a5032617242c485af0c8e10f40c383290136233a05ec0250f7a17740c985350eb21dd409785c929920db4109806304562fb4397816714460a841df8507072e00d409480bd01e20bd40a483bb155d04a6012812909d609544264213804a17741b694c90b9217541158bed0b1e16448f6872f0252195410984eb294a33ec5eb94dc845b09142f78437050e04fa097c193025e33e4a7f412f83261ef43a787590ec6177411682510b6604ba128c77500f104be012877505fe17442d885af0baa17245f68a230542161c097828701e24f8409f412f804a08ac09491d51216212c2e48a23077e1dd41a794bf07ea2df423b83cb025e17c2116c5dd2346163c2c88b7723da1c0c283821324be06c41ed801d004a064c2e487750e9e1d8c1fa8287045a059c1a6422d804a0cc42598c6b18d2318c4308c648327177412882090f7a1d3c3ac876302360d8c89e822d0d320cc4197827528360f4c0c981e884eb164c12285ef196249ac6b280570a5109463ac82e5037a08b490885dd0a0e1414197811b006a120c0db422d85ca06f48a383870a0a120a10ec42b085a358a10dc0251bba032c13e8e3f218a086c9b382ef14d651047fd8fad1e2640543f787e11afa55e210dc02500c61b144d893cb14fd085ea0b82931769084e1ef85070695080e1738b2083fb07f40f885ce840317747d941f7804a0ed20f2c60313f507860128cc483831b04365832a837f0b941db8346835b06fc0d681c12982076e559803115a106b60df81c1035a0ebc3de8231298207640ed88f1224647fc56741d9898e2aca0e0c73d075e53042d784ff09261a6c0ec8549027607843de81ad04621e7c48187c703b6165cb1b91a3095e05e40e041e1804a0ebca6084eb00c609541cf871526361e7a06bc02501ad0766012869b092653040ec81ad09d507662b28551075e5304118879f120a240c44d87c703b6165c3d481d90142018c37186df0351076e94882510f0507663d480b50e4e44ba0e0c5eb034215743cf41bf8bba16ea0d6c0250f7a13fc0d68ae516361b7c557872304cd06b61d78062833b009456a414b88ae16c40a54193804a36a408089b0831b0a6cb3e418b9d02149c73e40498cfe0122026c051009a14b20bfc2af053905f60ef818882f70b444c484d682ef58340c48119115d04460b48110823f047c57a414b8b221634283818c82932c6455582f515c1051624684e92cd5037639680dc80cb0194b3e413f95c200c455a411f80d6296a088c737081903ae01880ea81e30bdc57040eb958a01ac52a4025804a08b2050d4c90b5e019605480a0804b1ee401287bb162a0dc43dd87b9004a2c5400e868700ca03ac078885d00622b02078c0eb003a1eec3dc8025162a01942ee8475152e0ea49bd8ac1155a240c0889143033a0db2075c0eb07520e3c3dc802515fa41dc55640eb803a1eec3dc8025162a0194343937b15fa2c1c5718ac108de241a012c0f106a61eec2ee80eb004a11d409f87270f724eac482889b2a561d12078c7bb0bba03ac23a8025152903ae08f80250f76298a012c025023e03ac07894f3120e4a1452f86170e160c742fc81b910060d3c1b4892714be20cc0a540f181d6177401284750d0e0514112948b01e218445f186df18e505160758727028a185c0a483910dbe085c5d041498bba11d403141458bba11d4078c2bd00c503ae2ee802501d62fbc3438475003a01940d48229043a))) (q (ReplayFast.packedGroup 6 0x22dcb1d8b1503e6334a0a2c61f0c362c5207fd0790306093c37b8229021e1ddc34182f90632085c0e5804109ae0a8419f81b901ae07f4b1d40f19222252206bc2a7247a03fc65e40d3871e41e40c1824f0e762fb205dd69903d102ae00c80a1073e02d41c790790306093c39282dd075e2bac3ce873715da22e457840a1874200641cf80b5014229a41d78a5b0e5e02ac2cb85a5039e2964389937681570e841cf8019016a0ebc52d82dd014229a43bb838f243e241c4828903250a226c3e380ab075a02ec23e80d681770e3c1d08019073e02d416e80a114d20ebc52d921f120a226c48187c710f602ec3898ca314aa1ef460f8a6507c60dc205dc3a114b102ae1d78a690236060c90880ab14b2328c52a87bd08a2270c65a814481570ebc52d872f021e1ddc53180f10cde02ac3898ca30efe06e452a8a5f249a235c2fc86f714ca181c27783468143043c1c7869e812f4cfc06940819a1a405a03ac66f0cda04ba011c7110e262b7200cc01d0046006403a80810455024e5f382748103076c159812f04a247fc3058905113620bc13a40758046006415981db012606b414f9077062e0b7409780750c16094203ac72720ee1e74173838f120a240c9c88859228618fc31e849d11d9006601187bd0426006403a8023003a076c9bd8907045a4a1413a91e3025d01d63de802304260944304812e8033008c00e81db0f7a084c035829d0d124dec483889f250a1a3c2ee81e5057a024c09785ed0cda09d438b8081033a125c0f4822501422f1c35a89bf0bee0aac26281b907c60f9403a93e104de1f5c1778445071e0a7ca578097044608840d58181003102863048250810304bc13a8c6f07c61d74128407580c6052438c939504dd008e19280930142008c1b48062804701d408780230d36024c040839515c21c4c39b82dd006e0ff459a8afb0e5e0c1c115407581260e549bd89030f8e4ab42e28adc8047024c05081a900462b449bd89030f8e17145634023812606a405083950046018c1dd82d50e2a1bb43968b0c8047020439b81a90142052c0498395021e0b7412483070b6208ac397802303d2144c10e93ff04aa165c0bc91ec80471dd4221850508ae0b74355964904b6008c03a8179017508761ca869d043a1b7447886d90f0509260d487970142024c1ca858320ee4dec56d89030f8e171201bc66f006d06a604087b317d902863de80818296024c1ca81a9044a096414983250db62054393808105aa018c83b80a115a22b2c1d7847104562acc90f8be122610286049839504b20c9439388150f2e0a4c384869b1b4a5374482867b110202842c1857704922b82050c2590e120c943938093072a1a6ca6e867b0c0241dc0d480a102950a4e1498325803a2fb2149c259029606a41128093072a1b6c40a872701020b5403182930d06138c232820d0bba181c19282cf244e0f8c83b8a2d15ed0c9604982590e4e1c2436e863726ed0a4e3cb85830d560c941d78abf15c208ac5a28b0484b3024c00e8b1d04b22c549bd89030f8e17145714259803a2c740a581a9044a024c1ca825908ca41dc57e4259829606a4049801d163a08941ca907715fa11c40d684a8835300745f6809303d20e54289821d0cea23c40d493bb04b2496c1e0809284b307a4049839503521c9c9ff817918a22414440821d11e24eec2cb851329920db41158249158e024c0f483950a2608740d488f12776165c628890511021c9c9ff817906da532411582490cf62ad4a64822b22ba0efc12c8ade849319d42a98acd0ba62c0a0d4c093072a07a42898675160d052e00e8093072a06a4534907714ba06b4115921f12061f1c0a58a630b8a29620a5c14b0353024c1cd8903072a2fb483b921f23fe08ac0d68af88297024c3de8bed14ca180452f40a195760cb457b409382962a7c04981a9052600742ee87bd15622aac9bd890323de092411580a1154a112c8968aa084932aa4049801d15621ef4555937b120e22d40a58a9f235e2a9a0a5c09306ea17542ee836f02960d2c124914d2c6e0db400789a1085e377a124c0930f662ac40a5822b04920a4a1bac36f01261ecc5588293029608ac1a585930b6209261248aa486df052c115834b01261ecc558829303662a84a028aa50b624534b1b836d0976141c9b9414b81261ecc5588aa90e5a0a4c3de8aab0776018c1d7814b15490d2e04987b31562138c555829309ba2a741ff8aa08127024c555834b1559024e00e8ab1012617741b78aa5229a2d341b685350a0e026c67c803486df2ab4393814b86de0a4a049c293155a0074558872701260dbc5524093955a00745588727153e369448187c70526024c54e8ca31541024e049814b153e530411587bd155a4b5c48288811542154c2e98aa88297169434086a302950dc62a98a8109ee229c290436fa6562a821b4c64912060e649fd923b2281017e52e805f05390a0e1418ae686c73eec7a681951d15087e35780d6843b087c34e879a82a3054410e841f22210d3e19492ed07190d361db81e885ff0bfc573434b8d5e1cfc06b4347801e1d9a1a2c5d51efe4d4488c4329845e4cca134c1f507d60f1c0fa425d84ba07da12dc25b04d20e8a127c2df049d02663208fa880471dd404c8022864f16c45d8400f86be003a191c7131bc9009601289b0863b00943df4283804a0a0a091c0250245) (q (ReplayFast.packedGroup 6 0x292c0fa80c709b10d1e50e89cb0f8624cc93f4343996e32ac1e38020865b10e477b42f785ee2b9a191c06b0539000e834800283830704001420d841a000a190c6af18790c76357836a840f081c0014235846a000a07bc0f700050c6e357831c862f11b400143139386000a187c6af063504e609c80028193032400140a5814a000a186c48d0005063e357818e805700ac00143078932000a17dccbd00050be6247800285cf36dc00142e39b4e000a16dc43b00050b562338002859b119400142c588b6000a161c2c3000500de01b80028577300c00142a78d5e59c2151c6af29e90a4e2048002824f049c001428f87ba000a142c6af222909a660f800284b74a94001425986e6000a12ac85b0005094e5a68002849f0c3c0014249ac52000a115c2e300050896a7580028447516400142218d5e4ec210ed24f0005085e3de800284271b4400141fd8d92000a0f9c6c10005074635f8002839f1af400141cb8d46000a0e4c683000506ae340800283531abc35641a3858a000a0c6c6d500050606274800282a7138c001414f9eb23e840cb8e9c81bb19b406e40a58d12029200dc5e1003504de02084f482370104900406f874a01ba082c3a5049d00a63ba802881ff010443040f181e20af2054c0a9090903460208b24819f0104add40bf801a36d204ec38308a21ddc04e40b584f214ba052c02d08a500de340843480072b840528aef0006084c3898041243e240c3e380370f01029600182130c8a06b4020871305b61e0c4789123014902ae59f85ea80cf0464033834280b7016c30c40978aca0d6a02dd5fd05f60412028c11b04321aa201acdd70069013e1868056801b013c14a8335009e02ac1478295001a4f0c19e8a2a801b02d402780ab051e0a54006805b00a20a6451580f302ca025c2f485e10a4a438487290eb234a495c86f40b5809e02ac1478295017e02d4848833521720f1c874829916ad02d60278295066a0a54055804f016a0a3c02885e7096102d629c8432809f02ac06793c3009e3f1c05580cf239641040278295016a4152067c04f20aa013c06882912082013c0678fc681a3126c14a40cf809e0a5405ac3c70662412a055c01901564ebc14a80cf067a126c06780b506f21ddc027805120b20a8c0278fc7052a0cc482580d1078e4102068c6cb2b89033e055804f01a2033c82a40d181e6310406840cf852a0cd405a80cf14561ddc07a825316b1033e02890e0816b02ac05a84a7059a01440279059067a0a5205ac0ab019e03cc05a40cf8156013c07f80cf21620a6446e8fc720a20f1482040ff852a02ac1668117066203d44db40b5a75e045a055c0ab179e0a52055c04f00a202ac05a85c112de18144a840b581560a5405a833501fe1fd409b8a2a81ff1ac400c40b58156115c14a80890b2a16343fa95c3004d02ae22b8775052a013c0a795dd06760cc41a0833d003202d41bd80ab0b22126c0c68026816b412c19080ff0169053e8a5829506620c340a392db28da0dec4db414b80824eea0a4c71507da53740a2c72d161d04f663d81d105f63a94824827f20c503fe77782fb20a1035e0a9814f1e05034e1058dd68183010414e40bb91ce0282057c777227a0c540fb40ab821e1bc418185948143296402083230142007453440a191e2448c90f80a1035a296a050ca5d003a02aa037c2290eee0aec1ae81c906250106020801907420e3c050805f00de02bc5fa8b00815f01bc00c83a10082028402f859b071e2fd4573406f814201bc05d859b15c60e3c00c913d03d21a743cf839f016a0b7406080d3106602ba069c0a10176166c56e40c1814202ec2cd8add0e4e0e7c00c80b507420104050805f071e44f40f4869d01761e7c483928501e2240c8f7859b2c4e41e40bc877b0efa0b743bb88b9116e187c060844505a21a8415d8aec81831c9c114877708b62b3c4a8844b0f861a840d281a321c6300205dc38f003244f40f48041073e02d416e806f15ee2bf462888b915f10286037801d073e006405a8041014201041d08a5d015729a43228a58814341e40bc80ab16022bf439380a0815741e40bc87cd015623c499a8b0727562c2a055d07902f2223c44a828515cd02863ce936512064ba457b406f873e006405a82dd071e44f439b835f25c62d94a2081ff0691010600c8777073e0e3c05a80a120f2060c12786f708fa0e7c00c80b50142010458382dd01a602ac90f8907113e0e3c83c8183049e1c9437b8179267608a40878777227a135c15081e9160618cc63b8b0505f2035c06492ed159a1b043e180c704d1010600c839f016a028483c817905ba0e3c99d80d30156487c48488010176241c9428183049e1c9437b87770cea01bc0608041161e06e4306963a8183187445b40bb834604f40cc406f871e00641cf80b501420b7499d80d30156487c48488010cea02ec83c8183049e03fc48187c7266a1c44483928501e21bdc087877701821a0c17c806f063221c410b87d303960cfc52340c1871e00641cf80b50142034c055921f0cea241c44f80c1227a07a4a95824c81830e3c00c839f016a028416e80d30156487c58a80af91722c32037d0790306093c37b8229021e1ddc357868300de0c6402084d7054206e406b85fb0d8202bc52540bba0f205e40d2819b018202ea07fc675120e4a1483c8183049e1c9499d80ff028a) (ReplayFast.packedGroup 6 0x18c10f81c90452177400181f3031a00042c981750056016a001c017076e07a4192869d0bba06140c1800725da0dec0bc805d00c6087c0e4822904e600bc124865b03a2073c0ff9241066e083c4848801007a000c19980470bd601e434c4003965627fc001813b2cfa0664039834a8007000c02d403d829a0d9c9d18676805701e403240218776067200fc3210201001e114803d043e001c2ea82290eee0b14003844503920f8411582190b6a007c00b83b7003a0b3c2b9817903d20c942ac938f0dce240c14f8afd0f8e052a00fc0170662001c2e6805d22d208a43bb82c508aa08ac10c85b509260edc00e81e9064a4e3c48191ef0f8e008416783f30246007c03883c31039008600b83b703d2001c192938f12061f1c8f782290eee08ac2da849305ca020c9d1838b071e007e167815705360a7c16b8020800f005c1db82290eee087c0e4822b02a61774003801f005601fc18b80aa8057087c0a980070b26072c11487770456005c1db801f02d217740e482c3005e088c9a682cf0102500c18b401f8bba005c00f801b059e30ca00fc5dd059e33ca003c017076e087c3bb815303960724b4980e5000e007c3188224803f017400b83b7043e08a43bb82c50456179c0e581c9000e5a4c00e85dd08aa00ac0d1954f003e1cf40bb82cf0fcd007e2ee877704560b3c1f980c50fcd006e1bd877704fa013a00bc229228e0e3c172838d003a017400b81850036014c00f81e880a709e406c803d843e0b3200fc0630272007c58e81db16260a14387835316c21ca4885401f803e0acc128870f06a6014a00fc68f0cde052200dc2e504520e3400b801d17da006c2f385cd09be06b4ae1401b803a2fb410f821d03d21a7400b8229059a451c00d805d00c60b941c68179003e1184189826905d65304228818104c2099498b81cf041e242440080670baa287401e813b22d216f43238199033e053417e8a4f0a860f1c02580c7214624cc26a403d943a054432c885711f60d8c50c84db03f600f443887d3029a04c44dc4067a49a17ac37b881f01ca01dc13d401f803a2fb410f821d03d21a7400b8229059a0b941c6818500ba018c00f80b5033a2b4c55987270ddd007e00e8bed043e08740f4869d002e08a4166805d00c60b941c681790b5e4e3c2ac89091002007c09d819f018e06743778ab2803f00745f6821f043a07a49c7890710d608a40e482e5071a005c00081f3039e17542e885af059a451c00d805d046e19644fd885711f610ac00f8067025a395ca11406788d64e9c5598abd156e023c709401f8baa215c47d81fb0ba2196421589fb143a072411b8033082e286400f81b5025a000c235918b137246b200fc03313f602dc6c0823b16e6089a00bc01d05ca08a41c6960d23ce005c10c801f043e2fb42ea81c9043a07a49c789091002019c05785c3046a046416789fa815f07a41728229071a58340bc9147071e1ddc39e85b50ffa0ba409d8147033e02b40638707159606743678ab280cf08741728229071a1ddc11580a50b86062439e82e8803f005c10f82e504520e349df960d0eee072407e83e1003d005e1728229071a479c00e914700ba005c40f969300ce026c1e9875328da126c057817301f6006c1f880c480cf005c072805d103e0b94114838d2c1a018c0bc9147071e1ddc10f801b039208740f480672cd22de40c4825900ee03da00bc2e504520e34b06805d00c605e48a3838f0eee005c10f801b039208740f48b7909be0464675818904b203de17c8acb033a37a4559401785ca08a41c691e72c1a00748a3805d0eee09f404d81890232087c00d8bed039203dc2f584030e7a4de407e865b003e0a4c00b8ccb059e08b455b8ab91fe22b0200fc65b03921ddc13e805d0452117c00f82712a4a096a07ec2290eee0b14127834e81bf241c48188b50f8e2d8414040c980620c7455b40c5aa9a0b3c2998122805f587411482fb04921ddc0e480fd0446082c064802f28c60314080952d0b2503263bb81c9049208a417d80fd04460174a924087859e018c09e81e880bb08a41d2821f01920bec04388d920f2025411483a5233e043c3bb82a100de0ccc090805d0515021e06483a5043e04d43bb822905f609f483c919f049203c40e4932d0bba044c06f89ef11760c2404386a7040e0cfc00140c9843e072483c877703e60704064831904520e948cf90790eee58340bd4135874a175407fc101283659e40b588d881e30cc4a2088d8808f08248d9402184521ddc2b88445058a0672001c5d105c6000c0f48a47143a085c2e6813513fe03c480489cb008e008473b8159018e256c93f40f193fe173409a85d105c6000c0f48217064a4e3c48187c7120e21ac41092850d3a291c078819b01fe27ac8d2815083370b8c00181e912b60af449980cf018e0d0c31f863d129a0a242ff84a081ff291c00c80ff03360dec4e783c71a35066e47d83c70dd103fe03981f481e3173409a85d105ce287424981cb0b6a12f4205801913d603c493f8a4b139a0dec32c402193fe173409a85d105c6000c0f48217064a4e3c4848801148e28742e3900919e2008402380ff03360d1c13f82bb0b623f0c7e28741051903fe52381971d021d043999389056603fc314434783360d1c063872715a50cde205841500fe0cda1a5c15103ea0af44998041126907d650e87d310e2)))) (q (q (ReplayFast.packedGroup 6 0xb401a85e91f5e087c10080e52d26069c29180f31c3a39d4235832504ea022c04893a6807f00fc02d805300ba013c2a9802d00765104a2f804b1e6e041c402405d82b6055476994411e6d016e01680db034e05ac01f4053805a10a42f48fae809f013c025803f807e3b4a025c047005a05aca2094e52cf2053c6d981f90095013e016803b001a011c3e88837007e3b4ca2094e518fa36cc177835900970c7c7d2403f8a2e080201ac02d00760034023873f0bce17a410b82011f623ebc21480351f4203bc3598fb50eaa1d2c3b08fa502c207e492c851704ee3b4a01dc03b00723b4c91e8e1c801b012c0068e74806b00b42f48faf0bce3ec4100873f2cf205340b2816b1e6e3b4c28b8240805b011c016853d006a009c2c985410102131400e803f059e0a0c2c88b772346111456f8ac7295a2b6201fc035004e00742c984c5005a020429e8541019647a426e8adb03c2112c17f849f03d200f61db8018806b00b42f18015019600d400c82e502d24ebc01e83ef000215b45ef8bf1043e07dc22082c705c60e2a01ec0190aca14c403c8266806b05a4087850f06821032016c035007a071401e80352882164c2a38459094e10c40168a08807b00d4a208019007a013c01f83d704fa014c0b785e30bb21244619858f059d014e3a682c0809f41e49e6403d806a51042c9802714d605fc0fe92c50b22017401a94410b26009c5358c33258a05fc2c88689059d00d600c8053009e08548d18035186629ac0bf92c50ca201942f18547094e07f42d1805a806b013c01a85650002019a01ac04f00a64b142628071007a00d40bf82d50cd6087c39a83250a8a1a3c37883310bea181c28886b480e31164253802d1921014e02781dd0002014c2c980678a1e0b9429c81f7006a0e2a029c04f03ba000413e8a6b043e00fc08783af05be164c24385630bb230cc1678491094a312418680d900a6168c173405385b20c0201fc1f7007d013e13e804f0032014c0338a6b032201c4354809900e62f7402b824300be177461940738b460a4407a811680e329ac00c81f7000217742f58c33042e1d7c2b4818f00fa321426582ce80cf014c027801900ce518c10d833b0662018c1c586570cba0a5c11481eb004a01f40e6846280cf00640fb80010bba1b342f54053809e006410a853b258a1644031803523ae05fc32880530716019c19881f707ee098c032832d1b7a0f1c85d406782fe194410a92c50b22006461981f700cb070c167405385ca0062027c5dd003241e4029804f042e017600e811f064a0bdc39783232656021202dcc3317ba0ad402f404f8bba013c2f5805b14d605fc10f81fc80b7177402785eb00324ebc10f8153117d013e2ee805300b6014c00c827d17e2013c61982cf19da087c186404f809e59f202dc01920f2043c0888c33042e017c64f806b05fd014e00c9079003a47a42c88c8516ee4b1403f807b0b2615b40758216809f4ebc4f2400582b60012023c777003100fe0128098807b0b941c680358cba199c194822f095612e2017c37b00561774000822900ae09cc51b826d0b9a00bc01a837b007a44f40ff403d87020dec3bb847f007e00f4023962729fd011e39b83491342113c043403d8e6e1d843aa803c807f1cdc087899d06be00f615282a3015a0d2201ac02f06f6015c2e6826d045228dc139838100561774000801d0eee162401e8469070a11fc01a847d07ea2ad41768041050d00be1bd913d005d00f61bd8057005616c4018402f81360dec136805700021ddc97692ff0b6a16c403e807b274605f40174035827e059c0a082cb02c500be000809b06f6262401f402b842e000200bc05b00c5001e18783bb158900060008007002e0edc00e805d006a05e40f48bed00c600ac1598afd15a6010401e402ba71e240c3e3869d0e4e011c015819d0006008471786ef26c64ab431f863d005d00ae393938f1212200448187c723de241444d869d018e1f0c0cf815f06a626cc216804f053e010418d8e2f0dde4ab409b863f0c7a00aa027c44b29222244350855b09fa49d2023c69d0b0100f667e8ae2806b0b94114838b0002001c00b83b7003a01740f48325006a00de3938144806b0c949c7890b1096240c8f789051136241c43580630bba087c1c78035057a0a7c15981e5033a4d6c7fc870f225e0d4c59893250992131420e8551079206840d281fb0fa617ac43885c309b6149445e87d4806b4e3c48187c70d3a018c1c7823129ba4d8c95686ef0c7e18f40178afd26562b8a017d38f1216212c482889b225e0d4c99283c9085a0784015c1fb271e241c43588210d3a031c24f84a10512040c2ff88748003007419280010bba532400b83b7022a241444d855900ba018c01582b3053644bc2a982748057005c1db81e9000e0174031801d05ca08a4000838b071e1774a648559064a0454482889b12061f1c01580c7120e21ac410869d043e15bc11894dd26c61bbc31f863d26c20a2424f84a101de075c20e84db10de20a42d0802f1582276c55b402f84521ddc0528451006e1b9413285050a0e00d2015cad3159244bc2a98ac6800701040ce400180025a4c0d0801706f605e41db81e9043e0724003801d0eee177419285e70baa17a4b1b810103e6068c04e84052a9e0fc4504855919961f0c559400180ba55340c18017000e0edc976837b00ba) (q (ReplayFast.packedGroup 6 0xa1c0214009800a006cb1b80032d260ebc20787f507e222a4b008753000e029c0d085e700120dec89e800b1ee20d14564400b800a05e46658ab5061601840ec4009a1d6002c8744007803200140c1800900065a4c00387f5043e006c009924d0dee17a4006800f09da041401d4013806203ac1878ac50776004c07f8062800f0ebca60801d0036018c01880068007000c00ac1ad0649000e0018018801b49342d289390921000e2ee80050036000c05192ec800700742ee802909be0054006802700520054ad08029002a58dc00c818500061adc00b40038006003c10f40278052137c00a80030b26009c0169637002a087c0078019016600cc6c281c7054e3304b4086191422090c0604033802a553400b402d804e00a41bd821f060602a41df800f133a1cdc0e9834903c629f2001c02909be029c0148775002a000c0c08d6503fa07440c6832b198200b4181830506f6043c72f850a805b284430c8243003200ac060400380520054053801b0b26177410b96372bca00b430c8033142200640158559064a000c0608da50ed61a6c25b84f3048608f41238907147e06542848d01092a3afa019c019005632d2016c00d002900a6014803d000a570c00e93a30036164c014807b02321dd4016826b1aca1fc4647825703520b52016c0052b8600742c983bf000a128c19e93a306f63684078803503d100a600286472b86164c0139637003202cc014818d145500a600d8005274601ec04186472bba50dc9268089036208cc69c8062803700a400d821e805300b401982f104a6026c00d877500f200a427f83aa805300a401680830066104c093402d85e2094c04d85b10bba58dc092402984a6049c0a9801b0b621774a3685bb29da17aa00dc5b1000a006c08780472b4215ac22b802d012e16c43ba93a30e6e11f416e835f290626bc01485050692080c2f184bb0a1a0a640f3401b8bba012c023856b08ae00b404b8019274606142d89637229a12ec37b800f042e00fc06680f51b8a0c0c00d80250cc641d2025c5e3008f00b4013914d0b62003c4d0859316ee58dc10b8327003202cc15184e5048a0814069403fa6f20d92016c0190b6200fc2b281b32c6e00b201fc5b1000a115c2f485e1001e58dc8a685bb0ea21bdc4d08ddf037e0f4a01dc0190e6e37540df8303003d00b62f2817328da12ea009c01900d60eec03183a5014100464088348801b0dec00c400b9ee6439486f90e102aa0f442939256800b00b40068013001651040b296792d2603942918011000a006401d93af03d20ab4015803880770ac41a6403981420a72002c0051c6100d602b80251b5100462ee90eb005a17a400594410026003478990e527de1fbc3f080190eca38fc17280f9191e0e32005c00b006a41fc7b980471b6609f471f8295002600b4a7293f10bba3c4c85490eb028607e43f583cf002100d6006800b008e36cc13e8e3f002600b4b3c816b1e26177487593ef0fde1f843b280118bd24392005c013001a011c01680e500220e3c005827d01e653941c481a7021a001412180c100ae0062002c5dd0bd20012005c00b0059004601680110017178414a8013001a00b43f385e9007601b401f842901d211acaf687df0fca21943f684db27de087c01a816b2cf2053c081800b02c2055429587611f01002e235842901d257b43f2886509b600e4005403f9d82065c7bd403b80260034023802d01f248f48c38daf006a14ac28b93ef0fe621dc3ad85e90076065c7608ec7138e1cfc00c821f00020c1cb01403ba7de1fcc43b8517021639947bd8429138e038439f8019029e087c00082da806b39440cb8ed0802300b4023827d001a03cc0d3810d01ca0e249f894e5002600d42ee8daf052a06842f4803b000a039c0fc80111ef63b447bf8429021602e2002cef92126422c28b846b000900460fc801080773c0c85a89c12176145c002401181ce00e40088f251e4211ac28f82e08023039c0468039002208dc0c989f50852145c4e24011857207dc1bb82ef0622004409587ef085a109421487e1222e43d41d395ec806b00b4006804704fa03cc0d3810d011a004c9f894e501ca3da42f0838920ea039c78685511b2227d411b81d5047d004e01685e7006a00b4023800d0076004cb4985dd042e446401f91a3059e0c94a2884911892512c035805f0cc246940f08ca7067100fe0168047001a00ec7238035221e03a42ee911908d657b43f288650fbe00b4023800d0076391c88780e900720394b49803f09a6124c20a80bf0672126ca7293f1278643a47be80d721720a641c481ef0fa500fe20e8423220e471c87d40358bd200b2009c02d002600d42f4910e802700b40068047006a177410f91190076391c04680e908d6004caf690fb0fca219426d84d1083a124c8d2910680770394b49852304fa059402c40358bce00b2006c02d001a179c7d8400d808e00b4029800d0bd23ebc07180e91cea09f470e400d80ba00d4016803b001a00fc0b5923d01aa013c70e8faf00d2219410f90af040100fe01f805d005a00ec0068ed3009649642b088890fd6013c0b281711e6e3e9467281f913da0bbc4e48fa104ba3ea2027c02d2cf2069c7d080f303f207b47d28f93065e0cd46d9404b9da600fc01a800d005a17a410f8faf009605940b88f371f4a04243a08fb504263e840fc95c88097) (ReplayFast.packedGroup 5 0x7940d7824d085603b400b829f03765a542608274802f4dec483886b10420ac415e8693003606b4010829b26c2031c397851c80230044009c06307760c92008c01d0646076a001c025071e006400e80410022006c00180510b160c3c01481a9038500461c7801700320004192804105364dec4828013004e08a414f8029005a007c34480b104de00643bb96272c1e33ac0c4952503be07fc39b8010803f08b400f8634805b0aac09780dd04a100a6b4b8018804f006400083250e5e1dac03185cd0bce1d8c3ab874d0916000c16b89b704be0bcc3f4812e8027006402085dd071e004ca3196270036000c2c5830f0ba22df2009c38f002e0064000832500820a6c01385dd045200743bb82e5227a451c1c5822102f200a43ac800f06c20a8414f801305a218d45be822c80530064114838f002e000402082e50716009c89e822127461cdc022402780320c949bd8907250a08a41368a37037208b409791f904e9005e1c78019043e17740128325002a010414f937b120647bc00b85b5033a09d41149491003f05e4b074017864a4dec48191ef002a0a7c13a84f9002e0674225857902f2001200bc2750aca0c941288015053e0064396913d003e3094431822c802717bc12280c8801b11340ce809115a5002e52c844d158d002657180bb04e9001e0048007042e0aca003c00904ea000c2d7800705ea000c19285af042e047400d80090f3a241444d8881120e21ac27b855308e60134897835506ae067444d882f11022f9c2108b630aa613dc386887b0d36174c4a68141018604ac3e88521109e0fa43114009864a000c2d78217023a17342ea85d100361dd400e80410f3a2414481888111361f1c00480cf017644c43358001156a2adc54e84f70aa62d8c5f3882f107604ec1fc860702f2221c0cb818b041a364c496816d013d002610b87a9000f0c9400185af042e04743ce89030f8e001c0208156800f000c19285af042e047400d879d120e22d42e385d50ba2001c1578af102520aa400491590379002608e879d120e21ac154869b01862bc427b844705920afc4828881037a0844a5689290ba614b4250842903e2155465781950c524c5c645400780060c942d78217023a006c3ce89051136220443d85cd0b8e17542e88009017a0adc5f3882f000e17f40db4009800616bc14d8325000617442ea85c70b9a16bc10b811d0f3a241443d888111361a6c13a80078aa621b41258b63105e2a04808910d0b02109c1aa80ed0255000e2ee80030bd2001400380030012085c0d5924d062642dc28384ed0002061a004c01900060014b0088a92d2658dc1f880070012179c01581f7004a))) (q (ReplayFast.packedGroup 4 0x260878001003a076c393829f00321ddc001879d120647bc352822b059e1002000c003003200ac0018217064a02840488001064a002c08e879d12061f1c5788afd280a0022005c0410015005625682548017000c10b801b002a08dc0008019064a000c08e80070f3a1144481828f0f8e07a4641800a802b00e4009c019000600aa008c003042d00060018217003200441928001007219f400a8afd0e12046c57c4011864a000c10b80370032000c10b800100720c94995809115c5003e5ad94908007007400780030022004c1928f0112061f1c01180d080272bd411c811e8023000c10f835f064a1cd400c82c10a0601ac01c907926625a641d2806f183a02540998221005d003e00c801d03b60c8c001807505be1ddc00083a509e2003c0f4801d03b64dec483889f16f5003e00e81db00065a6419140038032018c00180110002005c0f48013003e0a6c010829f001e006c128801d03b61dac0ce92d7120a037c0eb82750cbe0b4c4864021803a076c780890323de008400e81db0eee0c541168b5b0c69007e00c801d0026076c00b81e9002200549bd829f120647bc00f8021833a112c13a84f91c29007e00a829f0eee0c54116827516b620fa00bc07500c6000c19283bb05624dec485884b07920d44972815d120e227c4358821057a) (q (ReplayFast.packedGroup 3 0x24003400b80360012004c451051e07a2002c001000a00441594005800200140ce801d03b61c9c009829d1b4a241c41080090e9207a2004c001053e00140ce8275000200740ed87271b4a006448191ef001d0016001800902f20014000829f003200740ed8013053a16d410c829b0016195c11781e925d6241c1288049002a08b2005c001003a076c393879d000200643bb8003045608b414f800902f200142da829b09f6240c8f782cf24a100260048063000200740ed801900260a740fb89011ab50026000829f0012000414d8003003a076c39380130f3a015448289030b2e22048f786a1089208b412a83f90125) (ReplayFast.packedGroup 0 0x801d03b6002c00880050032004c14e8003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38444 : (runProg 6 (evenMask 217) (s38444,get4 s38444 0) p38444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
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
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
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
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h14 h15 h31 h32 h47 h64 h78 h79 h91 h96 h106 h112 h114 h115 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7464,(R u1 Z4 1)⟩,⟨(R u68 Z1002 68),(R (R Z4568 u106 106) u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1782,(R Z5561 u115 115),Z1782,Z1782⟩,⟨Z2634,(R Z6678 u47 47),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z171 68),Z3719,(R Z7658 u31 31),(R u68 Z171 68)⟩,⟨(R Z1150 u31 31),(R (R Z4782 u14 14) u78 78),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1966,(R Z5786 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2782 117),Z6941,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3881,Z7813,(R u68 Z378 68)⟩,⟨Z1310,(R (R Z4882 u14 14) u78 78),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z6089 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z7124,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,⟨Z1485,(R Z5229 u114 114),Z1485,Z1485⟩,⟨Z2326,Z6377,Z2326,Z2326⟩,⟨(R Z3180 u64 64),(R Z7290 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3540,Z7504,(R u65 Z23 65)⟩,⟨(R u53 Z1041 53),Z4612,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1828 4),(R Z5681 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2683,(R Z6784 u31 31),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z218 65),Z3763,(R Z7698 u31 31),(R u65 Z218 65)⟩,⟨Z1177,(R (R (R Z4816 u14 14) u78 78) u106 106),Z1177,Z1177⟩,⟨(R Z2003 u47 47),Z5814,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2834 117),Z6982,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3986 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1337,Z5059,Z1337,Z1337⟩,⟨Z2160,Z6154,Z2160,Z2160⟩,⟨(R u121 Z2979 121),(R Z7160 u47 47),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4209,Z758,Z758⟩,⟨(R u32 Z1515 32),(R (R Z5271 u106 106) u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6454,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z7340 u47 47),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z7575 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R Z4700 u115 115),Z1088,Z1088⟩,⟨(R u68 Z1864 68),(R Z5708 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z6860 u47 47),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z289 15),Z3801,(R Z7736 u31 31),(R u15 Z289 15)⟩,⟨Z1212,(R (R Z4846 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2028,Z5958,Z2028,Z2028⟩,⟨(R u128 Z2894 128),(R Z7024 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4016 u14 14) u78 78),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1386 91),Z5130,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2232,Z6238,Z2232,Z2232⟩,⟨Z3072,(R Z7193 u31 31),Z3072,Z3072⟩⟩,⟨⟨Z887,Z4306,Z887,Z887⟩,⟨(R u32 Z1617 32),(R Z5302 u114 114),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2444,(R Z6522 u47 47),Z2444,Z2444⟩,⟨Z3317,Z7417,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3647,Z7637,(R u4 Z154 4)⟩,⟨Z1116,(R (R (R Z4763 u14 14) u78 78) u115 115),Z1116,Z1116⟩,⟨Z1924,(R Z5753 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6911,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3859,(R (R Z7779 u31 31) u47 47),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2061 112),Z6030,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2921 57),Z7078,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4040 u14 14) u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1429 91),Z5170,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2268 u48 48),Z6310,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨(R u128 Z3096 128),(R Z7245 u47 47),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u91 Z945 91),(R Z4496 u115 115),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1706,Z5394,Z1706,Z1706⟩,⟨(R u128 (R u112 Z2496 112) 128),Z6602,(R u128 (R u112 Z2496 112) 128),(R u128 (R u112 Z2496 112) 128)⟩,⟨Z3376,Z7440,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z7474,(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R Z4574 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1790,Z5584,Z1790,Z1790⟩,⟨Z2667,(R Z6702 u47 47),Z2667,Z2667⟩⟩,⟨⟨Z175,Z3726,(R Z7670 u47 47),Z175⟩,⟨(R Z1155 u31 31),(R (R Z4788 u14 14) u78 78),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z1972,Z5792,Z1972,Z1972⟩,⟨(R u117 Z2789 117),Z6947,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3885,Z7825,(R u1 Z389 1)⟩,⟨Z1322,(R (R (R Z4892 u14 14) u78 78) u114 114),Z1322,Z1322⟩,⟨(R Z2131 u106 106),Z6106,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2947 57),Z7132,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4165 u114 114),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1497,Z5250,Z1497,Z1497⟩,⟨Z2334,Z6394,Z2334,Z2334⟩,⟨(R u128 Z3195 128),Z7300,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3559,Z7510,(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z4641,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1836 4),(R Z5694 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2692,Z6800,Z2692,Z2692⟩⟩,⟨⟨(R Z249 u14 14),Z3780,(R (R Z7702 u31 31) u47 47),(R Z249 u14 14)⟩,⟨Z1181,(R (R (R Z4821 u14 14) u78 78) u115 115),Z1181,Z1181⟩,⟨Z2012,(R Z5828 u115 115),Z2012,Z2012⟩,⟨(R u117 Z2847 117),Z6990,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z3994 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1368 91),Z5065,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2210 u47 47),Z6174,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),Z7176,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4234 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R Z5280 u115 115),Z1535,Z1535⟩,⟨Z2382,Z6470,Z2382,Z2382⟩,⟨(R u128 Z3246 128),(R Z7359 u47 47),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨Z88,Z3617,Z7584,Z88⟩,⟨Z1097,Z4721,Z1097,Z1097⟩,⟨(R u53 Z1879 53),Z5717,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),(R Z6878 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z304,Z3826,Z7744,Z304⟩,⟨(R Z1230 u96 96),(R (R Z4850 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2034,Z5974,Z2034,Z2034⟩,⟨(R u128 Z2899 128),Z7038,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4025 u14 14) u78 78) u114 114),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1391 91),Z5140,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2238,(R Z6258 u31 31),Z2238,Z2238⟩,⟨(R Z3078 u64 64),Z7198,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z895,(R Z4398 u114 114),Z895,Z895⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5308,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R u112 Z2484 112),Z6546,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,Z7421,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R Z7643 u31 31),(R u4 Z158 4)⟩,⟨Z1121,(R (R Z4767 u14 14) u78 78),Z1121,Z1121⟩,⟨Z1937,(R Z5759 u106 106),Z1937,Z1937⟩,⟨(R u117 Z2752 117),Z6921,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3863,(R (R Z7788 u31 31) u47 47),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4868 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u112 Z2070 112),Z6046,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2929 57),Z7087,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4044 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1447,(R Z5185 u115 115),Z1447,Z1447⟩,⟨(R u112 Z2285 112),Z6326,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7254 u47 47),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z970,Z4504,Z970,Z970⟩,⟨Z1729,Z5416,Z1729,Z1729⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z6618 u47 47),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,⟨Z3412,Z7445,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,Z7479,(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z4582 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u115 115),(R (R Z5666 u106 106) u114 114),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2671,(R Z6728 u47 47),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z186 1),Z3735,(R Z7679 u47 47),(R u1 Z186 1)⟩,⟨Z1163,(R (R (R Z4793 u14 14) u78 78) u114 114),Z1163,Z1163⟩,⟨Z1976,(R Z5803 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2809 53),Z6964,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3977 u14 14) u78 78),Z7835,(R u65 Z415 65)⟩,⟨Z1328,(R (R (R Z4896 u14 14) u78 78) u115 115),Z1328,Z1328⟩,⟨Z2141,Z6126,Z2141,Z2141⟩,⟨(R u57 Z2951 57),(R Z7140 u31 31),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4174,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u32 Z1501 32),Z5257,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2345,Z6418,Z2345,Z2345⟩,⟨(R u128 Z3199 128),(R Z7317 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,Z7518,(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z4679 u114 114),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1851 68),(R Z5698 u115 115),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2716 u114 114) u115 115),(R Z6826 u47 47),(R (R Z2716 u114 114) u115 115),(R (R Z2716 u114 114) u115 115)⟩⟩,⟨⟨Z264,Z3786,Z7708,Z264⟩,⟨(R u32 Z1191 32),(R (R Z4825 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2018,Z5835,Z2018,Z2018⟩,⟨Z2865,(R Z7001 u31 31),Z2865,Z2865⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4004 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1373 91),Z5076,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2219,Z6206,Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z7181,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5286 u114 114),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 Z2429 112),Z6486,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u128 (R u112 Z3293 112) 128),(R Z7389 u47 47),(R u128 (R u112 Z3293 112) 128),(R u128 (R u112 Z3293 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R Z7594 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1102,(R (R Z4752 u14 14) u78 78),Z1102,Z1102⟩,⟨(R u117 Z1905 117),Z5724,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2737 117),(R Z6898 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3830,Z7755,(R Z328 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z4855 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2051 u48 48),(R Z5994 u31 31),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u128 Z2903 128),(R Z7050 u47 47),(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4031 u14 14) u78 78) u115 115),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1405 32),(R Z5155 u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2242,Z6274,Z2242,Z2242⟩,⟨Z3086,Z7216,Z3086,Z3086⟩⟩,⟨⟨(R Z914 u114 114),Z4472,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u1 Z1663 1),Z5328,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u128 (R u112 Z2488 112) 128),Z6562,(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3691,Z7647,(R u68 Z163 68)⟩,⟨Z1125,(R (R Z4773 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1948,(R Z5766 u106 106),Z1948,Z1948⟩,⟨(R u53 Z2756 53),Z6926,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3873,(R Z7800 u47 47),(R u68 Z361 68)⟩,⟨Z1290,(R (R Z4873 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u112 Z2076 112),Z6062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4048 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1470 u31 31),Z5190,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2316 u47 47),Z6342,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7261 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z980 4),Z4520,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1760 u106 106),Z5533,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6638,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,Z7451,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7486 u47 47),(R u1 Z18 1)⟩,⟨(R u53 Z1032 53),(R Z4602 u115 115),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1818,(R Z5670 u106 106),Z1818,Z1818⟩,⟨Z2678,(R Z6755 u31 31),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z208 65),Z3741,Z7691,(R u65 Z208 65)⟩,⟨Z1172,(R (R Z4797 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1984,(R Z5808 u115 115),Z1984,Z1984⟩,⟨(R u53 Z2819 53),(R Z6973 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3982 u14 14) u78 78),(R Z7843 u47 47),(R u65 Z424 65)⟩,⟨Z1333,(R (R Z4900 u14 14) u78 78),Z1333,Z1333⟩,⟨Z2151,Z6142,Z2151,Z2151⟩,⟨(R u57 Z2955 57),Z7148,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4190,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1507,(R Z5262 u114 114),Z1507,Z1507⟩,⟨Z2353,Z6430,Z2353,Z2353⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7334 u31 31),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3589,Z7540,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1077,(R Z4688 u114 114),Z1077,Z1077⟩,⟨(R u68 Z1859 68),Z5702,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),Z6844,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z277,Z3794,(R Z7724 u47 47),Z277⟩,⟨(R u32 Z1202 32),(R (R Z4841 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2024,(R Z5861 u114 114),Z2024,Z2024⟩,⟨(R Z2883 u64 64),(R Z7007 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R (R Z4009 u14 14) u78 78) u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1377 91),Z5104,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2224,(R Z6222 u47 47),Z2224,Z2224⟩,⟨(R u121 Z3037 121),Z7189,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z864,Z4282,Z864,Z864⟩,⟨(R u91 Z1592 91),Z5291,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u112 Z2435 112),Z6509,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u128 (R u112 Z3302 112) 128),Z7401,(R u128 (R u112 Z3302 112) 128),(R u128 (R u112 Z3302 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3641,(R Z7615 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1108,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1108,Z1108⟩,⟨(R u117 Z1913 117),(R Z5742 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6906,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3837,(R Z7760 u47 47),(R Z333 u79 79)⟩,⟨(R u57 Z1254 57),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2055 u48 48),Z6010,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2914 57),Z7072,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4036 u14 14) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),Z5164,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2258,Z6294,Z2258,Z2258⟩,⟨(R u128 Z3091 128),(R Z7235 u47 47),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4490 u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1694 65),(R Z5378 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 (R u112 Z2492 112) 128),(R Z6582 u31 31),(R u128 (R u112 Z2492 112) 128),(R u128 (R u112 Z2492 112) 128)⟩,⟨Z3359,Z7434,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3707,(R Z7652 u31 31),(R u68 Z167 68)⟩,⟨Z1129,(R (R (R Z4778 u14 14) u78 78) u114 114),Z1129,Z1129⟩,⟨Z1961,(R (R Z5779 u106 106) u115 115),Z1961,Z1961⟩,⟨(R u53 Z2760 53),Z6935,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3877,Z7808,(R u68 Z371 68)⟩,⟨Z1299,(R (R (R Z4878 u14 14) u78 78) u115 115),Z1299,Z1299⟩,⟨(R u57 Z2089 57),Z6077,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2938 121),(R Z7115 u47 47),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z599,Z4127,Z599,Z599⟩,⟨Z1475,Z5207,Z1475,Z1475⟩,⟨(R Z2321 u47 47),Z6362,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3158,(R Z7275 u47 47),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z987 4),Z4546,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1765,Z5551,Z1765,Z1765⟩,⟨Z2582,Z6658,Z2582,Z2582⟩,⟨Z3425,(R Z7457 u31 31),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z7466,(R u1 Z5 1)⟩,⟨(R u68 Z1004 68),(R (R Z4570 u106 106) u115 115),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1787,(R (R Z5572 u114 114) u115 115),Z1787,Z1787⟩,⟨Z2635,Z6682,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z172 68),Z3721,Z7661,(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),(R (R Z4783 u14 14) u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1968,(R Z5787 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2783 117),Z6942,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3882,Z7818,(R u68 Z379 68)⟩,⟨Z1311,(R (R (R (R Z4889 u14 14) u78 78) u114 114) u115 115),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z6090 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R Z7125 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,Z4146,Z644,Z644⟩,⟨Z1487,(R Z5230 u115 115),Z1487,Z1487⟩,⟨Z2328,Z6378,Z2328,Z2328⟩,⟨(R Z3181 u64 64),Z7295,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3543,Z7507,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),Z4613,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1831 4),(R Z5682 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2689,Z6787,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z219 65),Z3775,(R Z7699 u31 31),(R u65 Z219 65)⟩,⟨Z1178,(R (R Z4817 u14 14) u78 78),Z1178,Z1178⟩,⟨Z2007,(R (R Z5823 u114 114) u115 115),Z2007,Z2007⟩,⟨(R u117 Z2835 117),(R Z6983 u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,(R (R Z3987 u14 14) u78 78),Z436,Z436⟩,⟨Z1338,Z5061,Z1338,Z1338⟩,⟨Z2161,(R Z6158 u47 47),Z2161,Z2161⟩,⟨(R (R Z2998 u106 106) u114 114),(R Z7164 u47 47),(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4210,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1518,(R Z5273 u106 106),Z1518,Z1518⟩,⟨(R (R Z2374 u14 14) u48 48),Z6456,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R u128 Z3243 128),(R Z7344 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,Z7576,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R Z4702 u115 115),Z1090,Z1090⟩,⟨Z1865,(R Z5709 u106 106),Z1865,Z1865⟩,⟨(R u53 Z2727 53),(R Z6871 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3806,(R Z7737 u31 31),(R u15 Z290 15)⟩,⟨Z1221,(R (R Z4847 u14 14) u78 78),Z1221,Z1221⟩,⟨Z2029,Z5962,Z2029,Z2029⟩,⟨(R u128 Z2896 128),(R Z7028 u47 47),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4017 u14 14) u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1388 91),Z5134,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2233,Z6242,Z2233,Z2233⟩,⟨(R Z3073 u64 64),Z7195,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z888,Z4312,Z888,Z888⟩,⟨(R u32 Z1618 32),(R Z5303 u115 115),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2453 u79 79),Z6526,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3649,Z7639,(R u4 Z155 4)⟩,⟨Z1117,(R (R Z4764 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1928,(R (R Z5755 u106 106) u114 114),Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z6913,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3860,(R Z7783 u31 31),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2064 112),Z6034,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2922 57),(R Z7079 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4041 u14 14) u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1430 91),Z5171,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2273 112),(R Z6314 u31 31),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u128 Z3097 128),Z7246,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u91 Z948 91),Z4498,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1712,(R (R Z5403 u114 114) u115 115),Z1712,Z1712⟩,⟨(R u128 (R u112 Z2497 112) 128),Z6606,(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,⟨Z3378,(R Z7441 u47 47),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,Z7475,(R u1 Z9 1)⟩,⟨(R u68 Z1012 68),(R Z4575 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,Z5654,Z1796,Z1796⟩,⟨Z2668,Z6716,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R Z7675 u47 47),(R u1 Z176 1)⟩,⟨Z1158,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1158,Z1158⟩,⟨Z1973,Z5793,Z1973,Z1973⟩,⟨Z2806,(R Z6950 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z3886,(R Z7827 u47 47),(R u1 Z392 1)⟩,⟨Z1325,(R (R (R Z4893 u14 14) u78 78) u114 114),Z1325,Z1325⟩,⟨Z2137,Z6110,Z2137,Z2137⟩,⟨(R u57 Z2948 57),Z7133,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4166 u114 114),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1498,(R Z5252 u114 114),Z1498,Z1498⟩,⟨Z2336,Z6402,Z2336,Z2336⟩,⟨(R u128 Z3196 128),Z7301,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,Z7512,(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R (R Z4674 u114 114) u115 115),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1837 4),(R Z5695 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2713 u114 114) u115 115),(R Z6803 u47 47),(R (R Z2713 u114 114) u115 115),(R (R Z2713 u114 114) u115 115)⟩⟩,⟨⟨(R Z250 u14 14),Z3782,(R Z7703 u31 31),(R Z250 u14 14)⟩,⟨Z1182,(R (R Z4822 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2013,(R Z5829 u115 115),Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R Z6992 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z3996 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1369 91),Z5070,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2212 u47 47),Z6182,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),Z7177,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4238,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1544,Z5281,Z1544,Z1544⟩,⟨(R u112 Z2388 112),Z6474,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u128 Z3247 128),(R Z7365 u31 31),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3619,(R Z7585 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1098,Z4722,Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5720 u115 115),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6879,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z311,Z3827,(R Z7745 u47 47),Z311⟩,⟨Z1231,(R (R Z4851 u14 14) u78 78),Z1231,Z1231⟩,⟨Z2040,Z5982,Z2040,Z2040⟩,⟨(R u128 Z2900 128),Z7042,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4026 u14 14) u78 78) u114 114),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1392 91),Z5145,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R u128 Z3083 128),(R Z7199 u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z901,Z4406,Z901,Z901⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5309,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u112 Z2485 112),Z6550,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3339,Z7423,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,Z7644,(R u68 Z160 68)⟩,⟨Z1122,(R (R Z4768 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1939,(R Z5760 u106 106),Z1939,Z1939⟩,⟨Z2753,Z6922,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z351 4),Z3864,(R (R Z7791 u31 31) u47 47),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4870 u14 14) u78 78) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2071 112),Z6050,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2930 121),(R Z7092 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4045 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1453,(R Z5186 u115 115),Z1453,Z1453⟩,⟨(R u112 Z2287 112),Z6330,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7257 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4506,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1734,Z5524,Z1734,Z1734⟩,⟨(R u112 Z2502 112),Z6622,(R u112 Z2502 112),(R u112 Z2502 112)⟩,⟨Z3413,Z7447,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7480 u47 47),(R u1 Z15 1)⟩,⟨Z1023,(R Z4586 u106 106),Z1023,Z1023⟩,⟨(R Z1815 u115 115),(R (R Z5667 u106 106) u115 115),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2672,Z6742,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z202 65),Z3737,(R Z7682 u47 47),(R u65 Z202 65)⟩,⟨Z1165,(R (R (R Z4794 u14 14) u78 78) u115 115),Z1165,Z1165⟩,⟨Z1977,(R Z5804 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2810 53),Z6965,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3978 u14 14) u78 78),(R Z7837 u47 47),(R u65 Z418 65)⟩,⟨Z1329,(R (R (R Z4897 u14 14) u78 78) u115 115),Z1329,Z1329⟩,⟨Z2145,Z6130,Z2145,Z2145⟩,⟨(R u57 Z2952 57),(R (R Z7142 u31 31) u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4175,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u32 Z1502 32),(R Z5258 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2346,Z6422,Z2346,Z2346⟩,⟨(R u128 Z3200 128),(R Z7329 u47 47),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,(R Z7528 u47 47),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z4680 u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1853 68),(R Z5699 u115 115),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u115 115),(R Z6830 u31 31),(R Z2717 u115 115),(R Z2717 u115 115)⟩⟩,⟨⟨Z270,Z3787,(R Z7715 u47 47),Z270⟩,⟨(R u32 Z1196 32),(R (R Z4838 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2021,Z5836,Z2021,Z2021⟩,⟨Z2878,(R Z7003 u31 31),Z2878,Z2878⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4005 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1374 91),(R Z5083 u115 115),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2220,Z6210,Z2220,Z2220⟩,⟨(R u121 Z3026 121),Z7182,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5287 u115 115),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2430 112),Z6494,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u128 (R u112 Z3296 112) 128),(R Z7392 u47 47),(R u128 (R u112 Z3296 112) 128),(R u128 (R u112 Z3296 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7601 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1104,(R (R Z4754 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u117 Z1907 117),(R Z5727 u115 115),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2738 117),Z6902,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3832,(R Z7756 u47 47),(R Z329 u79 79)⟩,⟨Z1235,(R (R Z4856 u14 14) u78 78),Z1235,Z1235⟩,⟨(R Z2052 u48 48),Z5998,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2904,(R Z7065 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4032 u14 14) u78 78) u115 115),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1407 32),Z5157,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2245,Z6278,Z2245,Z2245⟩,⟨Z3088,(R Z7224 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R Z915 u114 114),(R Z4474 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1680,(R Z5335 u115 115),Z1680,Z1680⟩,⟨(R u112 Z2489 112),(R Z6570 u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3353,Z7429,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3692,Z7648,(R u68 Z164 68)⟩,⟨Z1126,(R (R (R Z4774 u14 14) u78 78) u106 106),Z1126,Z1126⟩,⟨Z1949,(R (R (R Z5774 u106 106) u114 114) u115 115),Z1949,Z1949⟩,⟨(R u53 Z2757 53),Z6928,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3874,Z7803,(R u68 Z365 68)⟩,⟨Z1293,(R (R Z4874 u14 14) u78 78),Z1293,Z1293⟩,⟨Z2079,(R Z6066 u31 31),Z2079,Z2079⟩,⟨(R u121 Z2934 121),(R Z7109 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4122,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1471 u31 31),Z5191,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2318 u47 47),Z6350,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7262 u31 31) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z982 4),(R Z4530 u114 114),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5534,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6642 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R Z7453 u31 31),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7495,(R u65 Z20 65)⟩,⟨(R u53 Z1033 53),(R Z4604 u115 115),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1822 4),(R Z5671 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2679,(R Z6761 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z212 65),Z3743,Z7693,(R u65 Z212 65)⟩,⟨Z1174,(R (R Z4798 u14 14) u78 78),Z1174,Z1174⟩,⟨(R Z1998 u47 47),(R Z5809 u115 115),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2820 53),Z6976,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3983 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1334,(R (R Z4901 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2154,Z6145,Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R Z7149 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4198,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1509,Z5265,Z1509,Z1509⟩,⟨Z2354,Z6434,Z2354,Z2354⟩,⟨(R (R Z3233 u31 31) u64 64),Z7337,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3591,Z7542,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1081,(R Z4694 u115 115),Z1081,Z1081⟩,⟨(R u68 Z1860 68),Z5705,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2723 53),(R Z6845 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3797,(R Z7727 u47 47),(R Z279 u78 78)⟩,⟨Z1205,(R (R (R Z4843 u14 14) u78 78) u114 114),Z1205,Z1205⟩,⟨Z2025,(R Z5866 u115 115),Z2025,Z2025⟩,⟨(R Z2885 u64 64),(R Z7013 u47 47),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4010 u14 14) u78 78) u106 106),Z493,Z493⟩,⟨(R u91 Z1379 91),Z5107,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2225,(R Z6224 u47 47),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7190,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z879,(R Z4290 u114 114),Z879,Z879⟩,⟨Z1594,(R (R Z5298 u114 114) u115 115),Z1594,Z1594⟩,⟨Z2438,Z6510,Z2438,Z2438⟩,⟨(R u128 (R u112 Z3304 112) 128),(R Z7402 u31 31),(R u128 (R u112 Z3304 112) 128),(R u128 (R u112 Z3304 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3642,Z7633,(R u4 Z145 4)⟩,⟨Z1110,(R (R Z4759 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u117 Z1914 117),(R Z5745 u115 115),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6907,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z334,Z3841,(R Z7763 u47 47),Z334⟩,⟨(R Z1256 u27 27),(R (R (R Z4860 u14 14) u78 78) u106 106),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2056 u48 48),Z6014,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2917 57),(R Z7073 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4037 u14 14) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),(R Z5167 u115 115),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2264 u48 48),Z6298,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3092,Z7236,Z3092,Z3092⟩⟩,⟨⟨Z940,(R Z4491 u114 114),Z940,Z940⟩,⟨(R u65 Z1698 65),(R Z5379 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2493 112),(R (R Z6590 u31 31) u47 47),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3372,(R Z7435 u31 31),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3710,(R Z7655 u31 31),(R u68 Z168 68)⟩,⟨Z1130,(R (R (R Z4779 u14 14) u78 78) u115 115),Z1130,Z1130⟩,⟨Z1962,(R (R Z5780 u106 106) u115 115),Z1962,Z1962⟩,⟨(R u53 Z2761 53),(R Z6937 u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3878,(R Z7809 u47 47),(R u68 Z372 68)⟩,⟨Z1300,(R (R Z4879 u14 14) u78 78),Z1300,Z1300⟩,⟨(R u57 Z2095 57),Z6078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),(R Z7119 u31 31),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4133,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨Z1476,Z5223,Z1476,Z1476⟩,⟨Z2322,(R Z6366 u31 31),Z2322,Z2322⟩,⟨Z3177,(R Z7280 u47 47),Z3177,Z3177⟩⟩,⟨⟨(R u4 Z989 4),Z4551,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1773,(R Z5554 u115 115),Z1773,Z1773⟩,⟨Z2585,(R Z6662 u47 47),Z2585,Z2585⟩,⟨Z3427,(R (R Z7458 u31 31) u47 47),Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z7470,(R u1 Z6 1)⟩,⟨(R u68 Z1006 68),(R (R Z4572 u106 106) u115 115),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1788,(R Z5579 u115 115),Z1788,Z1788⟩,⟨Z2639,(R Z6690 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u68 Z173 68),Z3722,Z7663,(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),(R (R Z4785 u14 14) u78 78),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1969,(R Z5788 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2787 117),(R Z6943 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z384,Z3883,Z7821,Z384⟩,⟨Z1313,(R (R (R Z4890 u14 14) u78 78) u114 114),Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z6094,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R Z7128 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z645,(R Z4150 u106 106),Z645,Z645⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨Z2330,Z6382,Z2330,Z2330⟩,⟨(R Z3182 u64 64),Z7296,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7508,(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z4630 u115 115),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1833 4),Z5686,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2690,(R Z6790 u47 47),Z2690,Z2690⟩⟩,⟨⟨Z225,Z3776,(R Z7700 u31 31),Z225⟩,⟨Z1179,(R (R Z4818 u14 14) u78 78),Z1179,Z1179⟩,⟨Z2008,(R Z5825 u114 114),Z2008,Z2008⟩,⟨(R u117 Z2836 117),Z6988,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,(R (R Z3988 u14 14) u78 78),Z440,Z440⟩,⟨Z1339,(R Z5063 u106 106),Z1339,Z1339⟩,⟨Z2189,Z6162,Z2189,Z2189⟩,⟨Z2999,(R Z7167 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4214 u106 106),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1531,(R Z5275 u106 106),Z1531,Z1531⟩,⟨(R u112 Z2376 112),(R Z6457 u31 31),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u128 Z3244 128),(R Z7350 u47 47),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,Z7578,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z4704 u115 115),Z1093,Z1093⟩,⟨Z1871,(R Z5715 u106 106),Z1871,Z1871⟩,⟨(R u53 Z2728 53),Z6874,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z296 15),Z3809,(R (R Z7738 u31 31) u47 47),(R u15 Z296 15)⟩,⟨Z1224,(R (R Z4848 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨Z2897,(R Z7031 u47 47),Z2897,Z2897⟩⟩,⟨⟨Z523,(R (R Z4018 u14 14) u78 78),Z523,Z523⟩,⟨(R u91 Z1389 91),Z5136,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2236,Z6246,Z2236,Z2236⟩,⟨(R Z3074 u64 64),Z7196,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z890,Z4379,Z890,Z890⟩,⟨(R u32 Z1620 32),(R Z5304 u115 115),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2481 112),Z6538,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3325,Z7419,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3651,(R Z7640 u47 47),(R u4 Z156 4)⟩,⟨Z1119,(R (R Z4765 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1931,(R (R Z5756 u106 106) u115 115),Z1931,Z1931⟩,⟨(R u117 Z2750 117),(R Z6914 u47 47),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3861,(R (R Z7784 u31 31) u47 47),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2065 112),Z6038,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2927 57),Z7083,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4042 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1436,(R Z5182 u114 114),Z1436,Z1436⟩,⟨(R u112 Z2274 112),Z6318,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3098,(R Z7248 u31 31),Z3098,Z3098⟩⟩,⟨⟨(R u91 Z954 91),Z4499,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1720,(R Z5404 u114 114),Z1720,Z1720⟩,⟨(R u112 Z2498 112),Z6610,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3380,Z7442,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3498,(R Z7476 u47 47),(R u1 Z11 1)⟩,⟨(R u68 Z1013 68),(R Z4578 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1802,Z5661,Z1802,Z1802⟩,⟨Z2669,(R Z6722 u31 31),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z180 1),Z3732,Z7676,(R u1 Z180 1)⟩,⟨Z1160,(R (R Z4790 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1974,Z5794,Z1974,Z1974⟩,⟨(R u53 Z2807 53),Z6953,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z3894 u14 14) u78 78),Z7833,(R u1 Z398 1)⟩,⟨Z1326,(R (R (R Z4894 u14 14) u78 78) u115 115),Z1326,Z1326⟩,⟨Z2138,Z6114,Z2138,Z2138⟩,⟨(R u57 Z2949 57),(R Z7134 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4167 u114 114),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1499,Z5254,Z1499,Z1499⟩,⟨Z2342,Z6406,Z2342,Z2342⟩,⟨(R u128 Z3197 128),Z7303,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7513 u31 31),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R (R Z4676 u114 114) u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1838 4),(R Z5696 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R (R Z2714 u114 114) u115 115),Z6819,(R (R Z2714 u114 114) u115 115),(R (R Z2714 u114 114) u115 115)⟩⟩,⟨⟨Z251,Z3783,Z7706,Z251⟩,⟨(R u32 Z1184 32),(R (R Z4823 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2014,(R Z5830 u115 115),Z2014,Z2014⟩,⟨(R Z2857 u115 115),Z6997,(R Z2857 u115 115),(R Z2857 u115 115)⟩⟩,⟨⟨Z464,(R (R Z4001 u14 14) u78 78),Z464,Z464⟩,⟨(R u91 Z1370 91),Z5071,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2215 u47 47),Z6194,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3010 57),Z7178,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z819 1),Z4242,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5282,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6478,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3263,(R (R Z7367 u31 31) u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,Z7586,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,Z4723,Z1100,Z1100⟩,⟨(R u117 Z1900 117),Z5722,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2735 53),(R Z6892 u31 31),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3828,Z7746,Z317⟩,⟨(R Z1232 u96 96),(R (R (R Z4853 u14 14) u78 78) u114 114),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2042,Z5986,Z2042,Z2042⟩,⟨Z2901,(R Z7044 u31 31),Z2901,Z2901⟩⟩,⟨⟨Z546,(R (R (R Z4029 u14 14) u78 78) u115 115),Z546,Z546⟩,⟨(R u91 Z1393 91),Z5146,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2240,Z6266,Z2240,Z2240⟩,⟨(R u128 Z3084 128),(R Z7206 u31 31),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z911,Z4410,Z911,Z911⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5310,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z6553,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,⟨Z3341,Z7424,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,Z7645,(R u68 Z161 68)⟩,⟨Z1123,(R (R Z4770 u14 14) u78 78),Z1123,Z1123⟩,⟨Z1942,(R (R Z5763 u106 106) u115 115),Z1942,Z1942⟩,⟨(R u53 Z2754 53),(R Z6923 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3866,(R (R Z7794 u31 31) u47 47),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z4871 u14 14) u78 78) u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2072,Z6054,Z2072,Z2072⟩,⟨(R u121 Z2931 121),Z7103,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4046 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1464,Z5188,Z1464,Z1464⟩,⟨(R Z2292 u106 106),Z6334,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7259 u31 31),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z976 4),(R Z4514 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1736,(R Z5526 u114 114),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6630,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3415,Z7449,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,Z7481,(R u1 Z16 1)⟩,⟨(R u53 Z1027 53),(R Z4598 u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1816 u115 115),(R Z5668 u106 106),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨Z2673,Z6744,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z206 65),Z3738,Z7683,(R u65 Z206 65)⟩,⟨Z1167,(R (R Z4795 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1978,(R Z5806 u114 114),Z1978,Z1978⟩,⟨(R u53 Z2817 53),Z6971,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3980 u14 14) u78 78),Z7838,(R u65 Z421 65)⟩,⟨Z1330,(R (R Z4898 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2147,(R Z6134 u31 31),Z2147,Z2147⟩,⟨(R u57 Z2953 57),(R Z7143 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4178,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u32 Z1504 32),Z5259,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2347,Z6425,Z2347,Z2347⟩,⟨Z3209,Z7332,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R (R Z7536 u31 31) u47 47),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z4684 u114 114),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1854 68),(R Z5700 u115 115),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u114 114),(R Z6836 u47 47),(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R Z275 u78 78),Z3789,(R Z7720 u47 47),(R Z275 u78 78)⟩,⟨(R u32 Z1197 32),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,(R (R Z5854 u114 114) u115 115),Z2022,Z2022⟩,⟨(R Z2880 u64 64),(R Z7005 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4006 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1375 91),Z5087,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2222,Z6214,Z2222,Z2222⟩,⟨(R u121 Z3028 121),Z7184,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5288,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u112 Z2432 112),Z6502,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u128 (R u112 Z3298 112) 128),(R Z7395 u47 47),(R u128 (R u112 Z3298 112) 128),(R u128 (R u112 Z3298 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3635,(R (R Z7602 u31 31) u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z4756 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u117 Z1909 117),Z5729,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),Z6904,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z330,Z3833,Z7757,Z330⟩,⟨(R u57 Z1242 57),(R (R Z4857 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z6002,Z2053,Z2053⟩,⟨(R u128 Z2905 128),Z7068,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4033 u14 14) u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1412 32),Z5161,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2246,(R Z6282 u47 47),Z2246,Z2246⟩,⟨(R u128 Z3089 128),Z7228,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4475 u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1689 65),Z5372,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z6577 u31 31),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,⟨Z3355,(R Z7431 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3694,(R Z7649 u47 47),(R u68 Z165 68)⟩,⟨Z1127,(R (R Z4775 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1954,(R (R Z5775 u106 106) u114 114),Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R Z6929 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3875,(R Z7805 u47 47),(R u68 Z366 68)⟩,⟨Z1294,(R (R Z4875 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u121 Z2936 121),Z7112,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4125,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1473 u31 31),Z5199,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2319 u47 47),Z6354,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7263 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z984 4),(R Z4534 u115 115),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5540,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2576,Z6646,Z2576,Z2576⟩,⟨Z3422,(R Z7455 u31 31),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7502,(R u65 Z21 65)⟩,⟨(R u53 Z1036 53),Z4606,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1825 4),(R Z5675 u115 115),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2680,(R Z6776 u47 47),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z213 65),Z3746,(R Z7694 u47 47),(R u65 Z213 65)⟩,⟨Z1175,(R (R Z4814 u14 14) u78 78),Z1175,Z1175⟩,⟨Z2000,(R Z5810 u115 115),Z2000,Z2000⟩,⟨(R u53 Z2821 53),(R Z6979 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3984 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1335,(R (R Z4902 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2157,Z6146,Z2157,Z2157⟩,⟨(R u121 Z2973 121),(R Z7155 u47 47),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4199,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u32 Z1511 32),Z5266,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2356,Z6442,Z2356,Z2356⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7338,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3593,Z7567,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1084,(R Z4696 u115 115),Z1084,Z1084⟩,⟨(R u68 Z1862 68),Z5706,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2724 53),Z6846,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3799,(R Z7733 u31 31),(R Z280 u78 78)⟩,⟨Z1209,(R (R (R Z4844 u14 14) u78 78) u115 115),Z1209,Z1209⟩,⟨Z2026,Z5869,Z2026,Z2026⟩,⟨(R u128 Z2890 128),Z7017,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u15 Z500 15),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u91 Z1384 91),(R Z5110 u115 115),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2226,Z6226,Z2226,Z2226⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7191,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z882,(R Z4294 u115 115),Z882,Z882⟩,⟨(R u91 Z1597 91),(R Z5299 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2439,Z6514,Z2439,Z2439⟩,⟨(R u128 (R u112 Z3307 112) 128),Z7407,(R u128 (R u112 Z3307 112) 128),(R u128 (R u112 Z3307 112) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3644,(R Z7634 u31 31),(R u4 Z152 4)⟩,⟨Z1113,(R (R Z4760 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u117 Z1917 117),Z5748,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z6908 u31 31),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,Z7764,(R u4 Z335 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z4862 u14 14) u78 78) u106 106) u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2058 112),(R Z6018 u47 47),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2918 57),Z7074,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4038 u14 14) u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1423 91),Z5168,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2266,Z6302,Z2266,Z2266⟩,⟨Z3094,(R Z7239 u31 31),Z3094,Z3094⟩⟩,⟨⟨(R Z941 u27 27),(R Z4492 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u65 Z1700 65),(R Z5381 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u128 (R u112 Z2494 112) 128),(R (R Z6592 u31 31) u47 47),(R u128 (R u112 Z2494 112) 128),(R u128 (R u112 Z2494 112) 128)⟩,⟨Z3373,Z7438,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,(R Z7656 u31 31),(R u68 Z169 68)⟩,⟨Z1132,(R (R Z4780 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1963,(R Z5783 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2762 53),Z6939,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3879,Z7810,(R u68 Z373 68)⟩,⟨Z1302,(R (R Z4880 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u57 Z2102 57),Z6082,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2940 121),Z7120,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z613 15),Z4134,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1479,(R Z5225 u106 106),Z1479,Z1479⟩,⟨Z2323,Z6370,Z2323,Z2323⟩,⟨Z3178,(R Z7284 u47 47),Z3178,Z3178⟩⟩,⟨⟨(R u4 Z990 4),(R Z4556 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1776,Z5557,Z1776,Z1776⟩,⟨Z2619,Z6666,Z2619,Z2619⟩,⟨Z3430,(R Z7459 u31 31),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R Z7471 u47 47),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R Z4573 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,Z5582,Z1789,Z1789⟩,⟨Z2666,Z6694,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3725,Z7665,(R u68 Z174 68)⟩,⟨(R Z1154 u31 31),(R (R Z4787 u14 14) u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1971,(R Z5791 u115 115),Z1971,Z1971⟩,⟨(R u117 Z2788 117),Z6944,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z3884,(R Z7824 u47 47),Z387⟩,⟨Z1316,(R (R (R Z4891 u14 14) u78 78) u114 114),Z1316,Z1316⟩,⟨(R u121 Z2128 121),Z6102,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z7129,Z2946,Z2946⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4151 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1496,(R Z5248 u106 106),Z1496,Z1496⟩,⟨Z2332,Z6386,Z2332,Z2332⟩,⟨Z3183,(R Z7298 u31 31),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3557,(R Z7509 u47 47),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z4634,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1834 4),(R (R Z5693 u114 114) u115 115),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2691,Z6794,Z2691,Z2691⟩⟩,⟨⟨Z228,Z3778,(R Z7701 u31 31),Z228⟩,⟨Z1180,(R (R (R Z4820 u14 14) u78 78) u114 114),Z1180,Z1180⟩,⟨Z2010,(R Z5827 u114 114),Z2010,Z2010⟩,⟨(R u117 Z2846 117),(R Z6989 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z450,(R (R Z3993 u14 14) u78 78),Z450,Z450⟩,⟨Z1340,Z5064,Z1340,Z1340⟩,⟨Z2198,Z6170,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7168,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4230 u114 114),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1533,(R Z5279 u114 114),Z1533,Z1533⟩,⟨(R u112 Z2377 112),Z6462,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u128 Z3245 128),(R Z7353 u31 31),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,(R Z7579 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1096,Z4714,Z1096,Z1096⟩,⟨(R u53 Z1874 53),(R Z5716 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),(R Z6875 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3823,Z7743,(R u15 Z301 15)⟩,⟨(R Z1229 u96 96),(R (R (R Z4849 u14 14) u78 78) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z5970,Z2033,Z2033⟩,⟨Z2898,(R Z7034 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4020 u14 14) u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1390 91),Z5137,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2237,Z6254,Z2237,Z2237⟩,⟨(R Z3075 u64 64),Z7197,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z892,(R Z4382 u106 106),Z892,Z892⟩,⟨(R u32 Z1623 32),(R Z5306 u115 115),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u128 (R u112 Z2483 112) 128),Z6542,(R u128 (R u112 Z2483 112) 128),(R u128 (R u112 Z2483 112) 128)⟩,⟨Z3331,(R Z7420 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3675,Z7641,(R u4 Z157 4)⟩,⟨Z1120,(R (R Z4766 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1935,(R Z5758 u106 106),Z1935,Z1935⟩,⟨(R u117 Z2751 117),Z6920,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3862,(R Z7787 u31 31),(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z4867 u14 14) u78 78) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2067 112),Z6042,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2928 57),Z7084,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4043 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1446 u96 96),(R Z5183 u115 115),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2275 112),Z6322,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3102,Z7253,Z3102,Z3102⟩⟩,⟨⟨(R Z966 u115 115),Z4502,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1724,Z5415,Z1724,Z1724⟩,⟨(R u128 (R u112 Z2499 112) 128),Z6614,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,⟨Z3385,(R Z7444 u31 31),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7477,(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),(R Z4580 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1813,(R Z5663 u106 106),Z1813,Z1813⟩,⟨Z2670,Z6725,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z182 1),Z3733,Z7678,(R u1 Z182 1)⟩,⟨Z1161,(R (R Z4791 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1975,(R (R Z5802 u114 114) u115 115),Z1975,Z1975⟩,⟨(R u53 Z2808 53),Z6960,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3907,(R Z7834 u47 47),(R u1 Z404 1)⟩,⟨Z1327,(R (R (R Z4895 u14 14) u78 78) u115 115),Z1327,Z1327⟩,⟨Z2140,Z6122,Z2140,Z2140⟩,⟨(R u57 Z2950 57),Z7135,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4170 u115 115),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,Z5256,Z1500,Z1500⟩,⟨Z2344,(R Z6414 u31 31),Z2344,Z2344⟩,⟨(R u128 Z3198 128),(R Z7304 u47 47),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3568,Z7514,(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z4678 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1848 68),(R Z5697 u114 114),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2715 u114 114) u115 115),Z6821,(R (R Z2715 u114 114) u115 115),(R (R Z2715 u114 114) u115 115)⟩⟩,⟨⟨(R Z254 u14 14),Z3784,Z7707,(R Z254 u14 14)⟩,⟨Z1186,(R (R Z4824 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2016,Z5833,Z2016,Z2016⟩,⟨Z2859,(R Z6998 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4002 u14 14) u78 78),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u91 Z1372 91),Z5074,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2217,Z6202,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R Z7179 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4246,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1548 u96 96),Z5284,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 Z2428 112),(R Z6482 u47 47),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u128 Z3291 128),(R Z7385 u47 47),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3627,Z7593,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R Z4751 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u117 Z1903 117),Z5723,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2736 53),Z6897,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z323,Z3829,(R Z7751 u47 47),Z323⟩,⟨(R Z1233 u96 96),(R (R (R Z4854 u14 14) u78 78) u115 115),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2046,Z5990,Z2046,Z2046⟩,⟨(R u128 Z2902 128),Z7048,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4030 u14 14) u78 78) u115 115),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨(R u128 Z3085 128),(R Z7212 u47 47),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R Z913 u114 114),Z4414,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5311,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u112 Z2487 112),Z6554,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3351,(R Z7425 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3690,Z7646,(R u68 Z162 68)⟩,⟨Z1124,(R (R Z4772 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1945,(R Z5764 u106 106),Z1945,Z1945⟩,⟨(R u53 Z2755 53),Z6925,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3868,Z7797,(R u4 Z353 4)⟩,⟨Z1288,(R (R Z4872 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u112 Z2073 112),Z6058,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2932 121),(R Z7104 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4047 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1469 u31 31),Z5189,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2295,(R Z6338 u47 47),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7260 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z978 4),Z4518,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1738,(R Z5532 u106 106),Z1738,Z1738⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6634,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3417,(R Z7450 u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3527,(R Z7483 u47 47),(R u1 Z17 1)⟩,⟨(R u53 Z1030 53),(R Z4600 u114 114),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1817 u115 115),(R Z5669 u106 106),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨Z2677,(R Z6745 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z207 65),Z3739,(R Z7688 u31 31),(R u65 Z207 65)⟩,⟨Z1169,(R (R Z4796 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1981,(R Z5807 u115 115),Z1981,Z1981⟩,⟨(R u53 Z2818 53),Z6972,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3981 u14 14) u78 78),(R Z7840 u47 47),(R u65 Z422 65)⟩,⟨Z1331,(R (R Z4899 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2149,Z6138,Z2149,Z2149⟩,⟨(R u57 Z2954 57),Z7146,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4182,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,Z5260,Z1505,Z1505⟩,⟨Z2348,Z6426,Z2348,Z2348⟩,⟨Z3211,Z7333,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z35,Z3586,(R Z7537 u31 31),Z35⟩,⟨Z1076,(R Z4686 u114 114),Z1076,Z1076⟩,⟨(R u68 Z1857 68),(R Z5701 u115 115),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2721 53),(R Z6839 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3791,Z7723,(R Z276 u78 78)⟩,⟨(R u32 Z1200 32),(R (R Z4840 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2023,(R (R Z5856 u114 114) u115 115),Z2023,Z2023⟩,⟨(R Z2881 u64 64),(R (R Z7006 u31 31) u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4008 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1376 91),Z5103,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z6218,Z2223,Z2223⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7185 u47 47),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z859,(R Z4274 u106 106),Z859,Z859⟩,⟨(R u91 Z1590 91),Z5289,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u112 Z2433 112),Z6506,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u128 Z3301 128),Z7400,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3637,Z7606,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1107,(R (R Z4757 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u117 Z1911 117),Z5730,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),Z6905,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3835,Z7759,(R Z332 u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z4858 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2054 u48 48),Z6006,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2908,Z7071,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4034 u14 14) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1413 32),Z5163,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2256,Z6286,Z2256,Z2256⟩,⟨(R u128 Z3090 128),(R Z7229 u31 31),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z917,Z4480,Z917,Z917⟩,⟨(R u65 Z1692 65),(R (R Z5376 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2491 112),(R Z6578 u31 31),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3696,Z7650,(R u68 Z166 68)⟩,⟨Z1128,(R (R Z4776 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1957,(R (R Z5776 u106 106) u114 114),Z1957,Z1957⟩,⟨(R u53 Z2759 53),Z6934,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3876,Z7806,(R u68 Z367 68)⟩,⟨Z1296,(R (R (R Z4877 u14 14) u78 78) u114 114),Z1296,Z1296⟩,⟨(R u57 Z2086 57),Z6074,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2937 121),Z7114,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z595,Z4126,Z595,Z595⟩,⟨Z1474,Z5200,Z1474,Z1474⟩,⟨Z2320,Z6358,Z2320,Z2320⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7269 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5547 u106 106),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2581,Z6654,Z2581,Z2581⟩,⟨Z3424,(R Z7456 u31 31),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7503 u31 31),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),Z4608,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1827 4),Z5678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2681,Z6783,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z214 65),Z3756,(R Z7697 u31 31),(R u65 Z214 65)⟩,⟨Z1176,(R (R Z4815 u14 14) u78 78),Z1176,Z1176⟩,⟨(R Z2001 u47 47),Z5812,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z6980,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3985 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1336,(R (R Z4903 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2159,Z6150,Z2159,Z2159⟩,⟨(R u121 Z2976 121),Z7159,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4206,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u32 Z1513 32),(R Z5269 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2365,Z6450,Z2365,Z2365⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7339,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3594,Z7568,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R Z4698 u115 115),Z1087,Z1087⟩,⟨(R u68 Z1863 68),Z5707,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2725 53),(R (R Z6853 u31 31) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,Z3800,(R Z7735 u31 31),Z281⟩,⟨Z1211,(R (R Z4845 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2027,Z5954,Z2027,Z2027⟩,⟨(R u128 Z2893 128),(R Z7019 u47 47),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u15 Z506 15),(R (R Z4013 u14 14) u78 78),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u91 Z1385 91),Z5113,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2228,Z6234,Z2228,Z2228⟩,⟨Z3052,Z7192,Z3052,Z3052⟩⟩,⟨⟨Z885,Z4298,Z885,Z885⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5300 u114 114),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2441,Z6518,Z2441,Z2441⟩,⟨(R u128 (R Z3312 u96 96) 128),Z7412,(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3645,Z7635,(R u4 Z153 4)⟩,⟨Z1114,(R (R (R Z4762 u14 14) u78 78) u114 114),Z1114,Z1114⟩,⟨Z1919,Z5750,Z1919,Z1919⟩,⟨(R u117 Z2747 117),Z6910,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3858,(R (R Z7773 u31 31) u47 47),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z4863 u14 14) u78 78) u106 106) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z6022,Z2059,Z2059⟩,⟨(R u57 Z2920 57),Z7077,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4039 u14 14) u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1424 91),Z5169,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2267 u48 48),Z6306,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u128 Z3095 128),Z7243,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4494 u115 115),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u65 Z1703 65),(R Z5392 u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 Z2495 112),(R Z6594 u31 31),(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3375,Z7439,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,(R (R Z7657 u31 31) u47 47),(R u68 Z170 68)⟩,⟨Z1135,(R (R Z4781 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1965,(R Z5784 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2763 53),Z6940,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3880,(R Z7812 u47 47),(R u68 Z377 68)⟩,⟨Z1305,(R (R Z4881 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6086,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z7123,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4142,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1481,Z5227,Z1481,Z1481⟩,⟨Z2325,Z6374,Z2325,Z2325⟩,⟨(R Z3179 u64 64),(R Z7287 u47 47),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4566 u106 106) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1777,(R Z5560 u114 114),Z1777,Z1777⟩,⟨Z2623,Z6674,Z2623,Z2623⟩,⟨Z3460,Z7463,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38444 ok38444)
