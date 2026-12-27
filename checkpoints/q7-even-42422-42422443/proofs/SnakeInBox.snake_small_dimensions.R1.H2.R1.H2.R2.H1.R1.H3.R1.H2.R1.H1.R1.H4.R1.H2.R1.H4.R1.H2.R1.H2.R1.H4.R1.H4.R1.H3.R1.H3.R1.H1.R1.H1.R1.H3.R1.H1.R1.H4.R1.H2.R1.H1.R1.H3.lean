import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s20288 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144030862041055260) (lf 155655) (lf 155655)) (node (lf 15637815465) (lf 1022401787203895308) (lf 15637815465) (lf 15637815465)) (node (lf 14564384921) (lf 7010483408616565243930) (lf 14564384921) (lf 14564384921)) (lf 3277083)) (node (node (lf 94567463469188) (lf 1144001175227154462) (lf 94567463469188) (lf 94567463469188)) (node (lf 1450033) (lf 16846127198) (lf 1450033) (lf 1450033)) (node (lf 7047258185) (lf 7231952429390097743908) (lf 7047258185) (lf 7047258185)) (lf 3318163)) (node (node (lf 5972959257) (lf 138550545711156) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150619963546) (lf 140752253452300) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2105521) (lf 972886383780364358) (lf 2105521) (lf 2105521)) (lf 86870478913566)) (node (node (lf 105014031999119) (lf 139653412798566) (lf 105014031999119) (lf 105014031999119)) (node (lf 1663051) (lf 1153009475469443092) (lf 1663051) (lf 1663051)) (lf 1040507) (lf 139646903238734))) (node (node (node (lf 1597603) (lf 7895981169550786134046) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 138003474448404) (lf 12550758563) (lf 12550758563)) (node (lf 69825364418639) (lf 855787293628678170) (lf 69825364418639) (lf 69825364418639)) (lf 3375405)) (node (node (lf 1204243) (lf 125355869110316) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 6789068428839538032652) (lf 12550824099) (lf 12550824099)) (node (lf 109412288176133264657432618) (lf 1153025969352065062) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359091)) (node (node (lf 50031738724379) (lf 7896161325630509187124) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 693632414249074702) (lf 4228243487) (lf 4228243487)) (node (lf 2007267) (lf 120959567380550) (lf 2007267) (lf 2007267)) (lf 1035922481221517356)) (node (node (lf 11476967587) (lf 9371909862027747311674) (lf 11476967587) (lf 11476967587)) (node (lf 6107619411) (lf 7969876226739257507860) (lf 6107619411) (lf 6107619411)) (lf 9445872513900345131228) (lf 810734797835190300))) (node (node (node (lf 1237127) (lf 102265185058846) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 137999447474208) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 843875) (lf 1153011675298037792) (lf 843875) (lf 843875)) (lf 3522875)) (node (node (lf 29139004497941) (lf 9371909854331165917228) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 1153006176397639692) (lf 103915996881045) (lf 103915996881045)) (node (lf 7315693613) (lf 140750106263600) (lf 7315693613) (lf 7315693613)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 139650460008506) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228325409) (lf 7010591488410552565774) (lf 4228325409) (lf 4228325409)) (lf 958565) (lf 954862085975212084)) (node (node (lf 125906229469349) (lf 139646433181772) (lf 125906229469349) (lf 125906229469349)) (node (lf 119311307530389) (lf 7010483406417541988374) (lf 119311307530389) (lf 119311307530389)) (lf 1148555360443678910) (lf 98961147199516))) (node (node (node (lf 5033385995) (lf 86866653708318) (lf 5033385995) (lf 5033385995)) (node (lf 97318524510351) (lf 16846127292) (lf 97318524510351) (lf 97318524510351)) (node (lf 9003056068993060733092) (lf 103364831199264) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3424597)) (node (node (lf 118207768879251) (lf 95663552036910) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 7305739392490930634764) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 855785090578890808) (lf 7449731119) (lf 7449731119)) (lf 1089564)) (node (node (lf 34636696870927) (lf 14227816532) (lf 34636696870927) (lf 34636696870927)) (node (lf 55531042086981) (lf 6789077440436839301140) (lf 55531042086981) (lf 55531042086981)) (lf 1040503) (lf 16912523388)) (node (node (lf 3288670247) (lf 963886874530332756) (lf 3288670247) (lf 3288670247)) (node (lf 103367511432038939215151174) (lf 120958896750614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195149) (lf 954865381221548060)))) (node (node (node (node (lf 286739) (lf 125351037190172) (lf 286739) (lf 286739)) (node (lf 3154485291) (lf 1022413881831981068) (lf 3154485291) (lf 3154485291)) (node (lf 12765696389844703002650) (lf 720660609083113498) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3522845)) (node (node (lf 81604190059559036492267526) (lf 783720899202629676) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524526761) (lf 17181925596) (lf 97318524526761) (lf 97318524526761)) (node (lf 15638241449) (lf 103365099634724) (lf 15638241449) (lf 15638241449)) (lf 3457381)) (node (node (lf 12416393367) (lf 8412553066105004310580) (lf 12416393367) (lf 12416393367)) (node (lf 139100906021045) (lf 5682272792713718054926) (lf 139100906021045) (lf 139100906021045)) (node (lf 958547) (lf 14765490270) (lf 958547) (lf 958547)) (lf 1026907583170199557)) (node (node (lf 855771900802187406) (lf 963872580610654266) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13624688778) (lf 1153018271562596372) (lf 13624688778) (lf 13624688778)) (lf 2089211) (lf 1035944471454072916))) (node (node (node (lf 303109) (lf 95668115193886) (lf 303109) (lf 303109)) (node (lf 11068262641749675245580) (lf 1022435872735952918) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1810649) (lf 140750106083354) (lf 1810649) (lf 1810649)) (lf 3457327)) (node (node (lf 10134659219) (lf 837764094731173932) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 990873291277369356) (lf 31339638464533) (lf 31339638464533)) (node (lf 1941707) (lf 846777896827027504) (lf 1941707) (lf 1941707)) (lf 3539315)) (node (node (lf 102815008776331) (lf 9371909858729212428340) (lf 102815008776331) (lf 102815008776331)) (node (lf 69823216705567) (lf 7010483402019495477262) (lf 69823216705567) (lf 69823216705567)) (node (lf 2023651) (lf 17181671518) (lf 2023651) (lf 2023651)) (lf 11678031918)) (node (node (lf 8338730055520019054755) (lf 9371972912422530613306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 120956211937300) (lf 14295916739) (lf 14295916739)) (lf 9335178535360133824700) (lf 86866653331484))) (node (node (node (lf 598023) (lf 117658348077086) (lf 598023) (lf 598023)) (node (lf 1433647) (lf 124809335046180) (lf 1433647) (lf 1433647)) (node (lf 1859747) (lf 7969786161343779700768) (lf 1859747) (lf 1859747)) (lf 3522881)) (node (node (lf 83418980840614172431630340) (lf 7822230230848925761582) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 7969714092754625363980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1941733) (lf 990899681972748336) (lf 1941733) (lf 1941733)) (lf 3539325)) (node (node (lf 18144022454287) (lf 737356) (lf 18144022454287) (lf 18144022454287)) (node (lf 175926021652512) (lf 120958896685070) (lf 175926021652512) (lf 175926021652512)) (lf 8389566549) (lf 1026919677798285319)) (node (node (lf 8412526037914533249156) (lf 116554273030222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9003002018649834406084) (lf 738672808569372694) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2105597) (lf 1144013269854748700))) (node (node (node (lf 13624254603) (lf 1134993975838081054) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 124809335308356) (lf 131404458762415) (lf 131404458762415)) (node (lf 108203214782563847118798918) (lf 990896382364074016) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424599)) (node (node (lf 7895918115861830975622) (lf 1135002771931119662) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11585104749883086422042) (lf 1153022669072302092) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114718439) (lf 990899682509619256) (lf 17114718439) (lf 17114718439)) (lf 116553869918213)) (node (node (lf 52228882882575) (lf 14362034262) (lf 52228882882575) (lf 52228882882575)) (node (lf 1026937276495052932) (lf 6789095454835348815892) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523800663) (lf 17046683655)) (node (node (lf 3825541157) (lf 9371981933915436531796) (lf 3825541157) (lf 3825541157)) (node (lf 118211661586583) (lf 855766398881218582) (lf 118211661586583) (lf 118211661586583)) (lf 3244303) (lf 117653516156956)))) (node (node (node (node (lf 1597573) (lf 1144039658134208540) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1044959917515800588) (lf 3959808043) (lf 3959808043)) (node (lf 16980353237) (lf 6789194537325686030362) (lf 16980353237) (lf 16980353237)) (lf 3277089)) (node (node (lf 95667109314694) (lf 7822230229749414133804) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318457409704) (lf 6493893502061884063756) (lf 97318457409704) (lf 97318457409704)) (node (lf 893003) (lf 990888686185218086) (lf 893003) (lf 893003)) (lf 3309929)) (node (node (lf 14563877013) (lf 963869282075770932) (lf 14563877013) (lf 14563877013)) (node (lf 1135011022429913260) (lf 7305586271203111387150) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 974931) (lf 140753059151976) (lf 974931) (lf 974931)) (lf 11543814188)) (node (node (lf 18144022470673) (lf 963872580610670650) (lf 18144022470673) (lf 18144022470673)) (node (lf 12249124496039062568972) (lf 828743701605318676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1711436586065756268) (lf 117656670388310))) (node (node (node (lf 1351813) (lf 6862999530218191224862) (lf 1351813) (lf 1351813)) (node (lf 11068532859376786243596) (lf 1130491477735243802) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1810593) (lf 990900780007997466) (lf 1810593) (lf 1810593)) (lf 3375413)) (node (node (lf 10403111059) (lf 954857684640317484) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741415444) (lf 846759202713157644) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1958059) (lf 828759094768107568) (lf 1958059) (lf 1958059)) (lf 3424633)) (node (node (lf 102265185853578) (lf 9372080995515052818484) (lf 102265185853578) (lf 102265185853578)) (node (lf 140200551866527) (lf 990882087504740366) (lf 140200551866527) (lf 140200551866527)) (lf 2056403) (lf 963865986695086126)) (node (node (lf 55528894341157) (lf 6040436812) (lf 55528894341157) (lf 55528894341157)) (node (lf 963886882651390098) (lf 6789095455934860443670) (lf 963886882651390098) (lf 963886882651390098)) (lf 14093884496544902398014) (lf 1144001175226662940))) (node (node (node (lf 1384583) (lf 837756397210255390) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 124809335144496) (lf 26941189316623) (lf 26941189316623)) (node (lf 107598678076773038304280644) (lf 7010591498306157215776) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440973)) (node (node (lf 954846693886673028) (lf 11677581358) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 466997) (lf 846766899294666764) (lf 466997) (lf 466997)) (node (lf 15906676909) (lf 140749300285488) (lf 15906676909) (lf 15906676909)) (lf 3441023)) (node (node (lf 34636831121431) (lf 14227767374) (lf 34636831121431) (lf 34636831121431)) (node (lf 13624713411) (lf 1153029266276384782) (lf 13624713411) (lf 13624713411)) (lf 7852433461) (lf 12483354682)) (node (node (lf 127005338427555) (lf 1135024762163740750) (lf 127005338427555) (lf 127005338427555)) (node (lf 9003002017000365523092) (lf 846777895082197014) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3449251) (lf 14227767324))) (node (node (node (lf 11476885643) (lf 1144001175227056158) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 124809335324742) (lf 131403384938639) (lf 131403384938639)) (node (lf 131407143297191) (lf 990910676015448096) (lf 131407143297191) (lf 131407143297191)) (lf 3277145)) (node (node (lf 1677910037) (lf 1144009971320176686) (lf 1677910037) (lf 1677910037)) (node (lf 105016045559963) (lf 103363489021964) (lf 105016045559963) (lf 105016045559963)) (node (lf 2105583) (lf 990910677626060856) (lf 2105583) (lf 2105583)) (lf 117656804573212)) (node (node (lf 88521357615247) (lf 139652339056726) (lf 88521357615247) (lf 88521357615247)) (node (lf 117661100425350) (lf 693635712783958036) (lf 117661100425350) (lf 117661100425350)) (lf 16577781975) (lf 1026922978548154426)) (node (node (lf 11342766245) (lf 1144031961552732246) (lf 11342766245) (lf 11342766245)) (node (lf 1108004270019068054) (lf 891795195900248086) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277077) (lf 116553870327836)))) (node (node (node (node (lf 1335435) (lf 6862963501421172195358) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 140747018821646) (lf 11611234467) (lf 11611234467)) (node (lf 52232909938719) (lf 7969822186842263846938) (lf 52232909938719) (lf 52232909938719)) (lf 3162407)) (node (node (lf 3288473615) (lf 11543363628) (lf 3288473615) (lf 3288473615)) (node (lf 3959840787) (lf 5682263784414951669772) (lf 3959840787) (lf 3959840787)) (node (lf 909355) (lf 8560118003799113007142) (lf 909355) (lf 909355)) (lf 3457387)) (node (node (lf 7969822190145161576596) (lf 963869282075787316) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 5903651735997144842254) (lf 1564735) (lf 1564735)) (node (lf 679987) (lf 140750239809598) (lf 679987) (lf 679987)) (lf 963864887183458348)) (node (node (lf 10805821592) (lf 7896161328929044070458) (lf 10805821592) (lf 10805821592)) (node (lf 12322848423038629232654) (lf 103364025892884) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 208915598835820) (lf 139646903238746))) (node (node (node (lf 188423) (lf 810734800385507358) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 140754333941786) (lf 103915460010125) (lf 103915460010125)) (node (lf 17248755873) (lf 1044956070164627482) (lf 17248755873) (lf 17248755873)) (lf 3391803)) (node (node (lf 14161240211) (lf 7896161321232462676012) (lf 14161240211) (lf 14161240211)) (node (lf 134702859493557) (lf 846761401736445964) (lf 134702859493557) (lf 134702859493557)) (node (lf 9224444023323630321834) (lf 972880885416919088) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3187075)) (node (node (lf 15944730714125) (lf 117660227125306) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044446) (lf 1153012773601722382) (lf 139650796044446) (lf 139650796044446)) (lf 1728691) (lf 1144009971790233646)) (node (node (lf 99517413499043) (lf 116554273030220) (lf 99517413499043) (lf 99517413499043)) (node (lf 12544308436063486623812) (lf 693636812295585814) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1153061709118619886) (lf 94564040146972))) (node (node (node (lf 92369178378372) (lf 837756398149779486) (lf 92369178378372) (lf 92369178378372)) (node (lf 34637770711055) (lf 1044959920468590648) (lf 34637770711055) (lf 34637770711055)) (node (lf 134705812644037) (lf 1153022670414479392) (lf 134705812644037) (lf 134705812644037)) (lf 3440975)) (node (node (lf 10256524826167014998022) (lf 125356003328046) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416614552) (lf 990888684440387596) (lf 12416614552) (lf 12416614552)) (node (lf 7449927759) (lf 1044938479991849016) (lf 7449927759) (lf 7449927759)) (lf 139646903238663)) (node (node (lf 52231030448159) (lf 15435874382) (lf 52231030448159) (lf 52231030448159)) (node (lf 1613893) (lf 140752253468686) (lf 1613893) (lf 1613893)) (lf 16443547861) (lf 14228168788)) (node (node (lf 1035923583082487942) (lf 139646433181774) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 52232775721031) (lf 828744801116946454) (lf 52232775721031) (lf 52232775721031)) (lf 3178761) (lf 15435874332))) (node (node (node (lf 42333143965709) (lf 963857187716382750) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781442908838841073806) (lf 124809066037336) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076870067985174806694) (lf 140748226543648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 2214797333) (lf 12080234548) (lf 2214797333) (lf 2214797333)) (node (lf 105015911276715) (lf 990899679556829196) (lf 105015911276715) (lf 105015911276715)) (node (lf 1941681) (lf 140749837156408) (lf 1941681) (lf 1941681)) (lf 774706006386376734)) (node (node (lf 105014166282383) (lf 17046683738) (lf 105014166282383) (lf 105014166282383)) (node (lf 1035945575395639430) (lf 846764700808249364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1693418338862825560) (lf 117656670355532)) (node (node (lf 11879653541) (lf 1144052852273938522) (lf 11879653541) (lf 11879653541)) (node (lf 5973401685) (lf 1044917583902130198) (lf 5973401685) (lf 5973401685)) (lf 3277079) (lf 139646433083420))))) (node (node (node (node (node (lf 548871) (lf 117653784674332) (lf 548871) (lf 548871)) (node (lf 15637881001) (lf 1022405085738827788) (lf 15637881001) (lf 15637881001)) (node (lf 14564368537) (lf 7231844337501482516506) (lf 14564368537) (lf 14564368537)) (lf 3375389)) (node (node (lf 9463480452) (lf 9372080983420424912926) (lf 9463480452) (lf 9463480452)) (node (lf 3288719405) (lf 127558584336488) (lf 3288719405) (lf 3288719405)) (node (lf 13282128667113555558440) (lf 990893084097576996) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3514795)) (node (node (lf 5973155865) (lf 139650057355316) (lf 5973155865) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 140746884366348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153052362330144944) (lf 108864268386374) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 954849991481524254)) (node (node (lf 7010483411371519295630) (lf 139654889193596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5302231115) (lf 990883187419037716) (lf 5302231115) (lf 5302231115)) (lf 1007707) (lf 963886877416013908))) (node (node (node (lf 7158066364012550996100) (lf 774706003366477854) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 1044959918052671508) (lf 12550758539) (lf 12550758539)) (node (lf 52232641437727) (lf 972880883940524058) (lf 52232641437727) (lf 52232641437727)) (lf 3440941)) (node (node (lf 1543675923) (lf 138550008840236) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 846758103201513484) (lf 12550824083) (lf 12550824083)) (node (lf 1958125) (lf 1153030367398641702) (lf 1958125) (lf 1958125)) (lf 3391859)) (node (node (lf 50031738740763) (lf 954862083089530932) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1153006176531857422) (lf 8523341871) (lf 8523341871)) (node (lf 2007251) (lf 120960775340120) (lf 2007251) (lf 2007251)) (lf 1135001673023848492)) (node (node (lf 12013838499) (lf 1026922976333479994) (lf 12013838499) (lf 12013838499)) (node (lf 6107586627) (lf 882786897133862932) (lf 6107586627) (lf 6107586627)) (lf 9445872513900345131196) (lf 10603446300))) (node (node (node (lf 1368199) (lf 10603823134) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 140752723378208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1876195) (lf 990883188224344096) (lf 1876195) (lf 1876195)) (lf 3350935)) (node (node (lf 46731190542357) (lf 1144008871808548908) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 6493974566855176880140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389501005) (lf 7969849220534656024624) (lf 8389501005) (lf 8389501005)) (lf 3441021)) (node (node (lf 1279039888305586188) (lf 639052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4228259873) (lf 990893082621181966) (lf 4228259873) (lf 4228259873)) (lf 958549) (lf 954862082686615559)) (node (node (lf 125906229502117) (lf 1144040757645852748) (lf 125906229502117) (lf 125906229502117)) (node (lf 134704738771141) (lf 990879889018322966) (lf 134704738771141) (lf 134704738771141)) (lf 17249067261) (lf 954862082686615580))) (node (node (node (lf 9597722763) (lf 954849988058906654) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 127558584074344) (lf 105015240155303) (lf 105015240155303)) (node (lf 9003074083391570215076) (lf 1044938478381236256) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473749)) (node (node (lf 118208171548823) (lf 1144009971320061998) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751532957909034) (lf 7969822179145682452492) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1958119) (lf 8560145035292481929272) (lf 1958119) (lf 1958119)) (lf 229383)) (node (node (lf 52228882915343) (lf 125358553464916) (lf 52228882915343) (lf 52228882915343)) (node (lf 97926681115941660810297348) (lf 846759203250028564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 974951) (lf 16912539772)) (node (node (lf 3825541159) (lf 9371909876321398472788) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748119) (lf 103364160110614) (lf 119311441748119) (lf 119311441748119)) (lf 3260685) (lf 102260621656092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787336220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020251171) (lf 124807187365900) (lf 3020251171) (lf 3020251171)) (node (lf 12765696389844702937114) (lf 1153009475872096282) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3178785)) (node (node (lf 81605370651179753903570950) (lf 9371729710346070769708) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702701) (lf 17181925470) (lf 11879702701) (lf 11879702701)) (node (lf 128108541542568) (lf 990896382632509476) (lf 128108541542568) (lf 128108541542568)) (lf 3506533)) (node (node (lf 14563877015) (lf 9371783757939645825076) (lf 14563877015) (lf 14563877015)) (node (lf 139100906021037) (lf 5903633721598635327502) (lf 139100906021037) (lf 139100906021037)) (node (lf 958515) (lf 17181671612) (lf 958515) (lf 958515)) (lf 1134993975837704197)) (node (node (lf 855771900802154638) (lf 102260621803578) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 42336231399437) (lf 846777894947979284) (lf 42336231399437) (lf 42336231399437)) (lf 2056379) (lf 1144030862041055237))) (node (node (node (lf 565253) (lf 6862972508620426952734) (lf 565253) (lf 565253)) (node (lf 11068532859376786292772) (lf 124804636852246) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 17248788697) (lf 990896381961420826) (lf 17248788697) (lf 17248788697)) (lf 3178801)) (node (node (lf 10403094675) (lf 94563235102764) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530148) (lf 666609716973174796) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1941675) (lf 7010591507102250238000) (lf 1941675) (lf 1941675)) (lf 3252619)) (node (node (lf 837756402512576650) (lf 1026919677798596660) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216607263) (lf 990879888481452046) (lf 69823216607263) (lf 69823216607263)) (node (lf 2023635) (lf 140753059414120) (lf 2023635) (lf 2023635)) (lf 837765197128482862)) (node (node (lf 1351717) (lf 9372080998813587701818) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 140752253517844) (lf 14295916691) (lf 14295916691)) (lf 2089087) (lf 954849988058529820))) (node (node (node (lf 79791760605869320014184452) (lf 10603937822) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189349415) (lf 140748629237798) (lf 26941189349415) (lf 26941189349415)) (node (lf 1876069) (lf 990888685782564896) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 117110136283283) (lf 810743596478529582) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 990879888347234316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2072813) (lf 1153029268558086192) (lf 2072813) (lf 2072813)) (lf 3359103)) (node (node (lf 34636831121435) (lf 15301640268) (lf 34636831121435) (lf 34636831121435)) (node (lf 175926021586976) (lf 990896381156114446) (lf 175926021586976) (lf 175926021586976)) (lf 8389566517) (lf 1135006071070359604)) (node (node (lf 8412526040113757855876) (lf 1144030862041055310) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8117540287063797563540) (lf 747680007824130070) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371) (lf 12482723868))) (node (node (node (lf 10403045515) (lf 1144001175227039774) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 1044959921273897028) (lf 96218744414351) (lf 96218744414351)) (node (lf 108203214782563847118798886) (lf 855771896439357472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473751)) (node (node (lf 963853893275631750) (lf 1144009971320078382) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124557991190806554) (lf 855787292689154060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911023) (lf 8560172056890246201400) (lf 16040911023) (lf 16040911023)) (lf 116557158711324)) (node (node (lf 52231030431767) (lf 125358687682646) (lf 52231030431767) (lf 52231030431767)) (node (lf 125358554259588) (lf 846761402273316884) (lf 125358554259588) (lf 125358554259588)) (lf 7986798679) (lf 17046757502)) (node (node (lf 3825606697) (lf 9372081013107238862932) (lf 3825606697) (lf 3825606697)) (node (lf 135804116066455) (lf 1153025968278323222) (lf 135804116066455) (lf 135804116066455)) (lf 3260687) (lf 6040420380)))) (node (node (node (node (lf 1138823) (lf 1144052852273938460) (lf 1138823) (lf 1138823)) (node (lf 3959775267) (lf 1022413881966198798) (lf 3959775267) (lf 3959775267)) (node (lf 16913244372) (lf 990888685379911706) (lf 16913244372) (lf 16913244372)) (lf 3178789)) (node (node (lf 95668115988614) (lf 810742496966901804) (lf 95668115988614) (lf 95668115988614)) (node (lf 1466419) (lf 6789041407241773760524) (lf 1466419) (lf 1466419)) (node (lf 892971) (lf 8560081975002093977638) (lf 892971) (lf 892971)) (lf 3359083)) (node (node (lf 12416458905) (lf 98962086920244) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198964) (lf 990874390923231246) (lf 138551150198964) (lf 138551150198964)) (node (lf 974899) (lf 990899682912272446) (lf 974899) (lf 974899)) (lf 837764097616855084)) (node (node (lf 2214846493) (lf 102260621819962) (lf 2214846493) (lf 2214846493)) (node (lf 1495254455082844172) (lf 1153022669609173012) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 208915598884980) (lf 1026938371710943318))) (node (node (node (lf 1613957) (lf 810734799445983262) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 1130507970409906202) (lf 103915460059277) (lf 103915460059277)) (node (lf 17248788641) (lf 990910675612794906) (lf 17248788641) (lf 17248788641)) (lf 3424565)) (node (node (lf 12013723795) (lf 963864884029276204) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 990874390789013516) (lf 103915996995733) (lf 103915996995733)) (node (lf 1859755) (lf 8560118009296671146032) (lf 1859755) (lf 1859755)) (lf 3449251)) (node (node (lf 102264984453258) (lf 12482871354) (lf 102264984453258) (lf 102264984453258)) (node (lf 140200551768223) (lf 1153011674090078222) (lf 140200551768223) (lf 140200551768223)) (lf 2056371) (lf 95666437832750)) (node (node (lf 88253503491431971867082756) (lf 138546787237964) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1744981) (lf 846761402407534614) (lf 1744981) (lf 1744981)) (lf 14093884496544365527102) (lf 11543085084))) (node (node (node (lf 1253509) (lf 837756397344473118) (lf 1253509) (lf 1253509)) (node (lf 61026184060967) (lf 1044959919931719728) (lf 61026184060967) (lf 61026184060967)) (node (lf 107598678076773038304280612) (lf 7969822190140798730272) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3457357)) (node (node (lf 954862087049461892) (lf 116559910174766) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 466985) (lf 990882087370522636) (lf 466985) (lf 466985)) (node (lf 16980484269) (lf 1153049059767681072) (lf 16980484269) (lf 16980484269)) (lf 3473791)) (node (node (lf 52229017165847) (lf 14362001486) (lf 52229017165847) (lf 52229017165847)) (node (lf 13624729795) (lf 1153030365788028942) (lf 13624729795) (lf 13624729795)) (lf 16980549861) (lf 1089612)) (node (node (lf 783718705347707014) (lf 1144031961552699470) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 9003002018649834291348) (lf 7010591492808599076886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3514795) (lf 14362001436))) (node (node (node (lf 13624369291) (lf 954849988461625374) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 124807858077766) (lf 131404458745999) (lf 131404458745999)) (node (lf 135805189808295) (lf 1153040262600785952) (lf 135805189808295) (lf 135805189808295)) (lf 3342681)) (node (node (lf 2214797335) (lf 9371972905825460846638) (lf 2214797335) (lf 2214797335)) (node (lf 103916399648939) (lf 140750105968652) (lf 103916399648939) (lf 103916399648939)) (node (lf 1958065) (lf 1153040264211398712) (lf 1958065) (lf 1958065)) (lf 125353251864604)) (node (node (lf 105014166282395) (lf 15301640282) (lf 105014166282395) (lf 105014166282395)) (node (lf 126457193447558) (lf 1153006176934510612) (lf 126457193447558) (lf 126457193447558)) (lf 7986815065) (lf 1135009369605242938)) (node (node (lf 11879653543) (lf 9371972927815693402198) (lf 11879653543) (lf 11879653543)) (node (lf 1108004270018969750) (lf 990910675344359446) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326229) (lf 117653516173340)))) (node (node (node (node (lf 1597579) (lf 774706002426953758) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 140754333843470) (lf 12550774955) (lf 12550774955)) (node (lf 69825364451407) (lf 990893083426488346) (lf 69825364451407) (lf 69825364451407)) (lf 3227943)) (node (node (lf 2214731789) (lf 116559775957036) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 5903624713299868942348) (lf 12550840499) (lf 12550840499)) (node (lf 811083) (lf 120958896881702) (lf 811083) (lf 811083)) (lf 3539307)) (node (node (lf 1269787) (lf 98962086936628) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 846761401870663694) (lf 4228341807) (lf 4228341807)) (node (lf 111830139851395718072385586) (lf 140752253911108) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94566926204972)) (node (node (lf 1335331) (lf 954865381624414266) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339945998) (lf 140750106034196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141304224522429) (lf 1135032459349426276))) (node (node (node (lf 319495) (lf 8412526032412612132894) (lf 319495) (lf 319495)) (node (lf 130304812884109) (lf 1130507970812559392) (lf 130304812884109) (lf 130304812884109)) (node (lf 2105505) (lf 140752253567002) (lf 2105505) (lf 2105505)) (lf 3440955)) (node (node (lf 7748434236364146507923) (lf 954857685043019820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 7969687071156861091852) (lf 101716973625493) (lf 101716973625493)) (node (lf 1941613) (lf 120958896963632) (lf 1941613) (lf 1941613)) (lf 3219847)) (node (node (lf 18143888187405) (lf 12482986042) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019321196232862) (lf 846773496498749454) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9224480056518695862450) (lf 12080685108)) (node (node (lf 125906229436579) (lf 1144030862041055308) (lf 125906229436579) (lf 125906229436579)) (node (lf 12544308436063486623764) (lf 1153006177068728342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9445881521099734106302) (lf 1144008871808172060))) (node (node (node (lf 1812045835) (lf 8412553054010376405022) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 140749837197368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9003074085041039229124) (lf 855787294031331360) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457359)) (node (node (lf 84023517438318590189256710) (lf 138550143057966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716906541208) (lf 1153018271025725452) (lf 101716906541208) (lf 101716906541208)) (node (lf 7449927727) (lf 140750106329144) (lf 7449927727) (lf 7449927727)) (lf 95666437472284)) (node (node (lf 17044242358287) (lf 16912449614) (lf 17044242358287) (lf 17044242358287)) (node (lf 55530505150531) (lf 140747018584078) (lf 55530505150531) (lf 55530505150531)) (lf 16443547829) (lf 14362386518)) (node (node (lf 1035923583015338118) (lf 1144039658134208590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 1153022669743390742) (lf 52232775720983) (lf 52232775720983)) (lf 3211529) (lf 16912449564))) (node (node (node (lf 42334217805837) (lf 9371909846634584522782) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651726) (lf 1044959922616074328) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1908841) (lf 990883188492779556) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 3825410069) (lf 116560312827956) (lf 3825410069) (lf 3825410069)) (node (lf 105015911211163) (lf 1153029266142167052) (lf 105015911211163) (lf 105015911211163)) (node (lf 2105577) (lf 1153049060304551992) (lf 2105577) (lf 2105577)) (lf 783713205641134110)) (node (node (lf 87421577519247) (lf 126459138850916) (lf 87421577519247) (lf 87421577519247)) (node (lf 5973286983) (lf 7969714097152671875092) (lf 5973286983) (lf 5973286983)) (lf 1693418338862825528) (lf 125353251864652)) (node (node (lf 12416524453) (lf 9372081023002843512934) (lf 12416524453) (lf 12416524453)) (node (lf 5973385289) (lf 140747555454998) (lf 5973385289) (lf 5973385289)) (lf 3293463) (lf 963886874261880860))))) (node (node (node (node (node (lf 155659) (lf 1135024762163740700) (lf 155659) (lf 155659)) (node (lf 8560118009301034123428) (lf 1022407284762116108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311374647448) (lf 7969714100451206758426) (lf 119311374647448) (lf 119311374647448)) (lf 3473693)) (node (node (lf 11543879812) (lf 95669054717996) (lf 11543879812) (lf 11543879812)) (node (lf 3288719377) (lf 17181671523) (lf 3288719377) (lf 3288719377)) (node (lf 15638257893) (lf 1153022670682914852) (lf 15638257893) (lf 15638257893)) (lf 3375461)) (node (node (lf 10268893333) (lf 7896044232040197341236) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 990873291411587086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 974965) (lf 118759873036376) (lf 974965) (lf 974965)) (lf 963857190736281630)) (node (node (lf 720663361889681550) (lf 102259816497210) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 6107537483) (lf 846773496901402644) (lf 6107537483) (lf 6107537483)) (lf 1007675) (lf 116557158760532))) (node (node (node (lf 106501) (lf 9371720695450234617886) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 140752723279892) (lf 1417261) (lf 1417261)) (node (lf 69825364418591) (lf 120958896783386) (lf 69825364418591) (lf 69825364418591)) (lf 3457325)) (node (node (lf 1812111379) (lf 139649520484396) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 7231790286609372577804) (lf 1482805) (lf 1482805)) (node (lf 1941731) (lf 140752253665318) (lf 1941731) (lf 1941731)) (lf 3424627)) (node (node (lf 85231410240267290920763402) (lf 9371900851529957670964) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523341855) (lf 6493974567954688507918) (lf 8523341855) (lf 8523341855)) (node (lf 2007219) (lf 140752254074968) (lf 2007219) (lf 2007219)) (lf 1144008872278605868)) (node (node (lf 11476983971) (lf 1135009369000984634) (lf 11476983971) (lf 11476983971)) (node (lf 6107586579) (lf 1153029266679037972) (lf 6107586579) (lf 6107586579)) (lf 9445872513900345000124) (lf 837756396002066460))) (node (node (node (lf 1630343) (lf 10603839518) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 140754333990944) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1892579) (lf 6789194540624220913696) (lf 1892579) (lf 1892579)) (lf 3375425)) (node (node (lf 46732801187861) (lf 9372080991117006307372) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 6789122472035066576908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389500973) (lf 990896383437815856) (lf 8389500973) (lf 8389500973)) (lf 3473789)) (node (node (lf 1302559) (lf 14227767372) (lf 1302559) (lf 1302559)) (node (lf 3825606689) (lf 828740403070435342) (lf 3825606689) (lf 3825606689)) (lf 958517) (lf 98964972716084)) (node (node (lf 6641602578041397330052) (lf 1144052852273938508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311307415701) (lf 720658410059857942) (lf 119311307415701) (lf 119311307415701)) (lf 17249067261) (lf 98962086723612))) (node (node (node (lf 10403029131) (lf 963857187447865374) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 138001460740158) (lf 97318524477583) (lf 97318524477583)) (node (lf 1892455) (lf 140750106132512) (lf 1892455) (lf 1892455)) (lf 3490133)) (node (node (lf 118208171532435) (lf 963865983540903982) (lf 118208171532435) (lf 118208171532435)) (node (lf 11585104751532957909018) (lf 990893082486964236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2089199) (lf 1153025970560024632) (lf 2089199) (lf 2089199)) (lf 1105948)) (node (node (lf 52231030431771) (lf 138552693194836) (lf 52231030431771) (lf 52231030431771)) (node (lf 116561454579844) (lf 990874391325884436) (lf 116561454579844) (lf 116561454579844)) (lf 974935) (lf 17046683653)) (node (node (lf 7046766631) (lf 1144030862041104468) (lf 7046766631) (lf 7046766631)) (node (lf 119311441649815) (lf 140750106050582) (lf 119311441649815) (lf 119311441649815)) (lf 3293453) (lf 1144016568389681180)))) (node (node (node (node (lf 1138821) (lf 139646433181724) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 1022425976460066828) (lf 3959791659) (lf 3959791659)) (node (lf 12765696388194831515674) (lf 990882088310046746) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211553)) (node (node (lf 783713206178758790) (lf 98967589650476) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11879702697) (lf 140753059471464) (lf 11879702697) (lf 11879702697)) (node (lf 909421) (lf 140752253648932) (lf 909421) (lf 909421)) (lf 3408231)) (node (node (lf 10805780629) (lf 98961281613876) (lf 10805780629) (lf 10805780629)) (node (lf 139100905971885) (lf 6789077437138304417806) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007735) (lf 127555966140510) (lf 1007735) (lf 1007735)) (lf 783720902088310828)) (node (node (lf 855771350710796430) (lf 1144016568389828666) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1495254455082893380) (lf 7969822183543728963604) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2072701) (lf 1144030862511161428))) (node (node (node (lf 1155205) (lf 7822203200455068467230) (lf 1155205) (lf 1155205)) (node (lf 11068532859376786292748) (lf 137998776385558) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832836769) (lf 855768597904474138) (lf 14832836769) (lf 14832836769)) (lf 3244337)) (node (node (lf 12013707411) (lf 963864884029259820) (lf 12013707411) (lf 12013707411)) (node (lf 11363716797751741530132) (lf 8559955859918876213260) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1958115) (lf 7969822198936891752496) (lf 1958115) (lf 1958115)) (lf 3375481)) (node (node (lf 86871821664394) (lf 1144013269855060020) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015911243935) (lf 720654012013346830) (lf 105015911243935) (lf 105015911243935)) (node (lf 2023603) (lf 140753058463838) (lf 2023603) (lf 2023603)) (lf 95666437718062)) (node (node (lf 55528894275619) (lf 116553870327884) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430134467) (lf 140747421237268) (lf 14430134467) (lf 14430134467)) (lf 14093884496544902529118) (lf 963857187447488540))) (node (node (node (lf 1106053) (lf 138549069316126) (lf 1106053) (lf 1106053)) (node (lf 26941189349391) (lf 140752723427366) (lf 26941189349391) (lf 26941189349391)) (node (lf 59930430971941) (lf 1153018272367902752) (lf 59930430971941) (lf 59930430971941)) (lf 3260741)) (node (node (lf 117110136316053) (lf 9371756733043346669614) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424645268) (lf 720652912501719052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1941677) (lf 1153040263674527792) (lf 1941677) (lf 1941677)) (lf 3383707)) (node (node (lf 52229017165851) (lf 16912449612) (lf 52229017165851) (lf 52229017165851)) (node (lf 5033730115) (lf 855762000834707470) (lf 5033730115) (lf 5033730115)) (lf 7852564565) (lf 1144013270325116980)) (node (node (lf 10846892702916925472774) (lf 117653784674382) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 9003002018649834406036) (lf 792716004097916950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260675) (lf 622620))) (node (node (node (lf 11476787339) (lf 954849988058923038) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 140752723673156) (lf 105015105904783) (lf 105015105904783)) (node (lf 131407277777095) (lf 1153025968949411872) (lf 131407277777095) (lf 131407277777095)) (lf 3178841)) (node (node (lf 963857191877664902) (lf 9371900848231422787630) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 105016045559987) (lf 972880883000999948) (lf 105016045559987) (lf 105016045559987)) (node (lf 17114718383) (lf 1153029269094957112) (lf 17114718383) (lf 17114718383)) (lf 116553869918215)) (node (node (lf 52231030431759) (lf 126458199326806) (lf 52231030431759) (lf 52231030431759)) (node (lf 56630687948871) (lf 7969687075554907602964) (lf 56630687948871) (lf 56630687948871)) (lf 17114783975) (lf 954865384510095418)) (node (node (lf 7046832169) (lf 1026938369496268886) (lf 7046832169) (lf 7046832169)) (node (lf 1108004270019068102) (lf 882787996645490710) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3195157) (lf 138546787221532)))) (node (node (node (node (lf 1204359) (lf 6641602572536254922782) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 140747018625038) (lf 3959775243) (lf 3959775243)) (node (lf 52232909938767) (lf 1153018271965249562) (lf 52232909938767) (lf 52232909938767)) (lf 3227941)) (node (node (lf 1140973581) (lf 9371756731943835041836) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 846754804666581004) (lf 3959857203) (lf 3959857203)) (node (lf 909411) (lf 1153018272770555942) (lf 909411) (lf 909411)) (lf 3391851)) (node (node (lf 14563942553) (lf 1144013269854945332) (lf 14563942553) (lf 14563942553)) (node (lf 138551150198956) (lf 675618015739559950) (lf 138551150198956) (lf 138551150198956)) (node (lf 811091) (lf 990910678028714046) (lf 811091) (lf 811091)) (lf 94566926106668)) (node (node (lf 10625473221738958618640) (lf 1026922976333381690) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 52232104501263) (lf 855787293226024980) (lf 52232104501263) (lf 52232104501263)) (lf 208915598884972) (lf 1026938369496236039))) (node (node (node (lf 1105927) (lf 810734799580200990) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 138003474497562) (lf 103915728511141) (lf 103915728511141)) (node (lf 2105561) (lf 1153040262198132762) (lf 2105561) (lf 2105561)) (lf 3522869)) (node (node (lf 14161207443) (lf 94564040425516) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 675616916227932172) (lf 103916265447589) (lf 103916265447589)) (node (lf 2056363) (lf 1153022671488221232) (lf 2056363) (lf 2056363)) (lf 3506553)) (node (node (lf 18143888236565) (lf 12482887738) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 7305658328797149446158) (lf 105015844126878) (lf 105015844126878)) (lf 1859795) (lf 1026916381478387758)) (node (node (lf 88255274414891845003001860) (lf 139646433083468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933972369429) (lf 7010456384819777716246) (lf 48933972369429) (lf 48933972369429)) (lf 115457101795695841518534718) (lf 94563100622876))) (node (node (node (lf 1384581) (lf 7822257243650597011486) (lf 1384581) (lf 1384581)) (node (lf 34637904994319) (lf 140752723509296) (lf 34637904994319) (lf 34637904994319)) (node (lf 107598678076771388835266596) (lf 990893083829141536) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490125)) (node (node (lf 954862087250813060) (lf 117659421818926) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466969) (lf 990883186882166796) (lf 466969) (lf 466969)) (node (lf 1957999) (lf 120958897029176) (lf 1957999) (lf 1957999)) (lf 3506559)) (node (node (lf 34636831121423) (lf 737358) (lf 34636831121423) (lf 34636831121423)) (node (lf 14161600707) (lf 1153040261392826382) (lf 14161600707) (lf 14161600707)) (lf 16980549845) (lf 1089614)) (node (node (lf 8486285992611741450374) (lf 125351037190222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1761367) (lf 7969822184643240591382) (lf 1761367) (lf 1761367)) (lf 3547567) (lf 737308))) (node (node (node (lf 1155085) (lf 8412670147600688250910) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 140752723689542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076870068535266394310) (lf 120957017243680) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067)) (node (node (lf 3825410071) (lf 9372080992216517935150) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 990896381021896716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941737) (lf 120958627856440) (lf 1941737) (lf 1941737)) (lf 138547391594524)) (node (node (lf 88521357582479) (lf 15435874394) (lf 88521357582479) (lf 88521357582479)) (node (lf 1035945575395639430) (lf 6051252713483388846100) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7986683961) (lf 1144016568860000314)) (node (node (lf 12416524455) (lf 1144039658134208602) (lf 12416524455) (lf 12416524455)) (node (lf 1108003719927611542) (lf 120956346155030) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391) (lf 6040436764)))) (node (node (node (node (lf 1335443) (lf 774706002561171486) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1022401787740766228) (lf 12550791339) (lf 12550791339)) (node (lf 52232909873183) (lf 828747000140202010) (lf 52232909873183) (lf 52232909873183)) (lf 3260711)) (node (node (lf 3288473613) (lf 117659287601196) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 6051198665889813790732) (lf 12148170915) (lf 12148170915)) (node (lf 811051) (lf 140750106181670) (lf 811051) (lf 811051)) (lf 3285391)) (node (node (lf 32437673631771) (lf 1026919677798498356) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 7010456380421731205134) (lf 4228341791) (lf 4228341791)) (node (lf 2023669) (lf 140750642462788) (lf 2023669) (lf 2023669)) (lf 1026915281966759980)) (node (node (lf 2617548835) (lf 9371900854828492554298) (lf 2617548835) (lf 2617548835)) (node (lf 5839167571) (lf 990896381558767636) (lf 5839167571) (lf 5839167571)) (lf 139104664395965) (lf 1144052852273938437))) (node (node (node (lf 581639) (lf 8486313008707584557086) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 124809335013408) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 140752254075040) (lf 140747823890458) (lf 140752254075040) (lf 140752254075040)) (lf 3473723)) (node (node (lf 1220629) (lf 9371900847131911159852) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 990876589812301836) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389501029) (lf 103365904941104) (lf 8389501029) (lf 8389501029)) (lf 3375485)) (node (node (lf 1279039888305635348) (lf 126456320278586) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 139650795946142) (lf 990888684574605326) (lf 139650795946142) (lf 139650795946142)) (lf 2007157) (lf 837768495663366196)) (node (node (lf 99517413531813) (lf 117653784674380) (lf 99517413531813) (lf 99517413531813)) (node (lf 12544308434414017740820) (lf 6789122477532624715798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153061709118619838) (lf 11677319196))) (node (node (node (lf 1812062219) (lf 9297996769550045495326) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169870) (lf 140752723574840) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003074085041039229092) (lf 972880884343177248) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375445)) (node (node (lf 10256777031044749778950) (lf 139649654702126) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416516248) (lf 846777894411108364) (lf 12416516248) (lf 12416516248)) (node (lf 8523735119) (lf 7969849224932702535736) (lf 8523735119) (lf 8523735119)) (lf 98964972404764)) (node (node (lf 34636696870935) (lf 17046683726) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734412161093) (lf 1153049057485979662) (lf 46734412161093) (lf 46734412161093)) (lf 16443416757) (lf 1089626)) (node (node (lf 1384489) (lf 1135033558256894030) (lf 1384489) (lf 1384489)) (node (lf 48934106488855) (lf 891816090379272214) (lf 48934106488855) (lf 48934106488855)) (lf 3260681) (lf 17046683676))) (node (node (node (lf 80999653353768227677749252) (lf 1026907583170691102) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715618958) (lf 140752723837016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7047274597) (lf 990888686051000356) (lf 7047274597) (lf 7047274597)) (lf 3490139)) (node (node (lf 5972893717) (lf 117659824472116) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150620029098) (lf 1153040261258608652) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17248886961) (lf 120959031279678) (lf 17248886961) (lf 17248886961)) (lf 10604290078)) (node (node (lf 105014032031895) (lf 138553766936676) (lf 105014032031895) (lf 105014032031895)) (node (lf 5973286981) (lf 990879888884105236) (lf 5973286981) (lf 5973286981)) (lf 1693418338862694456) (lf 139646903238732)) (node (node (lf 15637749925) (lf 1022395190134030348) (lf 15637749925) (lf 15637749925)) (node (lf 12691760790363645214744) (lf 6789122479731647971354) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195163) (lf 116554273030172))))) (node (node (node (node (node (lf 286731) (lf 1144031961552699420) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1022408384273760268) (lf 1400875) (lf 1400875)) (node (lf 12765696389844703002698) (lf 990879889286758426) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3490077)) (node (node (lf 43433863667727) (lf 7895990184446622285868) (lf 43433863667727) (lf 43433863667727)) (node (lf 11215841098488869093392) (lf 17181728988) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15638257833) (lf 120958896865316) (lf 15638257833) (lf 15638257833)) (lf 3424613)) (node (node (lf 10805780631) (lf 837768492777685044) (lf 10805780631) (lf 10805780631)) (node (lf 103916399665325) (lf 1153002877996924942) (lf 103916399665325) (lf 103916399665325)) (node (lf 958563) (lf 140751985410136) (lf 958563) (lf 958563)) (lf 86870479028254)) (node (node (lf 855771900802187414) (lf 954865381221695546) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 6107553867) (lf 990888684977258516) (lf 6107553867) (lf 6107553867)) (lf 2072827) (lf 1026937269984591879))) (node (node (node (lf 172037) (lf 6641611579735509680158) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 1022425977131155478) (lf 26941055082509) (lf 26941055082509)) (node (lf 69825364353055) (lf 103364428546074) (lf 69825364353055) (lf 69825364353055)) (lf 3522861)) (node (node (lf 1812127763) (lf 7896044227642150830124) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 7969660049559096819724) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056429) (lf 140748629196838) (lf 2056429) (lf 2056429)) (lf 3506547)) (node (node (lf 102815008776339) (lf 963869282344288308) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823216705583) (lf 6789122473134578204686) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056439) (lf 140751984640088) (lf 2056439) (lf 2056439)) (lf 810743599364210734)) (node (node (lf 12013854883) (lf 1144016568389943354) (lf 12013854883) (lf 12013854883)) (node (lf 14430150867) (lf 1153040261795479572) (lf 14430150867) (lf 14430150867)) (lf 9445872513899808129212) (lf 86866519113756))) (node (node (node (lf 204807) (lf 116558836432926) (lf 204807) (lf 204807)) (node (lf 8707709976289488437388) (lf 124807187562532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1859779) (lf 846773497706709024) (lf 1859779) (lf 1859779)) (lf 3408193)) (node (node (lf 83417800140907063963435012) (lf 98967723868206) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759956) (lf 846764700271378444) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7315497005) (lf 1153025970023153712) (lf 7315497005) (lf 7315497005)) (lf 3506557)) (node (node (lf 18144022454295) (lf 14362001484) (lf 18144022454295) (lf 18144022454295)) (node (lf 175926021652528) (lf 1153022669206519822) (lf 175926021652528) (lf 175926021652528)) (lf 8389566565) (lf 1026919680013271092)) (node (node (lf 8412490009117514285188) (lf 963886874261880910) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134704738771093) (lf 1153009475603660822) (lf 134704738771093) (lf 134704738771093)) (lf 2105599) (lf 1026919677798285340))) (node (node (node (lf 11476770955) (lf 86867459014686) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 140752723623998) (lf 105015240155279) (lf 105015240155279)) (node (lf 57731273252903) (lf 7969849211738563002400) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 711652314142883974) (lf 95663552053294) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104751532957843482) (lf 828739303558807564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1958063) (lf 7969876246530466807864) (lf 1958063) (lf 1958063)) (lf 8926101532)) (node (node (lf 34636696838159) (lf 139652204838996) (lf 34636696838159) (lf 34636696838159)) (node (lf 125357547602052) (lf 5903651739295679725588) (lf 125357547602052) (lf 125357547602052)) (lf 8523800679) (lf 17046741118)) (node (node (lf 3288670245) (lf 9371972926716181774420) (lf 3288670245) (lf 3288670245)) (node (lf 135804250415255) (lf 990896381692985366) (lf 135804250415255) (lf 135804250415255)) (lf 3162383) (lf 116553870311452)))) (node (node (node (node (lf 1204357) (lf 1135032458745249820) (lf 1204357) (lf 1204357)) (node (lf 3020251147) (lf 138003474382860) (lf 3020251147) (lf 3020251147)) (node (lf 104576584825607806998102042) (lf 990883187821690906) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244321)) (node (node (lf 86871016292486) (lf 810742496161595436) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879686313) (lf 5903597691702104670220) (lf 11879686313) (lf 11879686313)) (node (lf 893027) (lf 6789194543922755797030) (lf 893027) (lf 893027)) (lf 3457383)) (node (node (lf 12416393365) (lf 954862082686812212) (lf 12416393365) (lf 12416393365)) (node (lf 103916332548268) (lf 846759202847375374) (lf 103916332548268) (lf 103916332548268)) (node (lf 974947) (lf 17181409374) (lf 974947) (lf 974947)) (lf 810742499852582956)) (node (node (lf 1318945) (lf 954865381221711930) (lf 1318945) (lf 1318945)) (node (lf 1495254455082893324) (lf 990893083023835156) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 1711436586065756268) (lf 1144030862041055239))) (node (node (node (lf 1220741) (lf 98966650126366) (lf 1220741) (lf 1220741)) (node (lf 11068532857727317475340) (lf 1022405086678351898) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 2105565) (lf 990899680496353306) (lf 2105565) (lf 2105565)) (lf 3309873)) (node (node (lf 14161191059) (lf 1144008871808434220) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 1153002877862707212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1958091) (lf 990893084902883376) (lf 1958091) (lf 1958091)) (lf 3408249)) (node (node (lf 102265185853586) (lf 9371972909123995729972) (lf 102265185853586) (lf 102265185853586)) (node (lf 140200551866543) (lf 1153009475066789902) (lf 140200551866543) (lf 140200551866543)) (lf 2056419) (lf 954858787440328750)) (node (node (lf 55528894308389) (lf 117653516173388) (lf 55528894308389) (lf 55528894308389)) (node (lf 14430134419) (lf 5903651740395191353366) (lf 14430134419) (lf 14430134419)) (lf 14093884496544902529086) (lf 86867458637852))) (node (node (node (lf 1253511) (lf 139648580960286) (lf 1253511) (lf 1253511)) (node (lf 34637904994343) (lf 140748629434406) (lf 34637904994343) (lf 34637904994343)) (node (lf 57731139018789) (lf 846777895753285664) (lf 57731139018789) (lf 57731139018789)) (lf 3375437)) (node (node (lf 810731505810817156) (lf 102266258800686) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1153009474932572172) (lf 1515577) (lf 1515577)) (node (lf 16980484325) (lf 140752253747248) (lf 16980484325) (lf 16980484325)) (lf 3408255)) (node (node (lf 18144022421519) (lf 17046683724) (lf 18144022421519) (lf 18144022421519)) (node (lf 13356277955) (lf 1153025967741452302) (lf 13356277955) (lf 13356277955)) (lf 7852564533) (lf 12483338298)) (node (node (lf 10847144904496058220550) (lf 1035945568885194830) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9002984002601856041108) (lf 1153018271696814102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3416479) (lf 639004))) (node (node (node (lf 13624270987) (lf 86867459031070) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 1022435875957178438) (lf 105015105872015) (lf 105015105872015)) (node (lf 128108608413863) (lf 990899680899006496) (lf 128108608413863) (lf 128108608413863)) (lf 3227993)) (node (node (lf 963857191810515078) (lf 963865983809404974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559979) (lf 120958896668684) (lf 105016045559979) (lf 105016045559979)) (node (lf 1958121) (lf 1153030368606601272) (lf 1958121) (lf 1958121)) (lf 117656670355484)) (node (node (lf 88521357615255) (lf 138552827412566) (lf 88521357615255) (lf 88521357615255)) (node (lf 127008023044291) (lf 990876590349172756) (lf 127008023044291) (lf 127008023044291)) (lf 17114783959) (lf 102263507599418)) (node (node (lf 7046897705) (lf 1135024762163773526) (lf 7046897705) (lf 7046897705)) (node (lf 972895731106496662) (lf 990900779739562006) (lf 972895731106496662) (lf 972895731106496662)) (lf 3227925) (lf 139646433067036)))) (node (node (node (node (lf 1204363) (lf 94568603549726) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 140752723230734) (lf 11745468587) (lf 11745468587)) (node (lf 69825364451415) (lf 846777895350632474) (lf 69825364451415) (lf 69825364451415)) (lf 3309861)) (node (node (lf 2214731791) (lf 102266124582956) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 990869992742436876) (lf 3959840803) (lf 3959840803)) (node (lf 909387) (lf 7010591501604692099110) (lf 909387) (lf 909387)) (lf 3441003)) (node (node (lf 14564139161) (lf 954862082686828596) (lf 14564139161) (lf 14564139161)) (node (lf 138551150149804) (lf 1153003977508569102) (lf 138551150149804) (lf 138551150149804)) (node (lf 811059) (lf 140752253861950) (lf 811059) (lf 811059)) (lf 954857687928700972)) (node (node (lf 10805829785) (lf 1144016568389845050) (lf 10805829785) (lf 10805829785)) (node (lf 12322920488879339946054) (lf 120958896734228) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1711436586065756268) (lf 1035945571099918422))) (node (node (node (lf 122887) (lf 7822230222052832739358) (lf 122887) (lf 122887)) (node (lf 103915728511117) (lf 137999044821018) (lf 103915728511117) (lf 103915728511117)) (node (lf 1777825) (lf 120956614590490) (lf 1777825) (lf 1777825)) (lf 3359035)) (node (node (lf 12013756563) (lf 1144008871808450604) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 6789095450437302304780) (lf 103916265447573) (lf 103916265447573)) (node (lf 1663147) (lf 882808892869345328) (lf 1663147) (lf 1663147)) (lf 3539321)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044462) (lf 990883187016384526) (lf 139650796044462) (lf 139650796044462)) (lf 1859763) (lf 1035923580733145134)) (node (node (lf 88255274414894044227608580) (lf 963886874261880908) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 48933972254741) (lf 990876590483390486) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388927) (lf 954857684640038940))) (node (node (node (lf 1384601) (lf 7896044219945569435678) (lf 1384601) (lf 1384601)) (node (lf 61026184060943) (lf 124809335210040) (lf 61026184060943) (lf 61026184060943)) (node (lf 130307766132933) (lf 828750298675085344) (lf 130307766132933) (lf 130307766132933)) (lf 3539277)) (node (node (lf 1237015) (lf 11677679662) (lf 1237015) (lf 1237015)) (node (lf 12416614568) (lf 846773496364531724) (lf 12416614568) (lf 12416614568)) (node (lf 8523735143) (lf 103366441812024) (lf 8523735143) (lf 8523735143)) (lf 3539327)) (node (node (lf 52229017165839) (lf 15301640270) (lf 52229017165839) (lf 52229017165839)) (node (lf 14161633475) (lf 120955809284110) (lf 14161633475) (lf 14161633475)) (lf 16980549813) (lf 638983)) (node (node (lf 1035920284480454790) (lf 138546787336270) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232775721043) (lf 990893083158052886) (lf 52232775721043) (lf 52232775721043)) (lf 3383707) (lf 15301640220))) (node (node (node (lf 42333143932939) (lf 9371900839435329765406) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959783715651750) (lf 124809335472216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076870068535266394278) (lf 140752253616160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835)) (node (node (lf 5972893719) (lf 12080218164) (lf 5972893719) (lf 5972893719)) (node (lf 103916399583387) (lf 1153025967607234572) (lf 103916399583387) (lf 103916399583387)) (node (lf 2105581) (lf 140752253812792) (lf 2105581) (lf 2105581)) (lf 139646903238684)) (node (node (lf 105014166282391) (lf 16912449626) (lf 105014166282391) (lf 105014166282391)) (node (lf 126458200121478) (lf 6789122476433113088020) (lf 126458200121478) (lf 126458200121478)) (lf 7047159865) (lf 116557158711372)) (node (node (lf 15637749927) (lf 1144040757645852762) (lf 15637749927) (lf 15637749927)) (node (lf 1777753) (lf 140752253534230) (lf 1777753) (lf 1777753)) (lf 3227927) (lf 138546787237916)))) (node (node (node (node (lf 1597587) (lf 7822194193255813709854) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1022405086275698708) (lf 11745452171) (lf 11745452171)) (node (lf 69825364451359) (lf 1153022670011826202) (lf 69825364451359) (lf 69825364451359)) (lf 3309863)) (node (node (lf 3288604689) (lf 11543461932) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 6493920523659648335884) (lf 12148170899) (lf 12148170899)) (node (lf 614443) (lf 990896382766727206) (lf 614443) (lf 614443)) (lf 3482023)) (node (node (lf 50029859676187) (lf 1144013269854961716) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 990876589946519566) (lf 8523341883) (lf 8523341883)) (node (lf 2056437) (lf 990910678565584966) (lf 2056437) (lf 2056437)) (lf 1026915279751708679)) (node (node (lf 11208532131) (lf 963872580879171642) (lf 11208532131) (lf 11208532131)) (node (lf 6107603027) (lf 1153025968144105492) (lf 6107603027) (lf 6107603027)) (lf 139104127525053) (lf 1144052852273938439))) (node (node (node (lf 1171591) (lf 9371756724247253647390) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 138003474546720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 827491) (lf 990882088712699936) (lf 827491) (lf 827491)) (lf 3506491)) (node (node (lf 29139004465171) (lf 963864884297777196) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025301) (lf 693631314737446924) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315693645) (lf 1044938479454978096) (lf 7315693645) (lf 7315693645)) (lf 3391869)) (node (node (lf 1279039888305635340) (lf 138550948364346) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4228325425) (lf 1153018271159943182) (lf 4228325425) (lf 4228325425)) (lf 1024117) (lf 98964972601396)) (node (node (lf 125905692598437) (lf 1144031961552699468) (lf 125905692598437) (lf 125905692598437)) (node (lf 119311307530437) (lf 846764700942467094) (lf 119311307530437) (lf 119311307530437)) (lf 1153061709118554302) (lf 12080021532))) (node (node (node (lf 5033287691) (lf 9371783745845017919518) (lf 5033287691) (lf 5033287691)) (node (lf 105015240155307) (lf 15235514556) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707908163813707907236) (lf 120958896832544) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3391829)) (node (node (lf 10256777031044682629126) (lf 837765193437495342) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101716906541208) (lf 7010591487311040937996) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523735087) (lf 990896383974686776) (lf 8523735087) (lf 8523735087)) (lf 98965106622492)) (node (node (lf 52228882915351) (lf 117661971955796) (lf 52228882915351) (lf 52228882915351)) (node (lf 55530505183301) (lf 5903633724897170210836) (lf 55530505183301) (lf 55530505183301)) (lf 2023543) (lf 15301910628)) (node (node (lf 2751782949) (lf 1144052852273938510) (lf 2751782949) (lf 2751782949)) (node (lf 52232641372183) (lf 972880883672088598) (lf 52232641372183) (lf 52232641372183)) (lf 3293449) (lf 102259682131996))) (node (node (node (lf 81000833945388945089052676) (lf 1134993975838195742) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 15235514462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7047274537) (lf 1153018272636338212) (lf 7047274537) (lf 7047274537)) (lf 3539291)) (node (node (lf 3825475609) (lf 12080332852) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 120955675066380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908913) (lf 107764756758596) (lf 1908913) (lf 1908913)) (lf 10604306462)) (node (node (lf 105014032031887) (lf 139653278580836) (lf 105014032031887) (lf 105014032031887)) (node (lf 7047159881) (lf 720657310548230164) (lf 7047159881) (lf 7047159881)) (lf 1024123) (lf 116557158711374)) (node (node (lf 12416589993) (lf 1022398488668962828) (lf 12416589993) (lf 12416589993)) (node (lf 14564384981) (lf 846764701210902554) (lf 14564384981) (lf 14564384981)) (lf 3244315) (lf 1026937269984591900))))))
set_option maxRecDepth 524288 in
private def p20288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118223bc44508ed11d62228474838b00c40e241cb8062072a0e4c03103910d9e019836686cb00cc1b2436980660da21b5c03306d50bf62c582fc85ff162c17f43018b160c02181c58b0605117e221845e88c7110c23145a98b0e16a22d3c5870b4d168e2c385a28b43161c2d04e11807e3842705c57f1c15379e2668de683ab010c0ea45cb8b96002a70ec08d00da386e03784b89c3312cc11182210a760eb61d683af0045385e6328cdb068a330270ac01f002e0e22709c35306e53846037808e9c1f00fc02182789c1b13040d8822a9c17160c2c089f89c1301141f74e0799f20d1463c4ca1969e09446504adb982a04dc56d4e05972604d460f4e03874e0f3a700caf5173a04ec6344dff826a04ec55e4dfd975204ec57f4dfb980e2f0c0ad8b2a9bf3004c00a812c8c6f15fc31b4df7842237d619384df0d9715fc3654df38a8e12f42c8c57f0b21189634f86249be30e1c69d4a2f827228ba69acd350691164e2bf85929a9308446a44def97022b3c09c8c0a9bdb138c2814d858742105c20446cb8b223614365465b8d3e196a395c323063e1caa6b4c4170b592ae655c8ac702722ffa55cc13502762ae231bcd690c6d37ae36485d5068d37a614a82aa9bcf00b4018828b042e0902311c6870d66188a6adcd5b0a35291e0d88a469bcb09841338304955b00b4018850309620902552c02f005a00cc556844f154933ee67d8c85089e33b26eecd590c891a2634f86888cdb1a1c35986c28beb19b435c85f48d471b04351851a8bdb1aec2f646a58146036a2f0c10b01cd02be05785e08cdf1acc352851a8c17182c2f3c6b90bcd183e33786ab0c1d27be6f28ddd13dd379620b842113ad19ae18f893e88d315ac1f0866b08d1378e08a80589bc319741dd45dd8096177433846158d5618526efcd35068d19f608b8058826315a420b83a1081219f4341863f0daa0b9c24c85b4825f04c400b812e9bbb106c4e84ddb85163766273827a9ac734ec2a48d629baf0b9c6e8840e87a7079c0d943cb8796148c1e94dd586aa0d3c1e44dd3898a16522ddc58909da16ea6e8c6410c9619fa6c4c5871b1119a635986689ac316140908d609b9f192c320425d85060972365c6cb0c6e16be2c085af0a260b8a6e6cd590d79357e2c2831d0246372c172849f1abd372e18e8d389b2b162c2d1852505f9135e2b384d70b5935966b28d949b9301ec1b083909b8f0a0c1a54dc58bba012a6e1c6cf0b5936e61ff8db89b83162c19785be9b7f11bc2454dbd826e08b234cc6990941362e27285b88d7f15bc2dc45cf8b9e1afa2ebc5830d961b3c2eb85cf0d7a19dc6c584910b2936362c18385098636326ddc21d097136e61d383f09b6f162c10e832f09da0bf429685c08ceb1b3433a4d958b06102c20484971b2916ce2c085b29b6b13742d94db389ca16fa6d8c57f098a0a0c2ca834b1b5f1afc36086469acb15fc36586cf0bae173c35e86771ac936b6058812c9b5702c40774d41864635021d4c3a90756008a1f9c20105210fbe1f9852b07dd163e2c0858f0d1e36a62c0856709ae16ba2ccc4c30a9216622ddc32f0b75369e0fb81f108b90756222844903a91a4e2eb86930941165e2cb8da589421af436686928ba7174c33e4da38986106c2c08da10b1e1af42eb86750d9635426d0c41b070e13742c085050a1216b46ab84069b3f1b0433b4d9d8b5a355e6ab86769b37007c0964d9980e60d5c05c80229b2f0c2c269823e9b2b14442d64d93888e11240114d918ad210842d646538d3e194a6c7c38300f60e3a6c6c6cf0b9e19dc36585d70d7a163c2848406973f16042d74af798da2e7c09d8af68d1f3614365466b8d1e1a7c3354d8b8b06101c28485928b5b16042d64d89882215542d04d878cea361636686bc8c531a7c31445dd8d3a17726c1c34f06e50b3601881f1033e0722161c2c30a4a0b326c0c04303e6098c0e94081805a08dc04040af8d761832056c0af015a14ea6bfc29b05f935f6017810f00b135ee2378d7088e3111423884b89af3067c0e34d778b16086c25c4d71808635c26bac04303ea01626b9c0ab019d35c60eb802106e935be08981988d2b011402c468d805a0202235c4a108d61a54360868c9adb07c4021819f03ad35ae02181f303b1359e2bf8d6708160b9433a850b1ad3175c35e85969acf15fc31b863f0bae174c35e867d1acb102420585091ac712442cb4d6185d2357e28c840c8ba306c42e84d5d8b0e133c2a985a2891f123c2cb86bd0bae18dc35082e3093a146a247c48f0926146c1718d5b8d4a1acc31d46518152034a2e8c3610a9a01ec21f84550d0e174431186511a96127c1c84d598d9a18da6abc5cf0d9d352e2638d4a9a8f10fc2a784c11a8d355614d82ca9aa7061c133818488b7110c22d4d518b0213741c385ad0a22101a324c20d05cd17562ea86489a9f165424982e29a8b0b942858d449a9b1b3c31cc6c10c71352e03d822e9a930a541714d47836211526a2c2e7092616426a1c5810cea19dc2eb85cf0d7a1b3c2c7848d0b5935062c085b10d9e173c33b8385098e0b6428a840685b3160426f82090b5e128436786c10d290b5e16c805705ad34fe29f84c30b2134f62a282d10af934ee2c1839f080d34e62c1812305cd34de14184df06460d1c2d78d358c8a34ce36686ca9a6315542d44d2f80f604fa1bcc35306f1) (ReplayFast.packedGroup 6 0x2e7c789cd4d05c53c460fd81c688cb06740da81cf089611942454e71882e39c2787c66d08a13c3628982e2811701740454f0b821e0b2a784c61700953c1e1d0839d13c93c1608482dc9e07150c2a289249e030eb41f84e518a96394277fc52d0a720fc277ec5671b5238f477dc6870da13be60ce81b29def0a6c77ac3031ce60bfa778c21b1de23b22779c11101a93bc629283029ddf1a3c2ca414380f6050a776c68f0b253bae08380ec9dd301940964ee780d604b2772c4df0b693b8e31982ac9dc3155c184829b0b4612ac1814edf818a0ab276ec305054603ba76dc32f043a16ec29683049db314fc2c94ed78a9238ba76ac4bf1d593b4e14a82e486ab0d541d84ed1870a0e42767c0c507793b3633a86029d9715842d84ec989a60c2c2d14ec7816203a2762c4b106090ac60d582b09d87157429d4ec180f60e4275fc1b10a9e114a75ec49f05d50cae19585b09d7715242c94eb98aae168a75bc4930b213ad610b82429d67085c25c4eb1873e1022757c4ed065e1702756c36108a93aae6ab840a9d53164434785b08c9b19343674e8d8b7a16fc2968e8c9d4f11142b8853a9d4b156c22d4131824204c2751c54b0b213a861fc83b89d3f04140734e9d85360c0a74dc1c308b93a662b884769d2f0a6c17f4e9584460c02749c6870af93a466e8840a9d1f042c0764e8d89620bf2745c3cd079615641b34e89893e103a743c3ff1d0b0e9c1e64e839b0e102a740c11305b934861ee8d209cff0a6c1634e7d85e204ba73dc10701cd0f861ce83e08bb317b42ec4e79838613442314e77852a0ba273ac29b0a7539ce10e833c9ce3158472f4e6f8a8e1642736c06d011939ae10d8d7e9cd3019c3464e5d8ac23972733c1b9047d39961cf86a69cc7181c09f4e618ada13a42dc4e5f8a7e350c2038491092e39662c8868f0b591a9e2a486a71a86101c3678e589cbb0c942d84e5b9a66101c72cc4970b59395e67783dd17b539560438b4e9ca71a3c2c84e51818a0ef42c886650d8d393e6e682e49a5b15041d083f91a5939361d383c89c97374433b4e4986ce0f22723c3b7175939166cf840687c30fe41f04e43899e154c2d04e2b899e38aa696c3611a591abe2e786ae9c8307ec16e45978706165a71fc0b10212039a71ec54108fa15ea71dc411079938e61f086690cf138de08780ce9c6b087417e4e3380d60232718c0ad019d381e7038cd09aa311f469dc4bf1a7534b66a886b88d9b1b346964e2f898a1642716c3611a351a9e6cf85cf0d4d38ae2a9845a9c5301ac0474e2789da1afa712c4ed0b7d388e22883b91c4319943454e1d9b0e164a6f2c4cf1b1136162618d851baf361c2c84dd39b9a0b9a6c2c3a11ac70e1420345978afe08442cb4d61870e101a6a8c3b91a9f198433c4d498162039a6a2c385081534ee1b084509a6f084417546598cb219a41f046cd99f215dc69346c1869e0dd235dc3f90af11ae61c28d3a8d6716146eb448f8afe123a358c57f1a9d1aae01f8e1c88d3110423446a9870a3582098c58502611a9e2bf8d628d4b15fc6a246a18b0234da34fc41b1aa11a762c58de48d3716146a4469980721a92341c5811b0919262c2864887a700a41e9465f8afe374a173c58505cd114621f8450818f009c06341b5805206d20d9c02903650d8e015836280fb009403e407f804a01fa06dc03901b5037e01c80de81bb00e406e40d980720362064c0270191022601b8088811700dc04541cf8076073a0e6c03b039906de01481b68b6316042d8464d8d82197a2efc6cd0bbd002e34e800a8c971a74326461d8d3a18722f1c69d0bc517ae34e85ea8c371aac30d45f78d5617da2f7c6ab0bdd18d632586348c4f192c31346098c961822332c6830cc9195634186548c0f1a0c30346918d3e1a62343c6b30d6118ce35986328cc31acc33046738d661a1a321c6430ce51a0634086908c5f1a04317461f8d02187a30bc6810c2d17f635d85fc8b971ae42e546198d72186228dc6a90a351a5e353851a8bbf1a8428d44a18d3612822edc6970941012e2ef804a8bb3176c02545cd8bb2012a005c5cd0015387e1b084bf0a9a0e4403a824503561152320c6410c961b5c2da4677883e0ca409182e50a321604173849f0a2612642da86cf0d8219dc2074db58b0236d2171c58505c50bae2c282ea85cb161417242e98b0a0ba22cac57f0b2934fe2bf8d3e8b6b16042da440b8b06102a207c583081d101e2c184068813160c204440d8b061032229c43f08a5115621f84548ba3131c2e84e13808a384a2f0c0410bc1376e10b8dda9b6716246d94d8b8b12362a6e0c4ed1b811afe2c486be9a63161c6984da78886369a6c1c0451b05365e10d8d969b5701046d54d9189ba36426bfc58b1afd35e60f88d789af707dc6bd4d73805e35ca0e9c04303a5075e02181d683b7010c0ed4375808a0dd21b9c04506e50dc6022837086ef01141bb4379808a0de22dec5890b7916fe2c485be8b7316242dc45c18b1217020ecc04303b1071e01881c6860b162c18245a58b0e1692041c02d010506a622481a881a700bc06940d1805e0342067c02f019d024601f809088f3111423c4651805e1942074c04101d103ae02080ea81df010407740ed808203b2049c03f0125023601f808c811f00fc0474085805a0212073c04101cd035601780d488bb110c22e44618886)) (q (ReplayFast.packedGroup 6 0x41c02c4dc5803e0dc2308cdc50c220652123c4350a0508f611e84ab048d183e08a860e9ef7132422d41c9803e0d92063c0c70329069e0e281a703913de61a783649eef080c02c4f199e320cb4521469583fa1a527bac00f002a01627b9c00d00260162056c0ad01a13dc615b8e369edb019c03484b89e4307c47b64f0b82fe38ca2d2c4110aaa1692784c7a90f5e106c3d8460f805a0162118c31b0d3508a61148493046111be2378e1287fb065430783fc9d37067430f861703660a0c0e64e23803602420dac1df033a06d26dfc20303f61172130c06d04c202426c0c05d011135ee2ab8553039135c6041824496ab0cb40964b51806200b4122407d80b601f2599c10501520342583c4450886080c2454a7d85ae3c2c16e41b79e1206da360c4d30a421b042e485a294f3043c16e4a7383fe0b7252bc64b01a1290e0318090815f026c02d80ae9437194c1c746c1861a0b5c26985210d8210ec21885a08f2b041c0bb81988f0f043406a474985ca04f4303863e8beb036c2fa83fc8e8702ac06946c189a61b0429085c90b4210a432146df826e1b7a023c105008d1b7e04d805b028e02be03e80af03291b062e48443088a122c10083688ce3166c54146519ab218c2325c0170105190e5468a7d0aee29722f9c2e9093e10322f6c4bf06c2388a2eeca6d076e29f2230c6dd0dbe016222cc28f0406140a1f5c10f01a90fa6367863905c90efe51e8a57068a29421b4ca4314ba0d1452a435585160cda16dca7314f20f7451542cd8516140a15fc5c31b1501262ad8e9a800300e40008b16800717741fe4001800600ec59c82db168e00f45a9804908de2d74000857716a9000601d8b39142e286c01e8b53009211cc00080b50579000601e8b5300762ce4024846f16ba11cc00180011436285c292855905b60b345a38b330aee2d541df83c716a21d2458341a789a2116a024c03b167200f45a98a1b142e01240eb801d034e0afc1f48d7101d50afe01e8b5300762ce402481d7003a0af45aa80030002156416d8b470aee122c5ae42bd82163c82024c03d16a6015c0248b5507ca0dd400f80ea809300ec0248b38808f02a40674003800200ec59c803d16a6286c50b855d00060f941f48b55034e011c0eb804983ee07d43608b5c808f00f45a9800300762ce41f28b5508de2d7402381f50d81011e01e8b5300762ce42378b5d0006011c1f2878716a9011e50b8a1b007a2d4c000855d00060fa408385ed165d000e01d8b39007a2d4c0018109021635c45a383eb16a9000e000855d00762ce401e8b531436285c230400186aa00f45a982bd07ca2d540008b5106c6156c22c8d8116b9000615f8b07007a2d4c15e83e516aa0f5401d8b39076e00043a1800308960b3459982a905b62d1a000c3b707aa00040238049054a03242f9864307f90afe01e8b53057a0f945aa835500762ce432882bf0ab62d1c2bb8b5d03ee36fa1b1c34f06d1000e001804700920ff41b1864b0ce11e1e2bb82dd168d0af63ca8b55007a2d4c01d8b391af62d7415e80eb02121b0215ec355003e02a45838d810ab60da45a883b70f0e15dc2278b47057a2cca6c0c03b16720b6c3604795821610123a4c2a9089e1d221aac03b167200f45a98a1b142e0d5408583e508c303ac00f80b508e60dd21f5c46f0aee2d721aac355165e041c5aa803b167200f45a98a1b142e1184237847316ba02d40738177169e0fac74086c18aee2d1a230c03d16a6286c50b8461003e02cc1f4837488c3041c01d8b39007a2d4c50d8a1701d6039c1f48177034e2d3c0eb83eb83e607d459f833f168d0d5601d8b39007a2d4c50d8a170bda0fa42308473016a0d5429d43e987d20fac29d45ed80762ce42f681a70d823c145a346c1868a0d0459f8d81169d17b60f981f5167e0d145a340c78c1a17b4063446196aa00ec59c803d16a61b045a88d6d1af62ccc2308b5d089e1e1c1fc87949ae3015c6b84f6f815204140754f6d833e071217ec2a104420bf27b5c46303fa116a7b4c1111ae53d9e5788c89044e32f2279c4f909e612e2749ce930da11a9e1cf841b0d4d3d167a286ac9ecb171c35f41cb83f6072a7b1c4450ae23b0a7b0c4cb06123ae2761c3a71d853d7e1928ea89ebb1abc2bc4e47821203b26b4c5691ad1347668e8e471a4d3d6e6e786d7173d3d662e185a29eaf07e41484f55973e126417143b58c661a1c33782ad076a15f27a9c2d11bd13d462b884748d7f139435f4f4f8d2618827a6c6550d1511a61b684689bbb37741a34f4b841a0b8a7a4c52d05893d1e14d8d55058a043c0684f459a6616b274dc4d11d35038600e801701c23c027a1c0ad1e7502d605a80b30a753d0603180829e7f05c40cc4f3d854208841814f3b821a034279cc4d108b90b6e08481f505b53cde00e801902653cd627a84ef09713cce2ad846297e300f401c8bf089d313a42e0462f809618bc1434f3186460c6c4a0400981b200240e64f2f8a3a14ac1e64f2d89da0ccc2df4f2b8c8a0d22794c0b10bc13c9e0f48029007203d46e243bf877e0f0c29d4f258036020a22bc45706cd17be2f785e8816f02dc29d41a383460722791c1f103a53c861f280ea9e3f02ac0684f1d80ca020a78dc07102593c66031808e8b5f34cc6ac85ae8c8f191c32286391a6616ba31ec5851e2e1a4431e86d30b5d3c5e28785171e2b) (q (ReplayFast.packedGroup 6 0x6ee0dd8ff0866713b419985c09b7b0e747fd4c638aee318a6b8d01b1149031e09a80c68d77131471782830412400436241839fbe15240c185930d7a171c33a90452091116e1fc86bb08b60ee26a5c4e7067923ce10482831fd10ae67b6868c83073f7c2e385490b1a0ecc6b882b90826164c4bc894f0d7a19d47e182d706321ae47ea81650306213a15cc5c7129e3f7c2e383b30b1a104c6b889790b8e25047ef85490b261af433a8fd50236130c36286250ca60c642e3858d053632c481e82ff040e12ac111821d0d1a22943ee903b00f60a0c6a5833f1da22b940d5835906c20ae423188f29ae33f7c2e385490b1a0ecc6b882d71f86104c7ed8cd50b260c4c17886c9183617541a487dd026a3fba6b8cfdf0b8e25044a7829b0a92164c36485d50d7a19d436286250d120ecc2c68413098635c475689790fba22947ea811f109e3d2446e82091b793ab608d8f8b1faa2034461807b15de0bc457a4d718766133410d8e6b060e3f346b8811b03563f547565045a08a253a824c7dd12f2411e1cf8121081941161c28978a087127428b82e2a083048c08e880ca07f10cc684503d860a0c0414d8316a0773f7c2a485910d8a18941038fe9129d2b2e09c8aca90f70d8443d5039818a1d32756cead13e9116e23d835908b540de14d8f48a06b0e0c3484597898613842cb503382423fe2818cd590cea0e7c090900c9abf356433a8d5e8c3b073430e85f8a05f10746f8502d870a0e3a810d021198940ae0c9811f027940a619f834518d1031e05280f9018d409e1a0813c9fdf3f0c16b8fef171e046c3c380d30c963f4a812c1231faa37447694e219c421152811c121203d40861a08c4aa03f0c6c10882e698e30edc638501d85a2402280dc20d1fd201ec3248343027d3d367a68ed0a0330c6c10890178242401c80acdd105cd404e26c8692a023100408c500f8cea3f5235dc5430d754036206900b893e0b9a7e2c5431f893a861ce8ea08be717cc3185009852a3b7a032c0650265401e0908fd48be719d46ac85f2a00b0d1463146bb8aca1aea801c513055902de05b8132a00318941164fff9faa3b340a04fef98361d0c5c7418392061f7406283b3171e1e1c3a18b331fa63d040c14d7183863fbc00d8d709ffb048444046738e862ccc0c345db8ce6176a7fdc3f907750ed62a183b49ff30e7c1c3840c848b12a425b82449fef0e1c3594ff5806200b411e4ff3823a048c4054f53873e048c1c28f531a713fc61b28f329fdf0d9473c4fed82ae31427f5c32103260d2a7f4c07b098e08b27f3c05705213f965cb8aef0276317a7f1c4c70d213f860ff82909fbf171c2e489829fbb0d441c44fdb8826337a62bcb2b178605a463a4b45968a315c5de8169164d2d165a28bd902ae2c327eccbfd18ae057c5de4e6b84360a6c183830299630c1c7354c45870e103a608cc45182205346584fd7970e304c09c8ad89fab0e7c7e84fd39836315409b8ae49c3f1a243298e1e9fa30e142064fcf9eda020a7e6cd7100ca09122d4c5a9060506ee0dd80229f970d940e24d9b8036366a7e4c35106c93f1e1968fb89f8b15941fc857c99e3306c62a8135171d32b65c78c1b02722b921b7c04506de008a074c10b01d13126656833f06823122674ccf1171e0edc6744cad995a0d0c6294fc385a2240a7e0c39f08193efe020803f0315240616889009f7b0b741644f6b80ae07d406882c8838b118c7b581c49e93087419683048d530c9420f85b089430e1425086911b9e19ec3544d699ad20e8420b8e459c8a1b3a788c29b1e9202ac6aa8f11058d3d2614d8f47038e015c0fd80d1058d399e28e8f48843308647334fbb926e0c7c4b34fb9843a35fa7dbc0a901d13ed625e854708a536f61418dbd1b8d3ece0188055005e014c16e82c29d070e147418df29e7b29f41624d65883e047c6b2423f843608fa6eecfaf1e7919460d88f170ca237727d4c6bd09323ea27d8c217099a12e27d7c019003a04b2568c07b15a13656269821b1b293d2e31386c89ca7394c5cf4f17852a3d2a232c1df08c93a6e0f48e9a9c33162c70c4e598ac23962057c137015d038602980e09d3f02a474f4495892a3c5a7bec0411ef91b7e07986de88b3133422c4e3d8ac638f27cfc10b1f3d3be60ef8ef89de30c2c778469981e21a6213ec5c904f9018e031868c9f5b043478f4001806e0002274c56d09d139e62ad8e789af300c46bc4b45829e054c5a24f97853e3e5a7a9c63f0ba610326eec5451ea508c618d8ddd04613ad61458eb49f57373c36485929f5335641714eb9861a3ae27d3c41b08153e96248840a9eb70c7c0908f5b05cd3e8e1d086b29f43355c2da448d891a124c78a467d83fe19f27cfc3e701d53a960e28ea5038d3e7610f82711c350806100805880e301cc03884b89f3715647c34f9980e60e227cbc29d00453c8e0cf8f229f2b0a54118865105593e4e2618f91870a0e3273ac58b1ce921ee1c1838c90e3111c22285350a520dcc1f64423884621ec43884151101108e21189d3083a27c2211c423083227627c7c58909da16e429484b89f1b04340cc427d8996362213ac27d096209d2286c50f0a1a12822d4c4ab0b513e2e032868c9cb314fc72c4f8981a23d8c0674f878992117205cc4c908bd02de05c80b69f0b15dc65f4f83812a2b5a7c0c05703313dfe0ce81cc9efb) (ReplayFast.packedGroup 6 0x40c43e744758d1e11d4871468f88ea3aa22adc07b1e9911d63478e6510d2149423a841b0ab62be47a4811b11b2250a57cc869083623422adc869083624d223ac93b0d4e1a3c732855b0aae1574292851d12920d842cc86c50d12354469d847b11ae25d42738fc71e9211d418383631f16227c3ea841315f11a3e2b086a70d1e3d7e8718ea990d2106c2ab895a8d1f1a3c6ce4e83832634ba732c8690aba258420d89509cb719d472d4d8d9aae434a434c8690aae15744b288690ac2155c4a689770c2613744ad486990d21584353855d0a4a3d7c7328ea9128a3a0c6c6811b1b3a3d244694ea99cca15744b04e659ebe158473289490ac2399429e86a7097a166475486c50d7a0c643298d33196216b424b889f1b921f527afc6a721b212f42b0855d0a7a3d7c732893aa1b3158486c4f5f8ac216ac7dd8ea890d343747af855721c2437c3678d9f0d7221a48708f5f21be1b3c6cf8eb11be243742ab811f0fed438e2ab8976a1c3155c86e8976a1bf43742b085b10aae0c9442650dd8a7a1a9c7af85611cca12f475490db864a212a86ccdf30d7a34cc18f85b09ebf15742ab896521b21584353853d097a3d7a86cc55d108d326e65d8b4904a2326a86bc12f1e3a086c12150d586520b9a57cc07b15f13c362d985b109323c327f3cfe701d9362e2e38d8a877b0e7c1b083bc88cb187c30b84649b6b106c6da4fdf9fbe19da868c5d31d613e8669d866d0b211a9e2ae855b0d4e258a46ccfd51b0e1662353c6a711b215847d0853d209523662ad90d112fd1a9e2ad88d90d4e156c4bf84ed0a3a25fc0c185b88d4f15847d0855b21aa1a9c4b950d58ab6255a354c5610d51434e26e841b0b593e862ab855b12f91a0e20b8fa10d05434628e85ab0306362a867c2d1219b0c9469a8ecaa19704bc61d50c996b6053c5fd4d69870a35a2863c2d10a8a15ea738c3a11ce143161c384dd1ad1430e2b085aca183132c2d050bf8d9e173c76c50bd9a66367285dc5610c25186e19287e4801317dc30d8008a17308dc7c54f21846a3c826b9c10d1ae542de1518304a16b0d0c67245d981fa02942ec45f18be20322698c4d31a613d3669d83611e991ade31a86b71f8942ce3468f8b04460c0a858c33d1afd35861d084151ac142be1be8f92a15b172475c4d85882a3612855c6531f2536ee2c58dba81c3013c070507d8ad241f276ac54d1da942a62b785bc9d67161c7594d3b8a9a34ea75fc4c11d7d36561858d949bfb37f463a50a78a3a0afa24ec6790cfe19bc6e7849d05d142960d281daa147098c82250a1873e0e744f845c1899e170284fc48508bd0b8e10882e29c9f393c2c9509d8f763ae43e4509b91863ae44965099899617242d34d31882234c21a7c34f06cd3af631c8d9f1d79425e23d82cd899a139c166509585ae33e27f1c4dd1fc517d607b85f49d7b3af42075035898640d2849c3f708794246343863a892b41fc20d8494a11f010407180589d73134c75c508d842e139c1458276a117373c36b863f0ba60e8420b85b5092e103a844c4e704f1421e1d383ff07de0fc428e85711b060f3a842c3ff087917662ec80c8a10717242814ec1870a131c760508182423f4283fc4dd083616d283ec4dd084216d2731c4a9095e140a275ce630c7d11de2b884eb08ed41ee202843c88b7150c22d507984360a420ddc4c90ab606ea673c3f919cd41de2468e52a0eb047c61d4f5189d63d42347c68f1be502ce05980eea0e71334281469389c61a4a23cc36f08f136f62a18dbca0e307fc6be4f4785360b2c0558f469dc73b8c361505988364162349c4c90d25126e108849aa0df16141068fe387063f8a6a8c5431aa107660fb81d89e2b01c4099445b873a116a1c9c07b06c2130432983929ab715946ad4de1864e137c1088f149ab7150c1ce83f90bbe37826a7c3bb1a9e101a349c4850a05126e27083830d250ab61cf80c50a860a5409082ad081a127c24d8d5b05d141b626682409eab34cc6ac8f54a0d7137421385aca02713341214df58882404a6e9c20d098a37d234bcdd30b250ab614a85430cf219fc2e986610c66373c1dd82ad05d215d424e8696a0d30c942138ea8a0cb131c18f9064a0cf0b442b086a0a0cb083431e5063989233720ddc5c10375418669986208c7b13741c1863c9f6f04147db4d9d8646414a309cd9d0d710a6620b8d2c852f0a6414b85cb0c2606ca82fc4cb0b45409618e9024a0bb0dac82dcbab1a4a0edc68d50598b62355c82bc41b1be1415661d81351755146e2c0851a8d47161431c86a2a0a7137c5cf50518b362e1a24acd571ac10ed618f85610b020b4414a8495076a18ee31d90508a37125428d866f1b9e41463688f54892b127424a46a9883e1aa408f8d571d61413e0c5818700d60242826c5612097137c1918eed173d36ee2738dbaa09313147294fb189ce3ec2822c1f3052140ee1fc8b8ca03b0b44801c0c5200333dc1f58baa9ff7064c08f8c0a9fe331dc5d5813b16013fbe0c9811d18153e561688f948d6b0e741fc86b49fd30bdc25c46a3a0861a8a7efcdd11d613f6e1c38123063a107435946b58a860b4406283bb0cce199431a86b51fb517ce090839f0a860a542f9901c816f01c405b4fdba00615f27a9c67b0cfe18943048dcf20353ace26986c11d653b462a984cf08c53ab6106831d1ea51706019803108c5)))) (q (q (ReplayFast.packedGroup 6 0x9ae2a985c0806b00ec5e58271006a13246bc8bc904d62ad45f884f909ea0d3c5e68bf917da089c227871e84e3133401a426b806a133401b8063162900d601b8b1500762f2c5f88a2d006a024400d806d00de11c41b94035806e2c5401d8bcb17e200d45168a2b04d6099413782711f3a12e41c0846f06a6140c709837108e6074427483990db210d478043998eae00dc01e83990cb61b4c34a49fd824e0a8c7a449e99c460dca4c0c1611b011e5e779847501591dae2c3858b06251a761e083c70a75177611b8316846b0da41ac85dc83af10ec2188a8683ab026c34e81d7012e27f40ea8a0709fe28442238a0d08ce0da42218445141608d4502844f12f51a760eb80971e82140450b4447888a111c1b9461d8c3a03620ebc1d71e821a723b4c0511f411a7604f809b141119c61ee80028ab7080c6be4247848e1e5a2abc115033112ce25e85470b1d12b62a3855685b70b6c25683d907b6289a256ca6f07be28a21b4c9e914d210bc53642d5814e036a0eac1f304ca0752133c2671e1509fe00b808e839b078c0e641d7812e027c50941838ab60b5418c84ad096619c40eb836911ba09fc3b5818305162294517869d088625fc0c185370a42291a34eca2f0a6e148453a853714c61a7418a476580f6253a338c4451302110c4bf82d5030619c423e8a59067e294a338c2d5063212b4259867104ee23741b4c7670ed60b5418c84b30a6e3cc419083051b26213a16ac55b030629e453d8369088a26043b28769088625fc29b8521130629ac25e854708f619c45338a5d149a37cc52a81eb0d8a1b0c34486871f6a11440d58fc30ac60b54168857905923a6c1be810d0096066404c8179142d29f60bc81988ab7129453c85210b4229f423d844312fe1b0445284c1082225e44a789670ab61f7253eca79088a2604221908b12fd29ee53c84451302110c4bf84ff211529e627d8a78948f0b145234a79888a2604221897f08fa10bc5414a47948e240a53ac2c9062d075e222844903e6075a535c4ad094a140a531c02f0892111c03580ab0045288e17883128d5f41047fe87b08ce3111422481f703ad060e4f48182848f1abc5464183848e19c429a852114c6060c511842f0791298e1238671160e12b429a84a50a42140c539810f079e1774511c443088a430c4f34247960e045c25684a514e6091a357ca4d08ce29d2338cb07151a10d43388b0714c62c1c5358a7b151a1abc53c90e514460edc4b34a798a6a14841e783c9056e166c18b46af894a2c1c0ff81fb14f62a3453585350966148412086af079e192c7b846af960e1abc8728a228d5f1b0416786ae8ce329e4583867114f62a3453582cf0a6a148451183cf0d5f0edc35789ea8ce32c1c54685370886112429086c1038e19c453e50e7856e0b5a872c2b707d5364e09381291b25438e13c833c943f287c50ec13b026e2872870c4ad094a140c5838368945f110c22490aa944b0b4411849e98886111c1b346af888611140c189e713d21abc6f945dd8bba2892357c6af1c79287e5178a1ea1bf015414850dd86b20f3a6d2c3871b4943660838198a18711f44f44deb9bd637ca85ec0fd000508d62218449046a42ae0fc81c6949329242278a68a11711f45465039a0721bda71dc3a707fe155471d5077895612c428150458a7e412a620cc41159e089c6264d13876e344a816cccf1a2e0d0c63b4ee3a17a1ab26e2cee30b211a5626e90c287cb00c434a42bd857a0f946e2425d84120972777c4c506463bbc82943f5808201141fa500b810602142668f6c89d701ec27586489e2f0c7c78b4fbd818a40aa76fc4df0d953af62a88ede969b02347198e948b6b05245a642eb882e0e848458ebd05d61b3c24c85b49f531af433a8fd0988b0e84622463b8c6618ea7d3cf171a9a41f2207c31f082e15a41d08121081e422c8054e77824239da6d2c41d081518de21f84bd1b4a37ca174c63705d1123e28a85070a1e145c2474fa1888a110c2454f6b898640b22ccc5990cda3b52789c31f0d971b2c7b5850b1e253dae5cf85050d9539be25f8e6e9ebf174c36a867f1b9e3c3618f8f0c9e9b11d479181d303ea0b12787cf6d01013aa61c28ea89d9b11d416582c703f63a0275ac6751a66102c20484970a2216d2754c40b1d9a34ba751c3871f4d39962a880c5055d37362618ea29a6f137c19185b48c83146428883270c8234da246c5190a22142418f848d20ee3ea42c84dc7830e01ac0c54daf88ea00c401782c895f311d402a8031005e014c7de49f783e23daa4e1cdcd05c5101e1c0840690d3146420746a79c5e36bc6e3447588ea157628e8d8a88eb11d42ae468f899a3ad224dc5850935155e25e8f0f1be511d623a855713061a9c25e868f08ea14f47d0894e80f3172c03c85cc8abb11d42ae89668d1f1a9c57c88690aba11d44e1868f13ee259a4e1c47d138627a44fbc3610b3242ac36248698d4e11f423a89f71cca2be4347847510d22762732c4750aba279263fcccb089e31fa1f0c56507c13546132904495f311d42ab898290f705c471448698d4e12f46f986c50ca621ea347c475129e15744a28e6108ea060a0c8c19100f204fa23ac86908ea109c20f895488eb11d442588690836211423ac68f1ebe1a9c25e84750ac214f418f8e5311b313744aa468f9ebe1a9c23a8e6510d2106c6f986bd063e) (ReplayFast.packedGroup 6 0x1d142028791018a0fe45d04207809a1d3481c8f94818f0844026901704b61e3426d8e610f11003621f85c9005a00c40638283001a132c13e85a108ea08bc38b86eb0eee1dfc6cb8241097e13843c28231040e096e2c184a0845f031c14184cb0b9200342d084750a3a013411782bf207108c602680530eea11cc7b28404845f00bc5d5400d845e0da4208843f0b9209ac2c3804d001a004402a84cb071208c423d848b045a138c3be878d0f021e6425c84bf1a7613841c18583040e176a118c04d0a062ab42728724845f10442e4826b00aa08ba116c5c91cc1031e2e4826b00aa031c208822d045f132c11784e50a063984245422f809a1df41b0878c845b17240198cca818f1724029803300aa132c13e85a108ea0b7c6648caf05a21cfc1b0874080ff166c3bb405f852a3782026c04d0ec208bc19184df046215846ce86d30c52097436b85d50d9e18e4142822501ce437c141804d005e00b4135805f0e8e3ecc18486f308e20d2c7f582e70c92025c0638a9e80bf08bc19184df046215846ce86d30c52097421f84c105b2017c104828304b61b5c2ea8625050a089407390df00a600bc02a834b045a08ac04b807f170a3ecc09d846080ff00bc018803300aa0b9c1868ccb18fe0e2c669807f08ca1792186c6e70716117a173c13b20a22e22142c23120ce08ba118c22f009a0a1417384cb1f6608c41868ff516a20a0410d86da861b0a14026822f05ce3ecc26580e70b321c3c2a0856121be12ca118c285045e3ecc11886a10e1d08c61428ff51f661aec140822f050a3ecc29c823085cf1c8c7fa84cd05022d447d9821b0e9628943b94285809a0c3439184cd045e013401680310ac20a143b9821b060e09043a583231b3a0a041688dde850b158411784df009a00bc016803100660c9c1088de10b5e191c829850b05260a5435686cf0e9618e473c8daf05ce1e6c37a82cf023a0d1c1a4857b050a04dc06386fc861b0c3428285c90b0111ce02a805305be00bc019873d08e61db22c0c30b045e160414086cb0db71cf42b082d10646377c82946cb845e1a8435dc22f0422137c3654581899608bc26f802d00620904556820708f6160435d86cb8dba15847ad87448d7708bc350c2950ac237822c0c22f009a11c439e85610a820b44771857a8a0b08bc07390df009a1664186870f0a9e132c2b084b385a2367436886870af638f423d872109c6420a117c0e70e5106ee0628dbc809b1c6c02684ed0eb1013602687150ea6039c0dd87270e1a1cd40d880e70e1a163401680310db60c5c56841bb8e2a1c44026875f0412137c3a9858100a601546f986370d8a1a240dd807b0716351c23041bb9be61b1431287530412130c11781b10e75013607387290e2a1d4c02684b30986137c0dd871d0ee2082436541bb8e2a1d4c02684b30986151c0dd8df70e2506ee2a38dd30e9d0136026800f001a004427681ba8967039c394829b1b5e0b3c3a984b30e3a1bcc350807b0a0a1aea259c32309be0a6c6d782cf0b161d4c261871b0a8e12cc6f58e53050615a438b87211ec61c6238ac02f00621c5423a872b060e3552395c74f0ea6130c073872b0eae1ca238ac71b0e2a151c2a587548eaf084476f46cb864e1b2a3aac74109da1d1a309c4c90c251c6e2a4871581ce413439446fd88f62a9454e4613806200cc84f459b8dce031439f45998e4609ac38e445f806633242cd8cb684e3131c6e440e784e21d6422f86130dfa039c2cc874f041a3b5c3628753087e16047f187548b33117c37e861308de1cec0d885990ea5117e07386130dfa14fc71786c30d0e158401880330ebe132422f8f3308f614e42bd46fd9bce1c42186c30d0e21184e30987528dc309ac3af46138ec209ac3af8de70e22184c07386fd08de1d3c370831f041a405c3ae46fd86c2015402982dd0e7600c401981b10a723202309c2710eb116ee7af86b88623137430942718e2a1c6c07386fd08ea14f43a985bb098e089413e805300aa0b7c18885910d7a35643ad875704e214e42178cda8eb71dbc78b87448e371bf423a85250b76089413e8317043a003c0068e3516aa0c0a37ec0e70dfa1c5438d875c8eaf039c38dce710eb51c5613e87608dfb00bc01983a707fe0f3a2ddc27d0ea6039c2dd8de70e46368c38a45bb9bce1c6a237c29b15f1039e23780e70ecd13b601880330ab2118a073c0e70dfa00bc0198f2d0666147429587571409118e264846287a32dec56481391809039e07383d1028a16ec2764a0782c6056c5e245b9965a057c58544ed9f66379c18a40e78822039a1e8c0e7028a16ec3a7873b063a0a542a284110ec2393c08e86e081cf015402982dd07a2051400780e7140a13b42dc802f00660f2c2dd85c508720c4c29c8c4f19ae054c5e8453985a21cea1e8c02f006611d46d7853907a116ee2dd8eaf140b00bc019851d0a560f423abc42b079d16ee197802f00661d5c29285bb0a720f3a2ddc52d085616ea3abc21d001e003409683048e3f2df45658c068db331bc6388b7c8b830d8457d446f88de1d9a27ccaa316f204dc5b544e981fe2e32239c2d119d111be2378473001e003409944738b8e1d640298e27080a00bc016875b07f230d45d38afd02721b82238c77104d61dca237c767065e38942e18de71d5e36dc2968af9062d0e661b08d4684e300bc01983ff0795)) (q (ReplayFast.packedGroup 6 0x30923adcdc70266061a3abc75718951d6611180908eaf2b6409d8b868e270cfc62342c385860b1a320c2fd05fe1c4a161c64105851d5617883148ea7335419f8cba8e9f0964648474d82223c7a38ec0390e390a7614e822e8e971aec5db47479bfe2dbc09b8aa88e8b2adc09d8b688e83287c5018a1d13fe04d45004739836a0acc39c473f956604ec5b2473d868a2b72377c1f90ddd1cee5e18c6902ba301a03fc07f00a91cb6160824089d313a466c40f18e5a03c239cc1111c611cde582813b152d1cbe2ac8f38834f00f401d80371669068e0d381a30e5d1c7601e871c81e303c45af80f516ed1cd60ab8b088e67051c0a8815318591cc65ec814d17611cb607c872c8e5f112429d44e9a00a32fa0e6c10309d103c607d80f901e22ef20cec19d03991ca60fc81ff058502563948b25012a2b0a0adcc0b165e056c5e3472d81fe03cc5b0472b83f207fc11747298136025c548472797b6307c0ad8b468e4b087c70d82788e47011402c47218ae235b238ec03716211c6e04c809d151d03de01c80f68e33060474f47178e2e32bc0f38c828e2f07a40f58c7c8e2b1c5438b81ed03c2326238bc715191e0794659471583c607bc0f58c9283e709940f981d28e273a5401144f9957213e2002c25100091c4609b8135155d1b862dc86e1028e053458a45b98e221b842dc471196322ebc0b48c0886670a6c3e587110a5a1c4c199831b0f7911a626c84688e270c7c3ee47118e220c743d1471185361f2a387c3a11c723582386c1230cea35647448d388dfb154476741cf8226073a37bc3a10832102237ac0ab1dd11bce2e18eb88ddf00fc02c410381fa04040818b768dd70dfc080800287fb04041fe46e786c22282207cf5f081d1b860a48a068c4727cc2e889be836306c470686231da90bae09082ea8dbb105c35c46db98d22e7409a8c2a8d97344c5ce46c9803e0d9a35dc0d71bf6051c0a78b1e8d631abc42f41f7808607dc02c46a1975a04d463c469d9e121a5e20f84270fe91a0e20b841b0fe519f622788a08ce30484751466f9ee63dd4099466d9772053c590425b841a131c12d465984da384425c45a988ea0a6c18485a88c8f064c8674641853a071a31bce5b0cb918b62e48f608c57107c1928fbd023e3ad430142ff8546049c17f4629815604b230ac20d1e25179e6bc83d31ad912160fe8203045d0f4e2428f7a800f0264316862b0c2a179c1e98007011118761b283670ab20f3203ec09500f917a620f84088a1b08241c288f3098e189c28640099d7a0314813400583c200242f48089000a001c30e461386623a322f6c3271dc917960fc82c48bb70484324459b8a320b922ccd0151ff1160609086968a13407c6e780110d921422285c31f173e1b3c31c85cf0b26142c358457f866236ca2a4c0290056153c22a44d189a2086c1838e6b03863f32284c5090b2514e625e8df30cda00a4015854708a914162b584ed86da136420a8387074219641cb400d801a423a23cc00d08f10dbe006836e898300347be44b3801a3e5a250c00d0cf9080600682008923003478043ad801a0eb2243c00d1c3111ce0068d9888e300346f143a9801a0ea2237c00d1ae9008e006802280b3003402c44658b1604ba230c421084503de07b86708717137c1c5445f89ca352a225c0e303150f5e6bd85a281b303d406c43c18242359a14bc029052d0ef62bf863685d715a4175438b8ad21a0a1bac47513ed02e629880b88697137c32043498a863a82186c54d07790bd62a8900883bf077c7bf42e788ea39fa171c4751ce90b1623a82c4859711d416542c788ea0b1a01ac03900690a5e14a829685b311d478842c98afe40d2156c4751e8d0a4e2c182ac850b40a4810426b85823c8212ecbf702b62d62122c1491625018e145806284630c5418b82f5045f11d41644207890e37b20e7c00d1eed06d6088869d0f2d06560ce81b508fa073a075c1570329039e70984f2818f162c14d8f62817304441e0879680ff09541288c9e80ab2cf459b824f1695014e5cd813b15e5013600d801f026500ce0198c6d067e3162019c345216900c623a829f059500be07b80da805b021458040118c7e373c2e986c9081a12442ca400f8a92375c7e0400d81ce1ca400680110e9d0036006800f063614fc57c82931f560b8a008c46f001f1cec103805500a60b7c0068055001e112c008800f05a200c401985c719f5003e0188033001e02e400782d10a9615fc01780310b8e3d946428a5b17261e4c3bd82a70aca34fc3618cf70d0e19bc2148d3d07ae1b32007c2d100aa171c7b2800f0023122c2b68d8a801f00bc5c9803319da014c007801109da184c202837519e60edc0758e570f0500363b086e1001a039c02687390e66150413e8f650e5a1cbc39882bf073e0fe42b685ed08fa1cda006c5c9009a039c029802f00aa003486f827d1d720b7c016877d0eee1cfc03f8f6505a2101481d8778805b015402985c901ce003486f8eb905be09f40268033005a1bdc37586dd1eca0d84168840519ce1bba016c5c901ce003486f86c104fa132c026802d0062031c117878d0eda139418582451aed08be02a80531d720b7c135803306c2081c15f851d0ada3b24245893d0a7211f46754207809a1d9a063c4bf0b92039c00690df1d7209f42a0843f00a600bc019831b018e1e141b082071eca) (q (ReplayFast.packedGroup 6 0x17242f685970a2e4064310849b2135188606285511f29165e2cb89b48acb247c2b282928bdb272c4f189e5147619fc6e7902313c90d2e2b08292864f09f42e4832704220d2c35285990bda26f41da863d124e131c75c88be893723cc263849b0c4117b61938569084241f409885ed0d9e18e4821832720fa1b4c26f894920de23fc75c889e8d4b0d2c19382110d4a0e2e098895486970c9c108838b10d226dc4f083830242106c1a586b290d30c9c2b48421026217b44dc8a270b351a964e69017135d0e2e19389c90716271a2d7c6610d0e154c22d459b92463ae445d459793b240644e5458191ca04c44734517842226d44e089bf02420e841c384151455143e2b28a328a0f141c287450998ca2bcc09b8c2889b32ccc38842eb863e0baa1c5c12107151236108832709be16bc35e8ed8881f0c8c46743c18742397a174c2e90b8e3cb46d983c1127e25bc18c88db0422166a1e0c5c71b660c6479683c11272235429f82110b0225a21e0c5c71b660c647308f2d081e0f0449e8935070e358420a84d906da19ec32d839687830e84090848d070e10541e084930d651236090850911a1103e49d89550a7e235c2cb894885d30ba44c1893f12ee04844f7840f13a213741c383e99ebe21a41f4440f93de103a174c2e914b2145c52a90c512690ba624686a512e20ba44ae46a592f2123652680118242123418f80110d4a361c2044a4d92aa29344b44a59934e268452389968a2f267c4c985158842294a287c5150a1e145c24e840c94ab1a7c4c8439386c20e4c331834894a742fc34a4a4d8ad228fa51cc2951471166e4bb895b074204842cd4a479ac229162e986c71db129066818d0107b62f7224dcd590636410c24d42e9882a14fc1744a3f89ba142a51dc415146128ce1d08121082a28cc5184a39818a356a1a9c3531f31166e20a8ff68a330f6c1ec8bee85d3387417444098b364032174c1211f4a164435e86750242102c204849f0a320ba251bcd0717ca0f6c68746a3873a1a8a519c2950a8a12762c2849c94630484622474587424202150c7450541165e2478596945f14fc7ae8ed8945b087483c4a2b86361aca351c5510d451d9e77983130ef91a6e5cd876718c917b619385ed0d3528a656d8c4c8b67005c04187748a1b14346a04009852a002476943e9863e0fa42d94a279a6e41844794495863e1252350c6a11879287650e8c6085432ddc562813917f906a611082a1035128966108b9502722baa510c5550b45287e56e8b8b0272305a506cbff02be2efa305ca0d0c1631aa50eccd7068a32f250bca0f180205ac5d74a138a4214d486e8368837f0d3c0df87229423122402c4a0d8c1628322dad0631892319c1a28cc2829728440a585b4942330b40aa8b208c17182c3998bb902b22ed2507c15f02ca2f02389cc5b0e26313a39ec73d15ad182e0a5814717d1022e305808a941b30240ae8bc4941714ac1e441a583ea0692504c4ab04f1281e2b08f450af51a8e14a86a2940b0ed44934a0390aa216c1b088508c2b131430a473b89e21cea500cdfd1f161dea4ffcbad160604ec63c49f7946a27ce51f8137141d1cfe39f8bc291f330f4581813917591cde39b8b2a900f2e74615813915e91fce1918d351b391e6e3cd8b7f159a04e4604479b8f362dc409b8aaa8f3704ec09a8abe8f33158418f8295212234f239dc4f70971054639d879902a2051c6154799976e052c5f3479785a223e23c9c39f1a9d166609085988f230a3402c428f851e01623c6c33121511e0e0978fee8e9f062c17881848d3f36842c986bd0cea34cc34f45ed9a9a17b22ecc5d91725053e62b874f17ea053c5ab473582c62ca2127cca1049e095459c466d82d605b458b45d982762ba22dcc5d90b7219b40a987348e971e0c5208a3102ca28ea355c6ab0dc31d2c86440eb812e03aa299c5250a65073607c81cc8bb3046c37040b98a5602e20f2c0270bb106560f281948a97152c6e244798ae211e23c4ca4514720534545478596b231dc0a48c3a8f071e0c0a6815914651e0e532814b146d1cbe510872f147d1d3e0a98157162512ce02c84b309091ce66e886488c370c7430d453785e20cda019c0330e9e331a299c5330a6e1ce23c0cd1719ee0cfc667477f8efe1a0e34187f50842200a3bfc807101a10543fc472f826a28d20dfc1bf0e5d0a2614480588efb2e5c62f813518491dee61b8ba9026a31d23bccaff186e04dc63a4777960a2a5c09c8b1e8ebf1ddc3af814d02a62eda3bbcc071786057c63a476d8eda302c5e3815f18f11db63b68147029a2fea3bacc77160204dc61d47738c963cea3b8c1731c2d097e712825f1f1d1d2e0ab8153162d1c6e78e81848d572f1c63c8169165d16fe32c86aa8b7b16fc2de405380a6319208bc71b022e0b1a38dc2c71c820b2a388cdef0e221d2c5b945bf8b7e14b476240958e3602523b7c0f901fe2e4a3b6cbbb02a630f23a2c745026e04d4550440598762eac09c8b00878b0f1420241a5834a074a3b3c13518511d3e626834119691c6e04f871a8e9704ec56040058132001212ec25d18751d1e04284f88e3f08dc042415b82b61c7c591814f17751c7e0a48147162d1aee3a3871e848b1d2c35d82451bf501fe5d58c77026a30ea02ac07f00aa1d3c6624761a07a0c523afcc37028e2fd2002c0f500091d7662f8aef026e) (ReplayFast.packedGroup 6 0x4ee231879708363f0a014c02700522dd209ac0e500c9040e0818aa7026e2db2081c13b026a2aea07dc1cd020603ea28bcdb901c10f6662e83d91845143e6dc84918ae20dca07dcc5301f603fc5bd4421804e00ac5d1440f9e6e1244072813287bb2d8c5d9813915610f6609b8aec8777228c44c88a50d3e227a1cec31f081d0a667b281ba816f111405b40e181aa034c77980e083770a640dd857f02610e0e68283dd17c50bd66138b9902722bc215fc139172d0a660dd85c505d109c65c98c1f02722ba20ddc2e90a1e09c42d281310532357415f850f04e216946ae8131053206ec26585a30a4a42cc17a83831232244449084dd083642ea1c1d0c5082e243448b8d2d12390bd61ec8af28377143c13885a51aba04c414c84cb0b461494859838303760e7457982f500f6106c4d742f595e601ec4d782f5136d0e764de83bb12c106ee2b481bb218a105c1d0857912a106ee2b489610a86137421081bb0c9a16b21c1c383073914562b087f288b715841688295063e3d5479543eb9422140a1ecc91300f6224a1c9c78708090e461ec83df17bd09c6174827d05d2143c138813105320e441c983eb064e116c80e891888b7105c69443eb92a243144af4383870615121c9ce43073a25841c989bd124e0eee2e889ec87274074489839312550e7644988b5117622fc2a8856107f20b442108e930d290e4609882e90a1e09c47218299057f25e415f839d12ce0e4428a439d918222f445788a1082a34b215fc9db123e26d445b85d1139509c617481310a1e0a64208859f0b3a02141f582bf04e2106c86286950d9e367c82b895e8707106c26e90c50a2d09c61dd856b04e20e744de892713fa01ec06280d3155d09c62b483f91b221b4c36886530cc21a1c22d8d3d122624ac1c182708ad727844dc842100f62c0a1ddc89311761ad445f42bf87d60afc4b389710723358433c86611b7a031448142bf9e06230c49689f11382279415f83f9018a0b44783838300f6131c1dd86630cce194c31a839106b20ac21f5c95d0a8615142b58575135e246403d80c505a22ba41f58aae8aeb0e7c2b484170aea24342bcc0c50c6e36f22bac569070a1b7433d86790ca61984343827107f2116c69e891c8ad7245c4d6807b05a2159616b8ae88a8b22ac458888f11660e142a283f9018a105c3c945439236272435a89cc8a2f22b485d88b88a2b188c494450f8b920ba2283cc4b182604dc56c449d971e315409d8ae485330c2c69885c91b2a3bc40b98298857f230c49689c1057e279224dc6bb05e2380224ace0b118a27e44fd89c511ea0e14220c4c70882082426d849488c70b4447f43e19f5237321e9c32311ad0e76477892720ce22fa174c13105d20e2e198836d8b8e36ca1a4cd8d1d450bae45288dd11e6253a174c2eb05d20bac1a4895d148e25c21a4c2eb0d3e39c44a942eb92ee25e44aa851512d10ba64c189ef12b625bc1c383a11c8a364212dc3850a0e096a15fc5d113e90a663a18f1d00a504c6174813105321714730893d127609f449b8935127215ac1b6841507f21c3a14cc13109360a644cb89a1133a269c20a8df10cf219843348dbd06920f84062835906da242c49e847507a6263469689a88533126c09882e9057e0bac14c8991064f106c17ac49d20ad0ac62a982b108c50a66174813109360afc17590c50996105c1cf89850532358c4ca85af0cf10bae15f8999218a263a15fc99f132615844cd839d1316150c1fc8d910da2198434383b90af20d641b0847b1c56268a098c2e902621714796827d05ea0e2c1938121073e40cc33f8dcf057e36cc2af831905d6176c2cc8211118e1bcc44243278b8a39842c288d712ea0c9c4a4821109c211043798383113e131c24acf4f11e50e2e4b081211b660c641c388d312be084420a8fa285eb1714796895105ea2552193c58511fe25d42cb896885eb234480c894282630ba424d813105ea172475c832712ce25e409090330cf619fc31286091b9e35c44a7432793a6276445b89b502423d4c3a242f582620c9c4af89530b923ae42b082f5117e41944de4327826215a4193838b073a12542e48eb909ba11d418f907d0da61b4436786610d0e18e4821894920de132c1a4845b0dcd0e2e21084dd054a172418f907d0da61b3c6cf86391462410c2cd906f13710c9e18f838a85eb0e7c24a4293899617242d0413182623c0c19389d313c627c449490a1052640cc06286790cc218cc1dd857505e90c9e2878517064e048481986790cfe18cc3048dcf0012240a193c92d052a17b2098c1310aca0c9c5029033083612762e986d50d290fa633f8dcf0c1219e43198008864f13742c042eb852a154424e41318ad20bac193839d11fe12540984327922e248c26e83e885d70c9c1da82950c421724175842109ba0c7c16885451f4e281c84b88ba8c430bac4e441318262246a2f6c2d10d6e3af22cbc4411471143e49289e50a1e272a2c0c3e913c115964e389190696273224dc27d05d10fa6090838708360fa2193c27d064e126c47588f111da172481981210cf619e433f86250c6618246e78009119a3ae4445901b11c5126e469849b0aca415c20d8f5e82630c7c0984565863e160224dc8ef11ce0c7c2e4856909ba41f436986cf0c721a8c82188cb1d7223848378888864f09f4193849a8a2f274c2b289d88937))))) (q (q (q (ReplayFast.packedGroup 6 0x275c4d988e9023e0e14755832a882f0fe46de80bd02050fd6266821705161cb434743bf88460da61b48849082e212a1b4c41f084a25a216dc5d30daa3972123c193023e3aa208cc0cd023108d63f78e710fd1056e7db815a83db047c35841d790161fb46b4880483ab3a0c44d41bf863e1f2a0b2ca0d029a054c5d940f78c1603dc50b8733176905860ac8a16829706fc0a5816502b205b458c414b837e052c6048161165906fe0df81d50e6a30020eac14d02ae2c720dfc14b18d5056e3888f4102b6192c07741a385a223f20c1c1bf1ef103de0a68a0e80970f54230404386f603da01ec18f09d100ae0eb80430a420a4c0158435046900ae11a85c70306010c1b4802b06b228f453b81d506fa040427d850114fe2a0c223887114a227bc53883bf068607b476c803d14be012c35e81a30d0234cc5248da9090508d65438043846a1da40228043008214a429a844507ea10a421782db048d08d62d284ff085e10a411a90710c8508d621784a50a4208d42d18442846b169421784ff0852190c2188429085e1694223871f088621c40ff8f0505b608d416b8309025e04c43e9423594261d0411a87fa888710a422145a5885e10c4870452f82ea3a7a221ca130825068e1b483590a5214d429784430a4207ec15a81a28b37014c0cc4599802a013c068459789963d6214ec73d158d0a1e0978f1b1afd074e791829d03a5001e00382868af30c543b0829b1e921d6229cc475218114ce264836689c716b46394491826e2b521d4c3a907990f4629685328603158482240e181c2306214cc2d1105d098660c814717a9097612a873684b313342728fce8377014c097413b8aaa390c72441358e1214e438540e198a604dc571400584ba0012011c6410252008a031cf410e35014e16b82990376014c031811b02e642a42cc843119ed018e0dd829900c6014c0cb80e10f0e04d435f8300826b04d404240e18aaa38ec6f2841107fe033c3648e4c80a706ec14c8063026a038412c87431f16014c187878d02750966208908481c306ec14c8063026a096413080e10b3616ba070c1bb0532018c09a825904c20214070867305ea157c18c84e284b3169471d8259061d09a6178830e84c30a640dd856f01c202143884135853206ec13090a90af210c414c806304c236542698d890ce609a40dd90a9027604d47a0818a827727fc09d820684d306247a08710816f013405b837284c30a640dd86bf04c1009e013802b1749098614c826100c6134c14c826906163bc478e849085473c747f84269853206ec35f806309a60a646c486c103760cdc134813b054616bc78e82068547011c77982a301c20fbc139859684d3018c26982991b121b042c381bb1c0e09a41e88d0f1e1e27fa248c05314421d0a17acc59183e04dc57441cd865a019610e8dd880c706ec14c80650f1a018c02381cd092205bc17a85dd060309c409d88f885eb0194031849102ee05bc0dd82990f1a011c18082cd05e912460e685d9062e08dc0dd829900ca1e340318047092204ec4ff45d980c60a6402380531e3a073414c8063008e019424881bb0f1a166e09d86a080cb0a6403283130b0b10c4685406583760a6403180e5008e0c4c34d806500a5018e0dd806305321afc130c4310af104ce68385f517c9018e0e6826100c604a409983170e9e0a2c048413383760a6435f85850b35018e0dd81cd0266421c03184130d7509860dd81cd02660c4c13085db0b0b07340dd8133210e104a130c1bb0266421c20985ec8267145c1e885270a5215c41ff83ef01ce0dcc130801b003e06140c582fb026512462d782072172336a0e6c491062606ec0e682990f1a15e667b813b1a51138e7e184630f2e41642a144918532342c0e6c43103990b3610d8e6883ef07dc16642078bb231620e6c491039a288c14c8032839b18840dd829909221dac189831709c61e340e685851e82062419684cd01c6010421480830826003400c83a7040e15e2310c1bb09221dac189831709c61d3c0dd82990f1a3d042c244e3808e145c3a785290ae209643a18f6909c60fbc7098fb084b3011c28b852d1e92011c12c84e3030917b60dd8299087a0ffc3b345db9e3a3f922d7ce0518b1124614c8e1687a31d0c1e8440f809a3efc6e383ef0922103a1e8c0471aa6096602382a31de60964070410382060f42271c3ff1b7209661f7857113d102de26585870ae2138c05b424f849e331c64a8259167d081e10381d28af3133411c8083040a006c2778a1106ce15e2103c20703b500165fb8ca519ee333c0028b588b5b30d409b8afc80c706140318a42853310ec14c459d8436404a14cc5ad0b3a10bc14c81bb0b5e37f416b813b093916be02387431ed2143e1f7856b1baa143a2d6cf1d0b39166e16b859b1a11167e2b58e848b3b10ec16b842f0532167402381cd839a1dea2cec2d7085e0a640c28f410ef204ec7e945458a8a306a2cdc13b19a916667e185610691165e29385711c260dcc25c801b04da02421cec39d1e622372224d0a503b6112439d4585854204ec3cd42f585ea04ec50f45819a1a322467f8f670cf915e650983cf0a3e3db22bac3ef09220fc21d7c58b1fd10a8e0238743030902ee1d782a3017515ae28e852307e10afe57782bf184915165db8b1f18260014607454385a223ea1a4c4631f860d243cb41cd99e2) (ReplayFast.packedGroup 6 0x86c7788fcd07ae07e486b41359aba04d2103cfbd112904d616c8ee0826721dc12388bc81df3c74778808481db047c0908854801710bc00580ed1e5a03bc7b28db302620c643de87db0f96084476c87cd0f9e123c36284e1059103be217857e81db002c09a837b01da1e8c6c5842f1b660cd4295851d1cc23d941bb85890fa604cc74f8e4701de007c2c48413079e38541b3832b09920c5412f8e16826716e4708832b062a081a076c37b026a10bc00585891b8216f47b284e51b161474295809307063a7c72380ed01de015c00f8e15082604cc1e7853302820bbc70b43838b721e8a1bdc12f026a10bc0058e611b8238cc7b28db31b560ddc17886ab040e1eb21a4cd9b1f3109ce0ad82f4840f29041c8838283c30fe427141358016162421781351eca13946c58db3074a1474295841304e6078419a8207109a14a42dc8e1106560c540b28c2683c336cc27285891b82078404985b9109909ce7148dab0d56213209ac00b026a04bc2c4842f09ca36cc1d283350e22142411ac31307ea0c52103c12f1d3e03bc29a8e15065504d6005842f1b82024c730858908263d942728d8b1b660ddc1d2851d0a5a14ac09a81e10b72212c04985b90e2208d4103827320ee1b34873830284e7156c703423589fe41c43668207908a105442441e19d3e03bc1e784f9003e38541b382ef0992050209ac3b30126046c6cd8faf1f3236ac73e82fb03b6090c38e802b0282025425d84c90a660f3c05e86ab026a14fc2c886c70c0e04f464e8d111a0e28dc66081e10dd5012e5998af68017012c0058976823338cc355404b80161f5408c804b001608d4209805309d20e9c171855f1db21b1435e86531a66255426e8b9f12920c642618d8f1962227a08cc00b040e002c11a81190ac23b6435e8d331ab212642f441198016012c209842f02320b5c2318c590326212a08cc0c7023239ac04287111d3e1db442541198536162c6cd8f9906e60fbc74f8e3f02320b1a11ac00b12f1081e3f5880d0fea1ebc26185610a7e41a20adc71121ca142208cc2f1023104ce516824282330bdc12180328097002c209804b05d2200c40687f50efe15a426e82351b85012e3ea842f0232391c4bc804b02b638a4355404b90f221bc0258a52823310bc103827306922554213815b026633e46d5811908c50d2643c886f00961b32139c4230d99081e21784ff09ea13bc1398561040e162c23287890bd1081e1d28387023601c41bd8349025a02ac103438782b6212a1bdcd9b1b5601c408c812d015612ca139c4231c0d075e049827308c1056e0ad876c826738a476386aa801710bc005813310261fdc2098387083613741d981d707aa1a5463c8d270da61b3c32d8d9f07360e5c2b18149012e0dec1fe41d790261fdc26e81d68267002c29087dc801704cc00589830cd6256c6da86cf1b3e19c449f44f3823e048442e402b80563cd212cc02b04b10ebe01583ae897300ac718449580561cea241c02b0b7d0ae601582b888ff00ac392446180561962223c02b1e2910360158fce81cf00ac07340b9805602e20dac02b03690e96015900a874700ac6dd4071805601c2195c02b1f610bae0158f9c85c700ac17140ad805602b2121c02b09e502d601580b4841f00ac7a1420b805635da0a0c02b097103e6015853a801700ac20981330b16002c07c805305d20a6c76180c70abe05043678d9f08fe046c7a48e6b08c10506869850b13b903e60058133085e2134015858b083e0cac273900b083e047c61e8c7913fe38a474f86e0801700ac2c58413076604cc175805305d2031c4ef800b043639ac18382431961002e4fd8053054a27141c2879f0f3a160c24a88c5206e131c03d811b071e193c32b86751bea1824206820f0416050409f83a50746002c07c85f085d704cc21788830326277c20e8c788267104c311805305d211d409982eb0d3e00442b0853f1db2412c362865312663e4c7b5835900ea01ec701889707ea237a175c1330c460ba4209869f12861a7c02984751a7e1b143298f931ed60d6403a807b1c06033444c821b060e0a3c8094243899a05f478e824301ce0fba099c4130c460ba4029847502663b643628653129e3e4c7b5835900ea01ec70188a507ea120a099c62300a6104c217829b1db21b1431281331e9239ac1754133929e0ecc17483d500a6046c76c86bd0cea1b1432984751f263dac7e8835900f60e947018447060e051468390af026622940be8cb08c47188c22185dc8c47213c76c8d87023e36944ae462183260fe460245f59fde266a2f6cf650261159e52286f68a17159c869895a89d315844aa84dd0a1613a22f4c86f147e216224cd06b13260474285849921a9177629f8eed0ac2434c42245db823e17a22eccd5f133916be08f883e8b5b0c8c3de45218f9a14843ea45a59aae3b2a11ac5cf1a7e08d22b1c80b1d461fda29ac3150e8d09fe13f80ee84b7048412d41c98392034a294c11f1fe62692290cda30f9d08d611a87ea89d324ec252c69f1269120e35e8d5912f22374811894088ff3a8c4ad446188fe11844a6447f9b3a236a230c6d30c4a228c47988da888f02f40298ed90d8a1b1c312860705d640dc08d81410eca0eea011c2fd00450b4e2b182d308fe15ea221c41f08850cae08f856106560b6c6d244458d7a34cc72e44438ac214fc6a18d648657)) (q (ReplayFast.packedGroup 6 0x262c43389b9137a047431040e181de212c077800b001217140918f65025e04cc070811d063a064c2758c0505920fe445f8eb9124d03860058009024604bc2c385c5038a03bc0998f650822267c0c983f907b2040c56490e500f6038445482d11d72241a099c5c5082217d2077c0ef0f9a03bc3d1800b001203bc208813303621f42099c0ef02461f2a077c00b0b0e00242e28123038a3d94097841101de04cc43181e110c904ce2e28411023e064c60281331abe180c81580bd0e2104ce7b2813281df002c2c380090b8a048c0e2812f01de048409a90070cf619fc1f486250c12373c80d8143200e19fc6e786090cf6194c0908385032640ac6e58c05076e124c1c641358822211c6af8603205602f4090841103aa171475c813481df3d9410480ef10ae105c32e86751ac2214a077cf650b8a047c0c98fd501de19e433f86610c123ef420b88a71d722412104cf65082221544cc811f0326106460441c584b202120d8d0251d5a17143d98eb90f7d050e40b8eb9105d04d620882d70a860a82099c98707f22622091c00b0012171420881330faa212c4a481c9026a25840c988ff0246227a099c1330f4604cc3e6800b082200242e281c9026a3d94099820d0f7a1f4426587bf0f66082414181b10fae1f4c2a9839705ae0b441fc814318a63f9c1304133801600242e281c9010a083420881350452211c0998843073e3d9403d8247038a358c730809305ae0b441bb884515260e545704247870a160c41384411cc220f2114cf650b8a072409a811f032608a412380ef11ee3ef430186750dee251a123c11f048e19fc7ea86f71159091e3048fbd111908a60c9811f113603bc4a2420d8b8a37020a1c283064232a46558e7d1821048e06281c9026a17440a186050c4a23cc46b897302463b6a0e2c67b0c4a23cc41441338392205a091c4cf0aa60e5a077c38500f6131c6978a1b0c09002600584110b9203bc00481230f5e1f8c3fe880d07061f8c3f587b9041a131c194863d0fe9048e00580ef0012172420881c5044a3ae409187b10f561e941da87a0824704cc0918229083e3f7c20f81230fce0e14748867684531fbc4009025213907160e287b10f561e9c3d2869d0b7507160998123038a19dc20f83290c7e43443f387b7070a3a4432441c58fde200475687ba82671f943ef87e10c36107c2d286b88013172420880090266220442c887306f62164411831f10ce131c106863d10dd04ce004812f0b92104409981c51d72091c08e832904b6064c6008c0504520cec1db84e71d663f24601425b88220e6c0c98c08848f266c4838193018a0b446328b8121ca3162114c5c91d7204bc6008b670676034c2738e151d6507162e480090f06262c454819300f602145674133934e27943578133044a071484d41339382230c0c9824680131724208813304be08a475c827304b6048400482b110660fa475840098242172475c90070cf219fc2e986330c12373c36a831f00120b94289907f1069096e139839f1062096c33c82d884b7154406286610c661bf41ac8423140508a609782730452214440d82b102423ac418f87388453172426582730b0e08a4803867f0ba6373c36a82b9024201ec12d8fff09aa02f414042b987fa3c32114c5c904e608a415c867b05b3415c42942b9899611d42d188190b0e194c3128ec111e60d64501882b1da2139c160828185721c42139c85510c60f3c09083851ebe102a114c8191062174442d82290836214a114c551018a01ec1cf8d630cf619e433f86530c4a18cc3048ec102860d64114425f90be07b443b886b1faa0b6443b81ed10d63f5433f8dcf0c1219ec312885f203620920e2c295018a064c18e8748826704bc2e48ffa81df002c26585c9082218b40e4813301de1a740e287af0f8a1ee42b083251cba0b4483386d10dae1ef434385d50746431c1a3847b0502398a0e2c7d1038a0c9c3d441c58b9207243e8839f0c5a132c20f81c50f821ed472e90670d9e1ef46cf84070745071620f82db0d7103be00581330c5a097c07781c510ce244c3238427136107162e481c90c5a132c20881c51072208c2e8887d0aa60e5c0428272838b04cc2e481c90c5a132c18680c508c2109c45a807b0ba227542a981c488c3191c186c62d061a064c23190cc861b109c48d40ef801604cc12f80ef0d520c9c43042b188362182077c1330b92072431684110d520c3403d8461018a3ffc08d80ef04e70b4413942299da20ac40d58345045111861938834861b0e7c40a80c50aa20ff435c86790cc218cc37e830d06b22284211c2d105610ff620d881c87af176c2e986d5083e397212fc00b0c5a104412f88631372243c20f864684bf002c316841104be21cc4918193219e0e6e21389c884bf002c2e481c90c5a132c2088587073620dc40f807b05a2419c41684e704bd0f3e20d886c87370e1420f811f05b6102a099c41102661f721cbcd9b1f5e3f2a099c5c9039218b442789790266081c48a83919f7a180c33a902f1369081e08f81931faa19fc3048d2f040d04ce4dd8133070f10744e543839d720ed43e2437b9d720ed441c42d987d23ae441f42c9852a03143a44247863a13aa0e4c30b048d04d61848ddd0269071620880ef038a00747d780d3059107160e28fcb0392366c164caab1536053454c425f85721592123cddd09a6) (q (ReplayFast.packedGroup 6 0x18c414a89bb1cca1fba09fc25f1ab239dc3f7825f1ab239dc1c284bf10020d8476a813f0d1501e64a7896704be01e41cc868b097e0e141b0813f8caa0e3203cc25f12ce1eec02985d1040e209203bc25f0a9e09844a284bf00ee27ac2c886c30d0e20040298877023e0f8428890c680ef09844a2825f038a20040298877133a048414a84bf0f161e3c2a785d903260c7434286030e921144229813f018202fc1af835b035a06bc03b807884c3097c13087ef00a621ac19289c50b923ef430286031abe1a244c68ebf039222ba192c0c50a9e12f42c882d10d86152c3438513218d098612f8d3b0d1619941b0839f0dfa1f7212fc915124a097c33d8fd50f92014c2d7425f924a12fc1b083850ca60e32115c2d10f7d0716316809f84c2027c02987c305a2172484a409f8fa209840e2896104560b5c2a1809f04be021470a80d315ce2e441a481391839027e4a28325013e137c28643259192191c41642a19bfa3c743bd4261838a258420f841b10da014c3f841c5838a20044b0805310ee0e1c49282d11002014c43b819304c2335c6b78c6084c320040298877023e064c18588bd1d5226ea0e2c2610b860b5c2a187d10b0e07146c58db30a3a0bc414982df08620a82188cee1085e16a216fc23f0f0e002216dcfdd07120d5c1e4428f88620462144c49b0e6e05b46fe423f84fa3bca10cc0470a2d04062a68e210771027e44887b70c8e014c40f405f8a82158418f829505a2116c3cc865100be3d5414481010c8a1ab40d78347218e027c240862e839f073c83b404589ce3ee414d8475043a162c26680e105161a3c11f8219008a3c6407c872104f10a2614a831f0c7637a212ccd17067e33da009c01304b1012e009804a8233004c08c400980260022011c0130045073e00981ce84b7004c1d4420d80262842100c0130f2104c6009828e825b004c144412b8026183a072c01309410166009820080a3004c1d6404f8026121a022c01308e501060098470807f0164009c03f009e066401f80130b1a1b94022804105d210dc1f7403f825637e409580130b1a1b94027803f0082014402982e9041a1664337874f01c904ae16d803f008216e437f4015866204c2009c763002a004c096825b025609f43a886e5009e066416f87070e061c04090839f1fa2406433d867f0df618943048dcf0622406c37c42df807e01042dc425b8dca014c23a825b05250b6e020803f0309096e01f804f00a204b43378041030a1b94022804104b504b6372812d0c5a014a096c2df061211d42cb8015002604b416d42df8026020c6fc8051009e0b7c00a86e5019e066401f8041054216e414c4311842e0a2c2738e0e841b0ffc106430d89ba18520a9cf2f1d0a0f2c1f68559069d051e7ec873102a6051c60e414d98b2307c0a68cf885eb155414942e597c6051c63042db86123bda05ac0b507ce3a3a16cc9c30b210b2628e8a0a85731a74784880d083a1fe2158c2b301f10a0e080837f0c21025e1e989788117025c04580ea84db333c1368429199909b61368bcf00820fdc2188008850302c40b78e7a84db035c1368c4d199e0a042148cd1199a0f6c1418009007e083438281310e9e3302141c26d199e10a46668cd107b6002410686f084e73e7c139428185022f3c0a98cd08503063c14080410012333a140c10b028a33440a68d49182909ce1f180f884db10c466740a381463c9c15485f084c3429c2cb425f89960e8a12dc053086610b41f781311dc20ba205ac0b50bc10966004843c848f10947e28efb1cb908ae2e481c8845313147178f4b045508360208e0882c30584174420b86421a9a104c1731cd504d67368135011907b61d084190e1907861ce8a2483ab0cac19b41b1824230ea0b0c0530b5204c20adc10d020e167a0a4c51f0a620f320a1c0530f7904ce0998b1f16ae05345954133826605240ab8c36826731d40b18c0682471abc3f281ed134d04662148008820704643b640f78c16058407b40ef88ea3cf2070c4cd041502de18f893a80170cac7088dda8013002c00480e100961f542e280ef00a5012e07087d50012002c2e480e10822014c316813100a63ae404284cb08ea161c4bc896112aa137402584e7016e040c09983190ac22e7c0ad84e30da60bd43448577129234ec4b9404b92f20cdc1e9804b209d0386005841101c2048c2e28e611eca1f4c3e883f90f9e14143ec413580de0502091c00b01c210443ee87d10ac21f343e7841b06210386004800b00a603842e280ef8bda0c2430940e181c2002c208894f128a0c9c4a140e585ba0b9a070c00900161044070813101ca17240298eb9010a132c1c28587024604d40818319066e04cc077864f0cea40c482b89348267139c09980e30f220faa09ac085114a2574263807b1b1e193c32b86750c4e401c47988dd026a0dac2e089a8826b1364099c4e7030e0fbc0c28d5304da140c3498e130055048e1c2805308ea046c02680b71faa0d94277867b1c56194c077c0ef097e131c45040ef871a0e3c1b0807b1141039600480e10262014c23a800b082217242658eb90b46021407784e7016e1c440ad8b3305820bd46a9889b14520d1462040b78996161c22380b701ca0fba077c0ef066e040e26c818681df3eec19b804b081d038600480530c5a002a004c0ef0faa03bc004800b02463d94097841101c2) (ReplayFast.packedGroup 6 0xb120dfcf571c2d06ee0ff85e4836f0ffc3a641b385360b141968f570ee20c0c14d82c51eae0b9c83b81fd007e043470b41b185ae11d482f41af8226063c2b082cf05ae3a04539829b1f0207d43f987bd1e920cb479f8274835b10ec83b419d832a0b5c18c8333022606247dc82b7033a1cac16e419d82260b5c18c81891f720c24658821d0ec23cfc6ec419b862a084a0cac1bf0fb906262d687dc82bb0bf47dc829b0f7a2d347a6824e82b7014c42d883b069621d209dc1130b3504de02987be822b087c23f82eb04f503fe2518a0881db318c62e40439ef6010a06ac7430ee9034e21b83ca818b366c1b240c3835e2f4a051c139181d027e0a581890f4501d634682be806f15a41e0402d8a72014c04f896101da432a014c53900a6390c01684d30b4e1684185855501a603547a08237047200a401b8f1d1ade155c0cc836b020e25840768b1f182630346178b6f183630cc5db809906fa028a01bc07518ed00a601684d30b4e035411c82371e82034c03a85a10aaa089472180ff16fa2cac6258029187e030c06280370132079c08a836b18dd04561b0835d036d03fe01684d301a616842aa853900a6390c2ab905c81ab00b426985a7061614e4029812f080a034e01684d30b42155429c878701a501d601684d30b42155429c818f00ea034e3a185b301a501d601684d30b4e0c2c29c8053025e4152016c085005a063c7f8802d031e1dd429c87430aaa4302016c02d00ea31dc06a853905ea0e4a06ac02d01aa14e403d827d1c860dac4508e2d013d035629c81ba803f14e406780d5003e0eac09d40f3825e06c206fc39d1a2d037606e80991f05037659d809d1529036e06c825d0ead028e07a80a281b3126c7f240ad80061dda053c5230159026e29281ac811b04540ad404b8852012a036c23d0b01010e16180d1003a42ac0fc40039e82000a01cc529053d000e13080a7000605140298039180e1d7416082b7181a306c07f80430e322edc0b0834518261dd41ea81e9054a03742fd861f0c2e01b4607819509fa30e2036c1f32146066c11281b28087029c01c8c0704c2000c029875d056e306c1a08c2a8073000c13080a7146a14bc029847502c200e460980430ade0aac1074043808605e4615839d1d2e0c2414b40438a5e0f545db81450492099460782ab1e76028406f85fb0c3e077c61282c1181900e613080a7000605e46158053067e309415b8c1a800709847c68003014e09843ae8043056e306c603834518260994046801903e5000e05382610eba010c15b8c1b0582303474f800301b230ca001cbb7181e07a455e8c07013603cc01c8025012609240ef86190b9a0fec0478093003601bc03680028087029c55e8c0701361d741308025011e006c00b806f00da38dc06780d3183604441d98c3301b604dc74f8bb701e6024c001c039146a010c618837106e60f5423b846d000605041be8457185d04de13080a7011e005c71b8c1b0032301c0f983450a0d036e0f181e903d6303c606826b1825036621a8c3a814f09840ae875d21ce029c25584a902ba27cc13740a782ba3f4c4f9875d01b20984157814500a6060416082b9026e029c07a816107aa036c2fd861f033a0244037806d04df12543ba419d849209bc0ce82d2855f05744f981d701b10a1608883c482bb0364130810d14f90546293853107e103660a8843b01b1054613081510eba0adc7e980d90a020a120a8c26102ba011c16b815100a60a647e9415d85b2098206ccd1704c21dd410982d9054a0b0415b8c8d0a5e2fdc67b810d014e057406c87810bf6187c30b819902c20abc0f98ca503be3be40ca8249044a0fcc69542d9821a166a169c491188504de61f813715a50ae6559813717850abe0ba801d1e760aae1ff850e815b14ac1d380ac853f13cc43f413995aa04e45c1426184c2101214bce6b0af1098621d86ba84bf05d486c4215844e001a109c58504230464685420786ce3e6c1b241f9853e0b120f7c10d007d01060fc8040805700ac7c341b59e4a0d920a9c3a702a506be6708169168106b629682b30971064674f81b507e104fe222865e824701dc4f3410182022042011c2ff0045012e218804a80c337cc35e8d59203e1b0c34386c50d12151c18d84bd05b2084426d847d05a60ef42568fb500c20d3414b410180ee2032060c92f1c8624c205fc9a91c8626aa03cc28b042e41b203bc967017e0d841cf807704be01e43f280530dfa048c807865c80f302fc1b0838500f2097c10d80c10cf619e42e986610d8e04fc73781011025030603c80bf070a0e7c12f86b91faa03040c880530fb9064610d8361097e1e8c37e8e510cc6220c080c30b09a6387a060c145023e0ae205fc25f0fde014c1c8886a80ef01dc12f80bf089e030432e810113761fbc09fc39f0df90406060864f00ee02fc227844d1f2103064b3825f018219d480387dc8183356433a89bb0fde39dc24f9046817f04fc24f80bf0cea03044dd90470fdd030605f813f0926097c14a80770a9e259c21f8583073e0d842ef8573020102fe09f8213042a124c12f829500ee153c34286030c6206b422a85491daa0d7c1ad88010f1e014c0908877055e0aac06080bf03de172c0c885cc827f097c09f839f128a200402981211cee21dc31f85d3070e351209fc13f04be1a140d68ed5100242046e88e76835b)))) (q (q (ReplayFast.packedGroup 6 0x96467b826d07fe016469285771a5500a616b82b70425007e18c8c77205a0d045398cf68017002c147855d0525002e07f800b018a17242c6804b003e155401681c5005201dc06082d120060402014c56101fe007c2aa802d00521efc00581c5073e14f40258583018a17241688a85200233dc0d881af0616072c64682a70bbe1ab48498d3c8053007c2aa802d038a012c07f85c9203a002c00f8555005a071402585c9005203fc029839f07ae20ca016c04b01fe002c2e4802d0f96014c014812f20ea03fc0298850805b1724062800b01fe012c00f858d0aaa024c04f8035005a1ba4376805f0f7d00d62e480c5001603fc025801f0b1a1554049853d006a1efc14a839f063e158428d409f8aaa02fc04f87cb121218ac0ad40bf805a1ffa04fc09f076a1f1a04fc39f01da056a049c077024602fc06085f3020100d602980f2803f012c149400b8096172429c80c501de09f44b0836b001610dc00f82931f0213042b583bf1a39002e84c82930a4a148c28e85c901de00d400585870322021429c84cb061e008c04980290512219a049c1090fd5002e2e480ef0b0e072404983390015024e097833b0126052c04f802910cd00d62e4843d213214e4062827d06d603bc1df907b0222042c210803501aa072415088090f8a1f8c02f880c81ab0efc5008539101a1efc0428539021225144a3810f01aa3fc2087c7a305a2091a084c4cb0a7200a463b87a3061e008c5ac878502aa09a468b40ef92f203bc31680530fa903fe2e480fe81df172407780ff809614e2077c0ef04fa25841da813681df03bc02987e281df03142e48539215a10443f188a9131601ec4b089a306c21724042836b15f503b672585da818b17240258e42816311dc7a881d106dd02a621d826c812b0c1c109408f85023ca40094073863a07b41d08fdb0d7a3ada038c053045501b614d8ecc80af3a7c0588ee901b1007e11f8057087a043400f405788220b7a027c0a9009d014623a82b0809f09cc7b7404580a20fb2021c0431346047443e4043823e048442d403d92e6252c01e897d04fa258c021897f1eca362c116896b0abe25ec1fc84ed12ad010e01e897d04fa258c1938956807b14fc01e8f6512fe1a7c4ab403d92d636144ab4031838200fa00cc019042200c400c829b007a023c83b8045039e3b3402182c4808b0064108403d8032078c14d8d7f02120c0a018cd6f1f1a0b9a00cc43b09f614040f18019006210bc66a403180623e1465c4031868a03b2011ce110746024a00cc031004618b400c82e90efe10bc6844019887613dc27d85010062008c0f1829b08ea3bd402283bf00320b2c22e80ef0dea0dac01e4019853600c477a81e3008a13dc27d85010b1607ec00c80c521ae3a92022c4f109ee162c038842f08ea0b6c24a82210c52096a021c1fd03dd00c62e382110536184c7c68ecc80473d94021829b00460c0c2c5803104863c7480940318062010c268829b00460c0c6bf805703c612bc039804f05ce0b1405581bd008a0cf40be81e903723c8c23c848a809f116416e404380ae0a6c018804f00da010c16280ef14e6080c73140438062013c036829b00460c0c02b8e291afe0cf422f858b00863d8c6b68279037600fa021cd7f067a117c14d84751f92179c13c8059037629cc021406d8b16008c121829b060635fc22f833d028238a407f81df034203ba027c0310536008c1818d7f03c60422018c29b00460c0c6bf81e30b1613c427d849500623f1c0be83ef03d2384c06382ac8063162c01184f70a0213c414d8d7f00ae120c01f81df21c5008e011821d067a008c02b829b1d2e00fc0188286807b28740fd806c806302ac01881fb058d008e14d821d0436088c25884ab00ae078c0278085009600fc04881bb0046080c281843b18be33f41a18cba80470a6c0dd81dd00463a5c110821d08ea3d341ea82e7058a3c7c0fe83b30a1e37540b781a7012a1c4c14e85b5007a0094375408f853606ec516404f895612c414d804f058a162c20681e300ae086c10e8f57011e0bec1108f4d044600243ae809119361ef2047c4b1095605dc1f783e50876140a027c4b10956015c53982dd0406140c21d847500ae12ac16e829b1b7e0b3c17d8319009e15c42af821d0436088c0f183110d1a00243ae87bd0fba367436785cf011e203c32f88a0811f3bf43ec4057811e015c111821d021e038c0ae82fb034a044c0488184834b086c0d9415d81c608740ae82e7021a413a0aec0e30226413a087c057043a086c04781e3034a06fc08781131fc20b340048fe502b906fe02b821d0536086c04782e7058a04340df41a59ce6015e14d83031afe023c0f18057021305cc0094057a1620a6c181808f00ae078c2c584e71f8e03bc0d081a5021204140f54109834a139c163810903d738a413c81c781ce0fba0d2c4e708ee38a427f827883430a6c1818d7f04c6067c6b68693008a071a047c1e3053611d42c584f10a0213ec27b81a1021e042416581a50606125403881e91f8e023c13c819f1ada014475341e99e463a640f441a58212015c10d8221043a06947528e991b060fba0d0c4f709e2078c14d84750b160b9c1628105019a10340d041e99c260fba0d0c4f709f6140427880570b3a0fbc7bc8ea50bce008474c83728033008400c81a1071212520f1c429086a342a0efc1f503e2) (ReplayFast.packedGroup 6 0x27e083859a812b00d4024809516363d0404f810d08660afa04fc0610331025602480610022057c2cd8107021a2c3c7a083dc80ef058c0b48bb280e30ffc72682c9079611d410c401180e2009c0084071909e01dc04f401190821e8c04f88431a7e1af433a8d5910960044427884b0f460484204831906d900de01b85c70426009c0334037806e3f0c03882990456110c231400d871623743de80c1028a003c060800d0f7a014c0608145014e0254735842f02fa03f4155800e814f32c40a1409782e204ba046c531014d022e0ab808a81030e5415e8cee80f7099c2ce40459ada067c2b8836f008900f668c8b5b02ce2fea014c07b00bd003e00780fd109639c4424400f811a01dc29f85930d7a34cc1808561001e2e7c26e88d100a640dc08d8fc7060e158429f8ed900be1af48248675092e13744aa8fc112a1003e02985ab0ac214fc18c8ed90d861a1c0078097206e27f4094803d0af600a423d80b112e900f6029903702360c646588ed90d8e181c02f83411a5e2522007c3230ac21a7c4688053063232c476c86c70c0e1b0c343805f053614fc81b89fd023604a401e800f0af611ec0588958801f131402982cf067e0d0409e80bd045e06ac114849f001e254201ec053206e046c18c8cb11db21b1c30386c30d0e017c29f8029068234bc4a1402980a640dc2be857b1c7a0fdc23d803d010202a41f7802902f614040e640a988ea3de47bd408d811a0044252408d8ac2258475d86bd1a6602dc46c8b9e802b0db42e38f650afe0054024407397ee34a40af8c3a804f009c6c5406180a6012606287cb0092158451f87ce809301643ee853f00921f2c7138f2d0fa61e8c3e780730fa901662e387dc809302347b287d300c2016404685c70426019c024847b1cc20db410683350fb21f540cb83a100261f3c1fb841508d1018604685c70f7a016411287cb1cc200f437180610fb102363ee87cb091a1ef202cc0590f961f743d9830d0f9d01fe23a80b4804f16241b685b7074a0cc419785c7004e004c214856f1d1e02fc3ba82f10425009e1b683310ade3bac03f856d086e10c41bb802680f701ec054407f8b8e37042b788d50ade171c04683310b1216dc2b6807f113a133409a80e106f202e406983810192031a069cb391946329c1ca89528193254c27f896d1092021c5a9846716b9031e2e3856d0ade157c1369073128e11ec063825304a2092c50c8a150192130c34886c51a7d031e5278b391946329c525824d04ae0e5406389cf098611aa05cc1d91ad6398a046c5c700fe15bc296838b0172023406988871042395445940d38b8e15bc65882d70346339205cc84906422352046c0e31c660c1203fc56f00d2171c2bf884901921f4c46a853f0326082a034c5c71b81010e04d82128073139c266840d00f100ae6fe816b0e7d009e0138bf30a322fd2013c0271a460f7c68f40278a32348200bc2091961001625384b50482032a000c405004e101403f8083002e006c685808504721c7c1368f41000a0ec461d8bab16b2323404c81e700863494015800106fa187468d4001975634947a0800103ca06d482d402b854a0aa409d8cf6800b101403f8083002e006c685808504763d0438f80d300560d9c1e1812b1b7e369c0b080e9000900ae202807f1a1602140a480d3010601a400d823304723a2c1b385230055009e01c802707fe054a013c3d50072020c00d8d0b010a08e438f826d1e8200041b280271a362eac5ac8c8d0132079c0218d2520b60df485e4043886e01fa01cc0390ee610f40888a56807302340b080850106005c08183f708060a141e380b9019e00fc73c8e6b037a32346858d1b151230ec1e880f9008600e42af844f145d040e7c6843c811b0ffc21e8085011a020c00d8017019e11d47268367007e122402440e3843a39b200fcbf7003e345c0bb843c805342a4014843c803f0c6485480e3003e00a60b78029187504060b282e5184d002e00589648073002c01c40ff801608d207ec00b05d103ce005876081df002c3aa40ed8016288a06ac00b04610336005903c8197002c18a40c9801625ba063c00b13a1031600587da8183002c46d40a980162532040c00b0825019e0058312805b1b2c68a40299a2e00b40148b32805b345c08d8067033a00b40388cf680cf020421b843b02ea1e5408d81970b36058415284751d0a34945ac8bab080a029407e8067036a02a482d809904aa03242f78980810310ec10940678016020411b80670ec102fe08187a2813f002c426409b80160c5a049c003048900de0058900801b16ac025805f098a003401b8e5909ba1f3a01bc05f006e003404983ff098a014c23a8e85019a032c04f869f0bae342454084d701363e244ac409f91b23962049c13f00ef1774425400d801a01dc34f841f108901de425842712a9003602f803700ee0ffc26280530126106c186850f1276031c2b089750a7e3bbc2c788d7063240dc10e817b1bb20a34006409392aa017c01b83ff00ee014c23a8e4d06b213142ca86c50ca63b044a140778faa106c3e74037801600dc1b482e90d0500de00580370fa60ba409f8848806f002c2b4865f006e1af469985b10faa0ba486d405f80160eec3d980590716205c005889f1146047c7b28567113901662e3800b033500d60058313042500b60c49037032900a607183190052)) (q (ReplayFast.packedGroup 6 0x6e14786ba802f008c1958015073900260028015002e006c00e821d05f20cf4029806d0efa045c004401d802a005c0028337043e0a3c03a401b896e12d401181d4802f0bbc19b82170195001e25884b509560014003842f081a201a003c005051e12c425a84ab081a1012002c28f000a001c086801700a603f4042803f0ee6020c0de80710036081c1068366802f3e34003c00700223a7c0494007800a014c07e8475000e004c27d808509e213dc20680630a4e14c4599810507da060c726400781fa0ffc5998058800b00940298475000600143ae89f70566001c07e818501ae013c280801e800f014c002875d056e0acc16089f7000611d407e818501ae2ccc082804f003e3d8c72684fb040e00fc003835108920812002c00300a60a940a2810d002a03f41ea800514c2005c06e8aef169232ec00e82bb05ba11bc64381dd1936085200ecc2515de016c5a480dd00a6051466a875319fa05dc5f080f505aa17e42f580890492006419b4017821a29cc00280fd002a014c00b803f08760064146801f01ae00ba00bc47507fe0104733820e800b10dc001810d01fa001402980170b160234171801d02ee0bbc2b881c6803b03f402982b308ea063406b804f0876007a00bc1310195001e0248052800b014c15b82b30582043407e808d002a063c00184750e2e00140288571000e032c7a4800d002e03cc18c802903b2076c7c38021003a0d9c03880d08053018456c805f1b6200a2030c05f00c2089c54b825115a90186598825118f5005e17790a500a9001e02982a5028a089400b83f520da0cdc1ce90a519162d2c66280550132001a002c58b000901761ff859e805f0cdc017400f87fe0e9c2ba400b92ce003c00540598006061202bc2891fc9012681b80fe808f03143ea80490046011c02f84c50ac2165435e8d3321a61f3a023c0150fb900f601f828d039900ee01b8cd4804f004401e866d169e05a45f54015802a009c019c12f004900be0308431005e00440c6803300060122019c02f0022063401180cd04460874048402f828a009601290d9004a0a3c21d80730021009600880250b16162419c874a804b00bc0128011001204ca017c025002200bc2158132805f004401285b900fe00d400880250b7201fc0118042804b00440128e9f0076009474f8009005e10f2012cf410066009400486bb009100960128033006a01fc0308f65067100ce1478057008e008c0194047851e384421e80e3092900ce03f80330136038c181403b8eda10ac3af4025807600d40718025006a038c023801101660bb408040479dba018201dc03b008e10f413f802f805e0182023c03b008d015e3af8010808f11d400880b50ebd00ee21780110eda01fc00440338a4a02d2017c4f703ad0096181809b004701dc0118053071600940c4802f00750096012802f1bb5009603d8023071600bc03b805305ae00cc12f8047004a0622023c02f00ee00ee16b803700763392019c023005e011c827807b00460e2c017807700a60b5c012c77f00660a2c27380248067004c200812d0065011e03d8023071601dc029802f05ae00dc10d8171060a1dfc77f8439085a33da01dc42f19bd008e10d807b00ee00dc16b802f0046004401d804700ae3fb45a0405782da05645934047850242dc73d403b818605b40b58b0c805f01dc16b803700ae011c017801100b23e3401d814680b300bc008807700ae011c16b803700f62d146b9810d0b361a5c02c8726805f01dc02b804705ae00dc03d82e1028a014c196800d00d201bc0c78173021a033c050802f00a600dc28a8058805f307c5a38bdb00ba04942ff85f7086e33cc1ed802e80df01a403b8057008e06143a78f69010e004a034c32d00ee015c16b8037044a05fc0bc806909e201bc0704069808e307c5ed8c590dbe3c645744057811e01a41968057030205e403e807705ae03c40a280370436162c1128a4300de125462c80af15d101f603b82d7006e027a037c06f0121015e034805700f6023c03b82d7006e0b8404a8185014a027c03d807705ae00dc03e801318b202043b7808a80fb017403d814500ee0b5c01b858b05c2089421784cd09e2027430085fd0bc6183403e8435081a03ec0758ac4814b01dc16b8037014902560a28177013e0254052cb47085e2d0a04fcc1f085e306a04ac43b0129027609280a5171d025602e8b9317b6029409285ff0bee1a641ed843719e501a6008805700f601a434b87dc811f01dc0768213010f13c4280809480af01dc029801105ae00dc02b842f010e0534138809f1e821c9a043c01100ee0b5c01b807b0076023c5a3816917b5015e03b805300220c6416b803700f6021c5a1816917ae027c02b8cf0810f01dc16b80371e8200ec656407b80f610bc03b82d7006e33d203dc07705ae00dc67c406980ee162c272838b00d2171c266813500221ef416b8037168e021c3e7403b85e23d0403d402589f601dc16b8037085e014c0a280e1099a086c2c584350876103483680a71e46062438a8adf192e32ac6718cdd18a2009404e803b0505029e70a84cd211a0454022877f19e9025610d90130b1613342064077860e0062011c4cd0045019e178801880c303dc0c38010806b01840978067042601dc0308011006a011c0804077806a0124217877c806b00d4033903f00920184008809500ee) (q (ReplayFast.packedGroup 5 0xbc400580190011002e0118004801300040038173000a35bc1788043086600ea003c001000a00240898d6f1e7e00fc01e838b009607fc0fa80068013001421d800b00460004004828110f6009c0028053032e0a6c1008020801710dc21d800900020a040028015009621ec0328023004e014c0948127001603f400680d5008a0152004c001015604340688f8d0012000414082ab01f9002e00c8004801300147c6838b0095001600a8003086e000400180051f5a0a0401980fd009a003a002c00100060a0401a8475000a10bc019809701fa05140b9819707de3bfc7428ecd0016032c6ed839d005a0d8c39181c309123e1a002c00100060a0401a803301fa05cc0b88eff1d9a032c6ed839d0096345a001c0150232000400180ab000a03f40db801309e213dc008800902f601ac048875b07de0d4c1d1401180a600040be806702a2111a004c0050006000407e81b7002613dc27d84f100a6062c2258b3300e200240268351075e0062004c20700620d9a002c001000602ac77380031d3e053c00840038006000401180091f16036400280111c7e00aa002c0030046001400480011f163f9415a82f701de162c07e81270252005c0bd801b1fc2354407284e703520fbc23c80e6803700040bd80fd0122139c13b846f08020fbc00983530929005e07e802300023e2c7f280ef089629cc01e801e8013000c011800500020b9c06a80ef0012005c06c801b01fa0074225803d1eae007e06d800c803b03f4000817b20220cfc37787568037000c00b80d90002004400d806b005636b4000401b80ae004200bc00300463e2c000400980023e2c24e400780aa0032002c2d7006e026c66a4003800204bc00082a300020134001803508ea03f47438145001610d42808f1d06ca3f943ab86d9068a12741a182b51c0201e429b40038002032c7c58fe4800300040018009002e39ac00a842f00350006002828f0001000e00a804b004a065c00480171cd600540038003003a0cdc1aa9089087607da00ec43b002a002400b8e6b0006376c06f401b800a1df435d801b04721cbc01c401b800a0e7419b86da8013021400480cb002a026c14d800701e6006c0028025028a03f47a4817702f202ec0068021009601740028fd7015a094400e8375014500760028e8103a604e42a2401b800a021400d4009800a1d1c0428017004a00147668197000e3a7407e801500120afc2168eff02ee097c6ec8729007d005e02980248013001419b81e0800f12dc25a8009000e005c002801f0136032c179821d004200740128197007e12140d640218e560a4200fce69000a0a3c15f401d896212d42558005081a) (ReplayFast.packedGroup 0 0x8e000c0028001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20288 : (runProg 6 (evenMask 217) (s20288,get4 s20288 0) p20288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h60 h64 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u112 (R u104 Z2064 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 Z2070 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 Z2073 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 Z2076 104) 112) 120)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s20288 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4867 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1015 68),Z5966,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2275 112),Z7298,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3446⟩,⟨⟨(R (R Z275 u72 72) u78 78),(R Z5035 u109 109),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1182,(R (R Z6692 u46 46) u111 111),Z1182,Z1182⟩,⟨(R u60 Z2680 60),Z7514,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3756⟩,⟨⟨(R u4 Z564 4),(R (R Z5325 u27 27) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1497,(R (R Z6880 u46 46) u64 64),Z1497,Z1497⟩,⟨(R u120 (R u104 Z2905 104) 120),(R Z7749 u30 30),(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,(R Z4076 u102 102)⟩,⟨⟨Z748,(R (R Z5502 u27 27) u91 91),Z748,Z748⟩,⟨Z1871,(R Z7081 u64 64),Z1871,Z1871⟩,(R u57 (R u53 Z3116 53) 57),(R Z4550 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4912,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z6156 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2418,(R Z7353 u30 30),Z2418,Z2418⟩,Z3527⟩,⟨⟨Z387,(R (R Z5096 u27 27) u91 91),Z387,Z387⟩,⟨(R u121 Z1279 121),Z6737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u53 Z2736 53),(R Z7604 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3833⟩,⟨⟨Z609,Z5373,Z609,Z609⟩,⟨(R u32 Z1561 32),(R Z6929 u111 111),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 Z2932 121),(R (R Z7827 u46 46) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4170⟩,⟨⟨(R u65 Z843 65),Z5558,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2095 57),Z7147,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3205,(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4952 u27 27) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R Z6340 u111 111),Z1125,Z1125⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3596⟩,⟨⟨Z452,Z5164,Z452,Z452⟩,⟨Z1331,(R Z6778 u64 64),Z1331,Z1331⟩,⟨(R u53 Z2760 53),(R (R Z7651 u30 30) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5430 u27 27) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1612 32),Z6983,(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u60 (R u57 Z2948 57) 60),Z4274⟩,⟨⟨Z905,(R (R Z5686 u102 102) u109 109),Z905,Z905⟩,⟨Z2166,Z7193,Z2166,Z2166⟩,(R Z3263 u111 111),(R (R Z4787 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4991 u102 102) u103 103),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1158,(R (R Z6556 u30 30) u46 46),Z1158,Z1158⟩,⟨Z2610,(R (R Z7450 u30 30) u111 111),Z2610,Z2610⟩,Z3710⟩,⟨⟨Z523,(R (R Z5250 u102 102) u109 109),Z523,Z523⟩,⟨Z1447,Z6832,Z1447,Z1447⟩,⟨(R u53 Z2822 53),(R Z7702 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R (R Z3990 u27 27) u78 78) u91 91)⟩,⟨⟨Z719,(R (R (R Z5465 u27 27) u91 91) u109 109),Z719,Z719⟩,⟨Z1729,Z7042,Z1729,Z1729⟩,(R u60 (R u57 Z3000 57) 60),(R (R Z4362 u27 27) u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z5753 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2210,(R (R Z7253 u30 30) u46 46),Z2210,Z2210⟩,Z3373,(R Z4816 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4877 u78 78) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1027 53),Z5982,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2318 u46 46),(R Z7304 u111 111),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3458⟩,⟨⟨Z302,(R Z5065 u109 109),Z302,Z302⟩,⟨Z1209,(R (R Z6700 u46 46) u64 64),Z1209,Z1209⟩,⟨(R u120 Z2705 120),(R (R Z7528 u30 30) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3780⟩,⟨⟨(R u68 Z580 68),Z5334,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1533,Z6901,Z1533,Z1533⟩,⟨(R u57 Z2917 57),(R (R (R Z7763 u30 30) u46 46) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z4097⟩,⟨⟨(R Z755 u111 111),(R Z5523 u102 102),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R (R (R Z1919 u102 102) u103 103) u109 109),(R Z7117 u64 64),(R (R (R Z1919 u102 102) u103 103) u109 109),(R (R (R Z1919 u102 102) u103 103) u109 109)⟩,(R u121 (R u117 Z3142 117) 121),Z4570⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4922 u27 27) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1097 u30 30),Z6214,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R (R Z7361 u30 30) u64 64),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3540⟩,⟨⟨(R u65 Z415 65),(R Z5107 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1302,(R Z6744 u46 46),Z1302,Z1302⟩,⟨(R u117 Z2740 117),(R Z7633 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3841⟩,⟨⟨Z639,Z5389,Z639,Z639⟩,⟨Z1569,Z6937,Z1569,Z1569⟩,⟨(R u121 Z2936 121),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4194 u27 27) u91 91)⟩,⟨⟨Z859,Z5576,Z859,Z859⟩,⟨(R u121 Z2117 121),(R (R Z7167 u46 46) u111 111),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3209,(R (R Z4740 u78 78) u103 103)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4957 u27 27) u91 91),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1129,(R Z6386 u46 46),Z1129,Z1129⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7429,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3619⟩,⟨⟨Z464,Z5198,Z464,Z464⟩,⟨Z1338,Z6788,Z1338,Z1338⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7663 u46 46),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3879⟩,⟨⟨Z707,(R (R (R (R Z5446 u27 27) u91 91) u102 102) u109 109),Z707,Z707⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z6997 u30 30) u46 46),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,(R u57 Z2952 57),Z4291⟩,⟨⟨Z914,(R (R Z5709 u103 103) u109 109),Z914,Z914⟩,⟨Z2183,(R Z7212 u111 111),Z2183,Z2183⟩,(R u120 (R u112 Z3304 112) 120),(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5000 u102 102),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R Z6614 u46 46),Z1164,Z1164⟩,⟨Z2634,(R Z7457 u46 46),Z2634,Z2634⟩,Z3719⟩,⟨⟨Z541,(R Z5266 u103 103),Z541,Z541⟩,⟨(R Z1472 u30 30),(R Z6838 u64 64),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u117 Z2843 117),(R Z7708 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4009 u78 78)⟩,⟨⟨Z723,(R (R (R Z5473 u27 27) u91 91) u109 109),Z723,Z723⟩,⟨(R Z1762 u100 100),Z7057,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3011 57),(R (R Z4367 u27 27) u91 91)⟩,⟨⟨(R u4 Z984 4),Z5782,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2230,(R Z7262 u111 111),Z2230,Z2230⟩,Z3385,(R (R Z4840 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4893 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),Z6022,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 Z2386 112),Z7332,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3472⟩,⟨⟨(R (R Z330 u72 72) u103 103),Z5078,(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨(R (R Z1229 u72 72) u96 96),Z6719,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨(R u53 Z2724 53),(R Z7574 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3799⟩,⟨⟨(R u68 Z587 68),(R Z5354 u102 102),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1548 u96 96),Z6910,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u57 Z2921 57),(R (R Z7768 u30 30) u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4130 u27 27) u91 91)⟩,⟨⟨Z760,(R Z5533 u103 103),Z760,Z760⟩,⟨(R Z1949 u46 46),(R Z7125 u111 111),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R (R Z3180 u30 30) u64 64),(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4938,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1102 u30 30),Z6236,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u112 (R u104 Z2495 104) 112),(R Z7379 u46 46),(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3563⟩,⟨⟨(R u65 Z424 65),(R Z5138 u103 103),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1314 u30 30),(R Z6754 u30 30),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u117 Z2745 117),(R Z7640 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3860⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5417,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1595,(R Z6955 u46 46),Z1595,Z1595⟩,(R u121 Z2940 121),Z4218⟩,⟨⟨Z882,(R (R (R Z5655 u102 102) u103 103) u109 109),Z882,Z882⟩,⟨(R Z2131 u109 109),Z7177,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R Z3234 u64 64),(R Z4750 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4967 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R Z6478 u46 46),Z1135,Z1135⟩,⟨Z2581,Z7435,Z2581,Z2581⟩,Z3674⟩,⟨⟨(R Z488 u78 78),(R (R (R Z5211 u27 27) u91 91) u103 103),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z6796 u30 30),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u117 Z2786 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3883⟩,⟨⟨Z711,(R (R (R Z5454 u27 27) u91 91) u103 103),Z711,Z711⟩,⟨(R u65 Z1692 65),(R Z7015 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2956 57),(R (R Z4316 u27 27) u91 91)⟩,⟨⟨Z956,(R Z5723 u103 103),Z956,Z956⟩,⟨Z2187,(R Z7238 u30 30),Z2187,Z2187⟩,Z3333,(R (R (R Z4803 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5011 u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R Z6638 u46 46),Z1174,Z1174⟩,⟨Z2658,(R Z7479 u46 46),Z2658,Z2658⟩,Z3729⟩,⟨⟨(R u4 Z548 4),(R Z5291 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1476,(R (R Z6845 u30 30) u111 111),Z1476,Z1476⟩,⟨(R u120 (R u104 Z2893 104) 120),(R Z7723 u46 46),(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,(R Z4016 u78 78)⟩,⟨⟨Z733,(R (R Z5480 u27 27) u91 91),Z733,Z733⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7065 u111 111),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u121 Z3039 121),Z4398⟩,⟨⟨(R u68 Z999 68),(R Z5795 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2238 u111 111),(R Z7275 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3417,(R (R Z4849 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4907,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R Z6099 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2414,Z7348,Z2414,Z2414⟩,Z3498⟩,⟨⟨(R u4 Z340 4),(R (R (R Z5091 u27 27) u91 91) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1254 57),Z6732,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u53 Z2729 53),Z7586,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3806⟩,⟨⟨Z595,(R Z5364 u103 103),Z595,Z595⟩,⟨Z1553,Z6917,Z1553,Z1553⟩,⟨(R u57 Z2928 57),(R (R Z7795 u64 64) u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4154⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),Z5542,(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R Z1999 u40 40),(R (R Z7134 u30 30) u111 111),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4944 u109 109),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R Z6292 u64 64),Z1119,Z1119⟩,⟨(R u112 Z2499 112),(R Z7393 u46 46),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3591⟩,⟨⟨(R u65 Z431 65),Z5148,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1327,(R Z6769 u30 30),Z1327,Z1327⟩,⟨(R u117 Z2752 117),(R Z7647 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3866⟩,⟨⟨Z657,(R (R Z5422 u27 27) u91 91),Z657,Z657⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6970 u64 64),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u121 Z2944 121),Z4250⟩,⟨⟨Z895,(R (R Z5664 u102 102) u109 109),Z895,Z895⟩,⟨(R Z2157 u46 46),(R Z7185 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3258 u111 111),(R (R Z4760 u78 78) u109 109)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z4971 u109 109),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1146,Z6526,Z1146,Z1146⟩,⟨Z2600,(R Z7443 u64 64),Z2600,Z2600⟩,Z3683⟩,⟨⟨(R Z514 u27 27),(R (R Z5216 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6825 u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2818 53),(R Z7695 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3971⟩,⟨⟨Z715,(R (R (R Z5459 u27 27) u91 91) u103 103),Z715,Z715⟩,⟨Z1712,(R (R Z7033 u46 46) u64 64),Z1712,Z1712⟩,(R u121 Z2980 121),(R (R Z4330 u27 27) u91 91)⟩,⟨⟨(R Z968 u91 91),(R (R Z5731 u103 103) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2194,(R Z7245 u111 111),Z2194,Z2194⟩,Z3351,(R (R (R Z4808 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z243,(R Z5021 u109 109),Z243,Z243⟩,⟨Z1178,(R Z6678 u111 111),Z1178,Z1178⟩,⟨Z2665,(R (R Z7487 u64 64) u111 111),Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5316 u27 27) u91 91) u103 103),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1484,(R Z6859 u46 46),Z1484,Z1484⟩,⟨(R u120 (R u104 Z2901 104) 120),(R (R Z7731 u64 64) u111 111),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,Z4052⟩,⟨⟨Z739,(R (R (R Z5487 u27 27) u91 91) u109 109),Z739,Z739⟩,⟨(R Z1817 u103 103),(R Z7072 u30 30),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R (R u60 Z3073 60) u64 64),(R Z4478 u102 102)⟩,⟨⟨(R u68 Z1008 68),(R Z5837 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u60 Z2245 60),(R Z7290 u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3427,(R (R Z4858 u78 78) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4868 u78 78) u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1016 68),Z5970,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 Z2281 112),Z7299,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3451⟩,⟨⟨(R (R (R Z276 u72 72) u78 78) u102 102),Z5056,(R (R (R Z276 u72 72) u78 78) u102 102),(R (R (R Z276 u72 72) u78 78) u102 102)⟩,⟨(R u32 Z1184 32),(R Z6694 u46 46),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2689 u56 56),(R Z7518 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3763⟩,⟨⟨(R u4 Z566 4),(R (R Z5326 u27 27) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1498,(R (R Z6882 u64 64) u111 111),Z1498,Z1498⟩,⟨(R u120 Z2907 120),(R (R Z7751 u30 30) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩,Z4084⟩,⟨⟨Z752,(R (R Z5508 u27 27) u91 91),Z752,Z752⟩,⟨(R u53 Z1874 53),(R Z7103 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 (R u53 Z3122 53) 57),Z4554⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4913 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),Z6162,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2419,(R Z7357 u30 30),Z2419,Z2419⟩,Z3530⟩,⟨⟨(R u1 Z389 1),(R (R Z5100 u27 27) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z6738 u30 30),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u117 Z2737 117),(R Z7617 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3835⟩,⟨⟨Z615,(R Z5374 u109 109),Z615,Z615⟩,⟨(R u32 Z1562 32),(R Z6931 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 Z2933 121),(R (R Z7843 u46 46) u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z4182⟩,⟨⟨(R u65 Z845 65),(R Z5560 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2100 57),(R Z7149 u111 111),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3206,(R (R (R Z4736 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4954 u27 27) u91 91) u102 102),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R Z6346 u64 64),Z1126,Z1126⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7419 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩,⟨⟨Z453,(R Z5171 u109 109),Z453,Z453⟩,⟨Z1335,Z6781,Z1335,Z1335⟩,⟨(R u53 Z2761 53),Z7655,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3876⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R (R Z5443 u27 27) u91 91) u102 102) u103 103),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),(R Z6988 u46 46),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u60 (R u57 Z2949 57) 60),Z4275⟩,⟨⟨Z908,(R Z5701 u102 102),Z908,Z908⟩,⟨Z2176,(R Z7198 u46 46),Z2176,Z2176⟩,(R u120 Z3292 120),(R Z4789 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4992 u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R Z6562 u30 30),Z1160,Z1160⟩,⟨Z2611,(R Z7451 u30 30),Z2611,Z2611⟩,Z3712⟩,⟨⟨Z526,(R Z5257 u102 102),Z526,Z526⟩,⟨(R Z1469 u30 30),Z6834,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7703,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R (R (R Z3991 u27 27) u78 78) u91 91)⟩,⟨⟨Z720,(R (R Z5467 u27 27) u91 91),Z720,Z720⟩,⟨Z1736,(R Z7043 u30 30),Z1736,Z1736⟩,(R u60 (R u57 Z3001 57) 60),(R (R Z4364 u27 27) u91 91)⟩,⟨⟨(R u4 Z978 4),Z5760,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2219,(R (R Z7254 u30 30) u111 111),Z2219,Z2219⟩,Z3376,(R (R Z4818 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4881 u78 78) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1030 53),(R Z5990 u30 30),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z2319 u46 46),(R Z7306 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3469⟩,⟨⟨Z303,Z5072,Z303,Z303⟩,⟨(R u120 Z1212 120),(R (R Z6708 u64 64) u111 111),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7535 u46 46),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3782⟩,⟨⟨(R u68 Z581 68),Z5339,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1535,Z6902,Z1535,Z1535⟩,⟨(R u57 Z2918 57),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z4113⟩,⟨⟨(R Z756 u111 111),(R (R Z5524 u102 102) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1931,(R Z7118 u30 30),Z1931,Z1931⟩,(R u121 (R u117 Z3149 117) 121),Z4585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4923,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1098 u30 30),(R Z6222 u111 111),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u112 Z2492 112),(R Z7366 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R (R Z5127 u102 102) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1310 u30 30),(R Z6745 u111 111),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u117 Z2741 117),Z7634,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3854⟩,⟨⟨(R Z646 u78 78),(R Z5391 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1573,(R Z6942 u46 46),Z1573,Z1573⟩,⟨(R u121 Z2937 121),(R (R Z7851 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4198⟩,⟨⟨Z864,Z5586,Z864,Z864⟩,⟨(R u121 Z2119 121),(R (R Z7169 u46 46) u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3211,(R Z4741 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1130,(R Z6445 u64 64),Z1130,Z1130⟩,⟨Z2560,(R Z7430 u46 46),Z2560,Z2560⟩,Z3620⟩,⟨⟨Z476,(R Z5200 u109 109),Z476,Z476⟩,⟨Z1339,(R Z6789 u46 46),Z1339,Z1339⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7666 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3880⟩,⟨⟨Z708,(R (R (R Z5448 u27 27) u91 91) u102 102),Z708,Z708⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7005 u46 46),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u57 Z2953 57),Z4306⟩,⟨⟨Z916,(R Z5716 u103 103),Z916,Z916⟩,⟨Z2184,(R Z7224 u111 111),Z2184,Z2184⟩,Z3317,(R (R (R Z4799 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5001 u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,Z6622,Z1167,Z1167⟩,⟨Z2635,(R Z7458 u111 111),Z2635,Z2635⟩,Z3721⟩,⟨⟨(R Z543 u91 91),(R Z5267 u103 103),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1473,(R Z6839 u30 30),Z1473,Z1473⟩,⟨(R u117 Z2845 117),Z7710,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4010 u78 78)⟩,⟨⟨Z724,(R (R Z5475 u27 27) u91 91),Z724,Z724⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z7058 u30 30),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u57 Z3013 57),(R (R Z4368 u27 27) u91 91)⟩,⟨⟨(R u4 Z987 4),Z5788,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2235,(R Z7264 u64 64),Z2235,Z2235⟩,Z3386,(R (R (R Z4841 u78 78) u102 102) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4903 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1041 53),Z6054,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z7339 u46 46),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,Z3488⟩,⟨⟨(R (R Z332 u72 72) u103 103),(R Z5080 u109 109),(R (R Z332 u72 72) u103 103),(R (R Z332 u72 72) u103 103)⟩,⟨Z1235,Z6720,Z1235,Z1235⟩,⟨(R u53 Z2725 53),Z7576,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3801⟩,⟨⟨(R u68 Z589 68),(R (R Z5355 u102 102) u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6913 u46 46),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 Z2922 57),(R Z7772 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4134⟩,⟨⟨(R u32 Z761 32),(R (R Z5534 u103 103) u109 109),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z7127 u64 64),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R (R (R Z3181 u30 30) u46 46) u64 64),Z4598⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4940 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,Z6260,Z1110,Z1110⟩,⟨(R u112 Z2496 112),(R Z7388 u46 46),(R u112 Z2496 112),(R u112 Z2496 112)⟩,Z3566⟩,⟨⟨(R u65 Z427 65),(R Z5139 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1320,(R Z6760 u46 46),Z1320,Z1320⟩,⟨(R u117 Z2748 117),Z7641,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R (R Z5419 u27 27) u91 91) u102 102),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1599,(R Z6958 u64 64),Z1599,Z1599⟩,(R u121 Z2941 121),(R Z4222 u109 109)⟩,⟨⟨Z885,(R (R Z5661 u102 102) u103 103),Z885,Z885⟩,⟨Z2136,(R Z7178 u30 30),Z2136,Z2136⟩,(R Z3235 u64 64),(R (R (R Z4753 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4968 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1136,Z6486,Z1136,Z1136⟩,⟨Z2582,Z7439,Z2582,Z2582⟩,Z3675⟩,⟨⟨(R Z491 u78 78),(R (R Z5212 u27 27) u91 91),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z6802 u46 46),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u117 Z2788 117),(R Z7687 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3884⟩,⟨⟨Z712,(R (R (R Z5455 u27 27) u91 91) u103 103),Z712,Z712⟩,⟨(R u65 Z1698 65),(R Z7021 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2977 121),(R (R (R Z4322 u27 27) u91 91) u102 102)⟩,⟨⟨(R Z964 u91 91),(R Z5724 u103 103),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2188,Z7239,Z2188,Z2188⟩,Z3337,(R (R (R Z4804 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5013 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R Z6642 u111 111),Z1175,Z1175⟩,⟨Z2659,(R Z7482 u64 64),Z2659,Z2659⟩,Z3732⟩,⟨⟨(R u4 Z551 4),Z5302,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1478,(R (R Z6847 u30 30) u64 64),Z1478,Z1478⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z7726 u64 64),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,(R Z4026 u78 78)⟩,⟨⟨Z734,(R (R (R Z5482 u27 27) u91 91) u109 109),Z734,Z734⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z7067 u64 64),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u60 Z3060 60),Z4414⟩,⟨⟨(R u68 Z1002 68),Z5806,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2240 u111 111),(R Z7283 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3420,(R (R Z4850 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4909 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R Z6100 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2415,(R Z7349 u46 46),Z2415,Z2415⟩,Z3501⟩,⟨⟨(R u4 Z345 4),(R (R Z5092 u27 27) u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z6733,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u53 Z2731 53),(R (R Z7593 u30 30) u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3809⟩,⟨⟨Z599,(R (R Z5365 u103 103) u109 109),Z599,Z599⟩,⟨(R u32 Z1555 32),(R Z6922 u30 30),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2929 57),(R (R Z7814 u46 46) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4158 u109 109)⟩,⟨⟨Z811,(R Z5543 u109 109),Z811,Z811⟩,⟨(R Z2001 u40 40),(R (R Z7136 u30 30) u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3200,Z4686⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4946,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,Z6316,Z1122,Z1122⟩,⟨(R u112 (R u104 Z2500 104) 112),(R (R Z7394 u46 46) u64 64),(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3593⟩,⟨⟨Z436,(R Z5149 u109 109),Z436,Z436⟩,⟨Z1328,Z6774,Z1328,Z1328⟩,⟨Z2753,(R (R Z7648 u30 30) u46 46),Z2753,Z2753⟩,Z3868⟩,⟨⟨Z663,(R (R (R Z5423 u27 27) u91 91) u109 109),Z663,Z663⟩,⟨(R Z1603 u96 96),(R Z6972 u30 30),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u121 Z2945 121),(R (R Z4254 u27 27) u91 91)⟩,⟨⟨Z899,(R Z5671 u102 102),Z899,Z899⟩,⟨(R Z2159 u46 46),(R Z7187 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3259,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4973,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1151,(R Z6529 u64 64),Z1151,Z1151⟩,⟨Z2607,(R Z7444 u30 30),Z2607,Z2607⟩,Z3684⟩,⟨⟨Z515,(R (R Z5220 u27 27) u91 91),Z515,Z515⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z6828 u64 64),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u53 Z2819 53),(R (R Z7696 u30 30) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3982 u78 78)⟩,⟨⟨Z716,(R (R (R Z5462 u27 27) u91 91) u103 103),Z716,Z716⟩,⟨Z1718,(R (R Z7035 u64 64) u111 111),Z1718,Z1718⟩,(R u121 Z2981 121),(R (R Z4334 u27 27) u91 91)⟩,⟨⟨(R Z969 u91 91),(R Z5742 u103 103),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2196,(R Z7247 u64 64),Z2196,Z2196⟩,Z3352,(R (R (R Z4811 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z248,Z5028,Z248,Z248⟩,⟨Z1179,Z6682,Z1179,Z1179⟩,⟨Z2666,(R Z7497 u46 46),Z2666,Z2666⟩,Z3738⟩,⟨⟨(R u4 Z560 4),(R (R Z5317 u27 27) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1487,(R Z6862 u64 64),Z1487,Z1487⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z7732 u64 64),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,Z4056⟩,⟨⟨Z742,(R (R Z5494 u27 27) u91 91),Z742,Z742⟩,⟨(R u4 Z1827 4),Z7077,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R u60 Z3074 60) u64 64),(R Z4490 u102 102)⟩,⟨⟨(R u68 Z1010 68),Z5868,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u60 Z2256 60),(R (R Z7291 u64 64) u111 111),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3428,(R Z4859 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4874 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1018,Z5974,Z1018,Z1018⟩,⟨(R (R Z2292 u100 100) u124 124),Z7302,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3455⟩,⟨⟨(R (R (R Z280 u72 72) u78 78) u102 102),(R (R Z5058 u27 27) u91 91),(R (R (R Z280 u72 72) u78 78) u102 102),(R (R (R Z280 u72 72) u78 78) u102 102)⟩,⟨(R u32 Z1190 32),(R (R Z6697 u46 46) u64 64),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u120 Z2693 120),(R Z7521 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3775⟩,⟨⟨(R u68 Z574 68),Z5331,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1499,(R Z6897 u46 46),Z1499,Z1499⟩,⟨(R u57 Z2914 57),(R (R Z7760 u30 30) u111 111),(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4088⟩,⟨⟨(R Z753 u111 111),(R (R Z5521 u102 102) u103 103),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u53 Z1879 53),(R Z7108 u30 30),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4558 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4920,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R Z6166 u64 64),Z1076,Z1076⟩,⟨Z2420,(R (R Z7358 u30 30) u46 46),Z2420,Z2420⟩,Z3531⟩,⟨⟨(R u1 Z392 1),(R (R Z5101 u27 27) u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1288,Z6740,Z1288,Z1288⟩,⟨(R u117 Z2738 117),(R (R Z7629 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3837⟩,⟨⟨Z620,Z5381,Z620,Z620⟩,⟨(R u32 Z1563 32),Z6934,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 Z2934 121),(R (R Z7845 u46 46) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4186⟩,⟨⟨(R u65 Z849 65),(R Z5564 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2102 57),(R Z7151 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3207,(R Z4737 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4955 u27 27) u91 91) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z6348 u64 64),Z1127,Z1127⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7423,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3614⟩,⟨⟨Z459,Z5192,Z459,Z459⟩,⟨Z1336,Z6782,Z1336,Z1336⟩,⟨(R u53 Z2762 53),(R Z7656 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3877⟩,⟨⟨Z705,(R (R (R Z5444 u27 27) u91 91) u102 102),Z705,Z705⟩,⟨(R u32 Z1623 32),(R Z6989 u111 111),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u60 (R u57 Z2950 57) 60),(R Z4282 u109 109)⟩,⟨⟨Z911,(R Z5707 u102 102),Z911,Z911⟩,⟨Z2177,(R Z7199 u111 111),Z2177,Z2177⟩,(R u112 Z3293 112),(R (R Z4791 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4993 u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R Z6592 u111 111),Z1161,Z1161⟩,⟨Z2613,(R (R Z7452 u30 30) u64 64),Z2613,Z2613⟩,Z3713⟩,⟨⟨Z532,(R Z5259 u103 103),Z532,Z532⟩,⟨(R Z1470 u30 30),(R Z6835 u46 46),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7704 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R (R (R Z3992 u27 27) u78 78) u91 91)⟩,⟨⟨Z721,(R (R Z5471 u27 27) u91 91),Z721,Z721⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7049 u46 46),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u60 (R u57 Z3002 57) 60),(R (R Z4365 u27 27) u91 91)⟩,⟨⟨(R u4 Z980 4),(R Z5767 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2224,(R (R Z7256 u30 30) u64 64),Z2224,Z2224⟩,Z3378,(R Z4825 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4882 u78 78) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z6002,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2320 u46 46),(R Z7316 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3470⟩,⟨⟨(R Z328 u72 72),(R (R Z5073 u27 27) u91 91),(R Z328 u72 72),(R Z328 u72 72)⟩,⟨(R u120 Z1215 120),(R Z6710 u64 64),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u53 Z2721 53),(R (R Z7563 u46 46) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3786⟩,⟨⟨(R u68 Z583 68),(R (R Z5352 u102 102) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1544,Z6906,Z1544,Z1544⟩,⟨(R u57 Z2919 57),(R (R Z7766 u30 30) u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z4122⟩,⟨⟨(R Z757 u111 111),(R Z5531 u102 102),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1945 u40 40) u46 46),Z7123,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3158,Z4586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4927,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1100 u30 30),(R Z6224 u111 111),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u112 Z2493 112),(R Z7367 u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3547⟩,⟨⟨(R u65 Z421 65),(R Z5129 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1311 u30 30),Z6746,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u117 Z2742 117),Z7638,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3858⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5396 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1593,(R Z6943 u111 111),Z1593,Z1593⟩,⟨(R u121 Z2938 121),(R (R Z7852 u64 64) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4206 u102 102)⟩,⟨⟨Z873,(R (R Z5653 u102 102) u103 103),Z873,Z873⟩,⟨(R u121 Z2123 121),(R (R Z7171 u64 64) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3232 u64 64),(R Z4742 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4964 u27 27) u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1132,(R Z6446 u64 64),Z1132,Z1132⟩,⟨Z2573,(R Z7433 u64 64),Z2573,Z2573⟩,Z3637⟩,⟨⟨Z482,Z5207,Z482,Z482⟩,⟨Z1340,(R Z6790 u111 111),Z1340,Z1340⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7681 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3881⟩,⟨⟨Z709,(R (R (R Z5452 u27 27) u91 91) u102 102),Z709,Z709⟩,⟨(R u1 Z1666 1),(R Z7006 u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2954 57),Z4310⟩,⟨⟨(R Z938 u27 27),(R (R Z5717 u103 103) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2185,(R Z7235 u111 111),Z2185,Z2185⟩,Z3323,(R (R (R (R Z4801 u27 27) u78 78) u91 91) u102 102)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5002 u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,(R Z6626 u64 64),Z1169,Z1169⟩,⟨Z2645,(R Z7460 u64 64),Z2645,Z2645⟩,Z3725⟩,⟨⟨(R Z544 u91 91),Z5276,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1474,(R Z6843 u30 30),Z1474,Z1474⟩,⟨(R u117 Z2847 117),(R Z7711 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R Z4011 u78 78)⟩,⟨⟨Z725,(R (R Z5476 u27 27) u91 91),Z725,Z725⟩,⟨Z1782,Z7063,Z1782,Z1782⟩,(R u121 Z3036 121),Z4382⟩,⟨⟨(R u4 Z989 4),(R Z5790 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2236 u111 111),(R Z7269 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3413,(R (R Z4847 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4905,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R Z6097 u64 64),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2412,(R Z7342 u64 64),Z2412,Z2412⟩,Z3491⟩,⟨⟨(R u4 Z335 4),Z5087,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R Z6721 u30 30),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u53 Z2726 53),(R Z7577 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3803⟩,⟨⟨(R u68 Z590 68),(R Z5362 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6914 u111 111),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 Z2926 57),(R Z7787 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4146 u103 103)⟩,⟨⟨(R Z780 u48 48),(R Z5536 u103 103),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1995,(R Z7128 u30 30),Z1995,Z1995⟩,(R (R (R Z3182 u30 30) u46 46) u64 64),Z4599⟩⟩,⟨⟨⟨Z88,(R Z4941 u103 103),Z88,Z88⟩,⟨Z1113,(R Z6280 u46 46),Z1113,Z1113⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z7391 u64 64),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3570⟩,⟨⟨(R u65 Z428 65),(R (R Z5140 u103 103) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,(R Z6761 u111 111),Z1325,Z1325⟩,⟨(R u117 Z2750 117),(R Z7642 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3863⟩,⟨⟨Z653,(R (R (R Z5420 u27 27) u91 91) u103 103),Z653,Z653⟩,⟨(R (R Z1600 u91 91) u96 96),Z6964,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u121 Z2942 121),Z4230⟩,⟨⟨Z888,(R (R Z5662 u102 102) u103 103),Z888,Z888⟩,⟨Z2140,Z7179,Z2140,Z2140⟩,Z3237,(R (R Z4756 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4969,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1137,(R Z6490 u64 64),Z1137,Z1137⟩,⟨Z2585,(R Z7440 u46 46),Z2585,Z2585⟩,Z3677⟩,⟨⟨(R Z492 u78 78),(R (R Z5213 u27 27) u91 91),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z6814 u46 46),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2806,(R (R Z7693 u30 30) u46 46),Z2806,Z2806⟩,Z3885⟩,⟨⟨Z713,(R (R (R (R Z5456 u27 27) u91 91) u103 103) u109 109),Z713,Z713⟩,⟨(R u65 Z1700 65),(R Z7030 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2978 121),(R (R (R Z4326 u27 27) u91 91) u103 103)⟩,⟨⟨Z966,(R (R Z5726 u103 103) u109 109),Z966,Z966⟩,⟨Z2189,Z7243,Z2189,Z2189⟩,Z3339,(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109)⟩⟩,⟨⟨⟨Z228,Z5015,Z228,Z228⟩,⟨Z1176,(R Z6650 u64 64),Z1176,Z1176⟩,⟨Z2660,(R (R Z7483 u46 46) u111 111),Z2660,Z2660⟩,Z3733⟩,⟨⟨(R u4 Z554 4),Z5312,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,(R Z6852 u46 46),Z1479,Z1479⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z7727 u46 46) u111 111),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,(R Z4042 u78 78)⟩,⟨⟨Z736,(R (R (R Z5483 u27 27) u91 91) u109 109),Z736,Z736⟩,⟨(R Z1815 u100 100),Z7068,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u60 Z3062 60),Z4418⟩,⟨⟨(R u68 Z1004 68),(R Z5827 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2241 u111 111),(R (R Z7287 u46 46) u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3422,(R (R (R Z4851 u78 78) u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4910 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),Z6106,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2416,(R Z7350 u111 111),Z2416,Z2416⟩,Z3503⟩,⟨⟨(R u4 Z346 4),(R (R Z5093 u27 27) u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z6734,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u53 Z2732 53),(R (R Z7596 u30 30) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3823⟩,⟨⟨Z602,(R Z5367 u103 103),Z602,Z602⟩,⟨(R u32 Z1556 32),Z6923,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u121 Z2930 121),(R (R Z7816 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4166⟩,⟨⟨(R u1 Z814 1),Z5550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2086 57),(R Z7141 u46 46),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3203,Z4729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4947,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z6334 u46 46),Z1123,Z1123⟩,⟨(R u112 (R Z2503 u111 111) 112),(R (R Z7396 u64 64) u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,Z3594⟩,⟨⟨Z440,Z5156,Z440,Z440⟩,⟨Z1329,(R Z6775 u46 46),Z1329,Z1329⟩,⟨(R u53 Z2758 53),(R (R Z7649 u30 30) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3873⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5426 u27 27) u91 91),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6978 u46 46),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2946,Z4258⟩,⟨⟨Z901,(R (R Z5672 u102 102) u109 109),Z901,Z901⟩,⟨(R Z2161 u46 46),Z7191,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3260 u111 111),(R (R (R Z4769 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4977,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1153,(R Z6530 u64 64),Z1153,Z1153⟩,⟨Z2608,(R Z7448 u30 30),Z2608,Z2608⟩,Z3707⟩,⟨⟨(R Z518 u27 27),(R (R Z5221 u27 27) u91 91),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6829 u30 30),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2820 53),Z7700,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z3986 u78 78)⟩,⟨⟨Z717,(R (R (R Z5463 u27 27) u91 91) u103 103),Z717,Z717⟩,⟨Z1723,(R Z7036 u64 64),Z1723,Z1723⟩,(R u121 Z2982 121),(R (R (R Z4338 u27 27) u91 91) u109 109)⟩,⟨⟨Z970,(R Z5745 u103 103),Z970,Z970⟩,⟨Z2198,(R Z7250 u30 30),Z2198,Z2198⟩,Z3355,(R (R (R Z4812 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z249,(R Z5030 u109 109),Z249,Z249⟩,⟨Z1180,(R Z6686 u64 64),Z1180,Z1180⟩,⟨(R u60 Z2668 60),(R Z7508 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3739⟩,⟨⟨(R u4 Z561 4),(R (R Z5318 u27 27) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1495,(R Z6877 u64 64),Z1495,Z1495⟩,⟨(R u120 Z2903 120),(R (R Z7737 u30 30) u46 46),(R u120 Z2903 120),(R u120 Z2903 120)⟩,(R (R Z4062 u27 27) u91 91)⟩,⟨⟨Z743,(R (R Z5497 u27 27) u91 91),Z743,Z743⟩,⟨(R u4 Z1833 4),(R Z7078 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R (R u60 Z3075 60) u64 64),(R Z4510 u102 102)⟩,⟨⟨(R u68 Z1012 68),Z5954,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2264 u48 48),Z7296,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3443,(R (R Z4860 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4875 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5978,Z1023,Z1023⟩,⟨(R Z2316 u46 46),(R Z7303 u46 46),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3456⟩,⟨⟨Z301,Z5064,Z301,Z301⟩,⟨(R Z1205 u56 56),(R (R Z6698 u46 46) u64 64),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2699 120),(R (R Z7527 u30 30) u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3778⟩,⟨⟨(R u68 Z577 68),(R Z5332 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1531,(R Z6900 u64 64),Z1531,Z1531⟩,⟨(R u57 Z2916 57),(R (R Z7762 u30 30) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4092 u109 109)⟩,⟨⟨(R Z754 u111 111),(R Z5522 u102 102),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u53 Z1885 53),(R Z7114 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 (R u117 Z3136 117) 121),Z4567⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4921,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z6206,Z1088,Z1088⟩,⟨Z2421,(R (R Z7359 u30 30) u111 111),Z2421,Z2421⟩,Z3534⟩,⟨⟨(R u1 Z398 1),Z5106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,Z6743,Z1296,Z1296⟩,⟨(R u117 Z2739 117),(R (R Z7631 u64 64) u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3840⟩,⟨⟨Z637,(R Z5382 u109 109),Z637,Z637⟩,⟨Z1568,Z6935,Z1568,Z1568⟩,⟨(R u121 Z2935 121),(R (R Z7847 u64 64) u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4190⟩,⟨⟨(R u65 Z851 65),(R Z5565 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2112 121),(R Z7166 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3208,(R (R Z4739 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4956 u27 27) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1128,(R Z6362 u30 30),Z1128,Z1128⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7424 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3615⟩,⟨⟨Z461,(R (R Z5193 u27 27) u91 91),Z461,Z461⟩,⟨Z1337,(R Z6783 u30 30),Z1337,Z1337⟩,⟨(R u53 Z2763 53),(R Z7659 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3878⟩,⟨⟨Z706,(R (R (R Z5445 u27 27) u91 91) u102 102),Z706,Z706⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z6991 u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,(R u57 Z2951 57),Z4290⟩,⟨⟨Z913,(R Z5708 u103 103),Z913,Z913⟩,⟨Z2178,(R Z7201 u64 64),Z2178,Z2178⟩,(R u120 (R u112 Z3298 112) 120),(R Z4793 u78 78)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4994 u102 102) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R Z6598 u64 64),Z1163,Z1163⟩,⟨Z2623,Z7456,Z2623,Z2623⟩,Z3715⟩,⟨⟨(R Z540 u91 91),(R (R Z5260 u103 103) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1471 u30 30),(R Z6836 u111 111),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7707,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,(R (R Z4002 u78 78) u102 102)⟩,⟨⟨Z722,(R (R Z5472 u27 27) u91 91),Z722,Z722⟩,⟨(R (R Z1761 u100 100) u102 102),Z7053,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u57 Z3010 57),(R (R Z4366 u27 27) u91 91)⟩,⟨⟨(R u4 Z982 4),Z5778,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2225,(R Z7261 u46 46),Z2225,Z2225⟩,Z3382,(R (R Z4839 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4892 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1033 53),(R Z6016 u46 46),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2321,(R Z7328 u46 46),Z2321,Z2321⟩,Z3471⟩,⟨⟨(R (R Z329 u72 72) u103 103),(R Z5077 u103 103),(R (R Z329 u72 72) u103 103),(R (R Z329 u72 72) u103 103)⟩,⟨(R u120 Z1221 120),Z6716,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u53 Z2722 53),Z7567,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3789⟩,⟨⟨(R u68 Z586 68),(R Z5353 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z6907 u30 30),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u57 Z2920 57),(R (R (R Z7767 u30 30) u64 64) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4126⟩,⟨⟨Z758,(R Z5532 u103 103),Z758,Z758⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z7124 u46 46),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R (R Z3179 u46 46) u64 64),Z4587⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4937 u27 27) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1101 u30 30),Z6234,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u112 (R u104 Z2494 104) 112),(R Z7373 u46 46),(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,Z3550⟩,⟨⟨(R u65 Z422 65),(R Z5137 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u30 30),(R Z6747 u64 64),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u117 Z2744 117),(R Z7639 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3859⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z5407,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1594,(R Z6945 u64 64),Z1594,Z1594⟩,(R u121 Z2939 121),Z4214⟩,⟨⟨Z879,(R (R Z5654 u102 102) u103 103),Z879,Z879⟩,⟨(R u121 Z2125 121),Z7173,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3233 u64 64),(R (R Z4743 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4965 u27 27) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1134,(R Z6447 u64 64),Z1134,Z1134⟩,⟨Z2576,(R Z7434 u30 30),Z2576,Z2576⟩,Z3671⟩,⟨⟨(R Z487 u78 78),(R (R Z5208 u27 27) u91 91),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,(R Z6792 u64 64),Z1394,Z1394⟩,⟨(R u117 Z2784 117),(R (R Z7684 u46 46) u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3882⟩,⟨⟨Z710,(R (R (R Z5453 u27 27) u91 91) u102 102),Z710,Z710⟩,⟨(R u65 Z1689 65),(R Z7008 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2955 57),(R (R Z4314 u27 27) u91 91)⟩,⟨⟨(R Z941 u27 27),(R Z5720 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2186,(R Z7237 u64 64),Z2186,Z2186⟩,Z3331,(R (R (R (R Z4802 u27 27) u78 78) u91 91) u103 103)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5004 u103 103) u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,Z6634,Z1172,Z1172⟩,⟨Z2649,(R Z7464 u46 46),Z2649,Z2649⟩,Z3727⟩,⟨⟨(R Z545 u91 91),(R Z5277 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1475,(R (R Z6844 u30 30) u46 46),Z1475,Z1475⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z7717 u64 64),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,(R Z4014 u78 78)⟩,⟨⟨Z732,(R (R Z5479 u27 27) u91 91),Z732,Z732⟩,⟨Z1805,(R Z7064 u46 46),Z1805,Z1805⟩,(R u121 Z3037 121),(R Z4390 u109 109)⟩,⟨⟨(R u4 Z990 4),(R Z5794 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2237 u111 111),(R Z7274 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3415,(R (R Z4848 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4906 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z6098 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2413,(R Z7343 u30 30),Z2413,Z2413⟩,Z3495⟩,⟨⟨(R u4 Z339 4),(R (R Z5088 u27 27) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),(R Z6727 u46 46),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u53 Z2728 53),Z7579,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3805⟩,⟨⟨(R u68 Z592 68),(R Z5363 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6916 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 Z2927 57),(R (R Z7793 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4150⟩,⟨⟨(R u112 Z791 112),(R Z5541 u103 103),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R Z1998 u40 40),(R (R Z7133 u30 30) u46 46),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R Z3183 u30 30) u46 46),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4942,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1116,(R Z6284 u111 111),Z1116,Z1116⟩,⟨(R u112 (R u104 Z2498 104) 112),(R (R Z7392 u46 46) u111 111),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3589⟩,⟨⟨(R u65 Z430 65),(R Z5147 u103 103),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,Z6768,Z1326,Z1326⟩,⟨(R u117 Z2751 117),(R Z7644 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3864⟩,⟨⟨Z654,(R (R Z5421 u27 27) u91 91),Z654,Z654⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6967 u46 46),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u121 Z2943 121),Z4234⟩,⟨⟨Z890,(R Z5663 u102 102),Z890,Z890⟩,⟨Z2151,(R Z7184 u46 46),Z2151,Z2151⟩,Z3255,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4970,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1139,(R Z6518 u46 46),Z1139,Z1139⟩,⟨Z2598,(R Z7441 u111 111),Z2598,Z2598⟩,Z3679⟩,⟨⟨Z493,(R (R (R Z5214 u27 27) u91 91) u109 109),Z493,Z493⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z6819 u30 30),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u53 Z2817 53),(R (R Z7694 u30 30) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3886⟩,⟨⟨Z714,(R (R (R Z5458 u27 27) u91 91) u103 103),Z714,Z714⟩,⟨(R u65 Z1703 65),(R (R Z7031 u46 46) u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2979 121),(R (R (R Z4327 u27 27) u91 91) u103 103)⟩,⟨⟨(R Z967 u91 91),(R (R Z5730 u103 103) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2190,(R Z7244 u46 46),Z2190,Z2190⟩,Z3341,(R (R (R Z4807 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨Z237,Z5020,Z237,Z237⟩,⟨Z1177,(R Z6674 u46 46),Z1177,Z1177⟩,⟨Z2661,(R (R Z7485 u46 46) u64 64),Z2661,Z2661⟩,Z3735⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5315 u27 27) u91 91) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1481,(R Z6855 u64 64),Z1481,Z1481⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7729 u46 46) u64 64),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,(R Z4046 u78 78)⟩,⟨⟨Z737,(R (R (R Z5486 u27 27) u91 91) u109 109),Z737,Z737⟩,⟨(R (R Z1816 u100 100) u103 103),Z7071,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u60 Z3072 60),(R Z4474 u102 102)⟩,⟨⟨(R u68 Z1006 68),(R Z5831 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2242,(R (R Z7289 u46 46) u64 64),Z2242,Z2242⟩,Z3425,(R (R Z4857 u78 78) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4911,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),Z6110,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2417,(R Z7352 u64 64),Z2417,Z2417⟩,Z3505⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5094 u27 27) u91 91) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z6736,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u53 Z2735 53),(R Z7601 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3830⟩,⟨⟨Z603,(R Z5372 u103 103),Z603,Z603⟩,⟨(R u32 Z1557 32),(R Z6928 u46 46),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2931 121),(R Z7823 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4167⟩,⟨⟨(R u65 Z840 65),(R Z5551 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2089 57),(R Z7144 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3204,Z4731⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4951,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R Z6336 u46 46),Z1124,Z1124⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7407 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3595⟩,⟨⟨Z446,(R Z5157 u109 109),Z446,Z446⟩,⟨Z1330,(R Z6776 u111 111),Z1330,Z1330⟩,⟨(R u53 Z2759 53),(R Z7650 u30 30),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3874⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5429 u27 27) u91 91),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 Z1611 32),(R Z6981 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,(R u60 (R u57 Z2947 57) 60),(R Z4266 u102 102)⟩,⟨⟨Z903,(R Z5679 u102 102),Z903,Z903⟩,⟨Z2164,(R Z7192 u30 30),Z2164,Z2164⟩,(R Z3261 u111 111),(R (R (R Z4784 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4978,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1157,(R (R Z6554 u30 30) u46 46),Z1157,Z1157⟩,⟨Z2609,(R (R Z7449 u30 30) u46 46),Z2609,Z2609⟩,Z3708⟩,⟨⟨(R Z519 u27 27),(R Z5224 u103 103),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6830,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u53 Z2821 53),(R Z7701 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3988 u78 78)⟩,⟨⟨Z718,(R (R Z5464 u27 27) u91 91),Z718,Z718⟩,⟨Z1724,Z7038,Z1724,Z1724⟩,Z2999,(R (R Z4346 u27 27) u91 91)⟩,⟨⟨(R u4 Z973 4),(R Z5752 u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2207,(R Z7252 u30 30),Z2207,Z2207⟩,Z3357,(R (R Z4814 u78 78) u102 102)⟩⟩,⟨⟨⟨Z250,(R Z5034 u109 109),Z250,Z250⟩,⟨Z1181,(R (R Z6690 u46 46) u111 111),Z1181,Z1181⟩,⟨(R u60 Z2675 60),(R Z7511 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3741⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5319 u27 27) u91 91) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1496,(R (R Z6878 u46 46) u111 111),Z1496,Z1496⟩,⟨(R u120 (R u104 Z2904 104) 120),(R (R Z7745 u30 30) u111 111),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,(R (R Z4064 u27 27) u91 91)⟩,⟨⟨Z745,(R (R Z5498 u27 27) u91 91),Z745,Z745⟩,⟨(R u4 Z1838 4),(R Z7079 u111 111),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4514 u103 103)⟩,⟨⟨(R u68 Z1013 68),Z5958,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 Z2269 112),(R Z7297 u30 30),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3445,(R Z4862 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20288 ok20288)
