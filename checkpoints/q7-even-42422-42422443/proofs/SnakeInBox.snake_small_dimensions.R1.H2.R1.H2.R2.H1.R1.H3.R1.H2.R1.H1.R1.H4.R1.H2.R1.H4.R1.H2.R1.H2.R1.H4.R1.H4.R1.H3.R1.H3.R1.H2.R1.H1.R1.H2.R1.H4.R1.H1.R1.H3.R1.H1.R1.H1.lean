import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s34949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506547) (lf 7010609521500759752752) (lf 90117)) (node (lf 12550758563) (lf 1008922871206674462) (lf 12550758563) (lf 12550758563)) (node (lf 129756131049668) (lf 124807857881108) (lf 129756131049668) (lf 129756131049668)) (node (lf 16980484301) (lf 1153022669206519822) (lf 16980484301) (lf 16980484301))) (node (node (lf 1646761) (lf 954858787574546478) (lf 1153030369009254462) (lf 1646761)) (node (lf 12550840499) (lf 9372026949020989390894) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1022424879364341808) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 101160438923284) (lf 7986667575) (lf 7986667575))) (node (node (lf 84022336846697872777953286) (lf 14630821978) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416639129) (lf 138552156323916) (lf 12416639129) (lf 12416639129)) (node (lf 69825364451359) (lf 140753059471464) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260685) (lf 7010609507207108591638) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 1008926172358901850) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 8855446078252865290324) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608413863) (lf 1153024868095590412) (lf 128108608413863) (lf 128108608413863)) (node (lf 3350935) (lf 8191210140623480274976) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3473791) (lf 972874282441506864) (lf 1597575)) (node (lf 34637904994319) (lf 1080959575597105196) (lf 34637904994319) (lf 34637904994319)) (node (lf 130856783528078) (lf 972859989528608790) (lf 130856783528078) (lf 130856783528078)) (node (lf 2089199) (lf 8560289127390813863950) (lf 2089199) (lf 2089199))) (node (node (lf 9887797105876965343236) (lf 1008905281503756340) (lf 1044943972181082182) (lf 9887797105876965343236)) (node (lf 64325255864357) (lf 139650057355316) (lf 64325255864357) (lf 64325255864357)) (node (lf 972895731106496662) (lf 855787289937690684) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089211) (lf 108857020432404) (lf 2089211) (lf 2089211))) (node (node (lf 3825475609) (lf 16912449541) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 139652339056726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338081) (lf 792710503452540940) (lf 6510338081) (lf 6510338081)) (node (lf 3227927) (lf 891795194960723990) (lf 3227927) (lf 3227927))) (node (node (lf 56628540203047) (lf 1144037459110920197) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 9371981937213971415130) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608659625) (lf 792711602964168718) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211601) (lf 1153043561135718432) (lf 3211601) (lf 3211601)))) (node (node (node (lf 122887) (lf 126452763508766) (lf 891813886658396216) (lf 122887)) (node (lf 131404458745999) (lf 981896874993221676) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107619411) (lf 137999447359520) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014896) (lf 747685501624123412) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214731791) (lf 1008906381149601846) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930775) (lf 126456051843126) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272277) (lf 1022424880303865918) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 7010483406417541988374) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1319053) (lf 1026932871938015239) (lf 1319053) (lf 1319053)) (node (lf 34638576082975) (lf 138553901154406) (lf 34638576082975) (lf 34638576082975)) (node (lf 140752589668512) (lf 6051252709085342334988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211559) (lf 7231862355198526914592) (lf 3211559) (lf 3211559))) (node (node (lf 8486322021408760414342) (lf 810743593928343582) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5973352521) (lf 1130500272888872972) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 675618014800035854) (lf 614443) (lf 614443)) (node (lf 3490139) (lf 8560136017098110894116) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 125351036813319) (lf 1153029269363392572) (lf 598041)) (node (lf 132503030849681) (lf 119858445107246) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973385237) (lf 1044959919126413348) (lf 5973385237) (lf 5973385237)) (node (lf 2056371) (lf 1044925280483049492) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 1026922978682372154) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 131953878499386) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389353557) (lf 140754334302278) (lf 8389353557) (lf 8389353557)) (node (lf 141304224686305) (lf 8191102048734865047574) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10551960982613777367054) (lf 1035944471588290644) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1597507) (lf 9371927886321861476428) (lf 1597507) (lf 1597507)) (node (lf 107598382910851810972958756) (lf 6789194529629104635916) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3522869) (lf 8191147090228696973344) (lf 3522869) (lf 3522869))) (node (node (lf 12416524455) (lf 13690830878) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022424877082640398) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023323630321834) (lf 6936714440123032567822) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3228009) (lf 1153018272770555942) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 1153024870511509552) (lf 548871)) (node (lf 26941055082509) (lf 1144031961552699422) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 138004279394324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523751535) (lf 1153024868229808142) (lf 8523751535) (lf 8523751535))) (node (node (lf 9597722763) (lf 1035923580867362862) (lf 8191327250706466537534) (lf 9597722763)) (node (lf 12282388643) (lf 8486322028001467220020) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 1044959919931719728) (lf 122610110882003) (lf 122610110882003)) (node (lf 15638143161) (lf 103359462211604) (lf 15638143161) (lf 15638143161))) (node (node (lf 819738705199775878) (lf 15033475168) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 5903597691702104670220) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211535) (lf 8191201127926667378710) (lf 3211535) (lf 3211535))) (node (node (lf 88253503491431971867082756) (lf 1035947770123173978) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 8265123247394833252438) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 7969885229540465754124) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3227973) (lf 882793493264105504) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 100064618266629) (lf 8191327243009885143088) (lf 1335443)) (node (lf 91277957943850287122137102) (lf 12214255660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192781) (lf 1044959918186889238) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 738672804676943892) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 918813498284261508) (lf 1080962875541815348) (lf 999917870841004112) (lf 918813498284261508)) (node (lf 93091568025198314593222676) (lf 7896161325630509187124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 1022425979681292348) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566525) (lf 122052099571732) (lf 8389566525) (lf 8389566525))) (node (node (lf 12416393367) (lf 17046683653) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860077) (lf 131956025983066) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288977) (lf 1044912086343385100) (lf 6510288977) (lf 6510288977)) (node (lf 3490079) (lf 999881586957221910) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553286) (lf 1080989263820882020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503777987) (lf 9298240000213807661152) (lf 15503777987) (lf 15503777987)) (node (lf 16175145189) (lf 78070694445070) (lf 16175145189) (lf 16175145189)) (node (lf 3375445) (lf 7010555471708161441828) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1171591) (lf 95666571690028) (lf 8560289150480558047288) (lf 1171591)) (node (lf 8781505959783715651726) (lf 1135039055815114796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 140752723378208) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586608) (lf 855771894291628052) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 3288473613) (lf 1080963975187660854) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855638) (lf 8265060179407863906358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1022425980218163268) (lf 15101272217) (lf 15101272217)) (node (lf 140203773386943) (lf 7969714098252183502870) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12617777292) (lf 1080976068271767559) (lf 12617777292) (lf 12617777292)) (node (lf 69823216672815) (lf 139654889193596) (lf 69823216672815) (lf 69823216672815)) (node (lf 827491) (lf 7231844329804901122060) (lf 827491) (lf 827491)) (node (lf 3375405) (lf 6789149504627947126816) (lf 3375405) (lf 3375405))) (node (node (lf 2751782949) (lf 1026916379263352862) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 1022424876948422668) (lf 14564270279) (lf 14564270279)) (node (lf 2056429) (lf 6125039686479826386958) (lf 2056429) (lf 2056429)) (node (lf 3490145) (lf 8560172045895129923620) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253511) (lf 131950321729580) (lf 972880879511273532) (lf 1253511)) (node (lf 131953275027600) (lf 131953073193006) (lf 131953275027600) (lf 131953275027600)) (node (lf 64327135043605) (lf 1022420480646676518) (lf 64327135043605) (lf 64327135043605)) (node (lf 137454121795762) (lf 1044926379994693652) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 12013723795) (lf 13691297868) (lf 12013723795) (lf 12013723795)) (node (lf 855785096552431766) (lf 8265096210403906191418) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8389402701) (lf 127558583386192) (lf 8389402701) (lf 8389402701)) (node (lf 3195139) (lf 7231916392896497319958) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884619280) (lf 1144030862511161428) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161584323) (lf 9371954907919625748556) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 792710505600253964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211577) (lf 7010591498306157215776) (lf 3211577) (lf 3211577))) (node (node (lf 15637749925) (lf 15033171998) (lf 15637749925) (lf 15637749925)) (node (lf 14698504387) (lf 140752723230734) (lf 14698504387) (lf 14698504387)) (node (lf 7584194637) (lf 1153012773601722382) (lf 7584194637) (lf 7584194637)) (node (lf 3359083) (lf 8560136018197622521894) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 8191210149419573297200) (lf 286739)) (node (lf 90673421238059478307651620) (lf 1144034160575987742) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966939791) (lf 1022413882503069718) (lf 14966939791) (lf 14966939791)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171595) (lf 12080021509) (lf 1153049060707205182) (lf 1171595)) (node (lf 6863008549520194945170) (lf 116560312827956) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610110881943) (lf 1022420481854636088) (lf 122610110881943) (lf 122610110881943)) (node (lf 15571026104) (lf 140750105313300) (lf 15571026104) (lf 15571026104))) (node (node (lf 963870385950048390) (lf 15301910628) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11585104750433446281258) (lf 138552693194836) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967070935) (lf 7010402336126691033100) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 855766397941694486) (lf 3178773) (lf 3178773))) (node (node (lf 125906229436579) (lf 1144034161180262490) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 8412724221582542372950) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 140746884251660) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162439) (lf 8560181050895361425440) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106501) (lf 245767) (lf 846777890384609336) (lf 106501)) (node (lf 97318524477583) (lf 14362001452) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192721) (lf 1022413883174158368) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510795824) (lf 846759197344448532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9961448974183116652550) (lf 12214255621) (lf 140753058463824) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 9298167918430513791028) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 1022435875286089788) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1153060609606910140) (lf 1044957166320730132) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14564139161) (lf 954875280248963148) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 126458870415456) (lf 139100906021045) (lf 139100906021045)) (node (lf 12986944728738332016672) (lf 6493929530858903093260) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 1153040261929697302) (lf 3244321) (lf 3244321))) (node (node (lf 127005338443943) (lf 1080990363332509798) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 138001326563388) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 140747017977870) (lf 16175145129) (lf 16175145129)) (node (lf 3490135) (lf 8191147092427720228900) (lf 3490135) (lf 3490135)))) (node (node (node (lf 139271) (lf 112159112134700) (lf 855787288662622268) (lf 139271)) (node (lf 62125695688749) (lf 6863008546213539004462) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 846766896543399972) (lf 14698569923) (lf 14698569923)) (node (lf 974947) (lf 972865486348091412) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 12483354682) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 8486529194683838267446) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070931) (lf 1044959921273897028) (lf 14967070931) (lf 14967070931)) (node (lf 1148555359906676926) (lf 6493992586751244533782) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 34636831121423) (lf 1144026464464650316) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866551) (lf 8412670172889455689804) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 8560009903114404757516) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 8560036935707285307424) (lf 3359023) (lf 3359023))) (node (node (lf 3288670245) (lf 837768490630152222) (lf 3288670245) (lf 3288670245)) (node (lf 15638143177) (lf 1022439170599796748) (lf 15638143177) (lf 15638143177)) (node (lf 2056431) (lf 7010483402019495477262) (lf 2056431) (lf 2056431)) (node (lf 3424613) (lf 8560181053094384680996) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253509) (lf 138547525812268) (lf 8191327249606954909756) (lf 1253509)) (node (lf 3691421747) (lf 9298122879135705120814) (lf 3691421747) (lf 3691421747)) (node (lf 14497259730) (lf 1022425978204897318) (lf 14497259730) (lf 14497259730)) (node (lf 7852564565) (lf 882802288551657492) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182836929063844724740) (lf 14228168788) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 9372080998813587701818) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332690034775) (lf 1022439175700070488) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8191147084731138834454) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 1008923973335646294) (lf 123156108083344) (lf 123156108083344)) (node (lf 8338874188302428700867) (lf 8412679184486756958292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1044961022799544484) (lf 1153018271025725452) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3326265) (lf 1153022670414479392) (lf 3326265) (lf 3326265))) (node (node (lf 8560118009301034123428) (lf 16912449566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5167996941) (lf 124805575901204) (lf 5167996941) (lf 5167996941)) (node (lf 7315693613) (lf 792711605111881742) (lf 7315693613) (lf 7315693613)) (node (lf 3408241) (lf 1044926379995037734) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1153029268558086192) (lf 1335429)) (node (lf 90673421238059478307602444) (lf 1144046255204073502) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040845455) (lf 1022421579084578838) (lf 16040845455) (lf 16040845455)) (node (lf 16175194287) (lf 999877188910710798) (lf 16175194287) (lf 16175194287))) (node (node (lf 1663115) (lf 918833288956182580) (lf 1044942872669454404) (lf 1663115)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 124806918438968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1040507) (lf 1044939574134423572) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 16107044869) (lf 5972893719) (lf 5972893719)) (node (lf 12685107379) (lf 125358687682646) (lf 12685107379) (lf 12685107379)) (node (lf 1144037465621479638) (lf 675616911396077580) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3293461) (lf 882787995705966614) (lf 3293461) (lf 3293461))) (node (node (lf 8412526037914533249156) (lf 1035951068658057312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736542807803314182) (lf 8412724223781565628506) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 675618010907705358) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342663) (lf 140748226428960) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155205) (lf 117656804573214) (lf 8560145035292481929272) (lf 1155205)) (node (lf 105015105904807) (lf 15435874348) (lf 105015105904807) (lf 105015105904807)) (node (lf 101553901350691461164236816) (lf 1022421579755667488) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507057856689) (lf 999881586956746772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745222795) (lf 918834388602028086) (lf 11745222795) (lf 11745222795)) (node (lf 103366241173668) (lf 116560447045686) (lf 103366241173668) (lf 103366241173668)) (node (lf 14564384981) (lf 140750105632828) (lf 14564384981) (lf 14564384981)) (node (lf 14093884496544902529118) (lf 6125039690877872898070) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1794187) (lf 981896878013235276) (lf 1794187) (lf 1794187)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 7231799293808627335180) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227941) (lf 6125057710773940551712) (lf 3227941) (lf 3227941))) (node (node (lf 127005875298467) (lf 1144046255673950320) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047028807) (lf 1022405085738827788) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 6493929531958414721038) (lf 909411) (lf 909411)) (node (lf 3277145) (lf 8560118002699601379364) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204817) (lf 117656670355500) (lf 1153025970828460092) (lf 204817)) (node (lf 91882494582086001678942224) (lf 9371783754641110941742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973385299) (lf 1022424878559035428) (lf 5973385299) (lf 5973385299)) (node (lf 679987) (lf 792723697592205332) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 963872583764852794) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510305365) (lf 1022435875957178438) (lf 6510305365) (lf 6510305365)) (node (lf 17249067249) (lf 8191093041535610290198) (lf 17249067249) (lf 17249067249))) (node (node (lf 52228882882575) (lf 981901276059746388) (lf 52228882882575) (lf 52228882882575)) (node (lf 1144019321196298414) (lf 8265123241897275113548) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 738667310071709708) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7231916398394055458848) (lf 3309873) (lf 3309873))) (node (node (lf 7046832169) (lf 1008906378532012062) (lf 7046832169) (lf 7046832169)) (node (lf 6107521035) (lf 124804099375118) (lf 6107521035) (lf 6107521035)) (node (lf 1859755) (lf 8560009904213916385294) (lf 1859755) (lf 1859755)) (node (lf 3359079) (lf 6789194543922755797030) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384593) (lf 837765197262700590) (lf 1153043563014766652) (lf 1384593)) (node (lf 3691405347) (lf 8855464071760653877294) (lf 3691405347) (lf 3691405347)) (node (lf 1761367) (lf 140752723427366) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 999895880608120852) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182981059645284720644) (lf 14362386518) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1405154423310975000) (lf 123158993305676) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690001951) (lf 140754334449752) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293449) (lf 828744800177422358) (lf 3293449) (lf 3293449))) (node (node (lf 11476967587) (lf 1080981567373705302) (lf 11476967587) (lf 11476967587)) (node (lf 97926681115941660810297348) (lf 8265123246295321624660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 846753701128798220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473723) (lf 8191201133424225517600) (lf 3473723) (lf 3473723))) (node (node (lf 3959808043) (lf 1135019264605519902) (lf 3959808043) (lf 3959808043)) (node (lf 5167947789) (lf 103360737280020) (lf 5167947789) (lf 5167947789)) (node (lf 16980517101) (lf 1153018271159943182) (lf 16980517101) (lf 16980517101)) (node (lf 3359091) (lf 828759093828583472) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548869) (lf 3539315) (lf 846773492338098224) (lf 548869)) (node (lf 12550758539) (lf 1135023662652096542) (lf 12550758539) (lf 12550758539)) (node (lf 112713499443340) (lf 15234367508) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135039063399366860) (lf 7010609502809062080526) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 7379454317793767374980) (lf 963865986829303854) (lf 972881979022901310) (lf 7379454317793767374980)) (node (lf 12148170915) (lf 9372080992216517935150) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 882802292242808880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248887001) (lf 1044936275599491092) (lf 17248887001) (lf 17248887001))) (node (node (lf 84023517438318590189256710) (lf 14630469639) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416622761) (lf 139651667968076) (lf 12416622761) (lf 12416622761)) (node (lf 69825364418591) (lf 140754334580840) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293453) (lf 7305757412386998288406) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 1026940570734198874) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 9298167936022699835476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999238) (lf 1153025967607234572) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3547567) (lf 8560145022098342395936) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3506559) (lf 999895880608383024) (lf 1204363)) (node (lf 34637770711055) (lf 1135002771930857516) (lf 34637770711055) (lf 34637770711055)) (node (lf 130856783495310) (lf 1022435872735952918) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718383) (lf 1153043559927758862) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887797121270329483268) (lf 1008905279020367879) (lf 140750776565830) (lf 9887797121270329483268)) (node (lf 33538661720085) (lf 8043699249423435006004) (lf 33538661720085) (lf 33538661720085)) (node (lf 999917878962077846) (lf 882808887701962812) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056411) (lf 972886377069330452) (lf 2056411) (lf 2056411))) (node (node (lf 5972959257) (lf 16912523388) (lf 5972959257) (lf 5972959257)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (node (lf 53332690018385) (lf 828739301008375820) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7969885235038023893014) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 1144037459580928096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430052551) (lf 9372081016405773746266) (lf 14430052551) (lf 14430052551)) (node (lf 16175145191) (lf 828740400520003598) (lf 16175145191) (lf 16175145191)) (node (lf 3244369) (lf 1153049058693939232) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 138547525812254) (lf 999900278654894136) (lf 188423)) (node (lf 7010555477762724118670) (lf 1080981565829988396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 1022435873407041568) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 792721498568917012) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3288473615) (lf 1026920779524898870) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 131953610063926) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368585) (lf 124807321092158) (lf 14564368585) (lf 14564368585)) (node (lf 141304358887647) (lf 7231844335302459260950) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1548449) (lf 1035940073407561804) (lf 1548449) (lf 1548449)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 1153045214564909216) (lf 6125039685380314759180) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227943) (lf 738678305187987488) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707362447494) (lf 837765192095219742) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047094345) (lf 1022418279878557708) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 8191029986742780477454) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3539291) (lf 1153024869706203172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 125353386082348) (lf 7969885255928744820796) (lf 598057)) (node (lf 97318457376912) (lf 123156980039726) (lf 97318457376912) (lf 97318457376912)) (node (lf 48933972254741) (lf 140752723410980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 792724797103849492) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1080966174210916410) (lf 1543675923) (lf 1543675923)) (node (lf 855785096552530086) (lf 138550948364346) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 8389353549) (lf 124809065988176) (lf 8389353549) (lf 8389353549)) (node (lf 17248952545) (lf 6789194535126662774806) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 1080980467862077524) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 8412724216084984234060) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 7010555458514021908492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 8560081971703559094304) (lf 3408183) (lf 3408183))) (node (node (lf 15637749927) (lf 14227767326) (lf 15637749927) (lf 15637749927)) (node (lf 1663171) (lf 124804099866638) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7010501416418004992014) (lf 1941613) (lf 1941613)) (node (lf 3260777) (lf 828753596270444582) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 7305766433879904206896) (lf 155659)) (node (lf 33538393350157) (lf 1008926169741606942) (lf 33538393350157) (lf 33538393350157)) (node (lf 129756131000460) (lf 17181728788) (lf 129756131000460) (lf 129756131000460)) (node (lf 7584210991) (lf 855761999895183374) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155211) (lf 1080959577141149742) (lf 8560262132181328658494) (lf 1155211)) (node (lf 12282388627) (lf 102266661453876) (lf 12282388627) (lf 12282388627)) (node (lf 119311441748167) (lf 140752723509296) (lf 119311441748167) (lf 119311441748167)) (node (lf 17181769944) (lf 972880879511109652) (lf 17181769944) (lf 17181769944))) (node (node (lf 963853893275631750) (lf 15033171975) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550665770) (lf 125358553464916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101321431) (lf 6051171644292049518604) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 8560136009401529499670) (lf 3244303) (lf 3244303))) (node (node (lf 88255274378863047984037892) (lf 1080983766262743130) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 8412697199984778100822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 972854491232206860) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 7969876233336327274528) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 1105925) (lf 1153040263674527792) (lf 1597587)) (node (lf 105015240155307) (lf 12482723884) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750395921) (lf 140754333909014) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129454063665) (lf 747680004065902612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 1080962875676033076) (lf 1044953867785797712) (lf 1171471)) (node (lf 103916265447603) (lf 8265105214304626065460) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332287348809) (lf 103360737443900) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675347516) (lf 127550328799252) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14563877015) (lf 17046741118) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810925) (lf 138553095848026) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 140746883760140) (lf 6510288929) (lf 6510288929)) (node (lf 3522847) (lf 1044917583902015510) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120685952352403462) (lf 1080989262411497479) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023044291) (lf 9372081019704308629600) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 972855590743343118) (lf 15638241481) (lf 15638241481)) (node (lf 3424597) (lf 7231916400593078714404) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 360453) (lf 1153043562746331192) (lf 1237127)) (node (lf 8781505959783715618958) (lf 98967723868206) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 140754333990944) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 882793492458504212) (lf 974965) (lf 974965))) (node (node (lf 5435957261) (lf 1135007170581987382) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407757334) (lf 7896161326730020814902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8265118743802991411352) (lf 124807723745348) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 1153061709118554334) (lf 8191075027137100775446) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 18144022421519) (lf 1080976069815566412) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672799) (lf 7896161338824648720460) (lf 69823216672799) (lf 69823216672799)) (node (lf 843875) (lf 720652911562194956) (lf 843875) (lf 843875)) (node (lf 3440941) (lf 7231871362397781671968) (lf 3440941) (lf 3440941))) (node (node (lf 3288670247) (lf 1135002771930857502) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 1022425976460066828) (lf 15638012103) (lf 15638012103)) (node (lf 1941707) (lf 6493974567954688507918) (lf 1941707) (lf 1941707)) (node (lf 3514795) (lf 1153029267752779812) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 131948911886343) (lf 999902477678149692) (lf 1384583)) (node (lf 1080961229026295952) (lf 138550143057966) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 102762974708232082422267924) (lf 1022421580158320678) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566565) (lf 828759092217905172) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161207443) (lf 13690830855) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 9298113878533520130106) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389304397) (lf 138004279394384) (lf 8389304397) (lf 8389304397)) (node (lf 3416479) (lf 7305703369191469744150) (lf 3416479) (lf 3416479))) (node (node (lf 1297089471455625232) (lf 981902375437156438) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13624729795) (lf 9298239989218691383372) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 7969786150348663422988) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227961) (lf 828750297735561248) (lf 3227961) (lf 3227961))) (node (node (lf 12416589993) (lf 15301640222) (lf 12416589993) (lf 12416589993)) (node (lf 14698504331) (lf 140754333843470) (lf 14698504331) (lf 14698504331)) (node (lf 7584194605) (lf 6789194530728616263694) (lf 7584194605) (lf 7584194605)) (node (lf 3457387) (lf 1153024869840420902) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 1153025970023153712) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 1026943867054456862) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040845511) (lf 846759199962005526) (lf 16040845511) (lf 16040845511)) (node (lf 16175194343) (lf 1153029266276384782) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 12080685108) (lf 891820483728162884) (lf 11476787339)) (node (lf 1482805) (lf 117659824472116) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 1022421581366280248) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753059381432) (lf 882809985133166612) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1677910037) (lf 15435874309) (lf 1677910037) (lf 1677910037)) (node (lf 11585104751532957909034) (lf 139652204838996) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202699612375) (lf 639588118269378572) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 8191210135125922136086) (lf 3195157) (lf 3195157))) (node (node (lf 125906229469349) (lf 1026943869269082208) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167501956) (lf 9298167937122211463254) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227497) (lf 8560262104693537964044) (lf 62129454227497) (lf 62129454227497)) (node (lf 3227975) (lf 972865486348484640) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 1105950) (lf 8560136028093227171896) (lf 172037)) (node (lf 105015240155279) (lf 14630469676) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396644407632368042000) (lf 1022418281220735008) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419363561) (lf 855766396733407252) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448981879765196806) (lf 12214902838) (lf 1153043564893814872) (lf 9961448981879765196806)) (node (lf 846777897163571364) (lf 8486529193584326639668) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12691792317210438467608) (lf 999902478013808700) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754468946108) (lf 140752387293204) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1532051) (lf 963882479369502796) (lf 1532051) (lf 1532051)) (node (lf 16980091067) (lf 131956428636256) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490649) (lf 6789077436038792790028) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 8560289131788860375062) (lf 3277089) (lf 3277089))) (node (node (lf 127005875314855) (lf 1135033558995271782) (lf 127005875314855) (lf 127005875314855)) (node (lf 4899528773) (lf 1022395190134030348) (lf 4899528773) (lf 4899528773)) (node (lf 8855486620552901755048) (lf 5903633721598635327502) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178841) (lf 8560081973902582349860) (lf 3178841) (lf 3178841)))) (node (node (node (lf 335879) (lf 112155286667271) (lf 7969849227131725791292) (lf 335879)) (node (lf 62125695672361) (lf 100067235512366) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1022420480512458788) (lf 14698569875) (lf 14698569875)) (node (lf 974931) (lf 999887084514967572) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 918836587491065914) (lf 9731956877) (lf 9731956877)) (node (lf 101717107957911) (lf 112162668904506) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070923) (lf 140752723673156) (lf 14967070923) (lf 14967070923)) (node (lf 17249067261) (lf 6789140491931134230550) (lf 17249067261) (lf 17249067261))) (node (node (lf 52229017165839) (lf 1144026464598868044) (lf 52229017165839) (lf 52229017165839)) (node (lf 140200551866543) (lf 8855392030659290234956) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 1153009474932572172) (lf 1892579) (lf 1892579)) (node (lf 3457327) (lf 6789194540624220913696) (lf 3457327) (lf 3457327))) (node (node (lf 3825541157) (lf 12080021534) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 1044959917515800588) (lf 1663051) (lf 1663051)) (node (lf 1958091) (lf 720654011073822734) (lf 1958091) (lf 1958091)) (node (lf 3457381) (lf 1044925280483409956) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384581) (lf 139646903238700) (lf 8560262131081817030716) (lf 1384581)) (node (lf 3959857203) (lf 8855419035764380090414) (lf 3959857203) (lf 3959857203)) (node (lf 118761551708356) (lf 124805710479398) (lf 118761551708356) (lf 118761551708356)) (node (lf 7852564533) (lf 891809487940616212) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981044251920580612) (lf 14227767303) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511025036863824265240) (lf 116561923440716) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701915) (lf 1130525566756962392) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 8560081966206000955414) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 1026938371710943318) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8486466160781729382484) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 828739302619283468) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 7010609512704666730528) (lf 3359035) (lf 3359035))) (node (node (lf 1400875) (lf 17046683678) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 124805710135316) (lf 5436448837) (lf 5436448837)) (node (lf 8389500973) (lf 7969786151448175050766) (lf 8389500973) (lf 8389500973)) (node (lf 3441009) (lf 6936804530807277813808) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1138823) (lf 3383707) (lf 891809488611885104) (lf 1138823)) (node (lf 1433647) (lf 810743593928343596) (lf 1433647) (lf 1433647)) (node (lf 130856783528134) (lf 1022424877619511318) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 1044913185855504398) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 954862085975212084) (lf 140750642348100) (lf 1155085)) (node (lf 33538930286613) (lf 126455917625396) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976533143) (lf 1044959920468590648) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 140750239547412) (lf 1007707) (lf 1007707))) (node (node (lf 2214797333) (lf 16107217008) (lf 2214797333) (lf 2214797333)) (node (lf 12685107371) (lf 126458199326806) (lf 12685107371) (lf 12685107371)) (node (lf 1843297) (lf 720652908340871180) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 7969876227838769135638) (lf 3326229) (lf 3326229))) (node (node (lf 1026919682161262724) (lf 1080987064797626464) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821732469624815622) (lf 8855446081551400173658) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 720654007852498958) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457357) (lf 8191327234213792120864) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1351813) (lf 119855827861534) (lf 1153025970560024632) (lf 1351813)) (node (lf 96218744414351) (lf 16107044908) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 141303419347121) (lf 1044917583901540372) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 783705509597364358) (lf 963870384741597238) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103366442524836) (lf 117659958689846) (lf 103366442524836) (lf 103366442524836)) (node (lf 15101272279) (lf 140752723607612) (lf 15101272279) (lf 15101272279)) (node (lf 14093884496544902529086) (lf 6493974572352735019030) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1794235) (lf 1008918475643289676) (lf 1794235) (lf 1794235)) (node (lf 34638576148527) (lf 138553766936676) (lf 34638576148527) (lf 34638576148527)) (node (lf 140752589668568) (lf 675616915288408076) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260709) (lf 6493992592248802672672) (lf 3260709) (lf 3260709))) (node (node (lf 127005875364007) (lf 1144052852743716988) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416069) (lf 1022407284762116108) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 6789077437138304417806) (lf 909387) (lf 909387)) (node (lf 3293529) (lf 7010609514903689986084) (lf 3293529) (lf 3293529)))) (node (node (node (lf 335889) (lf 119855693643820) (lf 7969876248729490063420) (lf 335889)) (node (lf 11216124826914795094032) (lf 112161863598126) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5704933397) (lf 1022425978070679588) (lf 5704933397) (lf 5704933397)) (node (lf 111830139851395718072385586) (lf 828752495148040212) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 981886982274367546) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 123157785346106) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510305357) (lf 1022439174492110918) (lf 6510305357) (lf 6510305357)) (node (lf 17249067233) (lf 8560027923010472411158) (lf 17249067233) (lf 17249067233))) (node (node (lf 52231030431767) (lf 1008922873824018516) (lf 52231030431767) (lf 52231030431767)) (node (lf 139650796044470) (lf 8412697194487219961932) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 8191093036038052151308) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375413) (lf 7305703374689027883040) (lf 3375413) (lf 3375413))) (node (node (lf 7046897705) (lf 12482723870) (lf 7046897705) (lf 7046897705)) (node (lf 1679563) (lf 1022405085873045518) (lf 1679563) (lf 1679563)) (node (lf 2056395) (lf 1153009475066789902) (lf 2056395) (lf 2056395)) (node (lf 3424615) (lf 6936768496512700645414) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646737) (lf 11678031918) (lf 1153049060572987452) (lf 1646737)) (node (lf 3959840803) (lf 9371972905825460846638) (lf 3959840803) (lf 3959840803)) (node (lf 52232775721031) (lf 1022418282294476848) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 1044931877552914452) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 14362001415) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 125358016593996) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701855) (lf 1044959923018727518) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 8191183113528157863958) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 1135024762768031830) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 9298140914424935563348) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 7969840193544191967244) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506491) (lf 1153024869437767712) (lf 3506491) (lf 3506491))) (node (node (lf 11745452195) (lf 1144026463994478622) (lf 11745452195) (lf 11745452195)) (node (lf 100344827885064449117683724) (lf 124807186710548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177933) (lf 828740402130911246) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 8191183127821809025072) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 8191201142220318539824) (lf 90119)) (node (lf 837765199679471754) (lf 981902372551442462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 124809065988116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 846754800640425998) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 1008901983103090734) (lf 999903577189777470) (lf 1138699)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 124806381568048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248886969) (lf 855787287454646292) (lf 17248886969) (lf 17248886969))) (node (node (lf 84023517546404981246148614) (lf 14630838362) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 117661971955796) (lf 12416622745) (lf 12416622745)) (node (lf 123710025195735) (lf 639588114242846732) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326221) (lf 846759198686937110) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 1026940570868416602) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 9371954912317672259668) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999206) (lf 8191237151226128269324) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3178821) (lf 1153025968949411872) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3539327) (lf 1044931877553176624) (lf 1335435)) (node (lf 91276186993368266130636814) (lf 1144009971319816236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1071978770662473870) (lf 1022439171270885398) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1958063) (lf 1153049057485979662) (lf 1958063) (lf 1958063))) (node (node (lf 13758472331) (lf 1008905281637974068) (lf 8560262136579375169606) (lf 13758472331)) (node (lf 93091568025198314593337380) (lf 8265060178308352278580) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 1022424880169648188) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056379) (lf 1044943972181000212) (lf 2056379) (lf 2056379))) (node (node (lf 5973155865) (lf 16912449543) (lf 5973155865) (lf 5973155865)) (node (lf 33539064504365) (lf 125358956118106) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690018337) (lf 882782497342128140) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 8191246163922941165590) (lf 3326231) (lf 3326231))) (node (node (lf 88859811084653856798556166) (lf 1144037459715145824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 8855473106447699329120) (lf 15503794375) (lf 15503794375)) (node (lf 15638257865) (lf 855761998686879758) (lf 15638257865) (lf 15638257865)) (node (lf 3260753) (lf 6789194542823244169252) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 139646903238686) (lf 1044936275599687736) (lf 319495)) (node (lf 8781505959783715651750) (lf 1135030259721961516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1130525562998865952) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011731837104) (lf 828750296124751892) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5435957263) (lf 1035927978779656246) (lf 5435957263) (lf 5435957263)) (node (lf 34638307581975) (lf 138550679928886) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368537) (lf 1130525565012131902) (lf 14564368537) (lf 14564368537)) (node (lf 141304358887615) (lf 7305631311597431685142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1548429) (lf 1035940073541779532) (lf 1548429) (lf 1548429)) (node (lf 69823216705567) (lf 138554572243056) (lf 69823216705567) (lf 69823216705567)) (node (lf 140752589619360) (lf 6493974566855176880140) (lf 140752589619360) (lf 140752589619360)) (node (lf 3309863) (lf 8560027928508030550048) (lf 3309863) (lf 3309863))) (node (node (lf 8486322024707295297670) (lf 11677319198) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7047159881) (lf 846753702403866636) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 8559964868217642598414) (lf 1958125) (lf 1958125)) (node (lf 3342685) (lf 1153025969217847332) (lf 3342685) (lf 3342685)))) (node (node (node (lf 79791760605869320014184452) (lf 126452763508780) (lf 8191246184813662093372) (lf 79791760605869320014184452)) (node (lf 131953275027624) (lf 125356003328046) (lf 131953275027624) (lf 131953275027624)) (node (lf 5704818709) (lf 1022413883576811558) (lf 5704818709) (lf 5704818709)) (node (lf 1859763) (lf 846767993437601812) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1135009369739460666) (lf 5570207763) (lf 5570207763)) (node (lf 855785096552530070) (lf 139650460008506) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510256205) (lf 124809468690512) (lf 6510256205) (lf 6510256205)) (node (lf 1157564759124345056) (lf 6936768487716607623190) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 1297054836638023696) (lf 1135023663256404052) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13356277955) (lf 8486511192379956658252) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 7231916387398939181068) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 1153018272367902752) (lf 3424567) (lf 3424567))) (node (node (lf 11879653541) (lf 14362001438) (lf 11879653541) (lf 11879653541)) (node (lf 1794251) (lf 1022435872199081998) (lf 1794251) (lf 1794251)) (node (lf 7584194661) (lf 8560027918612425900046) (lf 7584194661) (lf 7584194661)) (node (lf 3309929) (lf 8560118003799113007142) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286731) (lf 3375485) (lf 855780691592855600) (lf 286731)) (node (lf 33538124849165) (lf 1026940568519524382) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966939847) (lf 17181925396) (lf 14966939847) (lf 14966939847)) (node (lf 8523735143) (lf 7969849201842958352398) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 1135002772669693998) (lf 8560289153779092930622) (lf 11476770955)) (node (lf 12550824099) (lf 8412553066105004310580) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 140754334122032) (lf 119311441748119) (lf 119311441748119)) (node (lf 17181769912) (lf 999902477677985812) (lf 17181769912) (lf 17181769912))) (node (node (lf 7896026202252887867526) (lf 15033491552) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104751533025091634) (lf 126458065109076) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 1153024868766679062) (lf 3260687) (lf 3260687))) (node (node (lf 88255274414891845003001860) (lf 1135026961791287386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 9298140915524447191126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 999876089399083020) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293509) (lf 8560172043696106668064) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597603) (lf 245765) (lf 1153043562209460272) (lf 1597603)) (node (lf 97318524510351) (lf 13690830892) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 1022407286104293408) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992464) (lf 792716001010696212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81604190059559036492267526) (lf 1144013270325116980) (lf 140751984590928) (lf 81604190059559036492267526)) (node (lf 101716973740197) (lf 8855401024664405458996) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 124807186874428) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224653501) (lf 17180524564) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12416458905) (lf 17046683655) (lf 12416458905) (lf 12416458905)) (node (lf 1423171021246464044) (lf 139652607492186) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510223393) (lf 5903633720499123699724) (lf 6510223393) (lf 6510223393)) (node (lf 3178785) (lf 140747555340310) (lf 3178785) (lf 3178785))) (node (node (lf 96218610196643) (lf 1080989263955099748) (lf 96218610196643) (lf 96218610196643)) (node (lf 15503909063) (lf 9298194966416557129828) (lf 15503909063) (lf 15503909063)) (node (lf 15638241449) (lf 999877188910219278) (lf 15638241449) (lf 15638241449)) (node (lf 3408215) (lf 792723699739787300) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 1089580) (lf 1153049060304551992) (lf 1368199)) (node (lf 8781505959233624260750) (lf 9297969756748374245422) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 1022408385884373028) (lf 14430134467) (lf 14430134467)) (node (lf 958547) (lf 891800691847462932) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 12482723845) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 8486466144289054965814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1022435875822960708) (lf 1794139) (lf 1794139)) (node (lf 1153061709118554302) (lf 8560009908611962896406) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636831121431) (lf 1135019265209892940) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 8043735291414593568844) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 7969714092754625363980) (lf 811075) (lf 811075)) (node (lf 3457325) (lf 7305658338692754096160) (lf 3457325) (lf 3457325))) (node (node (lf 3825541159) (lf 1144009971319816222) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 124803965648908) (lf 14564270277) (lf 14564270277)) (node (lf 1941675) (lf 6789122473134578204686) (lf 1941675) (lf 1941675)) (node (lf 3375461) (lf 891802891542118436) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1646727) (lf 131950455947308) (lf 1044938474622943292) (lf 1646727)) (node (lf 131953274978448) (lf 139649654702126) (lf 131953274978448) (lf 131953274978448)) (node (lf 119311307530437) (lf 1130507971215212582) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389566549) (lf 846773490995822612) (lf 8389566549) (lf 8389566549))) (node (node (lf 1466515) (lf 13691314252) (lf 1466515) (lf 1466515)) (node (lf 1515577) (lf 8412724206189379584058) (lf 1515577) (lf 1515577)) (node (lf 1567305452923551820) (lf 17181728848) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 3514795) (lf 792716003158392854) (lf 3514795) (lf 3514795))) (node (node (lf 15100813465) (lf 981902375571374166) (lf 15100813465) (lf 15100813465)) (node (lf 14161600707) (lf 8043744303011894837332) (lf 14161600707) (lf 14161600707)) (node (lf 1062977070778040516) (lf 8191147079233580695564) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3277113) (lf 8191183119025716002848) (lf 3277113) (lf 3277113))) (node (node (lf 15637815465) (lf 15435874334) (lf 15637815465) (lf 15637815465)) (node (lf 1679437) (lf 124804636262420) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 6936768483318561112078) (lf 8389501029) (lf 8389501029)) (node (lf 3285391) (lf 855775194034716710) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3473789) (lf 882802289357127728) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1135030259721961502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 1022420479572934678) (lf 14966907023) (lf 14966907023)) (node (lf 17114734831) (lf 1153030365788028942) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624270987) (lf 12080021511) (lf 8560181070686570725444) (lf 13624270987)) (node (lf 31339638579221) (lf 119858847760436) (lf 31339638579221) (lf 31339638579221)) (node (lf 122609976631495) (lf 1022424879901212728) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 104458973855764) (lf 2056315) (lf 2056315))) (node (node (lf 2214797335) (lf 15436128358) (lf 2214797335) (lf 2214797335)) (node (lf 12819341499) (lf 119861129461846) (lf 12819341499) (lf 12819341499)) (node (lf 17114587355) (lf 8190993956846249820172) (lf 17114587355) (lf 17114587355)) (node (lf 3227925) (lf 8560145016600784257046) (lf 3227925) (lf 3227925))) (node (node (lf 810740302977712260) (lf 1026943869403299936) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1630279) (lf 9371954913417183887446) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 1153043559793541132) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260743) (lf 999887084515360800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 116557292929054) (lf 1153024871048380472) (lf 303109)) (node (lf 131404458762415) (lf 15033172012) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 846764697520144416) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419363505) (lf 82468740972564) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96216999387275) (lf 12214919222) (lf 1153049062854688862) (lf 96216999387275)) (node (lf 103366442524850) (lf 102266795671606) (lf 103366442524850) (lf 103366442524850)) (node (lf 12691792317210304249880) (lf 1044938474623098940) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 139105000063164) (lf 140753058463764) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1794195) (lf 963882479503720524) (lf 1794195) (lf 1794195)) (node (lf 16980091061) (lf 138553498501216) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179297) (lf 6936651388628737638412) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 1153043560464629782) (lf 3326241) (lf 3326241))) (node (node (lf 100617059360931) (lf 1144040758250029158) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436416071) (lf 124803965157388) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 6051207674188580175886) (lf 909421) (lf 909421)) (node (lf 3211609) (lf 1153018272636338212) (lf 3211609) (lf 3211609)))) (node (node (node (lf 598023) (lf 116557158711340) (lf 8191210156016643063868) (lf 598023)) (node (lf 62125695672337) (lf 102266258800686) (lf 62125695672337) (lf 62125695672337)) (node (lf 8043744303020015894674) (lf 1130506871569350692) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974899) (lf 1044923081459761172) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 918836587625283642) (lf 10805715087) (lf 10805715087)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569931) (lf 140754334285892) (lf 14698569931) (lf 14698569931)) (node (lf 141304359002353) (lf 6936714444521079078934) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 52231030448159) (lf 963886877416013908) (lf 52231030448159) (lf 52231030448159)) (node (lf 140200551833775) (lf 9298113888429124780108) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 6493992581253686394892) (lf 1859779) (lf 1859779)) (node (lf 3211569) (lf 6936768493214165762080) (lf 3211569) (lf 3211569))) (node (node (lf 7046766629) (lf 1144013269854748702) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 140752723214348) (lf 6107537483) (lf 6107537483)) (node (lf 1958059) (lf 7969714093854136991758) (lf 1958059) (lf 1958059)) (node (lf 3506533) (lf 140748494864420) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1646725) (lf 139646432804871) (lf 1153040264479834172) (lf 1646725)) (node (lf 3557187603) (lf 9298140893534214635566) (lf 3557187603) (lf 3557187603)) (node (lf 14295908548) (lf 1022435873809694758) (lf 14295908548) (lf 14295908548)) (node (lf 7852433461) (lf 96762392346644) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840614172431630340) (lf 14228185172) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 117661435084876) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034719) (lf 1044959922616074328) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 1153018271696814102) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 8855401042256591503444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8560117989505461846028) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 846764696245076000) (lf 3391803) (lf 3391803))) (node (node (lf 3154485291) (lf 981896874993221662) (lf 3154485291) (lf 3154485291)) (node (lf 44535388872717) (lf 124806381305876) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8191147080333092323342) (lf 7315497005) (lf 7315497005)) (node (lf 3457393) (lf 7010591507102250238000) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204359) (lf 3408255) (lf 7969885249331675054128) (lf 1204359)) (node (lf 34637904994343) (lf 11677319212) (lf 34637904994343) (lf 34637904994343)) (node (lf 122059348295822) (lf 1022425977131155478) (lf 122059348295822) (lf 122059348295822)) (node (lf 1958119) (lf 140747018469390) (lf 1958119) (lf 1958119))) (node (node (lf 42334217707533) (lf 963869285229969460) (lf 1153043563551637572) (lf 42334217707533)) (node (lf 64325524332597) (lf 131953475846196) (lf 64325524332597) (lf 64325524332597)) (node (lf 999917878962176198) (lf 1130531062167699512) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007675) (lf 107757508788244) (lf 1007675) (lf 1007675))) (node (node (lf 3825410069) (lf 16107044871) (lf 3825410069) (lf 3825410069)) (node (lf 12819325107) (lf 131955757547606) (lf 12819325107) (lf 12819325107)) (node (lf 6510338137) (lf 738667307118788620) (lf 6510338137) (lf 6510338137)) (node (lf 3162391) (lf 8191237156723686408214) (lf 3162391) (lf 3162391))) (node (node (lf 1026919682362613892) (lf 1080987064931844192) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 12027736550504451858438) (lf 9298167939321234718810) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 132506789404901) (lf 738668406630416398) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490125) (lf 8560262115688654241824) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 123154228576286) (lf 882806687403638840) (lf 1613957)) (node (lf 105015105904783) (lf 16912449580) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 1022425977802244128) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314353) (lf 140747554865172) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1187857) (lf 981884783251111990) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 140750105829436) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902398014) (lf 6789122477532624715798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698373267) (lf 1008918475777507404) (lf 14698373267) (lf 14698373267)) (node (lf 34638576148511) (lf 139653278580836) (lf 34638576148511) (lf 34638576148511)) (node (lf 123709958062240) (lf 8191029985643268849676) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309861) (lf 6789140497428692369440) (lf 3309861) (lf 3309861))) (node (node (lf 6715398561535624495238) (lf 95660598984734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973286981) (lf 1022408384273760268) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 6936651389728249266190) (lf 909355) (lf 909355)) (node (lf 3342681) (lf 846766895268331556) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598033) (lf 123154362794028) (lf 8191237177614407335996) (lf 598033)) (node (lf 11216124826914660876304) (lf 116559910174766) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 46734814781461) (lf 124805576261668) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 882795691481792532) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 1008908580038639674) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (node (lf 8389402715) (lf 1044959921408114758) (lf 8389402715) (lf 8389402715)) (node (lf 17249050865) (lf 6494001593950499291158) (lf 17249050865) (lf 17249050865))) (node (node (lf 52231030431759) (lf 1026937272199315540) (lf 52231030431759) (lf 52231030431759)) (node (lf 139650796044462) (lf 8855419052257054507084) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280644) (lf 8560027917512914272268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 792721500716531744) (lf 3424565) (lf 3424565))) (node (node (lf 11342766245) (lf 1080966172666970142) (lf 11342766245) (lf 11342766245)) (node (lf 13758980291) (lf 1022408384407977998) (lf 13758980291) (lf 13758980291)) (node (lf 2056363) (lf 6493992582353198022670) (lf 2056363) (lf 2056363)) (node (lf 3457383) (lf 792724799251415078) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384601) (lf 11678048302) (lf 882809985938522174) (lf 1384601)) (node (lf 3959840787) (lf 9298194936729743179822) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 846773493613166640) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 140749299908628) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 14362402902) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 126457528238156) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 140752723886174) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 8560117995003019984918) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1144031962157006934) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8412724220483030745172) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 8191201122429109239820) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522875) (lf 855771895499833376) (lf 3522875) (lf 3522875))) (node (node (lf 12550791339) (lf 963886874261880862) (lf 12550791339) (lf 12550791339)) (node (lf 112713566560397) (lf 124807320944660) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484325) (lf 8191183109130111352846) (lf 16980484325) (lf 16980484325)) (node (lf 3424627) (lf 8560118009296671146032) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 8560136023695180660784) (lf 155655)) (node (lf 33538393350181) (lf 1008923970718318622) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756131049612) (lf 127558583386132) (lf 129756131049612) (lf 129756131049612)) (node (lf 7584211047) (lf 8191201123528620867598) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 1026916381612605486) (lf 140750239694910) (lf 1006739467)) (node (lf 12550856883) (lf 7822239241346715402292) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 1022439173015715888) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248755897) (lf 882808885621522452) (lf 17248755897) (lf 17248755897))) (node (node (lf 118209782145171) (lf 15033171973) (lf 118209782145171) (lf 118209782145171)) (node (lf 833265998702641304) (lf 119860995244116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321435) (lf 5534662810227242549260) (lf 15101321435) (lf 15101321435)) (node (lf 3162383) (lf 7969840199041750106134) (lf 3162383) (lf 3162383))) (node (node (lf 55528894341157) (lf 1035947769988956250) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1044962122311188646) (lf 1153029266142167052) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3195205) (lf 7305793446681575456800) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 98965106622469) (lf 140749300170800) (lf 1597579)) (node (lf 91277957943850287122169894) (lf 12080021548) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418185) (lf 1130525562327777302) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 720658405899026452) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 1026919680013271092) (lf 1153043563685855302) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 9298077846437966217268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777753) (lf 891816086956720188) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 118753162035220) (lf 2072701) (lf 2072701))) (node (node (lf 10805780631) (lf 16912539772) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 126458467762266) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689952801) (lf 76971182817292) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408159) (lf 972859988790345750) (lf 3408159) (lf 3408159))) (node (node (lf 88859811120682653817520134) (lf 1035953267681312868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430036163) (lf 9371981940512506298464) (lf 14430036163) (lf 14430036163)) (node (lf 15638257833) (lf 882783596853755918) (lf 15638257833) (lf 15638257833)) (node (lf 3342673) (lf 6936768495413189017636) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 139647037456414) (lf 140749837041720) (lf 581639)) (node (lf 8781442908838841073806) (lf 1080989262411497516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916739) (lf 1044959918857977888) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731804336) (lf 846764694902669332) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2214731789) (lf 1080963975053443126) (lf 2214731789) (lf 2214731789)) (node (lf 93696104730989123407855654) (lf 139650191573046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 140754334236734) (lf 15101272265) (lf 15101272265)) (node (lf 141304358756543) (lf 720658409120333846) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894349) (lf 1080976069681348684) (lf 12684894349) (lf 12684894349)) (node (lf 34638307647519) (lf 139654083887216) (lf 34638307647519) (lf 34638307647519)) (node (lf 1859683) (lf 6789122472035066576908) (lf 1859683) (lf 1859683)) (node (lf 3326247) (lf 6494001599448057430048) (lf 3326247) (lf 3326247))) (node (node (lf 1384489) (lf 981880382318559262) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 1022421578413490188) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 1153003977508569102) (lf 1941731) (lf 1941731)) (node (lf 3318163) (lf 882795692287361060) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 126450682658823) (lf 1153030368875036732) (lf 1187975)) (node (lf 1080961229026295952) (lf 126455514972206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 7852433429) (lf 846767996055027750) (lf 7852433429) (lf 7852433429)) (node (lf 1728691) (lf 91264834125844) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 13690830853) (lf 1237139) (lf 1237139)) (node (lf 828762948696850582) (lf 7896161328929044070458) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8389402709) (lf 138003608223824) (lf 8389402709) (lf 8389402709)) (node (lf 3162371) (lf 7010555464011580047382) (lf 3162371) (lf 3162371))) (node (node (lf 10625756950164884619280) (lf 1135023663390621780) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 9298167931624653324364) (lf 13624713411) (lf 13624713411)) (node (lf 130307766132901) (lf 7305703363693911605260) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178809) (lf 6936804522011184791584) (lf 3178809) (lf 3178809))) (node (node (lf 12416524453) (lf 14630469662) (lf 12416524453) (lf 12416524453)) (node (lf 1663115) (lf 1044959917650018318) (lf 1663115) (lf 1663115)) (node (lf 8389533805) (lf 1153011674090078222) (lf 8389533805) (lf 8389533805)) (node (lf 3342697) (lf 1153022670817132582) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548875) (lf 3391869) (lf 7969849220534656024624) (lf 548875)) (node (lf 90671650296583557193433100) (lf 1135026961187029022) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13624729743) (lf 1022405086409916438) (lf 13624729743) (lf 13624729743)) (node (lf 7449927727) (lf 8191210130727875624974) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 1144009971790233646) (lf 1153043563148984382) (lf 13624254603)) (node (lf 12550824083) (lf 112162266251316) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881991) (lf 846777891659677752) (lf 122610110881991) (lf 122610110881991)) (node (lf 17181638840) (lf 1044938474622779412) (lf 17181638840) (lf 17181638840))) (node (node (lf 963870386017198214) (lf 15301640197) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104751533025091626) (lf 131955623329876) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 17114603743) (lf 6936615359831718608908) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 7231979443291280621590) (lf 3326223) (lf 3326223))) (node (node (lf 99517145063587) (lf 1135026961925505114) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412670170696942895236) (lf 9371927891819419615318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243881) (lf 1044912086343876620) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 891800692518862880) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 1089566) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 14227767340) (lf 105015240155303) (lf 105015240155303)) (node (lf 62128917192777) (lf 1022408385615937568) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992432) (lf 828744798566531092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961376916589078724614) (lf 1144013270459334708) (lf 140752387293264) (lf 9961376916589078724614)) (node (lf 103915996995749) (lf 8486511179185817124916) (lf 103915996995749) (lf 103915996995749)) (node (lf 103971162662587912732344344) (lf 972880880249536572) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140754468946156) (lf 1044953867785797652) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14563942553) (lf 17046757502) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 125359358771296) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 6051207673089068548108) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 8560262110191096102934) (lf 3211553) (lf 3211553))) (node (node (lf 100616656707747) (lf 1135032459483644004) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486466154191170060422) (lf 124805576613924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 1044913185855012878) (lf 16175145161) (lf 16175145161)) (node (lf 3424599) (lf 7969786163542802956324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 1105964) (lf 7231979464182001549372) (lf 1630343)) (node (lf 1450033) (lf 9371756733043346669614) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1022418281489170468) (lf 14430134419) (lf 14430134419)) (node (lf 958515) (lf 87966299193364) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 12483338298) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 8412724203990356328502) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844703002698) (lf 1022439174357893188) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1153061709118423230) (lf 1153009475603660822) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 52229017165847) (lf 1135019265344110668) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911309487) (lf 8265096220299510841420) (lf 105015911309487) (lf 105015911309487)) (node (lf 811043) (lf 8191075021639542636556) (lf 811043) (lf 811043)) (node (lf 3522861) (lf 747685504442744864) (lf 3522861) (lf 3522861))) (node (node (lf 7046766631) (lf 819754091852234782) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1022435872064864268) (lf 15638012101) (lf 15638012101)) (node (lf 1958115) (lf 6936696425724523053070) (lf 1958115) (lf 1958115)) (node (lf 3391845) (lf 7969885242734605287460) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1187973) (lf 138547391594540) (lf 140750105477180) (lf 1187973)) (node (lf 1466419) (lf 8043744282121173909550) (lf 1466419) (lf 1466419)) (node (lf 118761551708356) (lf 1022424878693253158) (lf 118761551708356) (lf 118761551708356)) (node (lf 8389566517) (lf 855780690384781332) (lf 8389566517) (lf 8389566517))) (node (node (lf 1728659) (lf 14227767301) (lf 1728659) (lf 1728659)) (node (lf 31339772813353) (lf 9372026955618059157562) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 17181925456) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7969786155846221561878) (lf 3383707) (lf 3383707))) (node (node (lf 15100813457) (lf 1008923973201428566) (lf 15100813457) (lf 15100813457)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 8560081960708442816524) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3309881) (lf 8560118000500578123808) (lf 3309881) (lf 3309881))) (node (node (lf 15637881001) (lf 16107044894) (lf 15637881001) (lf 15637881001)) (node (lf 42336231399437) (lf 124805307432980) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693645) (lf 7010555459613533536270) (lf 7315693645) (lf 7315693645)) (node (lf 3375473) (lf 1153025969352065062) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 8560172052492199690288) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 1144037459110920222) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 855766399216762902) (lf 16040648847) (lf 16040648847)) (node (lf 1974511) (lf 972855590743834638) (lf 1974511) (lf 1974511))) (node (node (lf 1400971) (lf 12080701492) (lf 999906875724660804) (lf 1400971)) (node (lf 33538661834789) (lf 123157382692916) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631447) (lf 1022425979412856888) (lf 122609976631447) (lf 122609976631447)) (node (lf 1024123) (lf 972881979022753812) (lf 1024123) (lf 1024123))) (node (node (lf 3825410071) (lf 15436144742) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648939) (lf 123159664394326) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114587351) (lf 1152999579327774732) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 1153025968278323222) (lf 3277077) (lf 3277077))) (node (node (lf 1026913085091496068) (lf 1035951068523839584) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12027664485213765386246) (lf 9372081014206750490710) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282128667113555558440) (lf 1153049057351761932) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293511) (lf 1044923081460154400) (lf 3293511) (lf 3293511)))) (node (node (node (lf 565253) (lf 117656670355486) (lf 855785089639366712) (lf 565253)) (node (lf 131403519221903) (lf 15301640236) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078722576) (lf 1022420480244023328) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347177) (lf 972859988789870612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 918834388467810358) (lf 11745239183) (lf 11745239183)) (node (lf 101167217918116) (lf 112162400469046) (lf 101167217918116) (lf 101167217918116)) (node (lf 123709622509781) (lf 1044959920737026108) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 6051252714582900473878) (lf 2089087) (lf 2089087))) (node (node (lf 1532043) (lf 981896877879017548) (lf 1532043) (lf 1532043)) (node (lf 138551150198964) (lf 139653010145376) (lf 138551150198964) (lf 138551150198964)) (node (lf 141302345490593) (lf 7010438364923710062604) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195173) (lf 1153049058022850582) (lf 3195173) (lf 3195173))) (node (node (lf 127005338427555) (lf 1135039056553410672) (lf 127005338427555) (lf 127005338427555)) (node (lf 5973286983) (lf 1022399588180606988) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 6124994650483552600078) (lf 892971) (lf 892971)) (node (lf 3227993) (lf 828752496758816804) (lf 3227993) (lf 3227993)))) (node (node (node (lf 139269) (lf 116557292929068) (lf 8560145037491505184828) (lf 139269)) (node (lf 11215841098488869093392) (lf 9297996778346138517550) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1022421580024102948) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 140748226035732) (lf 811059) (lf 811059))) (node (node (lf 11879456911) (lf 954865384644313146) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091735) (lf 117660227125306) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868874) (lf 124807857963078) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304359002337) (lf 738672807629848598) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 34636696838159) (lf 963886877550231636) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015844192430) (lf 9371900864724097204300) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859747) (lf 7010501415318493364236) (lf 1859747) (lf 1859747)) (node (lf 3260721) (lf 7010555469509138186272) (lf 3260721) (lf 3260721))) (node (node (lf 3825606697) (lf 12214255646) (lf 3825606697) (lf 3825606697)) (node (lf 6107521091) (lf 140754333827084) (lf 6107521091) (lf 6107521091)) (node (lf 1859787) (lf 8191075022739054264334) (lf 1859787) (lf 1859787)) (node (lf 3539301) (lf 1153043561404153892) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253521) (lf 810743599498428462) (lf 8560289152679581302844) (lf 1253521)) (node (lf 3959873587) (lf 9371927869829187059758) (lf 3959873587) (lf 3959873587)) (node (lf 14497259716) (lf 1044959919260631078) (lf 14497259716) (lf 14497259716)) (node (lf 8523800679) (lf 972874282441244692) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 14362001413) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405154423445192728) (lf 119860458373196) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 69825498701911) (lf 140752723837016) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 7010591492808599076886) (lf 3260681) (lf 3260681))) (node (node (lf 11208532131) (lf 1035945570965700694) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 9298122900026426048596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127239) (lf 7010609501709550452748) (lf 65427989127239) (lf 65427989127239)) (node (lf 3440955) (lf 7969840204539308245024) (lf 3440955) (lf 3440955))) (node (node (lf 3959791659) (lf 1008918473160097822) (lf 3959791659) (lf 3959791659)) (node (lf 5436448781) (lf 124806918242324) (lf 5436448781) (lf 5436448781)) (node (lf 16175177957) (lf 8560081961807954444302) (lf 16175177957) (lf 16175177957)) (node (lf 3482023) (lf 7231952435987167510576) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335431) (lf 3441023) (lf 1153030368069730352) (lf 1335431)) (node (lf 26941189316623) (lf 981880382318559276) (lf 26941189316623) (lf 26941189316623)) (node (lf 130855441318030) (lf 124804636737558) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 981883683739484212) (lf 972886377069412422) (lf 9887652990688889487364)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 999917878962176150) (lf 140754334187576) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2072827) (lf 1044942872669356052) (lf 2072827) (lf 2072827))) (node (node (lf 5972893717) (lf 16107233392) (lf 5972893717) (lf 5972893717)) (node (lf 12819325099) (lf 138552827412566) (lf 12819325099) (lf 12819325099)) (node (lf 6510338129) (lf 747674506507747340) (lf 6510338129) (lf 6510338129)) (node (lf 3211543) (lf 8560172038198548529174) (lf 3211543) (lf 3211543))) (node (node (lf 1368103) (lf 1135030260460388448) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 9371954915616207143002) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257893) (lf 747675606019375118) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 1153040262600785952) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 123154362794014) (lf 8560172056890246201400) (lf 1105927)) (node (lf 105015105872015) (lf 17046683692) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107603027) (lf 124805307826208) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837160) (lf 738678302235164692) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973581) (lf 1008906381015384118) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930791) (lf 123157516910646) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 140754334220348) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544365527102) (lf 6936696430122569564182) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119859250872458) (lf 1026932874152804428) (lf 119859250872458) (lf 119859250872458)) (node (lf 69823216705591) (lf 131956831289446) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564909216) (lf 8559964867118130970636) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162407) (lf 6936714450018637217824) (lf 3162407) (lf 3162407))) (node (node (lf 8486285992611741450374) (lf 360478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028805) (lf 1022413881831981068) (lf 7047028805) (lf 7047028805)) (node (lf 811051) (lf 7010438366023221690382) (lf 811051) (lf 811051)) (node (lf 3391835) (lf 8191201135623248773156) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 125353251864620) (lf 8560172059089269456956) (lf 335897)) (node (lf 132503030849705) (lf 117659421818926) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385285) (lf 1022435873675477028) (lf 5973385285) (lf 5973385285)) (node (lf 2056403) (lf 90165322481684) (lf 2056403) (lf 2056403))) (node (node (lf 792721505079378060) (lf 1008908580172857402) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603021) (lf 140752723689542) (lf 6107603021) (lf 6107603021)) (node (lf 17249050849) (lf 747680006884605974) (lf 17249050849) (lf 17249050849))) (node (node (lf 10551960982613844549654) (lf 1035944471454072916) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 139650796011694) (lf 9298140910026889052236) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280612) (lf 1153011673955860492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 7969786161343779700768) (lf 3473717) (lf 3473717))) (node (node (lf 11879653543) (lf 1135009369000722462) (lf 11879653543) (lf 11879653543)) (node (lf 14698520779) (lf 846754801915494414) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 6789140487533087719438) (lf 1663147) (lf 1663147)) (node (lf 3178857) (lf 8560081975002093977638) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1646745) (lf 918829990555516974) (lf 7969876249829001691198) (lf 1646745)) (node (lf 12282405043) (lf 9298239972726016966702) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1022420481317765168) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 846777889042399252) (lf 7986798647) (lf 7986798647))) (node (node (lf 47832447049751) (lf 14630469637) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 131955086458956) (lf 12416639145) (lf 12416639145)) (node (lf 52232909938719) (lf 140754334498910) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244301) (lf 1153022669743390742) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 1008926172224684122) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 8486511196778003169364) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563297027211302) (lf 8560136003903971360780) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309885) (lf 7969849211738563002400) (lf 3309885) (lf 3309885))) (node (node (lf 11745452171) (lf 981901273039798302) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 124807723646996) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 8560117990604973473806) (lf 15906676941) (lf 15906676941)) (node (lf 3473779) (lf 1153022671488221232) (lf 3473779) (lf 3473779)))))))
set_option maxRecDepth 524288 in
private def p34949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f2636c6770c1a1284636849ea37b19dc3068421083e31b627783950d821f6c2bd4c558b621a3c2ed85d118aa09848de90fb0466107a62ac5b10b461a3c8ec86a518aa0bf4571892723a62d04562834318d931562ac86a5033a2b8c3528337147a2a7c192818718a947663508b48a3a346fc2d88b510ab22d6c2ed862723a2146c26484c123b2476e2ed85d1236d476604180bd01b6035c203839319de2f5c5f58cd500620fdc04383bb087202848ebc7a123ab202c37e51d1966a17442ed91b723a1474e041826114d547465ad91bf0b62470c677852d1895470e09791c181ba020a8dbc0491733013c20f4b518ba22d445bec5a90c7d2d6e2e885af0c7d2d465a88b3b0d4a32fc56e8329146d2d468e1868f16a22d6c0978c4a96b72d448e1868d0b5e16c48db8c4b0bb6174432291c101ba2d6a5a8d1c30d1a16bc2d891b7167617445be8645238247445cc91c10bb617445a88b5b810643ec024841e96a3036c5eb8cef0d46176c20383f716b613845a84b998d1e1a342d885af0b46130425c89951732020a8e8c52d19dd2e6633085db0ba21a9403380d7083e0cdc1d782b7005a065a5bed1c30d1e46dc59d84c9098a1a8c677852d173213845be4983930a260c0414c6d83421a843528359038631b237bc6f701e61fb438b51cf876e473625a913780ca44dc3dc51c3a37e1a2467c91b70cbe470c0a38c4b0a8a3034238852b08c22df28e1d1b719de176c5eb84072385472e0328439238b471437a51c98782048c29784b50872471e3db91c5900a1e8a8e1c3f715f5470667785db007a00e42028cd517ae0fd449f51bf8ba218fa8dec5dd0ba2441c041804904991ce64028738a36f1a948db8336a377067c17351b98262020a8dbc65d0b521a34158856ea36b07dc194830ea367186412451b1822e049424246b58d3e1ad23e1c30f0f86133a8d7c2eb05c6039c094810aa35b07440c451ab8d46188436851638d42188c8b147c38efa1e0c3e151a98d42186c36651a78d3a0cfc3e442cd8d020b32357c69f0d5d469606e81708f5f201c3d751a3888a135a8d0c7830ef91f763fb87dca2871a7419f9142a33f1a7413b833d061520661d685828d7720643b986990d761954185519da1be20328cdc62f049e09128ccc20d1ac5465e33b860d0d710b3607f82cca32b0df4017519387b610028c8c3cf0105463e35286b2a31b1ccc8c5d13700c94626398876b900a1daa3b7c7c70edd461e2208484a30b17ec31f47eb8c121ae22e1c7eb0b85460e30a86caa2db0f948b6480f8c320912375c6eb101d1bbe377880d0d5546060fe85e0a2ff45642f0517d871210028b5d16b0f5d45ee33384708d7f1a6435f5179875a42e23e4c67b0d791bb637687c8a273019489c82f8a2ef039c08851758c1219ec35c5173895212128b8c447089200ba134c1ed04c50996134807904c945be30886990cf60d2435d516d8c2e17828b5c807103d45a61f383e3005d459e34c86770c1a1aea2bfc54b0afd45962a9861d075a16228b1c3530d9945861aa86cca2bf078c0ee856ea2bb154c2ab81be8fd31bbc3f485c28f831bb43e0515b90221efa8acc3e107ba00ba86ed0dd0f7d455e04c836f01de00ba3edc7db103d45562aa8557005d1e6e3fb879aa2a742ec3f751518c12453e34c86baa29b17fc2f0514b8aa217f42b7514983fa09228a3d14110311f6e40387daa28b036c135514384ee0c2a35cc6990d71450640d880c8ea71fdc3a9513f837a187c0e0513d809a06f430f90f0a2770bdc03291398eda44de3f686f6a26b0a2c33480eb05c944ce01d81dd02ee0662898c04d03be08bc0de512f8e26202c397512d818e0592895c281064144a613f82e4a24f199c24e5125891219a2891d1231ea6076c7b1512383ae07647b7512181de11b42688454a23f447c7ce83c31f25447e1e283c11f2d43f62c083cb21f944760bb8196a2370ca43ba51198aa215541c65115a22a3e341dd8f96a22f17fc2fd85b2a22b0f0c1df8f88881b103488983af06ca1002889c3c70801444609883d1220d443e30e910d87b61782000c00f000211941bb4f399e723d440e48f449e73073c0ea8f38a217072c0ec8f50a1fb013487e510983b2075479d5107809a0784041510586ae188c1ad510383ae0bca723c1451c8d44061ef85e0a1ff202c3aa50fd838200b41d74495892a19a287dc04f0796020a7d1cfa30c563e6287cc2b9060d43de0a182b8a1eb051c15c473790161cda00cc04d003143c60ee90f0a1e704b40b850f1809a05dc0e050ef9f2e1a147cc50ed81b203746b0401983820064041479190121e42875c6990cf60d2c36050e98ffa201c3bb50e7888a433635185072199439603b84caa1c710f42548482a1c3189421250df90361dca86ec6eb1039436e8278d7707ea414286cc699068618440fc86bf218e0c3a85fc5490ce617c485f50d785020ae286ac5510ad9434e127821482bf03fc0af50d186fe00ba867c6a308961444866c3e509ad432e2a883890ae5432633785f306561aaa861c3df081142f634c90c88eeb1a6486186ef101a42f43ba86eb103a432635e86bf0c9616d435550bd861a193c85e50c7903a43164088774a1871a643b98819061a195435e50c184e60c2a85fc1870ac542f618785b70d5542ee40d8818a173154c30f81bb0b1142de03b807d04d9) (ReplayFast.packedGroup 6 0x3ce01980f28733011c1cc439b808e0e6a1cbc047072d0e7e023839e873b011c1ce46bd8d321af22bec54b0af91f3e40887ce8df3206c37c47d990361f623c5c7ed0f151cee3f6873a8e031fb438047cb8fda1f8a3abc7ed0ead1c363f6870c8f4b1fb43d247958fda1e523c9c8050fc11e2640287888e8720143a14721900a1c8238ac8050e291e0e40287928ec31e0c3b0474f8f061d3a395c7830e551ec63e587b08f3b1f2c3ce47298f961ca22e1c7f70b851f463fb87f48ebb201c3ae47ab900e1eaa3e2c8070fa11e063c087c48f1f1e043c747e58f021f9a3dec7810f791e9e3c087a68f331e043cc47c78f8e1f923bfc7c70efd1d663e387588e8b1f1c3a2473d8f8e1cf2009c80b00251e1e40587868dcf2024373473f90121cfa32dc8030cb51efe400865a8df71ffc32d46f98ff2196a032c6fb00c91bce37c80648de31bcc03246e98de20192009c6e900251df63be8783104a1b0232cc501068a0c3432c8699061e170432a85bd0d82207440887bf099d0c2e34e830a86271a74189430d8d3a0c32188c69d06211b0634c86c0899f1a6c267455f8a92157a2b0c5490ac1158e2a48562a3cf012c8f351fd8d4247f28fdc55323f5485e2fd92168d2b1a7c34a51838d42460a8d5c515235544f60ee913ca27f013489f515f8aa2457a8bbc04b22ed44ae352912aa23b077488e50fd83c643f20dec04d037906fe02681be838301340e041c5809a07121d7c04f075d1b3e35086ce8d9b1a8436646cb8d421b2a368c6a10da1070e02681c2832f00ec0cb44d78d46135a8d1c6a323451ace34f86b28307155c0c143718aaa0dc22c4c5530b11042e025810a821b012c086411180960442087c04b021d02ee02480ba815300e40544109809604222b7c5510add15c62a885708b0f154c2c345858aa616122c1c5530b05065601d8194833b00ec0ce4199807606620cdc03b03350e3601e838c871700f41c54391807a0e421c7c03d071d0e4e01e839286431a9419050c98d2e43222b9c5510ae51ac634f86b0a47b00ec91e456d8bee15b28aec04d22b9446601e9118a4e7082c1038d5ea4e30d3428192528dcf1b9c009526f819a03447b5526d876a2d6a049c0bb0126025604a85e0a4d72d145358251147949a61d7855506da19a2933c5d9040608043349265889a113c01751ef823e00dc8f752638292022c05452618c1a15f292fc049009a091a90dc5530376486a92ec5510ade1a340f39248a4b716a434552598be2061c1085257a4ae13ec2798a0ea4af2e742808a149033185c2a985a31031495602784a2a4a7183c33b86c0975b15242a58baca4a3384410f8feea4830c04920524f89721a3a926c54523e7131c8f9524b825604a434752498d161a340988306a48f185c922c3db0841490e2228668a4830bfc041523f8b620bfc346523d80d6007c0cc523b80960134175523989861a2a377c6970ddd48de85d87cca46b152c307867f246948ce2f6866b03f20d0c9195235834215f2919c6110d771a5c35d5231823a44ea917c03d244948b62a487cd0eb6157c152858b05da1a32915c66b0bda1aae34b86aaa453154c90d474d8fee1d32913cfc31d220a7c81a5225898211da911c039007a102a910c4eb11e1487e197921d8076435a860c1f92181486e2d191faa43345040cf824f044d485e30b8644a283168c30986408d771aac8a086baa42b415c2ad904e8ee713f435c46ef8dde1dca909c40911d147be23191eea423122c334520f852219a23e9c2a50ebf1f4c3fb875e8e9708443e888070e9548362ea86448ffb201c21d87fca4170f048f650e9a1d2196a904c03b240f09fc903475190361d42903c2fd056d48160c38c52a407072463b51eda3da0192900c06523da028a8ffc06f00e6098a8fec6150d9947ee3098584931b26348fcc44508e9476e25d868a8adb15442d4856c97af1fdc3e946958d2a00e401e85db080a00e401e8bd711d13356260847297af33bc66a83f517ad1c1e02088090e0e02ba8e2c6a10d4a08cc1ae51bf93b633e61a58ab4985718342bd46f5900a1bd40324b5f8f4e059c3c0873496b710dc5a8d1c500c91ede4e2834313b51a565ad91bf0b6217443228b5116be476c2d1858b0d2a198431387b70d1230ac670c66b0bda152415b82b5030a0c8c2af86ab18971f44403881298571a9419b91f1197d1ede67791f51896033c3478cf90782048c29784370f4620143db84b5096611e461583af06ca117c66a4c2b8bb61744670847f185604a404180d7083d47de11781bea3eb470c8e0868e8e3b202438e51f38992020a8e0c12d23811fee40887fb0cb547c68f88a2b064e289a8f8c32906562a2a37bc6f700c947be8f780f321ff1ed4389c80b0e251bf62708b9e84bb1bf487f825ca3df0ef425a51eda3aa1bca8f5c7b7100a47a6398816a969f13745a74c5589c6137449e4b5996f213ac5ac4b4f89c613845a74b8381c6040a5b3c4e116112d7e2e88c550c892d565af8b5516ce137c5c14b5589b2136c5aa4b5f973a2d7c2728b7aa3cf04ac08451e5a3ba2d223b2c8070ec9478e33991e1900e1ff63fe865aa3bf20143db51d98e5a474e4048706a3a31edc402873098ab46fc2d185b10b162d445ad91d10d1e476462a807706021a948ee826323a62d028eecae3067e2b128e9ccc70466152434a85db0ba2)) (q (ReplayFast.packedGroup 6 0xf047be535f8e3e4d7638980f2a6b7002c0505359858605d40d3535786ca46b42cf838ea69f021c9a75355966e2c0c2748b48a65f03c49978102a6a7021c058534f815e4d3c38453518d063e129a7d1d50141195e33282e68ca3194432b9347a29e4d16863830aa67f0ad415c933b83ce065a8fdc0dd21e5464601e919096b70f0429780cf16b547168f88a9f222728f41928ae29cbb022405440578c2e17ec02b934698eb02dc1ae4be78896127a5f2d0690a4e3dda32acc4b0ab9125632a830a80af185c1ed8057084207ac99e405780ae17ec30b86850c86471430b85fb0d0a190c363805707b64cec20f804f0dc62f9c24a86a5268a0d741d1826124820d6a24ac04f03d60f6c2f0822b17ca0d7c167849524d12f9e0f5922917ce08bc0de835902fa1a942f04be785aa47ea5f2c07b04c52f7606180c11eb91e4e06780c51b9510360198037006a397202bc685222617ec30b86270c860f6c20383db0aa6070c9a7933f084210345f281eb0aa2155c1f680db032e2f7402290f300ae2f9c6238ce918c2031409183c1006a4d4a02bc045078a073c2cc87930f8e1e8c02b8c3f18ba2f8c091803501821bca02bc43500b2015c63a4bdd989a31cc63b8bdd03aa0f049a8535383922d4263acb51018a033c5ed4be587da338c63a8cf5039e0f0c5f29351818a10d43d187930b314cfe32e855307b6105406b8233267e02ec8d6808908094d3e1ed841f269b035c9a5c2332521444e2fd83db0c2e444c20f86850c86035c11980bb0112101a9a4ccd918ea15e467a53478d0a190a8e2c0d70466471404953458d46471428c84208b371bcc3e3859aa68717cc33686aa8fff19dc8b387db0ffd46b61e391aca67f07ac02783db26760e8c0418129093e199c331933e881b142c206534182ea062299fc495267a1082889c6d90d0a444c18086170bf6190c0f5804f07b64cec99f83a30106036c203533f8c2e17ec32181eb0aea0f6c99e840d08414cf611980d704c5444e30b85fb0c860f6c889835f04560d6c1ed86a50bc215542a88663232611c41c7533b807a00e420241c385aa08bc0e1530d8d4a4c3299cc1c1048d4cde093810ea66b1874999c1b90b114cc6078932f8e261c7a996c61d0bc14cae30886c0a5bf09c496f5329853e351a993c28705c94c960fe92eca64707548c552ef8bde4bba990c7010e2d4c7e03b826aa63b0db422a531ba4ce0c8298cc1bb05d54c5e073810aa62b0bf497d531381fe0b22988c3510d994c3e1a28ae0a61b0a1c334530b8c3a0eb42c15309830e19cc2af530786961f22982c5c106254c0e1a686bca6030d3497e52ff864e200a97ec6110d7d4bee13f82b4900b188c40252f985fa1a3a97bc27f05fa0aca97ac1870549291e2f685f3148d4bce260868aa5e3188c1a986d0a5df0dd42b152ed865e44aa975c28124ce44aa166c3190cd106860d082cca5d31dac17c52e787b64ace30e92b2a5cb022401752e38c1a4b7c40f90eaa5c31f6c91a52df8a9619fc8f052dd867a2bba96dc58b0b094b660fb8329233d46368c68164a5af1ec424252d581fe1a048b9c43d22e5461e07f8681230d4b4e13b830ca5a304ac08752cf8ec2196a0e1c1e103854b362c5856ea59701ec1c652c9888611c2963c37d08dd4b1614082b4a5871c4c37852c18bfe0e3a95fc1f7064a0c4295ec6250bc14aee140866896a32d4421a52b98402080c8b852b7825a020a95ac3df09ad4ace1d6841aa5630da41c552af8c361b2a956c23b0bc145ae8b58484a54f167c2c185870b8a187c8af92a703794aae8a386aaa55305ec0ca52a782ee15ba8cac283232a11d23dfc6ab233a0c323d8c7b10f7d4a9632b8312a54705bc2a252a1888611ba94fc1e3037948061d19200a53b0ddc3c78064a53717f435752998126107a94bc5ff070a435294ac7fb10394a4e2fe90d4a523024405d528f81ce04a4084528d83de16ca945c1eb060d4a26379874503454a1e124824b03f60702942c1cf0de94a0e0fe83208efb0d143be8658a1173e74797814d21154a06139830ca4ff16cc345527d8de61d6412d51c18bde4702009c0130e1149ee082871d0dd149e61ed917d8bfe45f293bc3db083549d631186caa4e317fc1c490d4a4db0f9426b52618c021aba929c6210a1e1b2a921cddb029a371a91dc1ed0b6548b60738108a403128c24e844f021147de28291c98896135a8e0c3750ab946f60fc8312a36b188436551af8f5e120a20ec5d3083946b61b283aea2c3048489d51218ce648b2636c69918d9430634c91bc9c8f011c9364ce180624802615c69719c11f0e34e87c2812701240494b83a47646ba40dc0cf23911036027840c90231a64938480b8a964982404c69924a5201e3519242900b1a848b048038d3a4302400c04317051ffe2a58c2a8ff301348fb47f783d647023fac69d23691fb601a91ac8f931a643e447e78282391a3f1c48922411f8606d826c861f1a74187455d8a921572078c03301e115ee2a5857a831700d40c5418d806a06320c4c03503110dde01b837686f300dc1bc409f8062027a050c0310141028e01880a2820b010c08241038086040a080c043020103d601980f4815b010405640b1808202c2057c041015d02ce02080b2834b01140d241a7808a069a0d1c045034506ae02281aa81f300cc07c41a9808a06a207bc03301ed) (q (ReplayFast.packedGroup 6 0x5c2a68c0bf07f24d3aa2fc11326be517aa67c0bf269d53360f083068c8316a42fb8640a9974eec08554c981e6531e389872f02c9531636c91fca9871cbc0b554c181c651eaa5fc3f306ed52f61678668a97707a487d48478e0e1cb2422c847108a020aa5cc00f01414e1e0239386a96f0a0489254b5802e007404154b382f60a42a58c0150036020aa57c2ad0cd152b61da8432a6cf47549b354ab87f2028239cc3670719062e031820926ca062c39c873b0dfe1c5c04f800b01e552a60a79448a94f46b4a52c61d0b09023e046808f0bc1528e2489492a94300cc0b5872f0e621c4c37a800701e5527e2b4838ca93b054c057549b819e03146e65371879e4dc2a4cc1dd28391bde01986f6a92f00cc08f83c10ded52561b185790731524e0959316a92300e406c8082a91f1884368548d8c4a518a5acc51725e12d5628b91b4969f0da41c84b4d969e2d545ac84e709d22d325a7cb4f16a908de20784170bc1086611682370bc1083e10785b704314746295846102ce4744257548ba6f21bcaa44c045077215e43798745034d521e01a811900860f14991548581e643fc2575483892e03ac085548181ce479a872c07b21c951fe0e48175031951f622184b908e5000e3ca918b00060e5aa3dc167225e03caa3ccb2f0b1a2cc2a3bc09122a951d617e944ca8e7012c0268656a37f46fc5728ac7067a27ca8dfd1bf067e0d144eb547195b60cfc55f546f868a274a627cc53189e32441518bf6a8db03045f1546b8c5630faa34c29b023a03c2a33c11328bf038c080545ba8b633441dd8ce8a407517c9018c60a6830a8c9a0546581a6518e04480baa8c30b0c5434c5398a62fec14c8bf098a70a6c14f8c52a8bf07540e78c4ca8bb00dc01a8c58a8b70f0c1df8ccaa8ab51543785459818e033c5e654578dea1bc437f93678e264d9aa2ac71301f1514e019803717fd31966328c89039631da632c1d9039e3192a1fc3c9287d51463918102a89f2a4454c8375151d51362a885572865512e2ad8c3aa89304540815447808e010c60e543ba88a50ec62154458a5a14ac67154438aa2155c0f4819899ef334c2318cf6a233498488c54418f8e1bcaa1fc5530aaa123c1d7543d99ee33b42978c48a87714a461f54398aa2154c036806b0b6550de627855b192905a637a8168a86b1cfc374543383ce0662678c6730ab60a9266dccdb19e211fc61254318aa2154ca17c07f00fa16caa16c139026a00baa0fc043283e371a89bd137095d50ae14f8db0a8530d941c754278f161ee2a0fc0451bd2011c70a8beb17d2507c095849307924ef402582df05b21a342c09268a84b0f942105423893219a2a0fc0451bd2011c70a8beb17d2507c24c866905be05fca1181c103c61a2aa11c047075a3852a0fc0451bd2011c70a941f284505a63988168a84701146f480471c2a509487e942302521a4aa12c2d90d1d508e08690fd00521a4ca10c1e10381507e2c0868aa83b05dc0ca541b851a080419054198b124a7c2c154178ae607a486a4d7d9afa3efc1049004a82b036c202541381aa4a42a08c3510da1503e33d914ea81b079c0ce540b8c26168c31f540986621ac2a03c4430cd1192695586b88c8f19242e28646a80b049c085540384e21a0437c54018da649829ffc129021d1276225849ca7fb0eb424e47738cf21dca8f4c6f523d1443e2a9910ea7f742ec8cb53f9a34220948a753f787ca106a9fac50525694fc60ec80c9013e4fc412c53f38192095c04f93f1a3aa1d529f7d14f0b7a0c2a9f6c28706414fae3e2855ea7d3143c95745098a121b2a9f3c1e903394f96223868b079e0e329f1c59f0d214f86327864b0c9a1d943d782c9090a4f7e17684a70d1d4f7635093db84fe19a29ecc6090bd210a431653d783ee0c2a9eac4f3232d4f4e2c5824f0c5d4f461c4856ca79f05dc0de53cd87be0fa41c6415f8696057a9e5c38908e91f3e3e787f0a7930a1415a53c7888a11c29e2c58d0ab944a617e9128a78719bc19386aaa5d71a9497553c1a77604ac08591e7091a0b7616e8668a77f443c1d753bd821a4eee07580e90cd11c3e3cc870ea77307ec0db93b78c3e09129dad39d0dd14ece095849302154ec62c485b28817102c2e5840296bf033c5af8432a75f0a0c1448306a75b03c49d5c2f30ede1c629d4c3b306c603cc9c58376a74f15e40d253a5804a02a29d1c0cf0f4610ca9d0c0c70062046c07c87170e02462c00280a0a73f15e40d2839d0f321d1a886c38f071617fc886539d8e7e068c10d80baa73700c406586e8a733031c018804301c61bda9cbc5cd0bbe101a9cac12d01aa4642211c06300be016c8f584ae883b10742114f25808e010c79247598de61d6412c531f80fa4c7a9c9c1010022068a9c8c3df23454e3e3109244a71b17142e98406a7171e3c38d53898c5642d29c3c3b90de94e1615e80ff266e3cc29c1c27f05c54e0630f81bb0b094dfe0e980350086045c8c5537d823e038c23f8104a6f7016402d93798ede0bd29bbc46d0cd14dd61ed84068df71f7437d4e5d81a639729b9c7150e154dc62b4838ea6df03b4334536d81c603ca9b5c7190ede0be29b4c17b03311c0e030805d00c6062439e87190e064d9e078800b013d4d96030805d001a00449b25351a6a23e0c1e18f7ca6c30b4c3345351a6c24d447bf5365813e4d8e99080f2a6c3) (ReplayFast.packedGroup 6 0x1e8aafac61d0b0557cea9a8668abe310f4abd508d8c5642329e9c1b727a557be17e8690abdb0f0c0b455eb87861bd2af4c62508414c4e3409312abcf162c1b990d4abcb0f0c21955e3809a013c2c451d7a3ae10caa1ac17705cd09e616482cb04f20114a1a81a4a3b347640b355e18bfe4352aefd3310201574e89781668fb31f64317557b8a96574a907c2892af500ae015802d241d57762258668a82f00b41bf9416abb70a2c01755d98c4a0f942f055d78c02557aaeac2d504911f3e3e7862caba719f48f052db8ea61f44113862f033e4b6aae8c61b0b09573e07d82e6ab9b0f341c555cb8dea4e8aae4c50f291d571e0fd81b70305571620d95c388160f1c2015587ab0e04faae0c62306aa1b42adfc1531bdd56f6015813eab774dbc09f51018bf64402adcc07d00ee098aadbc0db015156d60f582629edb373c75f81591ef1381e07395169b7b381c78481531b79381e0a7814b1c0d37f66fe8f6d1d7a05646e64dfd9bfa3bec0a98dba9a9f353c68481591a5956ce0a795b182a636e2ad7cffb1bea545c0a58ef0ab5b119474b55ab87fa0ffc2f055a98df21f32ad3c5c50ba61002ad2c3cd071d568e3009192ab43182c317559f8b3e1612868c5ff21aa43442b7551d869e5472ac4d4172b120e2aacec0650f4e10caacdc59f254e56662b78571078e0d942ff838aaa1b0f0ca865597809e0eac017559583c206faac9d11d048a09340f295828fb31f643f755918c4a091294cc5d50bb2177c94c558f83da09b2ac6c61f036e060c9f38584ab170dbc22a5589a82e02041e781950add1e0e1fb8782ab0f009c22a55858d3610fc3fd558381ae09b2868c19121a1505e2b99417032956065eb87d10abe081c317557f8252042a9e9c61f048a4f4c2c2557d83fa44aa969c277088243a4969557b83f606d40c15579aaea50b2abbc3eb005d55d622883e909ad55ce016836d2831467e355919d233d55c68628312aadf185c2838420aaab4c442ea9554a337187c9c081bb0b16466aaa8c80d0b7a554290cd2192451194e28086bf0d7a16f42dd86530f8555b63559147260d55ae864914726014fd622593f4aad30cac0fa82512192496440bc74f102d4aae955914ea5ff4f0c8ce92fea7af09cc19293d6a943046ca5055538aa619a298dc6a5263531b62a58c6ca183152c86040998bb60262a6dc5e72aa5509e1de9426a3a3048c8e854c1822a53023c1c0cb0f0512c608f84b0a913073ca444003808e000aa3dc11b28f54f9623693e4a75b04749d64b5b82462d6a971c69925c5499e3529266a4d3013c93453f98cf64fe29a7c0c7269d52de35294b6a7331484a6d472b8a061caa0afc50302bd194608a93988b7316e4328477d8a021df2aabc2772aad506630d9418a81f1824a075539823a54e2a4ec0c5293952561df9494aacf15449ed534183924d02ab2c11b01e54e560f79394a74f073c9d35357879e4d5aab1c5070a81558636d92f2aa9b036caa6437783d20ddaaafc3350d69548e1989522a93f0f3ca4f54ef83c653ba9c1c2fd27054d4e05f9352aabb07940cb4bdd818a2f723c9c0d10f25291e2f38a46901719dc4054801822620023fcc1df0ff11f8e1b487e2aab707ac3f0548d81a65232aacc6df24c11b86370824aa79f07749e7541f8082507aa14c3c728511a562e48694a27b05dc89e511d807644729fcc33f27f2450aaabc1f7067e0c2a04cd36f013204fa6fec14b029e37f2aaac35127d954d61429534aaa74aaca075485823e5212aa8d0df061516d62da85b7268d46e60f591b8aa9f0e3401380a8aa9b0794136554b83ca0652163c7fb0ec60b1a898c2d5226154161c59505071d552630086b4aa8f189494855458086046437a55438c2e09aaaa0c6170c8654fe2e58420894712ec251553d8c4a107a1bbc5690331002601b87890dea00241bb553b81ae4a429b2d3650e0554e614f80f88e0f1cb40058706a9cf07a42b480610e264f9c0cb8293005a539c07c418b80c201740c555378132025c2f05535850600ba9a7c153269d54ce0168196908f211c0b355318c2e0f6c2fd85e0827b04f40175427a84e0dda8c1c6d923054aee35292baaa5f04dc0999154aa5b17ec1ed92472a570864a94c0d70125092e2fc86ae8487092c2ea8242aa4f167c9c055258bfa1ad2a91d12b0b9a1ad2a90c8250d7d1cae0af872b104a43aaa8fd1a90b654b0696084068807100c20385ff285154761439282aa3715542a8838eaa3317949e254ad8896144c26b545f81c6517a9b6c11326d91e0e3c194acaa2f04a416b8108aa2b10748d694e307b6187421055138716538c1b3841aaa231c6c3de84b4aa1f17dc2b7539f8176086c9cf550da882165aa85d4a5075d4dbe077936eaa130fdca83c0872a0d432e2ff90caaa0f02fc05055058bfe15baa81c0370776462aa80c3c9010553fe021918ca9fb14dc0b854fb8f32019211cc2390bc153e611f9290a9ef0a7c17c54f5a6d603c2a79c791072d53c63918795072d4d762b48474896312c49ae87b4a84f509c25754ef8b020702a76c401169953ae1b18396a9d30f3c1c754e788ae4dc2a72c3cb075d531ea6380f0a9c70d941e3838aa9c30f3426554df81960fd405054dd87ee0282a6dc11b029e5302a5cc517291d1e0e3d187a10f064754a5c94d9876a0e5aa6bd4d31bd9535609794d381aa)))) (q (q (ReplayFast.packedGroup 6 0x107ab9fc0db272d59462259650ae7b04a498b5143903a431440f875d10421d345eb85f103ee09cc1928673030e4c248a18211054a5bf41538563077e0764918573b864e194ab9cc12123d108a68ef84b4844b08a42de8224ae6f0ca40fb83432e6b184435d477b8cf21deab99c4452d455cc631084248d8313f4220877b260a0c4c40e85bd0d815cbe1ed95e8ae5b459c3ed880a94fb29f4410572b8cf2140c36057298c9e1aaaaf9c6a30bae0facaf95727887a19e42dc57258cee1b02b91c4d10d95467e2f9919eae43035c13546ef8dde0c429a2c5630f8a204c9155189a31205aa8a7cbd726111aee35d914f0c9e4d128a7d14f0c961aeab8fc3292aad5c7619f940eae37179c3555719a79e06f40f082b2ae2f07a40cb4f739c063dcc0a58f00ae2b3c340a58e08ae270e0423a57118d5a4b34317570f8cee1922aeec08b005d554635195dc8b6b16d4b3395510d55416e9e4933b21ad3dc6745846520b53bfe7008eff02963dc2b86c5fb08011fd619487f5233a48aab85c329147d5c260bc8204ae0f17ecb82c3df08015c0e2fd9192ac53035c1189628ae030d0c1a48ab4adff0d0c4e54b6d868a0ca495549ff86962af24fecb6d13fe13f44fe4b6d8a02140c5b656fd842e032410852e7a15e14e47ca4a7d97ae4702538ca7125ce29f2b7dc12102d64624179556f87ca55bab7cc339069a4c9452e56f7a30a585490b80db04d1451e8a386beaccb0ca4b3256f586861afab79c1f72de30d141875335acea0eb49599335020e45a224ac6bf0d7a16f424a56ef80fe05c290ad2151f754cc60718113266143a634c827721d2450ab76c6090d7d4b5e21e84a925ad467e0fb8329233d4b5e34e827701fe1a0496b54c78236531ab75c67b2cc95ba630c9100a30317ec8c055b9ab724692b73d429083d5b96260868ea88318545be4599a8821662b71c62108355b8630485030cf21ae2b6fc41b2dbb0f241d74b7d8bee2df2addd5372b755b6e06e826cadb34c849b656d781ce5b56048813eada7388c0a58f34ada317e436e86aead9f13dcb66c6790fd55b2e2608544ad93162c98456c783f65762b62c3232a914e4e22184b9093d1d0e28c841a8e431c843a19392aa87021c056552981ae550ca9456c3a7760422b60c3cd007a012406b91b8ad7f0cbc96251858c2e461295ec1fd2579434e04d90d2ad7b0e2423b56bba25e03e2b5cc0e30ded170e1ea85c2ad6f17e435a56b5a29652642c256b3947e061c55056b1866a5492329c3450ca546063529180ad5f1a7c9ed54178bfe505a880c6a3220116762fb859cacc71a8cb3152ef8ce24bba2bfc6770afd5aae2fd9610a38319c48e053098be24c229cac04927291b5e36b96aaa76b01149da539f839e4e7a3e9c5f12612061c3e956ad82361bdab55c6af0b8a1422286c50d0d952d7627084eb16b9441636591050d9d5aa60fd8356ad4f03fc78b56a58bf2557ab51c51524d95a8619a86b2ad3f139c58056038bfa580ab4ec6070c595a6e3bb8310ad33296c1288a2cad2f2a745258251144d5a56285853ca65f038c997569383f20c2ab48cb0909e62c1ab47d1a30b961ad2b46c36507194c16862915b26095a2e30b841ead1310a42f48630ad0f182431653f384164fca2cec6130b39290626e84e91481579e31695e707f54c1698284cead0b05dc1bb5683871a11d2b40c69d03ee17ac2e1567f879a11d2b3ece5d2b6e0f9c210567b86e611d225bc4b72cf3142c29d46538cb2431c32947c1888612dc238477ba34220943bd87c1088213f436085bb099d59de2ef8246aceb0eb425253f983ee4fe2b39c0d10de1599613b833f0b6a1aacb329666a7f318249fc56718c3e161237dc54b0df648d2973c50b25cd59be05283e1080d59b62ee8248acd717fc8ac802f06fe1002b34c26f0625576635195d8accf16d49555665901a16f486f9142acc7154caee56618c3e160ab13c6172c4d536e30494daa44717ec911565f86ca54f2b2ed5970b11596e1d38370acb307dc9fc5657a77604429e9c1fb27a55956289849caca707dc1949343233a0c2ab28c3ad27fa593ea4084a4a1bb43743b9564d86624baab25c6090ee5592688e82e6ac8f09cc1535645a8521002b21c34527ad4d1e1a1861103f24d1ab20d0df0f9958fe19a86b0ac7b0dfc1b85577aaea55dc26b457f8c1a15fa503c4fd140d58eea8e941b037d064e0c982b6a6870ca49a156398c421b32b1bc149011604fa97fc34125fd58d628995c0abb70a24aed5633a95a174cb0d561fac3e4414b0d46d58bf21b54357563180760ae2b17cf571dce052c6f753ef8c224aaa0c9c193032206fa5c4c5031711196e30b86428b731a642dc45bf84de1ad4191830a8b7316e432d91e12342207c9f745b98b7e16e2b16ce0902a63dea8c0c619230158ae83a906108c63a42b14c1df04c5589ea969216ac4b1a843119180ac470f7ca5656218a2a5702b0fc5130d9d587628a91b4ac37144c3655619a0f238240ac8f0cac2f0c6c2f0459d8b3a190ab0ac5fb26e9584e140832f250558461ed8404ac1f14b481054118c425042aefc0e30226577ab06c3332a39582e0978170a5070d4c94142fb84fe0bec15a56098c36160ab03c3cd072558162fe8572ac0700f401d8572ac03162c98555ff8bf657f61ef8406abf718641af55f98cbe198ca9855f78e2a) (ReplayFast.packedGroup 6 0x31e4bad86e498f331e46804cfd88e2546a5fdc5570aa2065a154cbfb05522d5e158944c855315441548b3c93470efc1e28ccc85530aa413a89bb2f4e154c4d196b30af22d0a4ddc5530aae50824d1ccfd28e61b8ca3986630d0e11cc8fa804f2efa2d34bd089a316ae26eabbec5d70b8e1002b59ccc90ab6316aa39ccf70b8e33f42e7863e97f751cc15486630cca1544239964105722c4c5fd8b3d2d6631645ff82a315415ace2ad8c5f08c62fc2b20c5510aae4ceab1fcbc9179e118c5da547399fa33dc2e785c719bf1a1c31f4c7998f215e466f42a999ee34043438cf719ea334433182a9180d47d636e8cfd8aae154499d8cfca36f5e1c5a34cfd99fa46dc5a38cf70d0e5e1c6688cf508be2c4a8dbc6630d0e11ba631cd0119a6156c6314cfd99ee15446808cd32f06318a658d793168d2fee6588ca508c62fea67bd1b728725e640f794312322198c67e8cd50d0a1a2467b51b7a3ea173c2eb91b6a3eb51cc2d7868503de58fc49591f4ac7f1a1467e86890a8933de67b8b12a8e71a1462b4cfd99fa2cdaa1ec129296a545a67eccfd0d0a1a24a1e91fb28e533f634286892f3243cca1e433b95ca0cec563474b8cc611c213ac27519fa1b74bd2827519fa1b742e785c70e961912902d3090ff359049eb474b99fa16bc2c58551167a09d451f85f1125624bc36e85c70d620c8c3fc8aa10e965d849209204974f2f241fb8cca8ff3171cb1f4275974e0c8c5a48551167a17b4495892f2d661fe413a8cfd0b9e171c17e83012ec21a1455086450e97093c1308a3f14da061c98481f50e952e9e5a48551167a1fe4a3a82fd174e2a82b59c7f904ea154459e8a3f2d665134bbe56b385fa1fe2a39c5cf0b8e190c342864499ef33dc6055437977230c41048c2ca4474c243e2881321911fe6a1b86650ff250dc33296b328e633f4331952f244600f44dd895108ea13ac4b456b3856e0cda3fcc2b30ff1512e03c807d02e1315e2e785c70c892ff662b8c93053e2ff2a1bccfd0b9e171ca1b977f0c8550de2a885572e2d48169258656a3df199415a4ba7a3de28fa3fccc4f154109d6bc58cfd0b1609d434686e30d2251cc2e785d70cca15442e385550c86195c09587f92f365dfc902803d071a0adc20380db0106077c8d296b3174d31362968cd6974f154c62e8c5b189a30b42bc852d174d48162e785c70b1633f432186270bae154c2ab943703be4812a1bd4370b16516c15e91a528955e6e2a9855509260eba3fcc58b04ea1a442e785c719fa190c32b812b2f161a343718627057a154c2ab807b01020ec41e683c92f361fe40b8977f286e512e0ed945d28960484bd380452f52317462d80cf0af21662bd4c55b02ea332c66480cf29115e9e626855b18dd5e6e2e785c70b1633f432185d70cca154c2ab82e3240b06fcbc0953c96af139c2748b56a3df0cac90242758b16171c67e85cf04ea190a154c4632f3509d667e8b490b1651d417e83012f4a1b8c34382ed2f1617b43358aa1147e0cac0c390c904ea4694616427590261d7440a8bd7030e317c62e8563054a0aa4297827523dd5e962e785c70c7d195e33285530aae0b943fc8656a897512c616457d8cfa15f2bd1c03503a647a25d0cba709ba2e82bd0c5570aaa50b2bcfc5c70d5d5e76069808299fb33f417e8b472f2633f2bcdc46f16255e4e550944d2f0e154459e8a3f030e31843428c62aefb2a840c38c60aeeb061c51f4cfd8cca5df4a1897992f261a3cbba82e72f3605c467e8b369917318c645820917a933f66248521294633f2bcdc5c70d5e15542a896e529d2175c2e3840116922c4c2758b02af232d24bc88b12af3315442a9979580f601e42d95793aefa1544bca85530dbe162c5a385d70b8e2cf45a18b370bca181cbcc979b0f8a1fcc31684292f255e6e51f8551167a171c35a9309066a2a82bccc5512efa1a0c33185552f2f11c4a7457958aa25df4341858b0cca155cb8b8b49148e2cf451f866b2f2a0dcc2ae87c5102643249158aa106460acabcac5d70cc6171c2378b1309d65e4e2008b02af231384596578f8aa62d0abc6c3cd2a355e1e2a885532f0e2cf2bc4ca6d04a228fabbec6652f165e24bbe8c61147e061c15b8aa0af17154459e5789968e154cbc3c58d16855e163158c8aaf07156c59e577d8aa2155c0cd86652efa0ad2bc0c665046608c4171577daefa1a32bbfc5510aae5572bbec3352ef951ae623946b18615df634885cf0bae199432e85530dca131c25d853324d2106abbdc5d70cc615442e38555079a101c23883908017002cab257798d1e0f4491d547781ce51dabbbc49308355dd62a8855303c61a3c1e885b2aee71544bb552ebac624baabb8c11b02c93f5e06e95b49b2b3f5c81682091b291f6e8cb87db0afd5dbe530825114655db68138fd504123642a9fc5c52a7d5dae221930caed314b4856c52b21595d9e25c868aaecb576c33457638db61422bb0c5af0b62020abafc44b25695d76225974aae630f94b98575b8c2e5d6602780492eaf0f6c20f575585d20a42ba9c6170b9618faba8c3c908355d3e2d18582a97700eca5d40f5823a0be43b487130e6e03d4008818cae9b0f948d1574b8096013c2524013802602baba4c2890cd15d1e10c8092ae8b0d1498190c7237923c647888f50105211e0438846ae870fdca675501809e5402ba0c3db06ca)) (q (ReplayFast.packedGroup 6 0xaf42e785d90386519c640824902b605340e881d9199e30ec62c8cd101aa105401d8cc922224df4666421f8066173c2ec871f043e26ec0f082d905aa070c15e911922ba306c12c8cc11902519c124811302b6333c20a8ccb199203449be86f1199a0764979421f806631bc0228cdf043e306c08991ef04b21bc466580cb179219942a8855701a2033c6408c3b03d655740a3812d21f10966a268cca843f337c38481291342330410f82591902268c6588bc919ea2f8411980bb00460422658c7091342330410f8259190232c41d88075134607ac0948cdf060e012c63780450e8200cc2a885572aba31640ba81c92ab60694bb08cd10af233241e4942099eb1c244d08cc1043e09646408cb1076204a466f8c6f008a00cc05f810f097a333408f94529963268c0f5943c9347035c06d8be126a62f2212cc5cf0bb2093c4d18247016e32c463781cb043e01143aa803319ea30ec08d82590de133d60948cdf021e32c463781cb008a00cc0b88cf7199a047c67a86f099ef142c2e785d72eed32c60688cca934732c405e80c901862f24a318be084b3093c094804b0aa2154c1d889a319a207bc94686850106189c01d803919160962658cc6f134233040948cdf0066173c67b8cd1134646dc08f8ccd0d0e043c1af84910d95087e0948cdf18de0114019821b196232040e5821f17c2042401180bb017a035461d8ccb02361bc4a26c3c128b61a246664cb1843626846608cdf289a32c43638cd2996307ac63780330b9e1b2c8c1868519621a1c1358cd1199a02f408f91b6a89b086c1af49a199be31bca2689a1043a2f8464080d7043656d2a26cc6f0eaa513464081cb19960344669825b28bb18ac3428cd0a89b51346695453a3de1bc2a26c1eb0252337c637804500661a146588cd1060e1a1c0e79421999a047c3788ccb0cca15442ab80cf019630ec5e4955d21e9337e6378741057a337c16b8cf719a2073ca1081a302ea510ea3a8c58a843330410d8223043a2f84a9d8c80a693033c0b352f38d1233428f7c1cf19ee334267ac3c11995337e15e8c6f008a1c7c019866518360bac08980e328ce041423c91cb1902072c8fa8ccf251233d466f91ef17c2052c61d52898226038c08284790cca19742a9807f026249a4666937d199133d6332865d0aa601ec05e926919ea1bc266fd1ef187603343788ccb082a337a8f7d1ef02e147d623c85530aaa11f42408ccd2dba33228f7c535199a332c1e09672a397472c9a68be0a397052c0ac8c3b199e04b406e81710a6e334a0e1c1eb0aa6155c0e081c322ba0b6411882bd1982306c5f0815728cd46de02281cf0de14466022804318de0b6460d4cf78d0a334a63bccd318ee33dc17686910a72469267bc2ed025e1a4263bc0dd18ee086c0f68cd30c7a09aa648c04518b251740ba928898ef0bb4bbf8c910586306c63b83b119621a3cbcd8cf59996337e1da8cc898ef31dc61d82ed2efe324415f8cc117fe316414f8665056e0474a2981cd008a292c1198be1018244e2658c5510aa60ec44d18c6119a1268e1d889a3077232a6bcd8cc898ef5dfc6488bff18b20a7c08e81cd18ee0384a7a4c9197fe04740e68c5902ea0a7c0d1873f0ece0bca63bc2bd0586306c093810898d3175c2e384011cb931860f6863d0b65317e0e682c3034526862a985570436088c0e28c6e85532c940c38a3284eb2444984884c8333066419c82a914da317c13a892b13e60cf44d04c5f8b9e1764024804d04990aa613a8199068e27ca13ac275158d066613a8ac7033224ac497952e8333154459e82a9169206641918ae504ee48ac40690df061607dc51f4c538aa2154cbbc868c982b154c2ab81df03812ebe07c804707724b0a154c199066a0aa22a3d7992b1d0aa62a98b430cfe2a842e386af0aae15440cd86630a8e09c459e8a3f055219cc36e8baf168e5e1c63093090d061f3462f84710df211645894ba18aa6155c37ec1e303810666bc786fd03310aa65509775167906661548665056a0662457c8af0159066655082a904ea154c0cc8c6921e2313a0ccc2a919220b0c60a8293055232442a8855718a6510c0cc8cb7010215e4654979b0d2122be8e9872d02c91bf615485510dfa2e8491e8c4f115d2e8637e892b154228fc19289a1aa5e2b9237ed1ef055333dc15486fd17424bcc4d04ba18dfa09d44dd8cf72c82480c15485510aaa2e84bc6951b072250a41d886e3236e31dc6308cf5008a00d467483ed0a36173c2eb841b0a6e311c09180cf2b952e86331868708e12e1603f8081060d26d6bc48b4693435e3434546fd8dfa09d44d0807f01020c1c33285510aae0cd499f49a18dfa0aa488c89a10dba32c24d0c2a90dfa15442aa95d70719206e5c28c3c8dfb2d2467b85cf0b8e1bf466f82a90dfa0f34bc689b5007a09d44dd8cf70cca19742a986e5097249a4bd08c7917411bf667b868b0552154437e874b28511bf6bc786e5136a09d44dd8cf726921bf48fa83b7008e189c13a89bb19ee590490182a90b9e175c33285510b8e155432181eb103601fc183874b07220fb420389a121ea2e124d0c1230a5e033c4d091ca903700f42a885552a360e343fb845707da206c5c251f599d215e46394b85985e15e462346fd936a0aa401e874b19ae14a4bd086fd170926d61548275137633dc2a885530aaa01b402789b5071a) (q (ReplayFast.packedGroup 6 0x26ec2e785d7188632a2523c047008a31c24ddc189007a2fa402497a1148e26ec02485cf0bae198ca3b84a10e8526ee2cc9445148e1a440c48be90d160124654807b007a5e8463085cf0cc617642ab85550da61b645248089005e2fec36380bb08e209b41228b81137657bc0a28133175230ce8f88b34975331fc656862b196d2e062cc944517022e6c2708ba897f7173c2eb841a94930624bbd8ca8948f166434581630a7a291c6378198948f1a2c36f8553148e2d04331847103120124523803d2f42154c52484e1164d29262a98b0c948f16640b1853d09de1a2c8cb881d0dd62924640818918c201245fd86630dc611c401e952f0aa2291c61986ab0cda2c2a619c665064630ca640c189009231845fd803d0cca48ac191952f18670ae48f84a498b32058c29e84ef03121a2c8cb882117ae318436f8bfb0bae19942e38c331902101c5248145057129263718a9f0ce642fca8c8a48990330740c44c338dbe30ca637c6c72b9131860408ca898870f1c20f4c3d819e51b261ccb5f180530be019803517e130b6363835a97d3198c2a88471285116660c48be90b3230b46174c338aa22cea616cc3301aa173c2eb86630aa230b4238942929fa106a619c0d5025e14e40b84c2f98de0622616c66300fe04bc67e4c0f8aa2154c630459983122fa46408bdb0aa215542cc94e90cc6206e34184708b33311c61f83c317de206c5dc80cb187a166408e811f18665b0462145998b3230b44d18c2f02ea311c0ea8035007a268c61780d700920244a3b8c0f276a0b149a58c38987b30fc40d8bb901962fbc62383c30b3230b40ea8049007a173c2e3946b0c8650dc4359477181e044c2a8855518b2338422b83ed0721206e5f7881b023a047c61986871885206e02485550aae00f4044802f187e311c2cc8c2d03aa206c0688c3128ca08cca3b8c37987230b44d18c2f02ea038404480d317de303c1628145273a30dc3888c909037311c2cc8c2d03aa00d461f83c31036462c3dc80490aaa155c01e8089005e03845f78c3d2f1a115c37b4c3d97de0f0c621852908c212d240dc6630aa2011c0218c3d181e0f1c64a94288b33311c02485d70b8e590461981db17de5dfc60e8033023a101c0698cc918865e341e68c3f18620344a358c47078600f42a984b9098a46b40418c3d03ba011c40d85989993129c3484c49809200f42eb85510b8e15541e68131071a5e742034be999022fa46244cc1af0a34025f4c18917d23074097978d0bae171c20384c1196303640b84be983121a2c347939517d132a63318cfc994b044c9974c95af3611c2640c189015631be2e785d718de107a63bc701013d31be2e785d70cc61544a148421287e11c262cc1132d7130ee09381709847173c2eb841e983b198c2a8855507220e341e6847098373404bc28cec97ff336c5ff847b08fa30725ffccd90902308a5f0c127262d2f2602580e718752e9e0ed918a9743175c2e7842096b7475ca83418983122ffa44ac6630096013c250470983c61a3212cc04925c9070e290811502cd06260c481c3192a075c0e98c812efe31620c4c1c3192a04740c48c1b01c62254078870904b122560e18c950aa2155c149829f0336316212cc0e30086332c0e18c95023a00cc2a985550e221c5c38e918b0762516c1da8cc9075e11e408282bd05862e8463741899996070c64a811d0066012c12c88950e2e2d6c0c48be100821bc48ea8bc918b20a7c07880e1174e30ee2ab8555007257725e4cccb16b600cc12c81c3192a04740c48be100821bc48ea88950e2e012c2ab8555007630ec14980f101c200bc0458ba797922e9ca834c3b8aa2155c0cd41898096062462c803b28ed062644a8717187632046658b5b04b2012c0e18c95023a00cc14f80f1000e0044a3b86f100721cdc5e48209031130ee02581c3192a0474bbf8c59053e03c4070947700e254ecbc0810896b7070c64a80bd01a2031406580cf19022f845e48c3b18ee022463782310175225638488949347077c118915c912b00cc66582590386325408e918b008a31bc00381c3192a15444d1913318b20a7c44a49a38cca154c14982b7275a0af4878425987620f041da8ca91999087e398876b023a074ca7b41c384b232040e18c6f006601140e5821f1876332c4d18b5b199a1a1c66949a3a8ba334a4d0c3f70145087e12c8c81043e1c248ea89a102822f224d0c09b13422e9c05149a18aa2155c104933b18b1096610f8737038631bc6528bc904b230ecbbf89a118b109664d18be1194a2f2404381c318de1c2402282590066046cbbf8c5903921bd438580af02a233048e58e071835329604585d70b8e1004adb49a398d2268a648c2a301e1268e01981c318de1c246528c590392096402289a31876046c37a8731179231640e480d703d6098c99e826d0436330464894c503320d2c8964ca583d62fea4d1c21f0e6e070c6378c5918d22f244d0c143194a08349a04709999603140658be118d22f220e1c259199607848ae81c301a20314640823117c1070e38489bb05b2306c071811303c2457416a8cc122320af401985cf0bb2462c93d872323ea070ca339289199e09240a68c3b19a60354a7e470983c2457410d89bb05aa330416c8c1b0e121c8c38689a1190208c45f08157016526864dd81d128851c264dd82d519820b6460d81e122ba) (ReplayFast.packedGroup 6 0x1046e182311de2024c79285811e6605f42fd85f7223a397476c8d3d041221842ad82379e3a06fe1e3968c82fb3c940228ee10b023ccc0208dc304623bc448e862b1e51024e0208dc3012602dc0208dc31e4a309c61282370082370c04980d71e5201e40228ee11e4a17540be81bf0b022dbc79940938082370c7928c27184a08ec20b809296db2db43158ef096df3bc4321862b123908ee0208dc3008a3b847928c27184a08ec11b4b6d8c4e011477080411b862d2e1188a8783be5c824fec207028a3c224ddc62b078649f237dca6d0cff0d1452a46578be62db2202c29f1d1d096633f86fa80bb01744dd8141080a26ec12c8bdb018a30fa12cc55700ba1544aae89bb00b2016c05e825902824a441198c36880b30c40688c3e84b300e42ab855504b101764fe840500ba032405f80cb137602f40c483730cc6199461f8c1f17c6321467189a318e643cc64c8657058611cc601977f056e118c62e829f150d27f602e8405019626ec61f84a5825e2e62202c05d080a032c4dd8c3f0a7233b2202c663080a142c24f4405894a0174065818906e6175c2e38405183e335c671847f19c606241b9866308de0fe422f8b4a894b146c02e80bf019606241b986630aa61554a728c1f17c6338c674841519ca11f42398c0308c62dba02ec4a5179601744fe851b13762ee45b9853917a92dce0c4837317a22edc33185530aaa2f3c24f847d29ca2f4cb1f847316dd01762528bcb00ba2f444fec415179a03145d94725a19e2d3202ec4a517962edc4dd8bb900ba02f433184ef0e4a582c24f4725976a038c0c483730cca19742a99269079258fc5e7859988fa12c2252cbb70312198c1ca8363176a038c5b984ef090212944fe8725176605642cc4725890206241b189bb1772016402e80bd282616641cb815b0f322f1c392823f020a2ef416190f3178527f628d84ef176a26ec5dc818906e6173c2eb8663174a14e436584d708ea066423289fc974b12040c4836300b201741b9963f179e12bca7987b296e706241b18bb713762ee402c837317a22dcc5d98bcd01a22efc4d18bbd17762e9428d85352c7e2f3c1f9847f284d2eee5da8bb703120dcc3318665025a04bcbbf8bc30cae58fc2398bbb056e0a7ca304ba593762ee45ccc0bd02e12dce0628bcc937751640c48c3d06e631a239ac05d00b61f1c2cb459980b201742cc45d98cf609dc3604599a9e2040a0c4cbf50b32062460e85c70bae101a2cccbc917b21c643b78717174a2e642cc873502362dcc4dd852d0a42321460f8ce519da010ca1f8c4d0bb232640eb8bf702ca0bcc0a5814d05862f8c6618c7301a653e22ecc5990e6a046c019868519d217645f84bf7852615442ab829f033631725eccb990e6a06244dd978d08ae1664296936d183d2e96397818913765e3422b87350b321c4c5cc8c1d07da002c9b68ba5179214b460f4ba5973226ec2cc8bb70a42528c5e8400ba3aa1c4c00580a097332dcc0c48c1d0bae171c2038bf517f62e945ec8ce919122e640eb8c9a97b32e945b98bd91816076c0ec8c7a97b30f0c1dc8bf719ae1cc40278bd898172fd40c489bb0e6a5e3422b94a10b312e665cc8047076a302a2eccb73137606242e785d90aa6155c0e38c6518920704aea81be98171cd40c489bb2f1a115c62c8bc918512e6639a818913765e3422b83cd0b323374a1f979b17312e964dd868719da154c0c489bb2f1a12e48d685c70d0e130409885cf16e62fec3218c1d0bae101c1e6803d19822e94053910718f12fee4dd868917ea06244dd978d079a15442a98c0b0b6612e40e381e9235a303c2cc8735023606244dd978d08ae05aca50872f076a1c4c5fd4c0f8e6a326462e821f17ed302e5b989bb0b9e171c341864497f71cd40c489bb2f1a115c62d9539192d2fde5fa85990e6a046c0b54bf596e6166406780cd19092fb6066816a97b31c542e38189137630742eb84070b321cd408d978d08ae00f42e7943f084202248aa80e101e51cd60c489bb2f1a154c5ec8189183a0fb42cc8b7317ea03346008c03076a14b45fb84390f4e1cd42e385d7080e05ac08a8bc917d92fde5b989bb17ea18ac6058683180d2dce0c48c1d0bae171c5b9840697e7052ca674bd9897246b25ccccfb273230a25b9c14501b606244dd83cd007a173c2eb8b732d822e648dc4b7596ea4db25b9c59917b214b45b94be9876a462a5b9c59916e6046c2ab85512aba06244dd8c4f2f1a115c07c87190ede2f645f48717185e0f3464c8c5d0a42074c1798ce519da0af4a1f8c0f182a291c66b8ce917e30ee48c54be981b62fa42cc4bd9831226ecbc6845716e6166408d85570aa2557462780f90e321dbc06d8bd917d3016c0678c3d193202244d182f318e60afc05d823319852f660c489bb2f1a115c5b985990236155c2a8955d189e2ea607c8b758e26530a5b9c1891376155c2a8955d185e036c1e68599007a300c29680cf16e6012c095979b2372020c6008bf7038e011c1da973896e7166460180cf0a5a155c2a8955d17e22fb45b98657189e2fdc60a81d317e60b0cb7d4b738b3204540c489bb180614b406d8c1d07da0f3401e96c123722f64027814b18020ed461c4b7183de46425b7c5510aa62dcc5b88b6f0b1a1a2c3718b7497030f0421991c7095d26ee0c486630aa21554bcb89ba949311fc89b49bb8312))))) (q (q (q (ReplayFast.packedGroup 6 0x4824039807100de01d402884691136259442a90c9102a20345eb90bb232e257ca9393812d922572251c639105e128c2a4920900e601c4037807500a211a401e947d107623649178851127624cc44c89370ce621a48cb96cf1286486c4a34869888211a433c920911321a6440f91e104e658344694851a45e20ec01e947d10a225bc26d896a90a348bc41d8549241211a442888a112fe19cc43486090c1a266c90d899690d3110490488a108d219e4039807100de01d402886990d72207c8f082732c1a2372428c4690cf217bc41d807300e201bc03a805109b620dc35c88210fa25b444c584290c5a162c2c69381130d20de23486090c1a262c90d8986905f580c038806f00e601d44ae883b11b2260c49f922f09b6264a31cc837094618e43a4882e8c7300ec4618639219622dc2718a86905f128c41b882f122200f42b6891a905f20bc4378851122120be234867b124621a48a8834b105d21a6234881d218a1bacb8f90c91126216e90f88ce90a300ec865885109c620ec42d485f807a217c2b688689083010c62c483780e201bc0398075106e48bc478483d8b461a2a41bc841007a128c41b88bf08ea111445e84db116e236426e88ca906f2424234867b0d3220dc40e883d1176236441d890109b623a245dc03d131a136c3fc894c907b152401e866b2456137419184750876199c22287fb2c6209c444f483788d200f4a3e8837117620f241bc4f7106d22ee234867b234e1fac01c803d00e6233c48d85a32d5623a427489230bf21b74a0492489083128c9178469117619ec01e947d101a42ec41e88c71236182435c91f9118920f62348841107a25bc41bc4fb106d20f627b850310792316462896f09e625aa420c469260e465c42048c791762134038803d101a437c2348039007601cc2d196ab118e129c34884730cce111418390f906460cbcaab88dd11a6136c46d48c7807200f4b5588c7007a51f44b78b6d23f225aa5b6c4db1265231e30c974f072a11a433d88130f5e20ec462848308822402462c4f709fa25fa45dc03d28fa203485d8469007222ec5b788c72d5622dc5b6860d118a168c5b988bf09b647e445e4b7389821b8c3454b6f8c122db63b98a87907622f24fed0c9112526ae30485e70c91269633d90e892fb180401c803d218525ee11782e692db010c93d4955a32e24524a4c28722f206ec5c1494199e242fa46cc039007a1804b0848758a92478a3d8c4410f62461a435c20b1f6111a6234807100de00e400b8015007a2184435851b124605c40a484750666111409f486190c221ae917890890cf5ccc09f4861807a005c00a886123f204fa430c13b09ba2402429cf3d05463d9a422c337029120fe3338474907700f48fc483983aa0efc32844699256128c41c84690a2a4bc446744698c4620e441d883f2c421454bb1830900e201bc0b8807508d201c400b81090db200ec01e8be70d0615c4417844b256a00f448d88e9122210a41ba8f891e32053c84b483f8c465d8c484483b861201c431188392ec601d4402961b08d3132c2344839802e005441c9163027d20e636d89090da6139c491446980e2005c08688cf116623e4417846912111fa62148fc68fb70cc490e446981fe00f427c84a9184238dc78d846925ad1d26b0189108c73230cb0188ca894701d4038807300de23c20bec5490fd21d2492c405180a2020c0be882e84771b7c357423784fe55420bec051010605f431c83e523ee1f6c0be80510106128c11d82368fb7014404187f909de57044a885030fb624ca3fcc039007a102a11dc503027623641a2885909d625ecb01897306ea08ec44e87f9217d1f6e0be83e500a2020c8fb86398c7208da251c17d00a2020c27795c107ca128c8d18968894705f40288083094618e628184fb219e25ba251c4ef2b820144041817d07ca439c4b4850323ee255211dc3350475105e1a28273064e599a11dc27f2c6108de27795c1125505f6028808309de5704480892b0a0220ba028c4ef2b82012c024804f00a243841f28991108a13fc27a897d09462692049c04d0092177c2e9824c80a3013c024804b09de43841f28051012620ec27984a3107d024e277804f0096140427d84a31301014602885030a0225b2028c83909fa20ea003c04500823c947708dc30126001c0288d3d02fa17ec2ff911d00aa3b647998a871de208244358b6d1e5105f60498f2502fa17dc11b8f29008a3b84049817d0bee447476c80511a7a0fd442989410412156c77886391e6505f6794817d1e662db411d417d82fa014469e8007012601046e180451dc2078c2b285671e3a3b641fa885304125c84778423b80a234f41fb894882fb014469e80451dc23c9488e80551db23ccc5b689ab1292156c3ed968d1e3901560f183cb0b0216ca028c0411b865194003c00700a234f2003c23b082e05f415e80411b86011477082311de2001c02982091db2526414982b11df64eb471c4051882e01046e1809300a201540298e5d028e0ffc7948ecb1c723c74296846529411f6e1e38f2907ea3c7220bcf09008a3b840208dc304623bc411d80930082370c0228ee1040e082c76c8d3d223a17fc72e417d808a3b840be90f11db201046e182311de208ec10489fd1a7908ee0be80411b860114770823f01261714433823b0da221d211dc045008e1f6a0bec0451dc2) (ReplayFast.packedGroup 6 0x193c32586b506464d1c424c13b11bd084e0278049083a13bc49788350a3220cc1f2953d1202084c325864f109213a443f813b2e8a2352424c64b0fd620748628871111a04ecaaf887910ee590c42448718c96193c43886b502760c8c9a388d090e3193c325813b2e8a2392109c64b009e012420e84ef125e1fac41087d10e9a20d428c883307ca107c302953d1202101c04d89151102223443885eb03ea0944109862f030a162c2c6856f135d2206273866b0c9e192c277813b110e45f447497451101221e327864b110e5d144704915809e012420e88350a320f94480840712230514aa448d98646194a46bc3332a4920d648690cf106a235c22188d891af235c26e84d912cd235e4ac84e7131d20d6024804f12021ad419190cf125e0ccc484883509b2241241ac959106a194c46b4909888612e423849018b8a172c20f48f982a2055c76348f188ca038c08993a891d30f7c8be88dd8276235a46dc3df22f92366027804b09721282469d29b0d064a4a467c151029a370a465c06900ce05c2463c5291f29231693b841d291a4e3209ec015040204f2461c27f100d22fe0c483732ef922f610c9528917718645be911c916f0afc5294419883210442f048b381aa43ca456c12929064d84b6148a9802a44d48bf48a784fe501a450c5fb28151e563868795015e003c1cb489f823a0a7c179489d86c60ecc1bc489b8062032c3794899877600dc06781210de1224e0a98166911f00c437a86e90dfe1e44a83839707da0d841c5487bac721462439c0150d161a3c0f792b690df0eec1e1909490d300cc0188d1a90cb17ac0fa82510421218619281f704e6203486f831090bf0b5cb614859806a4c8a426c143024e039c0848be128260244a8e90cf027d20ee18a80e705d5101600a8083237207b4346426b8c3e549cacf94992b35099e2fb85a90add05f6160946680eb005415a93c90cce4652037c03707ea0eec94e405186ae1b3200ac26b002a24aa00bc5e725fd005600b803b0c4201440378015121202ec26e89010a2a5092039c15102ae3aea01ed3e10eed00ee36d9252802f005c4914039a7ae061c86f9120802f005c028806f00e65adc133887b109a246c128803d002e00e401d8071a01235c41068fb4807b1b4c0be4017866a0ccc202817d0da600f434f8071002e005403a88590aa6186c8d486af0b9604fcb9194ad107652f4265868e90b321640be86d3007a580c038807300ea20ecb1986d5099649fa42cc017002a04fa3a4c6cd0b8a1aba31cc67325e910160be86d32c060144039807524920d5ca62951e87e3101481982a31d0505f6135892a807b1b7c125826b00a2216444789b90c161d24aac89510bde48bc31c86df00de00e401e80730d660c8c439826703ea09446b28c8307e205f4b5088ac90b31b7c9294851a97a19a43edc2ab249118e6135895106ea25a2198c6170a0e4fda135c6990c72184419888511236217c13583491166482442681f504a22162135c6390662214442f891b00a201bc039826b0c221adc34c8039007621340fa825110b21f6c90488cf11660d64b2c91991f51216648496031222246c028806f00e609ac01d8893030e3ed442c954911d210a47d6485986461ab442c485fac06244448d805100de01cc1358071007a01d491795590dbe23c447483752032094442647f98dbe1aca3f4c3f720290cc63fc892306620c8cb5b43318dba213431c861110be224cb5b8331119e59643f4485fac062444426803b030e3f0c42f8333119d217e2fc8639109a07d4308834327ae216c3bc86770ea6486448a485b84e64d1a42cd60300a200e401d803d23fe224c48885f1030e05f46aa8fab07a60fbc909485586665ada428c7f91245101614c8404906f0c9c0fc47f98ff223a4430922083f30d0c0fc47e9a41222ca37cc67909ee1922309c6132e9d07e60fc97348d770ca435d463980a221ea251c27110e911a686f90bb09f60d1424a42758cf618e2028c0512412128c234884d11661fa413a892310b619ecb324275909a0144251806f007200f4039960312221be4aeb88e904ea0dd410682071b0e359436e826c8df3014490488b30fb6233c13b8469067e128c3f4884d2cb25c9c30488f90df2206448d47e98ce219b4488960312451be6234860d0c120144b5289b08ae718243174051894600ec01e889300a22444b0185730bfe248c27588e880a321340c38051124620dc13ac4a3007600f447483751f961b7c36e89090fd2246a028c84d030e15642a484a308d201c4037807300ea0cac9158815102620345eb875d217609d485f858b0df222cc028938112a91be633a86990cf609c437c845d054d20de251897d2ab2240426c8908905f312c85f463983ee43a2251c639094620bc491803d10b247e401e947d106e217c2f388512412215491786ab0cde228426e889e90b320dc01e947d241221449158855864654748f8485180e601c4037807500a211a440690bb232e219442896cd10b1214690d891a906f00f4a3e807300e201bc03a805108d200e44288855232e25dc33c96cd0d7226c4b55894309c620ec41b4855a412207437589fc90a317cc904807300e201bc03a805108d2486ca9393810b162144410881d0dd6432445488a70c1219acac0922a90a3214491188a92d9a2272428c9a92d9a25ca417c4a30c72)) (q (ReplayFast.packedGroup 6 0x16342f286070da618b4494851f232d1d86483879b121e1d845e18b6d12425b4448c47618f52239c415803703121f343eb90bb0ec22eec490866b09ba139c47f88ef088a04ec09a8139119a2dbc448896f100d2eee30096d10d5e246436996cf12511ea627484db09ca248447f88ef2da2111448c8b6d0f9a42ecb6796a312511e6e4838bbb124217f43cd89290da61aba3cdc5fd006200d430687a911de5b44a92929b12320c8cb6788210f361d343e88bbf11ce10a42f495e70b82085c4254bbfa4e20e2434184768f5313dc254843d0f5200dc019846b0cea549419a88909777241c5dd88ff07ca2efc274917d11cd2efe27388ee9777137448346579776195c5df84e111dd2efe27188e712262efc3e088f6977f2f1c40f8bbf007624a25e3c7c5178649e44874bc3806a00dc2b1c5ed0ac52efe30687728caf195c87388fe977b079c18346578cae2eea5d9d5751351195e489854b11de23fc33684eb11ce4fd447b882d0cfa10f409d88cd177a22445d986db1252212c3068656977b1a5c5b78273259d2ece48993f511ee04ec4668bbd0eee20b45d988b125b2212a5d9d3f50d4600dc0c4827f05fa4be4334868d0992131c229810b05ce078c88b8bb2977b10f43368697006e00cc3d5875d2af611ac5b78277094e224497c88b08f534fec3d44bbb9226248442586df006200d4b6889190bd61acc94d8323121e2db43eb874f042e07dc19988cc976f0c8c3fc4b6d8bca2db25ccc50301fe45ac5cc4bb5acee54f25d9d563174b0504afe4b998a0643aa5b7c03500660c9cb234b6d806a00dc2c685608ac719ac2b14a87805a05e4ad5838c94932b4c1938a8e93fb17f43578685252526e616195de90bf04a442f49b3a6820a8c39d89b18e2e01ba00ac0152a5d26be00a97a0935b0054bb049a9802a57ca4d3c0152a01267600a97649337005499a4999802a59724cbc0152cd5264e00a95da931b0054abb498b802a59324c3c0152b2d260e00a90d092ff0054abc497d802a54d24bcc015285925de00a92b892e7005498d4971802a49924b7c015232925ae00a926692d300549314965802a455a4b1c0152499258600a924092bf00548f9495d802a470a3fbc0150fed255600a916892a300548ac494d802a45c24a5c015220d24fe00a90fa805f00540174083802a020a45dc119149116762ce87e987f21fa22cecd6907e6359200ec143003a037406a9315127e22ec1af835b063e435c123911d0b3a43c245dd315127e007406e80d500f201ec35086d90c8e19142d18c570b9a4dbc45d90d721ee0d5c141933891774c5449f86d90c8a17ec2e6864728821a8445d9717048e00b41418357071a0ad4334813b0d1211dc5aa8454803b050c00e894b0db2460c346868b0a6a43ca4a5c01502864c5449f801d06b6435c96281e721e61b8c34591f30c7e007c2fb819692932c1c4a3c4e315e514264f089e709be278a00ec015262a0074bb08305025e4b141ad86d90d1d007698a893f0b52007c00d801d00d205c4371971721ae0d6c284813e928b082c1038d0a928736041048fc2927f1854afd493b8cc659ec0c449378a9219cc13887fa9267198c32f96569257451cb8d4923a486055c0a88ece9237045c0804915823211fc5c048e989f24b5a424c047109122ee45d93ce8017031c00541c3818e070a472c28125d51b0633c86c090e300a482d45dd8bba21c209ec0970279238e35292bc8cff0d3433f48e18aae5d2246fc5112ca1237627f918691ab4f945a7406f822601ba461c3b329d522ae1a78948911b1134b2d488b8a2a5cc2443c0bf2a85001e0218006910b144cbae48818d3a4b4a43fc5e52b0121e61dc939e90ef07ecac648718b9a4a62436c6172a59218e23c938490bb546c88647d38ce61f4a42bd6352c3d02662eb8098814300541e881ed238501be07180f080130fd400486ff01420014007806e8b0316049344849819e2fa23cac1590226038c240879528a120d641a89f0902320447c28fa102ba376a41ac9db065226fa408c811211e0544711481182aa054c70845b78dd6431413993c30b6e0c2a404c2eb05c603acabf46a9a29e2082109c601221d0686024804f083a13bc480892f106a14641f2841f2a7a181430b861d106606844ce888b12f22cfc1a68809103a43143758213136e04ecaaf88e311564f5c4364213842648ac27389ad12c6236c274894a842719e4354813b10da195c47141a1925e20d40278049083a146441983e5083e1874302953d120206841098971110a266433c8811133e04ec46f865710b920464b8881110422f5c33c8857132a5ac4a9288a50646216c42448578b1a54641b98401127a47048fc895a842701240278901125e107441a851907ca54f420f86051066068410984ef232e20845eb881d10ae431409d88d1068a249c35a955f06460c3486c827310ed215e27384e911da179c33b840106e64f1443188570cae2372431c8db0276218c32b88e08427013c024841d106a14641f2841f0c3a245a0d0c92f106a013c024841d0a320f9420f861d2a7a2404325864f03422664444821313661ad4191934702762b7a109c4e70cd613a44b089a711b625120d0c64f125e20d40278049083a146441983e5083e173ca9e8901042625c44428811069a207c3b281a1118221c44cf866f0cda2294461895a90e3) (q (ReplayFast.packedGroup 6 0x40ca008c457193600449b687190ede045c1278d0105260be2179c53908e100461798e691936093c680829318be004474c42f39936068e07d827f05cd0046161811705260bcc3b3873f0e3a5afc1ad80111d6a1b1c48d8eb0802300440d1821b06ad246e08b8105123613e423e8abf0a723aba62fcc5f02863a3a64ed36d0e221cfc162821d034600340a08d75041603246684c5f822e0b0c88187670e7e087462f800d02824fcc6944c9b993638ec64e8c9b1c7630246038ce6993b049c6048c07021e32740844d87a792042264dcd871935370e5dd8a6c9b0f093c680829308ae359608e8cffa6d603e264ec285280d326e64d8c9d1dfa049c679d6c319cf229c63d4c45823a4eac07c4c419caa2104766449f99b21bfa239c473093e148428f8c40893f11cc622852d19cd11ce32f85db0ba233cc6b2847308de0f1c20d44738a36127c67f8d651b0e33cc350865f0bb617442e4869f0dca190c2d1841b235a11ca6c3c6a10bb6174434f86e50c7a1a443fb80490841359667f851b025e46946b64cf39aca147c24f8d650a36361c6be852919e5361e35185db0b921a7ca764d7d825e53826b6c6a10ba2172434f86e50d06190a67fccff1ac9127e6b6865f024e04bc24f4d6d8bb617446b64cff8a3e33fa6b2cce70d461a8432f85db0ba228146b2849f025e35b6210851b29a5359628d812729a6356e2ed85d10841355635086a30a31343e28f85292165342e02280411b9134066808d0b03b2072c7f24d0b9a023f640e78ffc9a0307340ed81d71fbd33f67f381cb1ffd33de0e781db1e9133d67a881cd1edd22660208d371e1e3c54788808703b6537c8ea889899e3178426995ba99c703e466fd38b113924ce24b893299bb0484bd14cdb8256269a66cc1db2bd525ae143896a99af3fec821862b20912e6633c8b9899a70d1c52a4945928a37b4686820d1bb93346b6c809e979f3a047448e5f179e39d2667cccf07ee0fcc6c34ccfa1360fe46c84ccd8da630724a1c3bb001101c603892731285332e338958499930e042b84cc38d1a16ac2d6808286170ca40fb85f32e520c2a660c6d9288132de1ab91a8995b154c9ed46bb83ee1aea654c5f32e6d3266970916e8f2b19e427b86bc8f1302fc3ca400187e60eec06584330f461e843c491d5000252aa64bc17903293256333846e99230d8ca5f4c8993ca27cc27e89e6990b024404b8248990700cca2b4c818ad254cca4f4c7f8ad244720e1c0cf029e0fdc0e1872d0e5e1c748ea935b295131ee9dd9404896311fc07184b0907704bc265410baa3a0a1c1aa82e305d620ec094810a98f3130429e4c738a9209cc34e867d2b522fea638c6250e851d7e139875e804700940114c6f82fe0702634cacf01fe2e42632cf8907f2352a630c11512312b3633d86770cf22b325cfc3c109692e5606b8082942f285c69380c91ce9285e06580d11a41281e5028a07142e2e5427f8b9e98bb317469380cf1a35317606580c71c9d03d614f80f498b715a49f34c598cee1df262bc3db0c3a107a627c04b009a0ba2011c02305212d962c68b64989718744a04c4989f6310e1a293d7187f431cb764b8f809a078c041425984e209625c4c17b033500e613983250071281e5038b891415281e2808a0690d735f44358207041a35b2435c86b1ab51a4e192869294b3076c090918905f1284613b831383ee0c4a504c6710abd1d7e31c875f217d1f662ad8a368af71f642bd4945928a37841048d0e940b281427d84f909ea2e3a502ca05142213c45044a0589ee13cc5024a519c3a221c6c849c394b2270c1a58a509283167cb5a469384e648149eb858b0ef21ddc3498bd70eba0bb44a04c3d810201f42654c399d320a7c81c459b8ab60efc2cd4c37917e589a618c66f064e5baa617c4fb2dd9309e1418196984b1b8c2608b73254626b4182868e98430bf43464c1d82861aca60ad42b1bcd303e0eb91e893530fa44d44c0b8cd211bc1b98188980701dc1834bfb8b1a4c225fbce851cfe0afc7324709837a07843844bf58cea09ccb934be98a0e25fa5f3c1e903de0ada5f1c261016e240432245e98bd210a4b4e4bdb89ee42ecb664bd984e621d25ead21b23b92e7627b84fd17392f46b3f84709293252427084eb15ed2f3e1038299144d2f2e158819497930f3c5e3c369071d2f0e071946891bf00c4064918a8b6f0c9c2db47d5889614443ea88de977f1b4c5aa4bbbae02294c19f8a54821752e40854b6f95fe094452d4b6d809a05dc4bf49bb8dbe4a6a4cdc5510cd124a60ec89ba923302fc8ec888692270d0c995490f83ca0aca466c4a70905224630697249097568ca1488c49057491ca3296148faf023c05443e78c3a578c8b281b90faa25c41f392b28fab1874af1899a8f530f6ca0a80d70f3b46b420f479b84a256822e1c69b0b851d8629585291f1d1d3e0528996840717fc35285e10406505c01743fb8cae244c483876107f623da2e0c6d916a90fee48983fb124213742e043fbada224641fd890f25361b4c494874f232e20843e8879b0b161e742f5884a8f3b5a1c21488e7219e2efc47f84d911dd1e6e86788ff09b2136c477927111cd1d3e27985c1a19e23fa1fdd6d1123200c401a80370bca2db43ea87d70f3a1d3c3cd86af0d661804191884b11ce085c21485c107f51e6eb68891916da1f143f987cd2176) (ReplayFast.packedGroup 6 0x16008868704ae0dec31581a30f4e05040a1829308ae4f1c2388477088e1124221800500b2030c064825501f2344c6bc871901221dfc09f8309065900160ec82930fda00149b688410e2e0f141dc87011b16427c04f804f294e021469e40059e4e001469d47ed83b21fb442083c520d2082c6c547ed9a76082c782425786f6076431581a300221e9c0a08143049e3a24693820b0d0e050469380311c6a285c0a1845708e211dc75384470892110c1e295450dfe027c04280871e1e36a4a5382570a3622ca1bdc0110d0e0dea382c427085e2be21bdc01103460dec38287a70282050c14984571d921c5c38d87010f7a1fb402180e31176363c6c9852919d5363e06889a099d7044c5cf8d929177034412994971b26082c83947ed81a23c2c69f820b1ccd1e9e4848be086f71c140a08143025a0a4c22b8ceb1b1e41b445d80c904163cac9b68cd10e2e021400680870e021cec3f68e1b01463f4c02480d507f2079c041909907622f441bd8841089234f40e58ff08e0b05040a1824f142e34a47478eab04160fdc05187050f4e1a1c6fdceaf078214a421948bb927633ca0d1cdfb1f4603340d1829308ae3bec78d862b1d5a046c45d852101f2428c857871329461cbc79697710296105470e4f1b8a5a42c277dcfa31df618ac1798eac9df73e8c1798eb49d331a84a654e67934234fa6fdc1a30d0e00425d7c1e705711d861e2865083472ebc00881a302920ac41978471089211dc9e3824f0526115c18183051cd237ec88f87610c563e3c7638e4f09623e4a3b0cefb1d321d826fdc0cd1bf618ac0ec8e67023622ec07c87171e42427ca438fcc9cd3013c1e380832daa037a733cd271d4e1d5471a80310a560f1402191cc9bf73a841798760975f11c42218dfb00211d8677d8eab1caa38ec7578e610eaa0f047508043006a07448e641a3828a022c238844708923c3c0d1862b08e2110c23b94a70b0e004414984571bf6399c734876111763b1c7a78f1b1f2522ee01981d9019a046c5d747618ec2427a0d1cefb08e2110c23b94a700220a4c22b8dfb034622ec1798ea18a5a14ac85548bb9d5614b445d4dfb82520bf4087425784ae285c6938ea71c6a37ec7504e6985e639a2733ce671d4e38d47508f1b88fe15e458d4e699d8e3e3c88f8f9301c611fca4248bb9d5638ec7578e691d4a0f040e5847f11ee22ea787c04d1a793bee06680d11f2d3b8607c806f023e3cc2764c0f900de047c7974eb18412028a751c303010536ae06180c91a111c3638680b11b56521c6ce410581c6041274ccf451d9a35440e8820926ca210273fc11b2ba603e2732c183129938de1b684749bf700c445dc0431175378651b825114c9369679b814b1c4934f64be802f02ee0ae267fc153029638e2673c08702a6052c69e4767823e044c7644755822a048c71b42f9829605447194257878a0ee475141a3a2163e747c883b7188101d61048a368023068c0a180110c560be412b80bd018603246fd8d730092024403a80a884af0be4008862b206207640d181411ae6082c15a827f27923a04149845719363be40898cd126ce021c3aa8dfb04ae086ca0941a3802218ac17c8e810066411c0d181d9049e0a4c22b86271ed649bc08d80f90e2e1c4c3978bf120821d9c19a86e502ca30b477c9399029a40dc3638cd68ecf1d9c15a4bf1808e2fc2603ca3504a2298a179c11b01f244bc5f641a385f200443159047180e0bcc33381a2980f004431582f91d02146c14984571ed649bc5d4c11b1751001608f83c501f2320c38b800518ed22c66968d490faf0efc42042f988ae0be4149801103b235923b4c6210fad0be645880110c56093c17c8c07142d0be6673814319ce22c400881d90c560a4c15a93c904fe3a246038d270416326c71a811705f21da43b691d50eae027c12b80870436504c6d44ce7916200443158e4e98bf08fc9e74c09878a44e2603c1411c9d22c6149801103b2048422b8cff116224ec1498011019a5afc6038335024218ac3138c0902ca30b471a814f0296053474a8ead0dca1b1c350936f1b5a02444334c2d8d222424a494c07819a317a458c121002207641498457180e33fc4584c098242076460448b18c5622c415a827f019a5afc1498ead14b214846168ea891630ad406681d9116132760a68da49163010c13f812102c61d9c7508e950772053416088b12319317e149851b14b1301e090801103b20a4c22b8cff002218ac066829314b238d415a866708e2528c2908ea8802300446038f6f019a115c741811b05263272603cc07022e075c008829308ae378408b81d719ce372462f4de19caa339e9b5936c98bf045c0eb8bed18134ba43984c0783ae0a4c22b8d65002238ec72a8c5f019a075c1498ce71812301ca03917698bf199c142827f18bd37262968eaa99cf0af4b7d852b0a423abca518eb0993b03e4389872f02d614b48224c9b8d22131425c810c8ecf013c3b34c5fa3ce11c23b3c7670291246e24d81108ecf199c045847506ca25f2008c01104fe068e0a182b48023050c00882b5057644f487885830cce1994330804d08ea0d944be95370ad64472008cc9b0346326c0088fe508ae3a0c1278d010ece40e482696bf06ae086c22b8e8326da1c5c3ab8143056a40cc33382f3123605c40978470923702f406c8257041635d23b3cc9d0286)))) (q (q (ReplayFast.packedGroup 6 0xa1413f8fff1eca39f47f0810d024203e477a84838e320b0c9bc42398ace08e423a8667056e5c5c012844508921fb211cc59107a2159c31385b30aea13143418193121224ec002829308ae11b439d828504fe0a0c157810d047206f41328fe11ffe3d9473e8fb51dea07349ac812101f21c4c3a042399212189c002893b0b221304262846d0e7609fc0c9828304de19841e885670b661a0c253833506465afc2c5829308ae187c40d8083150e44148d48483190a180c39c81bf0471120e19c84ef1036187c1b9822b045e1624678839506ca178c4bc87bf16762b8c18687790eee2f5c3e887af0aba18bc326864b0b7a16ec24187c317191efe32a8a0d17222b7418687bf09ba1ddc326864b235e2e2a5c8caed159e2e44634830d007a1efa506ca1309ba2832543c35b150e46fc8094a87817a035c52093cd2cbe25e2520c519140e3e8440890af1d6614b473f473b8d0619a415b8c8d2a9a33ba2b3c5910d06242400286270b3e16b42b382650ab20f4449d829308ae32347ff8e7d023a03e438b873b0f16290423a90190cce2274934901e948332342ac829308da15a49bb95671f6a31bca3f8fe08acf167c2ac859109821a0c1e896bf121224ec1498457148211d432f8667088a49a415b8567150e330e31195ba950f281c28c904b1d66429c84e811d19c529062d68591098a1a0cb5f89091276001414984570c4e0e042b28569240e0adc3308285021a2a1c3119537148225f2543c569240e0adc142810d0b3e16b463782930c4e29044be8cc303fe02d41ad862504992906024806704da0062439c16d02de020a3f6d6bf027d1646b5f93c708ee11c42248667056e15a42c8971683270aec15a8667050611d42b49716831754dc01740199eca0064084c52d204d014673182231b4100666fc8f651cfa3bd4060814b1cfd0016028818b000a1a249e381092d42189c23b83cf003249ac681887302de301c26e976e8033062c17e80050d1211c4182890900a211dc9ca83cf088e199c9e381ef02125a84127862703262354a4f859f057243d419780190fd9218e59584db16011fb6127837b147a2c7c4f88b35158a5db4294886286f70dec3a1c4e909ba2bda1bdcaf904af138c5914019849e05bc00c824300760d6a0c9c477079e11c433383890b66187c40d9491272e091c88e90f680a3062c0c982fd02120dec197805106f60cbc0c580050d1211dc0c982570892198c32f93c7060a07bc12786230e8639a4add96d512011d0e0a2837b83160014344847704ae198c333865f060a07bc31388bb0e86340c5b8419382125a840c587ed000a1a2412b8477079e0dcc33393c7060a07bc2c5862706f6301c9358d030bce020c3a183230caa3784b5e81928e87052415c80a719010dee0c587ed000a1a2412b8477060a110c33186670cbe4f1c0f7824f0c4e22ec1588a41150e46b43128d930e860dec5b84a87879e199c40d95c70106253405a80de9483197c33386630d1211dc0a288bb879e052415c8569251a4cfc30f8a868fdb00140c586890212151212bc18b000a1a24238419389d229020c5c7ed04ae199c00282b70886198c32f96bf02125a842c5829308ae189c6688d030316167c2b3819103262534a49953705ce188445d4cd184ae199c00282b7088a1124331865f2d7e04fc01297170ace1894a9b425799a2050c12b4cef856e363c6408c0d8b92176c2034655a45619ac32a42578fda5afc08480050526115c3138257181a363c13f88bb00a3188402848bb936a0d645dd903b11763a6a520cb6f14812b365b78a2c84af042456686230c4e00143f684c508ae0a4cb508c0d1b1e19941e8824f08ea321412b81090c46115c1498c0d2d7e5874add4c9f9c9e38d40a58da8990b0a1469e8c9f03fe024412380df171d2b3622b829302121fb4260924f2d423344b5f8627000a13146068d8f04fe0d6c6778665050609bc1e8824f08ea321412b95d903e64d54304974d09de18941918145034225e41b283811b262e3c2c48acd0d72207486286eb06222b8c9158adc9b2702dc06f4c85850609fc1428c9f0122321412181e3227d363e1e88be72aa6266c2d94c9fa796327c4b7423984724ec26bcc06712f934f69e581a3193f01ac40d85b2981b303445d8c9e9a0721f4128884e99df1464503904b11763aca668c7ed0c4e001415d81e907a2334415a8005057607a4141859f032d33ae7178e450296368a668d35d0b6522ee0eb8d649037187caf147ed8d1e0426002868502111dfe29c814882130014341810886f7177c92f42578aca180a084c10906f60abc12b86a1000a302c9e396bf089207a423b8569032e1646012813e86f745ec15b432d82361d9a04ac1ff012a091a12bc109066a5afc002858b049e189c37287c108e211dc3338449079e0adc5f38569223a065c2d981790316187c12393b1048a10541ad853d280a0b9a0c5c6270315030e0618dd283470a1433380a512dd062e9358c2b1bc1042600282b50cce206a07bc3b52149028e08f8529173d004602783c70105001600881a3025a115c0a1814112760014051862b03b23ab46c88cef20de03241058cf31e5a210466883b10772164404390a3031638740278fd501aa079c04140a392760a4c22b8d971d6a0324858907b1a060fdc10580a30dfe1c5403780f71e6e03845f088a70211) (ReplayFast.packedGroup 6 0x3e438b87012a123b1c0ac8f94815b046c54380f90e22474c40880b1015920462968a408c97192c68d8a131c9d192e408864b1b5236646d18d9f0a5a0b0c4ec464b8e76192c40d852d1232276469182c31a3d206e68c8bdd1c71192e6938ea90a422462059c21b05261b1c67780330c962e2c02080b30e16127c089806f02ae1c5c7b48f8326a22e9a24fc041006634b47668ebd2a12047424f470b91f23df2059cacf016601040198d2d1d9a3af4443811d19b21c2a325c29308ae046c07c87170e02192c6838d111036343c0a68e0a9a2324ec350936f010a46ac09f4d0f90360534a6e8d109a0f05440a58d372a123c42677ccef10d2346c7278e271c8a366c67fce552a120f0c021811703b647b2677c21b0e760be44f48cef0a5a36a2677c52d115f349c04388ae99c714b471a4cd1823603e4389872f0c96339c6688ce299cf052c0a78df499c736e44498ef099a314847784c9d88ae32742dd8deb1bee076c6b24c9d88ae192a328c7170236409c8178d711dea0f0c021865110b2076c7da82b11ffd321622b8ba8990304fc5d9c4451766135a45dcdcb1a8a3d747b088bb1d7531a673a8d211c86368473c8bdd87ee4d3a5d7d41f023639fc07c8da50e2e1c045c883c310b2357ca848de6972338740a58f2c971700cc6e68dd31b66376408e804300de076c1e192c295db2b3c57680b380de1c448e980b295db5d0c6964acf9a963b1c443937300dd2a1e08d8e7f01f237f438891d301622904567814f1a2a2a1c7104acf9a0e3714543c3f703b60f0c9d04a419b824e6470c40b199ce02c2509ce271b36394c45dc1592e85204667f8d99029e36b239dc121022a38ba2c8cf651bf240b40a98590832702bc01e80050526115c31387e11176204472e83ed032604c43f683b1204e3d9473e811b01f214b439d4811815e064c3138005007a22ec3f0829308ae1c348138f651cfa006429694a31c0e204473f4193807a05140c948bb828a1a1c0c94881898202ba3f6c04901a6020a0c9c08b03251d9e0608e1c8ec3395c2968eac8e1b2f743c98df08c97046cb5d81648b6739d42968e4283270aec15a8667050611d40cb9271070235e44b440af807a4f1c23884490d220c0c1828193065e5b543138293000a00f423884490d221a2caf78303060a110c0868193065e0ac42d983350dca0514176865f08ee4f1c49d8457015e1d9c45b864b0e1a0e1c1c185910c0656ec36287ed00b61d823b3cf5f1b9635147218ebb1ec644241e280bf1081192e3868591027e52c405e87610d8e192a386ce7b1cee34847168e590eaa0f1401880c7008622ea057c6270526001401e847108921a4434595ef06060c14221810d03260cbc15885b3066a1b940a2845704ca09b410d80bd015e1c34509876701f21c5c38088810a5243bc76394871e85284e08d80f90e22474c295852d1c2e3c9c0a58e17110e362a386c70d1c9e14a4728470d8a5614b475340af88e2110c22493c708ae02bc311821b0d220c14af7810d0d160a4c09f8099010a1084363870c815f188c10d84710886112434883052bde043434593c7027e026404284210d8e02ba45bc52b2c1d16ce3488303060a064c158832f08e2110c22495ef021a11dc9e3829308ae558445b81452daa146c0868e690b6604fc04c835b2a7a00943f681bd00b63ce43b08590941b0f14258476182361d842dd80f900a6018c6fb8ddd10b21c5a48ac9db067e27ca45dc1d5239922de28d82b1065e11c422493c70526115c132826d01ae556c10d80bd027e0d6c04280af0e1b1c3488f876701f21c4438d91d30f7a02c425a8dd48e1b046c73f80f90e221c5c38d91d30e021ef4058870d103605346f194871c19206e68394dd1b811c3670d8b9f211502be0578d1b1c9e389c7248d9b07ee055ca6740af815e0be617c8c9d1b3102be3aa81670e5a1ccc40d91d30e1a02bc6cc48819baa3534a848f9290371ccc3d28eab1a520fdc6fd45b39cea34841fb85b28fdb1d8488f8dcb1d762f7442047618b2216ec6fb8df31a1a1d846dc47c383ca07ac15b47bf975e0ad22aecd0f215a3e620c9c4710cce11dc0a482b90aba022c0c9473b8e2a4e8a2c8c11b01f244bc2c8464d9b963aec0ac8f608c9756ccad745bb80e6052c77345b39cee39d450b8e2d122a39ca2c8c1670acf031c0608d0c80a3398c7358e6f00a222da0c9c19300f60e0c4b4455d803e019c99f837ba4e225a20c9c447010625340538191071900f6002862703261a140f782fd060a1a2423b803d272a5b6c48484710892043423b86670526115c6fc8e7d1dc21c5c380814121ee35c464083ed2a0d08e63408880807b24240c982fd060a1a242388449021a1a14002829308ae189c1bd82650326189c22b8293000a1a14182868908ee242417e8471089204341bd83730cce197c9e396a10b1624ec45d8323065e151411c92750c4613bc36695bb0672178c2b2855d0ace2cec2a48323158a28f458f8ae3165627c407f8a110d0200f4440456786e6195426e8b248abb2cd432a8a13159e2bb413b8b9086f740ac7b28e7d024614ac770871b0f7a2e7c81342398c4e115c14981930d0a07bc34493c708ee11c448482fd0cce197c49d88bb065e151413680d7017a0d6c52041e386f62cd20c9c1930286164426286831212001414984570472071c0f18be703da)) (q (ReplayFast.packedGroup 6 0x3e140a58f168cbf0f3c0df93b08ca3210432880411b65194601994548acf390c7a38f63039e206a1c3ce95029a38d217cc0872939068e06787668327047408d81131d7905ce0a5815111323bda0b6ccf719e902e61dd837880fb39d481290151ff201f477640af80922e5201ece751cf63484735803d1ce102b60268082814740941df901480fb076c3eb40599aa2076c6a3403d8242076c1df80088033393c88a8e451c4e346c72a8e4b022e1942008c12f2349001605684710886112422386670cbe11dc051801900fa0354024803d1276001414984570172146c0b68c7b015e064c041801107620e1c0a18091267e02ec78781730436068c02c8e771c5a39ec7318e7308fe21e202cc8110e221c5c38d873f0f7a016417a902520364e9c7ee42f58f4a0fdc219405980b2032c25a9020834734846b58d310962359a0c9c4710cce050c3df40b9815a006403e80d5007a43cc34840ad803201f406a8049025e02b42618082815b01f40248019015a14d40d180910f7e25f414282812aea04fa059c2c305e902b600c812f29a601f2051c01900fa035401e862704ca09b417c8335017202b203ec627003201f4b6d80af007a001414984570346064c23884770cce110c15a82b917c204b43b0877f10221c5c38d87010f7a159c051816f00221e2429b80b28f1354248128eed2042408c80d83c50f111dfe4338e771cea36841e0852907ee2d6a2b3c005025a11c42218be10526115c408871b0f7a028c2b38170814737cc0518df08acf01ec22b8293000a204438b87010e22474c2388443088e11dc01e950707da0e340c882fd0ace529ca8490251dda4084506901a8ec334846b78d691ad620441e18529023e54420c9c0af0346189c00c807d2db6001422b81930f821dfc5f08e7d0ec235c20c9c0190f4e064a433c0bf019637c20c9c005007a0064057862700fa5b6c43381931cfa115c3b0c0b30dfe1c549b68ef4832700640978171017a001401e80af0c4e01f4b6d88670526115c34381931cea1d846d041938346189c00c807d2db602bc01e800508ae064c6f88df71b7237ac10cc3c303b621020c9c0310c4e0064b6d803d000a0a4c22b82b50432192c13f82830e221c5c2ce91d30e0224242b394a71a0254240c94867825e24ec22b8d6f178235c467980b103b61a1c6b04811a6da03e408f8eee8ec30fdc325470b8d0e30b2328c1db0011192e01880412a0e1bfc38a82191c5a39d473d8e6b022e33622b3c1bd04364d4a0c7c12f02e2115c6b78d710d0e30b487681db016101f60e3807d015e006401e893b000a115c0d187bf0cc2199c140827f19e611c4a25877f0a6a063c1ad82f90162404c81690271bf20574ba142f983ca07ac15d4219a6da03e408e8ee283e30c0c34840b1816234820d1c1430031064e776811305f102ce0598df8831f4f7488240b3aa12409a058cd0d1ade35a469880c5102102be0a08019815e130400c405180a2031c0678d6880a335140658f5c8033189c01e80510326052419a8019012202b40578761000a115c3288335015a01ac49d86e50d0e35b40c78667050a09fc14182af12de25f423a81f119920d9c1b286032c12071431192ac815b01ac49d826503ca1f0c3308667050a25bc4be847519920d9c30182188033064c057801900a202b42608149000a0a4c31381a3016102b600c80e700a200f40f587c304fe326a042c5671b9602fc6a2401980a202bc00280850031020643380ad1101006603e807900d602041498457080a0062042c0af0982064c0a4833500a2071c057803d000a0a4c22b86270dca1a1c042870d0166206c64e86c719a102160c981490c4e0cd437280af12121a1c028803d04ca07940ef87c30c46481c3338475294e0214363824d0bbe107a2c8c70b1ba502b606580c51a11021610d893b0d42064c9b78149065e0144035803d0526115c5d9813f0c96021405688670b2210c4440cd4b017e374a433c0c7019e0304689459193d2353c05f80cb1ba5063e3e1806b0d0e35b415b8669031e25320c9c051028a064a0d1c33500fa24ec37289091d31064e03c806b0f7e068c4b44051815e00f400284570c4e064c0a4888100a216443b095830ca339f414990271eca3bd4067865100dd1d860488049065e039ca518c808b23052419a86270dca24ec350936f01220524197886685f340945f8901a816739ec72185b314b239aa028c19302920cbc057803d000a0a4c22b80510166130c00c82930c4e099413680bd05f2164417c821b0526115c3b08293023603e438b8033283e36945c883c32316076c77f82b10a5a2eba3b0c11b01f21c448e98e7f0a5a294217cce5718425d9c49d876105f208d4115822f06b65744350927519e21a34155926912011d8610d87611b6234ac6308e3c8b233e646a98ecf1bb601bc990950881670144057803d02565d9c610810e8163115ca518f651cfa40b4290859080a322040c98149065e0cd4057803d000a0a4c22b86270d0e1b9461680b10e1a01446348cd11175014626184c501be020c0268d010e1a0a4c22b86c7016644a40288c9d10373d747b18ebb10230f0c42040b18c4e00f40c98149066a2204057868712761b94350936f185a0cbc149845704ca09b410d862300ce02f405995c10da208bc3258bb3027e0214056c0ad17162bb46a78dfd023a) (q (ReplayFast.packedGroup 6 0x166002845700b202047d68e5f03ae359414d81451f79020622b814504322f3a02cc00508ae051402c80cf010209347d98e611f82075c1fec29b1ac902060e9808107e235946e48a968103033c31583c3043238b42d9804319b90166040912308ae01643158e5507e2359202cc4571c860a7c02c881a849b18ac1e181db1cb22104768421983a60ff2040cf3b0c563d1202dc7930ace18ac62040198da6131426180050c4e006402d824d0102086434184c3098a1b4c126868708ae156c77c8e81208a40f47db88391ae5156e350849f86e60624408814884331a0c26184c50da6093434384b901b6014c24f80db00a611d4333808b0fc201ac10c449faba2529c0a28e81206241148208fe31f6e0a8c2bc8a9a849b55340f280af049a052220cc12108310dee54d858d153102b68f88a9e8103016c09080190da61a0c22b893b015a0dec2b8808108333b5c72f8d591f8e3f4c02180e3018e0efc0ed86f68103102c0e9814902421a8400284570c4e0994301833704360c6c978841901020ff614f8d64810302046d48c9f115d0dee49d86a1015a05243698005102102b626284c30c4e036c029808b0fc201ac05684750cce08664a6818303f60992056c68301b6189c002814506f6130c262893b0d424dbc029868708da553c1fe83ff04ca188c10c405b8c4e001400c80ad0da61314261814900b60794057824c80b7156c341805b093d156e3438f6a893f24ec36984c50d0e130c25c868308ae156c23a85710cce111c24f8053017a393c2bdd11510823b1a24fd5d105ce542c24f455b8d422042056c4c509861a0c35080db2a9a014cae880ac84331a8433496250bc208ac0c09754815b130c26280db00a61a0c34380ad0972115c10c84750ae2199c17392691ed6127e24f8ecd1c4e3adc7618eb91d8a156c14f85791565127e24f8f430af639547208e4d0ab60b0c2bc8ad08af7045c14f936d0e2e1c643c5876f01663d447a6855b1139127e7258f8d1e823d2c7c3829f058615e45444219a94e3e3c7638e4f1ed63e5c7a18f4f07724db4420829f05864dec38c4175808a01046db416d96ca2d8a07cc7370319016e0e981db1e89014e02681df0105006636984c50d0e130c25c84c10d06001402980af038e07940ef95d100b600640b680f9028a1cec067817519c638a47158035008a47a20bac0cf0086086402180cf0a5a05d210ccd1d0a5a00c48f440f9a69a03e20b6c3bb07860ed474f94a71d4903e639d80cf02da03e47178e5b0a5a010c0bac03523d103e639d80cf01f21f0471440f9806a0a647188bf70086458200cc4571c4e391472a8e3f1c821e9c0218117006a0b0c0ba80f918ba0064a4494a71c9903e671f80351c8a127c02c948a80b702bc0ef81e5038e001422b819300b6033c07c934d043210bc1dd83c3076a15ec7e494a71fa115ee14f8c391dfa0534a604219819e1efa07cc0cf0066035c07c857b0e2d016e22b87a70432016c3b380cb10823af414f8eb68ecf4ca46a0405b832600cc07c87190e261dbc3b380cb00b51d9e6968d470166350a10cc193028a1d9c10c47a7a22a0f0c1da94a71f211d9e429842785360a7c79f42198066115c07c871300b2016e4208c41236e3ae202cc00508622a5a029c93b0da61a1c26086830d42001422b862700a6016402d8149049a086439d84270fce1e9c01a87671a0a00246d38811a6ee0c6419b476780821bd439886ff0ece542468c47e78fce3a0c0ea8e5a8fcf074c0ed8e60884f109c1e18daf1c762fcc69447a79b3a3474020803123da542210cc05910d2366c7138d1b19fe391202dc0050c4e55343d387e1038e077cae8805b093e08641e183f11cc1086639d805904321f0471482991c611f06021852d07f647a224fc7e71c8a0a6471f405b82da016a10ccceb1b463a0c72d852d02ce010442c873282db14b454b405b80b2389c7228e551c7e39046858117078621643b680b280b303140678d9a80a71b4c262868709861a0c00284570c4e064c02c805b029202040b6824d00a610bc1e1849f053e35d477e82191bfd127e6ae8de51db608660a5884680a70864029849f0f823bf40ea8ed28f834db438b87c11bfe21646ef47c18e261cbc3b3c14b0a5a059a24fc1d303b60bbc76d87671bc90866019884104320a7c6dd8d332a1201048f6424d83ca06541328337293207ec31183150499086642080331a5e36d41fb804100161bc20b6c08102da4db438b8701093e08646a395091b99127e6ec95091aa105b6040849f1b65016e369845701b655343d3805b02da1f840e387bf07860fc47dc829b1f811efe29694a08ca30a6c14f8ed482db02b40b6884107860fc47a2416d9d6e3af414c8ebe80b70314a4d80cf0536373a02cc6870da6131426184b909821a0c02d808100b214b464240598102115c0c980f90e2e1c045c5816d0ca219f4214950700b119f60028a9682db109c1e195071aa1016e22b819301f21c5c019800501b6016c0b6857b8a5a093c45288a315622aac04185e7038e077c8c588492ba20f0c55786070cfa15ea0b6c193000a115c0568651085e2a5a056c1c7015a05b202dc45700b63594a4d47a784ca1f8419b862303be07f41a9824c8f13035461d40b180b6219c058477f9eca37e40a58ef48ecf052ca2f45bb8b7636e4673814d0d8e37ba3b0c9231c22) (ReplayFast.packedGroup 6 0x5c49b780052ba2526430d80d500ce4694666888108ae4ddc0bf8955005e108404b8137004654dc3638249057a178c4578373025e469422b80b107da49c48e2862701ea18ac93586551bc103d6097817101b2035405e91a508ae063c4fb864b1bd902c60df85590162189c07a862b24d6301c7e083f109d2241a07acfa71cda401c7f981d501e901f65e7807d0b660eec10c85668e330024097853902e2036406a806700f23334261868312461a840028627141e102c31097330e761c64363860314292966385859d0852301a385ca8f0e1629461958a2c94830cf46694a1588ea24ec41f95bb12ee0c82509c623048d283e004812f0a7205c406a807909861a0c350800506e611b48d681890cd24aa4310841f12020f6c2b78738941b255420f48af90d202b47828e0520a2055c4574a0ba3e20c9451e49f79f4e3fcc14f8e6c93b3188c94349238286002212bc25715f22bdc26e8b0084af095c27484db1655241e5538aa309ba2a9212bc257166923e61a8932691772adc2148abe91632a141958a288aaf155ca59899a915f3a24a2f8f04914b47c488948a394c2137453140b1a3e21c2a03ec0b100f92266236802b0719221e56f858d15b922063418c2c90f30efc1dc909290d321e44348e89053e3ef243cc86905360a6472f470b960210a459a40098d061c2c004486f8cde5c6a434cfb71d020a8c81847c1804a1f02126c033006e00c4692405180a20932433d0a107664262429c14d0296382a0c9c1931c4e045c7224847808e010c790484182aa053c78a405b8776016a028c0cd00a109361268050907300cc01a80311a39206e7ab8f6102b63aea408c0272b791f9e4e28251137d1f8626d8acc85b705fc16d82908faf053477c4719a1aa15c438c8900857f0afc81b8f1105863fb215fc7d71df20afc76f47d785820b147f147bf93ee1efc50547c1805204fa3dfc4e314291e9e4b4807903391e4e22484452c6d1dbe26d84e9141d00ae2aa802a8ab7156c2134175808605d22bdc17f005d156e88a91230ab615ea3b3cdc111f23c4239dc62108421c3620e83e3075d1c1606781670e621ccc37a884910dd127e066870c884f109c727441980d6264a00cc0190e19030e027841c80b30a7c622401981a2030a004c059093e102c004400f82361cea004c0050d061a1c00c849f00120eec02c8767001e1e4a1ddc1d903a2075c1fe8fb8801f1b4c34384b909821a0c00780610e0a0eec1df83b3098612e40028457208a428420c80790e323f4c10c8eaa8e33065401681772a15106602784c50986115c0418f2b1d564db410c871908321dbc0ee82f705863fc2382c7e70fae018422b87050f7e4db438c87130ede1cbc17b97710582053c83e86c7212d003e3d387c10fc2003c77e862b1df1003e00783f911d5003e22b8121001d1f8669d862b1a7d1f0622b8115008600dc00787c11ae618ac6ba47a78f4e1f843f3cf1f0c563c623f0c0310f821f5e81e862b207d1f0608a8043231a47a489d80ff15ea13a458f47bf9d3a18ac74f47a788ae34e44208d248f27127c34191150d061a1c02c849f00121d9c00c91230f261e9c3df8ecd0c563b1a3dfd1230f7e045c040c0811ed51efe22b8043001f00dc37a86ff07f252ac007929c8f4f115c6a888b11a351e4e7c687698c563e223b3c0cd049b03440648d4a814734c477494d11b7100f612680a28013127c02c80190d0e1a0c002845700a200247358ff71dc63ff40c9936d077e010c38b884110b20ff47d2400980320164028849f0d0e1a0c002845700b61d9c090807d049a00f442080091a611d9e7218f591d761f5c7b1405b87fa016a004c84100123ba224fc0590da61a84002849e8aaf2e240cd85570cd10ff60e3941d1a0109361dd83c3202d016e0e981db1f65016600c86870d06016402d824d07fa1cec7408e75019a075c23a86670892111471a8eab1d3a010c1df8037231a051464f9637250651921fec45707fa3fe406685b3a07a3be482283bf03b221022b3ced71fa61f5c7e343fd88ae05141fe424d80b61a1c7b5805b00321a1c3418e4f2246115c2d9405b80b2006434384c309721304341800508ae016c0408767019e064c126862b1dfa40fc02180e307761bdc0e381d11a0250747dc424d88ae1da202dc05b019e0484126856703ae18ac74f8e3b006e0eec0218dc923d1159e2b38e7a849b115c0a2824c885b5dbc93584dd180d016e02d84279c8618ac72a405b88ea111c88a912308ae064c213805b02ee542c2ad80d1085a3aec7ac8f5b01c64ea22adcc410c56206a213d12308ae05142138d6480b3006434384c10d061a8422b837303124ddc02c855b1ff23dac77c8e8124de04549b693990e26335c39786c702ca053481b455b88ae0204067876703261da4315855b1df91da60678ee301c614b49cc947b19ae05343638ff48ecf39ac3158e8281033d4c3158f6e80b30014040805887fb04841fe81d7019a359414d8f0526da4e6438c906b0ede1b1c17b82c120a10ff6812900303b60ff2040c17b06e6062435080808b6705141fe8f748acf0484067862b0786076c2d9890b120e47a2126c121019e09342b3829b0a5a2ea22b3c0cf1e16156e2968b74849b033c31583c303b621041fe8ee48103066c0ca92710ad601e43b4405b800a448c22b949903361e9c9388e5d00b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b14a328405100e4ddc33483f107b645f4053841f27ce2e3c0278e6487e30fc4216877f159d0fc643383f0815b1344ac340558a2a037c35083d1015a20ec00c96390c4201541e8840b272e05d4408885c8b771a849b79163063a0d44334957308a9015600c96390c42037c350862707a202b4265943126de20ec61e94a302ea204404c865f2b765b5409f94e9083e17340128055216e065c12385bb2eda189c66781c116de1dfa2ddcccf145902b6056855b003200140ba85bb24c2211232fc5510b3e4dbcb6a89068b77145405680df0d4224ec9b7855b02ea001436483390b16528c00c96d5120e56ec2cf85e30b760b6c43344839466136c51a42db929210a43ed4175862a0522056c55b0d4205d41ed80f522fa4e5c18e80df0d4224ec9b784c5234a333436484570d12528ca6a960b00f2050c00282db26d2091c28a842d114a02b47368ff313ee3b947ed8fa703a654e408e848282eb24ec66680df07a20064350862702ea167c32f800522c6201444c883f100e180c661465f81be05d42d3859f0d42156c49d936f0d92189c002870b09a2201c09d847505b6197a385c14301be13140ba859f0ab624ec8d28ccd0d92006435086270e16180cadd470b800a24ec344870a82eb1a842ad893b26de13148d286c9003205d48b1880529aa582c03c8005120e2a1c403417581be1a842ad893b098a469466686c90d120064a09817502861e4c483c8112b765b744804793800a24ec385c6a1063a4ddc3858793077616747fc8e750536241a3c9c3bb20051c2e667870b077640220bac6a112764dbc3138807063a582c1ab80672f2a04e4144807c81bf14540ba90e5187a2b441ed80df003258e431086a10d1a2e440989163134e519420f417580321a3456880df011605d4350893b26de156c3648145174e04fc3c98005100e11d4a5e82912d5256aa568c0df15a200640a286b310f12b4600c868d01be051404581750d4224ec9b7855b174e04fc0028793100e2b44a5e807917292e9e350868d063a0d4418f8669000a492403581e703c239925cad3a505211c16155833681bf1c142ad80df172a134461e886900321a844d7885190a21a325cac55b062a006406f90e5187a1b243508b918d1a026409889a7083e4d34b6a8c1b26dd219e5c88f9881bf037c382c1750291037e00c855b02ea1a8418a893b26de145434684c524721b24b6a8099102204fc20f80252a165b7489880df05aa32da0bac55b0ed200640a1812f234a306c36486a124720014346960b29aa01e45689249088e1344aaa82d52a1605d22adc0192c7105a638281690ab6219a4ecd1a9100a27625c5cb0917132c4426e8b0696eb0f6ca9e442d8c4e10b25b2c0cd1b552d8e315909096b707347f44aed946a0cac54b4ad18d1a52f49244acf93c20fcc80c4aa79302253c26d898e930324f44cf84e31301101606d914500d6101252cc1e72551283e6b88d970c5636424fcc4112e8d25265478afb15a6481451647e192922c4458084df16551f6e5978a97146a481456d47bf9cfa119480c476fa99e37e238cc6690fb61a322ddc9d313d626fc01c89da893f07a495443f18f7e1dbc4fc84dd13e90eee3138c070fc25dba157c0d70809037e06f8a0f12961a320e0c9e1085227a20dec2af255105d604c841e8033002455380190c421a0c36d86d12c1605d41fd818f252208fcae896dd08360f9404c418fa84a02642104175a5e20c54948938f12d100662878009154e189c61e826d0da61a1c341886929261b1c28a86210d420fc400c841501224a44b048175027e0f849b741758d42005409988f903fa09140e08c6f14b100661ed862704da143cb0586870d061b1c28a86210d42086420f936f0792100c0458145027e1c64a0d88f9229215bc0ca802f037a50a41d481750032127c0c7842d0b75063e680800f031e0eec2178c0700792ace4f189e91563139c557c4d916552aae27089e6954f1b6c8724aa584123d0a551c40b272e0f6c1e6885d06ca106a54dc3f71a692a261ed8601080d15be2ff856f2bc2325cad54a87852231bc0fd82468e9f022c05443e1af1a5df200cc019084d009e205802707c24b0238cc92327920ad438c82830e9d2a1629695ec94b319a40168454942b010c0b448a5914a27da507cb8f047e037a0c9cbd10325273e8028f55029e3b92491c923056903d649d80f49247309c15d48af92fa0ad243cc87915f25a7c579487990f22cd4440c4eb161121e627284e916210fc600486db07e121a6036806909951da6872960a8e33582c0a44655935e2d322adc70510f205a2213c4270ab611947c687691eb1192e14182b68b67011c0218ec48acf0f341b4950487f755d440843f18da614545a643bb87f6463202dc05b07763e940ea8ffc857f0afc2e783150da10afe35082cc849307b40574219a87e308a0c9c4452aea4e44b41418f85d20aec43482bf139d01f64a6807c801f003c0c940f5a6ee102a058c1ed2b05025e1a28cf880131a1c25c800880fb5c4c0174023a96a52c409f4009800a002409785390d061c64ae894990c36154c0b880d901aa02f403391a5199a248c44086a108ae189cb998023081615c430195bb142a0d4c03e812f02e2036420591a514b2189c216812f02e203648d2859d01e9008e38c8009025e14e4341960907525ccc2a986a11246) (ReplayFast.packedGroup 6 0xcdc1b893dd224a0d5c15582850506497c34686fd005e26b405a8246855f26a48e4416da19e05b415785bb066612e458384b9162222644a345bb855e0ccc2dd8a47164516ee4ea816c855f05b425c8323055e16ec5cd85f90dba45045598ae916f228045778b7e95672acc2fc86dd22820c8c4f18ad515de2c325cdc4b917362ba45bc865314012e6e25c8b07097213745884b8b93d22b6c5988aef8c1a3162559c5f90dba45044f38ad9164e13ec1a28891103a431419a8a9515034f5c51945bb82da5b442dd89d5148f139c59549d59132138426f8b0093a30d1457149a38b5249724a1c6990cee4a548cb4899a42e1a0c32d4851a71a190a32dc5fb0cb51ab63568b8a8e4b1834b8746ad956216ee59a854789c22c8a157c16d2da22cdc25c8b1309ce2d220e1c4e1165105b686784b9001e05b4587419996522d1c0c7cae10ca627ba0b6c00f1666003c26c8b2882d312e40078b45161e003c27084e717350216570834314d101768638912807317c401c403da2862242008caef14320d04540400f831e00f43138085066a003c13290b70da616ec629400f831e00f4313808504ca151c19985d70b8e06241b984012efe0abc3438219219e3974119978100221ab44d19203033206241b9945b006e11e4b6b805d001e1c940b6848f148e05a48c580970eda324c6358bfd016630620b6c16d03851c960c48bb917de11944a1416d831215442a9852d07e605b20e1cc4717a630a40e18cfa8d5b15442a9889919d10abe01e818f097a12fc115c22b043108d6a388b36831f02140c790cf007a189c13286250d5a1a7c19995ba845f2754a3789d0831f189c01e80850d3e12f413290b7066608ac312818f091e144448095ba831f189425e818f0457012415740b184ca1a7c115923b0d1a07ac4284085897208bca5c86270dca00f404286272b0602c40f5868c810b02142888491045e52e431386e5007a00443b08ab2810b12e40a280850e4908be01e8627045e123c288826504662dd425c8b4c845f12e401e862704ca189411994252e5e2d32115c235045e1622110c22b046a178210ed251043a08846f44bb397760cee19d8dc2837b07a40de45278a4e27a23c9d79f0ca91c1638287932da52e862ff9374954b352c5528f5c9127030444949438196250a495c609125520263338808934336f47b6441984fe10622b3c0cb134111b62368566972303247584b63867e1762568c33d1421270e2fc940a92df18645f1479b8bd61e6a44fc1d3113d21c61978870843308645d049298a1e4e3a082c11302091d5608d875487bb0f74b1e48a98c2e49da446c1e717950f8e1f1888c911f02fc447485d989e22a23ebc60b25b5109e333896e882f034449443bb8cde105a16dc7d7206d0b360a68eec80e758bc0398db9029a372a06fc3451765016e1a68345138500f60a284b900b600f43438689219e2d3460d8085181a037c892409996c6421a02dd0cf007a1a1c35785cb0b8a5e7c34f80990836016c21040998d0e02620b4c189006e516ca2381690dd231343c888c2807b051401e424d93c605ce26c89e6807b433c16684b9169a00f434f979f0d5e17142e581731722106c02dc48b00b505ce01e80998d5e5e7c34f8489091e240402dd36f01465b5201ec2cd09722d3419984b9059a2d3425c86831ada0b3425e86ad066a02640a187c1102201441c59589007a024409f80e726de109c5688509029e055460f82db182100f625c84bd10220e2c02d824d00a2063c20e862509260eec007842700aa00f204cc3350da635b425c8683059a12f423c848f0922050c04c881100a2003c1c5824d00b6109c28481732daa03849b7818928b6511c37487911186300423296ac82e754f41ae867f02e60eec6f742cda19e102c9cb8c0d271a12e41f084bd010a217424482cd10211bee26f89e68cff1bec33f834115c92ebe5d79010976730fc1864bafab7e3d5a5d3c1e903050b6e31582da972b0f34a894b91aa7e1aba551d0131dea0b047ff45c991e240621fec41d1742484202dc3fd00b5028e35282cc810b4dd49c685c9154500f604280a3007a53fa5c7ca35146613645174b658a5a4d223e7d0af271240b22afc7cf0abd106620c92a895a33394643862b19f509061b98189048208f4ad54acfa2a2454c2b945a1837e16848d645558aaa154c2eb85cf2dbd2a1e842908d2021282e5058d8507e63632505c3f707f2425a4fbc5c50b9a09124a4d49925520b8a364c6c918c9241e09d85188907120c51648a598ae1e7244cc86728f2136c592858d164d219e57d858d15f9211601992308af7013ca5283a90af520fe2f285eb146d1e761ed938d0f3a102a3edc18510c91e4e0a9814f1b8d1c2e20591ad24ed1c167678fa102b2376a326c0c90196409a1fad05f07ea35fa02ac0550c9902165b2808480ab339cad88ef08033015400c91b48d930fdc1f98d488cbf5c547bd45bb900a4a2a2b5cc970bc1156e64b856b0bc1101677a814d20250156287805487e303040638d16863f47c45058a9e81bf0c64382405580aa037c31383d1063e132ca1880192c72145436486a126de022c1e8813f22c60c742dd94650cd249a4ac5841e863f1a8402a808b12764dbc18f8515027d0c7e06f86a11276006402a855b028a1acc36484c50282022c34483d12946189c8b1831d063e)) (q (ReplayFast.packedGroup 6 0x198c332865d181606241b985512e060eee5978b0906ea2be20e0c0b50b8e1ad40e086630cca19746058316838326bc05ac0b5038223ec1dd8b2316121ad430084df15f10eee1dd80b49247182486e84ce91f704ec0e080b52a4a4f1c35a96b70c022c5c56d8b3716662cbc5848af9146a10f433c867106ea23dc54b88fb22a24c5411a48fb8ce2152434e8821103e2f5c8f091c104ee162caf78abe91ef152434e82732b5242fa0e0c1c10a320afa0e0c13b03811f365ed87cc91e71a745ec48ef9606137c589488589b6139458343bbaa9254941dd46ed9466103626d8a2c877711c42238477259625a20e0c0b507761ad430081c1081a2cb4241c4db160510362068b1509b62bd2206c519140a19e44d4881d218a120c206859393ce136c4f0440d895a28141a29643081a4c541ad85319f0214ac84444ad95b212ae26d8ad2881b2a5426d8a8e84f309fc17e964925ed070605a83bb03822b5c5908b1d13ca13ec1a296ed103a431441087d12a4a2c6447b88fb2a922bd45188a1127b2450c55d858b2bde2a4a0e0d3c7077602d4a9286b50bc618040e084ad095612a456a88f315e6278c4778b0f16262c2c51783450c125b3c21486792286208440f8a910fa21d949ec86310b1616342c9825504a257bc6048ab901fe09e20e0c0b50d6a18049e383bb2a4a265433c84f7081a26a47cd882303c61bb4298888503820d147bf835b05f609fc17e92f72d5e520cb2441c1838227ba442cf77110a3e2c4918392910b513c1f983251459103605a83bb278e103405a82bf09a25abc442440d8d6a1804206899596261e9e2728b02881b19e427b89a90d6a1804a928923072605243d38e5d081a24041ca899493531fac35e8ae1068a27ba4cac4f70cf2207c3d790e315aa23cc5858a91228628ba491c07b12d10eeeb5b80b483c72b542728ad2816b078c09d8923016a1b9458b8adb166e2cd459989e90cf218241dd8a97166e27a456d8345162e4be455f835b12b745dcb534947945e0ca456a4923816a1b9432040b583c604ec05a490783f65ba2463c81d10b74314375830a816b02d459b8b1713d2140c59b8adb068a2cd451a911b15b516e61828ea28abb26b434540b583c604ec05a42bf8b720afa05ac1e3118e0c7c05a91c4863f216c18f40b592fe00a4012855d0d464f1c141887907be17ec4838983080257f4a1480b4918f231c32049078d0a18cc31b85a9056617840bc9716918f231c2ecc5d90a5614b483448c783c6471430b83e50d4604e409a93c710f217ecb0a9703014e231c32d898313f25b9a463c6850b6216a4491488586b614ac29691bf2105166e0ea859a8cfb07648c54641aed23e7c2948f98857f0afc4638f9a8b731474290851f1f250afe295852d215107e698f928a83c707e40f186e5140e146483c41f98b72078c3208b23146a2ccc270832b0cfa2c220f1c5b903c619040fc85b90a8e0afc5844641966a16e60fc88850b72241c3204943952a0cac519488583f21b9418b82bf084d19067d0852b21650afe352953112ee11c20fcc64103f20afa42dc51d17c917667bb85291ee90c7e7bc852b20e107e632081f9063d16e628e85211f3d0c7e18b842716562d2458f8b9d0cf2110418f85d9153e2d2444286e527a22cec2a4827310b619cc53589430b722f545a0431f96562c7c5a4831f0bb34c548ee85d9158907e632082bf09ba2cb426e8317084e2c5427b8679127a221437293d1164a17b433581f90c925bac530860d157a486c593493d865228ca442d0750a563dea320c64110c72b6c59a8329146920666eb81571d95174e2e585d30c89170630b85c1242d0fe60c483f907e62f323a1c7430ef11f06410874397ae1bf6b3d90be8c832b6c5918b370ca627a2213c74310c5062e3e0881101ce062a212c5fb2cde109a18bcab117110afe57184dd15b105a62f981f70ddd02d64548e5d0c2e1092058c0b10cc605a4ba58511016906664ad899506ea24f20b4c0b1135e02d605a80b1001e0c8c199979f2da21b4c0cc40b58162175c05a80b102d212f425c951b2e062d3205ac511239102c605896d1016902c615f80b5062e04ec05845bb89d62be218bc513230502c605884b9161202c415f8337046e5544137831715b628d411a9652857f0afc19985ba8b8354ac20f45bb816212e458480b11646138418bc0b116690afe18b851701620c5c05a848f0c260c8c15f8b3686e34684a904317864602c405a9183166e206415fcb8b1645030e02480c2831f06e401740b5801e2ccc058c0b5066602c205ad0cf0162063c25c80b509122d343529531062e19a205ac18f016202d435284b910da2d32130c9550841063e058833302d105b6369916282d3433c0b440b1831e17040c7816d0da602d425e82650c4649d43668489091e4a6c058416d831e0984289888502d9098625c800f06e1063e0c796d104c100f61a2803c855f185cbab426184c2433c25c8b890972139c1918aaf14062dec3298aea84c312e4867979084bf097c1308082831f433c0078b470646063c594416d88960abc19b40b582da170405a800f166502d605a833302da170405a816d0972003c15f837195622c3a15fc44b0a260afa05ac16d177e05b425c800f219e2ac458786150db219148c1848f0c26122430a86d90c8247f435084bf0972172c2e685fb2c0e) (q (ReplayFast.packedGroup 6 0x460211bc189046d308e0c4952a933b06244ce4c0583125daa5ffc1892aa12ff60c496c297730624add4ba1831254da5cdc1892bb12dae0c4910096bb0624a98486d831221b25abc18925752d4e0c494b6811f06240474aa783124dba4d7c189295d26060c494bc92eb0624a11493b83124efa49ac18927b9248e0c4930c91ef06249dd48bf83124f0244ac18926ed201e0c488068fe3062489245e183121782334c1890cd118c63f88630911f0d1c563486986c60e6a1f1c37f07c51ec61e084b521fe4db2130c62104c11e4e530834915791d2e1a5940e8c8717dc32146ef8cde19ac54c405b8d6e016a35dc3e52bd10fe61fc8fba8d030d2c562466597fa28c2331c18905ba0d6a32ec34b14a519561a28ad488730f0c21c45d789fa248a2e7c3270ddd0d0e30883428b8f01245dc459b8ce623da2aac09b1741111e22392c68167045c059455189f24b52258c6df184506c630f81b088df010444744018d021ec21fcc0350b350f863398c7284730cf411c422b8be61aea059c1cd016508661db84b0833326045538c5509d224e20c4c18904320fe20c4c66303120dcc237822b07f2171cbbe819907c21ad2115c40107f22254027804b045606241b9865d0a6e1994bbe8554833306242a88198880306241b9977d07f2198c237840112620fcc676455597fe24d21fcc555135e06241b9977d07f2171c35a82568aab08ac2e78535097615522e7c3f9135e171c0c483732efa1ad432e86650fc10fe60a1822a87c3197433283e107f22bcc200c74b03110f860a3822a8433012410c419997360662115c8bf04550eee1f985d6845708ac20081491cba0862115c40112760f8449d840101620eec11590e5187a21a432a96d104d908ae1158401016214cc2aa422b9276100405885cf08020eec26484c70455173e43487928777173c200818906e65df40588551127621a40a283f907762bcc4d784d915ed175e5a98b5d16d5173e20084c103120dcc2eb86630b9e1b7c299977d09ae1f822e7c5cf0d1a2d5c0a289748b9f173c2e386450d5e10042609439135e06241b9977d0fc102c625d80b092eb06241b985511889255eaa491c4880350ec200474b88be1194602440188021d2c0c483732efa15441dd49358312154449a895706ea25d2200c18906e6175c2e384010cc633542a286df0a7a311e28387e083d307a41594bb58c4a2ed2622cc63191628da620c1fb04c5174e2e9968a8b67011c02188470b6614bc7914c3f9aaa30fa325d7090c9608124a6c94d08e12eee5dd8cfc8fcf1f9c4f74c3fa2da14625eccbd905c92f4e3528bd30c76178261cd0750a5241ba616d14b25260654016838a81ef0f0c1e080f68aa7154c35183e5265930a60078018984f325c8a6819c97e3073c5f84c2389761a3a10ec21d20263f841118df8984317349064bc18c2e54fc3224b5b83b62d6a435c4b90d211f6683b8fbf20ba21ac3ec4125824a047474547558d4a585a196c755065916962d28bc8865b0cb45e081191c4d307e071896c887318ac21c4c1b878210cc8e383c10965300e838847f1e1101e603c8c029833047c718456ba7ce07a42ff856a982304c42654217830e17c410b49c38dba270a1a1c34306e25a4a5a8c3b516a13036bb78b28981716ac94b447b88f61204783455f8bca157a2f4c58d0bd1248e22089228c7f094452e426984d218fa307c54b0c1e170a604c6810945063eafa94a50752063a603c5fb080d30064a6930c97fb094452f42158bd609440fa82148e1709fc15b45a7a71a1c2a2d2c5ad23210e9630e83a50b4a160a0d9c5a7036506c60d885a70b092fde2dc868e97e704a49de4bef92be1a2a5f2c58b18412f8e832906308fa3c0a5eec1bb27052f6e336866f15212f66aca82ea8d8309cc3604bd581f6121a5e9c1fd04c52f46340827723c1200e6038b3280bb0d0c02e8802935319bca6d491392261c6686389a88e13308434683030e3105fe0bf870884eb15243388274979f08041468182836706cca5243f587ea41b203ac07520012f36ba9968a813302648094bcbadba46b471b4bc18eaa0cb47284bbb839a075c7f04ba187e202fc6ed40ad81de02b2174c1e705d1199633286631815251e0f38194915f251c5884811a58a20444574aef8cb622a49ab96aa80eb48547dd80751aed0e3e1c78ba125611c363868aef2a811c3630b84212a82168c3864bb9811251940da802e97372e6c4b38b9b09ca253a4bdc97b05c92e9e20d954708392e7614482e490a317ec4284b9b89ce13a44984b8b868a2b4a5c4c22106b92dfe2e685d50c852dee09494ca96f32534963802e9633383c789814b1f012bbe1e5841c95d741c42308e8c914b100c4524ae98bda19ac9a24ab39ee2117c2308e868ddf19bc13986ee955f56b483f4a578cc20b920b2c11502c9291e07196ac93530d0c8de4531935214c250cc6012bf92846294852b1a9522de45b8a191eb927564ea8a10943314a47af4a1195864b7450c49d595860cfc4ea4a038512266a008c085002107060e085290a563df2500c3b9213d27e66c5852d1a99277e7508f970a523e724eecba7276127561a589dc935314742908f7e92d3082c04393f091f7178404797088383420c2968f7e816b02d44ef834d14ad02d61a296fe802b02d42e386b5038223ec3728cbb002a218a47dc1c1016a) (ReplayFast.packedGroup 6 0x409c29d84b7025e269c07981c70b421c5c8c583c3205d02d625b80b50c89287e488901913470f1c20194e28e3f244480c84571cfa11848158535079a1c7c0a094130c4a544c1ed840311891c7e488901908ae39f4230902b0a6a1c7c23c95148e3f39f4230902b0a6a40b46fc8159204e200438f91d52a121722488ce7d204e146c0a080011ae120462e4877fa6c654222e4c1411ae1087e10f8544880b52ec038421f9eca045406390270a822d94396872f0e3a4754389821f1bf254246b881451cfa4024071806f28ce51a414982a3057a3ffc7da81311779087e10f80c7022a2d9439987a5019e146c21983ed07ee39746b842f59dea11f463540c782c6031c3bf8ef5029e40b4813821f13462444084840502d635c417a87328a7f0b5462f4405818e3bd40a7902d02c61dfc2028c8d01a65234a328415047a39f480f874f07da31342e44423806639f210fc3b5082a407a063c21f084640b40a981551bf2404c0b1809101ce545c73e902b205a14940258a1f018e14fc2308a9716124f1c40840c7828a35c406384611751287e73e8fff01ce40ac816852502c60a6c80483152daa14fc23093c71611108e10f902b0a56087c8158a1f0936407c73e803313460edc023891123d2087c50f84791cfa40ac2308422943f32344e0421fa946087a4d1c0cf204d087e4d19013143e04ac81681531bf2039c916931727660b845108d71018e087a510d465219e0d3cb6a421f9cfa2eec8168fff0066407c02389110a4205ac8f4872f043e0ee41d98fb5205e539c80c4a1f9346381c80949a382aa528c8164911823639f22fbc5f704ce245437186951346244491f92a893f72bd427f89fa93131b8c29d498589761b8cb3c4959930a26244ac8a7d1121259e4b3898f09be253a48aca21122a16bc2d886e3143e1512510d615122a16c4bad80a712bd287ebad8872922b1b8c8c246cd81621a42358c6230d990cf648a834b0679122e245844b091202c425d84b90836172c1ed86b11699286e23084ae939b43c40bb913f0b05272e54d8f04939337a41618dc6938f23dc8f349c1a496314a4dec0e308ca03ca40bc5f30dc2205c108492980964952475c8f70221239e1c492a08fa7549451b4279887e1404982427595ea09e455b96d115fe182413a8af3145a1f4c57d88d72a4a2b4c19196588fa75b4457f8005151e28b447388eb0cf21a643e98af909ee1fac40f914318122b4c22087d782762bda3e9d6d115fe00145478a2d0ff21b7c260833315a60cfc3494275956e10f43e98af90ff226ec191833315f628b413a8ad28fa710f455b96d115fe18242548b9913c109e657a87d704f25b4457f427995a609e45798005145a2a3c192827312522be436f84c113765b943458afb05da1f4a494c005151e09cc516832503ee19e427b87eb103a4314188427995a609e4433cb8b13c109e613c8af90ff21b7c4dd833515f628b401c8a8e84f319e427b96ed103e20743d790c522e603ec13c8a2d066a219a13cd525145a09e4433d3d7151d1f5e57a86790d6e0ccc09d960d2d6e1fe452d8a0713c20d3498188210fa22bfc52d86b52a4a28b441f85c50f362dbc0fa87d710cd063eafa804f031d2446371856d1336496c1b488952b9903a608880e918b90d261a4867b27dd11a627d8345064e11a42db880d103a42f2438c4430cd120be2228c548dc317cc355430b830a5c4205ac50f27d2169a047c909143a0c2cb81837d06e65d6c1ed8c070dc2185c2fd80b524f229545328a6b0d4a2d740478201005e21c4525882f21910c2e185955914d50c2e93c90e7007628742f98a6d14ca29a452f86450c1219e433586490656001452540b5a1ce0c2c49489bd122200ec05a491192222a2205ac30914ea272c53f8a830c1202d44e086590efa1dec33b8a7093830c940028a4c937b0c2c3708a6a92530c2c4948a89144524a618590e728ca24a450f89bd144a288cb628652861700ec1859279138e286cbad89cd143a0ca432989c92456218461289c0939b0c244e68a7b144a19fc3fa49c78076271c51285e703ee173c0028a4e938f0c2c4e383290ca627124e3c30b138e5cec4de4a1b8612004453c87f51441271e0028a1a861700ec8738a77138e31ec539861707b6301ca3292450a1629bc33c84ef068a1af440e90c50dd60c2c50f4c7b868a18241158a1e98e717349ba9193014e50a42ee4c6b8232038c400846126bd24f649e8ad88c8b19146444c69ae162b92610cc21048d0f461e897532ea13196a12841d0c3a5b72631c5031e2519163228b2d0a062c5219ec33d15c93186958899a8c8b140427f8b20844308843224c5da7fe0ad24aac34d14c1113e30e92b327fa0eb4999844f12a909662c6825898070d3452d4be392e22d5a3e9c58b0fa511ee5f1847b1805309e07f8ac4831306246134c3f831230fa5e9c18917a515ae0c4856a8eab06243aa4bf383122fca600c18918011c260c4870885bb062416e4b8983122e225bdc18916f531660c496c6920f06244834c5783125ba22e0c1890b8131560c493da91f7062447d418b8312062a110c1890441028e0c480a28adf06242b7455b8312156a629c189299502560c48094989f062463d485f8312217a101c189040522b60c488ac914f062445348bd831222f2626c1892b55238e0c488e290bb062442e4c458312)))) (q (q (ReplayFast.packedGroup 6 0x12436e899f2eb6253c26d898f07ca5a2a245c0c3091612dc36f86e3123e249c2779197103a1bac283890509c223d400288972192213a25bc0c30a1e24ba245c917009e013430e8588889f459428c443185fa0b9a215c86d1131108eb1690788833187420c967502560f9c20d85db17f91066985861d0d06122a1f8c929089d0f5613289b501690ece811851d20410ddeb998b2886c725f4334433b875a4a9a17ac6752be10abe2738ad4855b09dc33d891285472e2c581429b8b22214c3b3429983ae076c317405b80b60cea0decadb0ca62cda0d4c4b90031068e2898018832f06143e885ff259a1e6a08bc35517b904068cd81bb2172187c9e981ff075626644c98107263103c61ea85d68167130c23b868b16e21a3a011c97505d5006e6d880b3004603c4704804b00361d8418a88d0803702cc6ed801b022e0fc2059c0f10286382200dc04b1b8e038c019811500360af4a2f810101661c8a00dc033003638040278e15009a37a40258dc700d201ac183829300de329438b847f17e2387c3448e2480470c240788e09003638040258dc700d2019c035806d17d6045c68b81431b62376c2aa81970e0a1d8401184d10346260445a41a3857a03fc1ab835b10ae23f20cbc11301c644b4a63864d0e59045e07881451c11042693580b481e303c46ed81411a2e013c70a804d1bd2012c6e3801f1b62068c6f38109022e0ddc71285790b0e245a08bc04b1b8e01346f48db10346379c00f806b032e36c40258dc7052601bc38b87cb009a37a40d18de7022603c46ed804f1c2a01aca0f85590ad238940e785790772237c2ca80b50c4e5b6a084cd17022e0a4c08441178096371c0268de90346379c08b923c8213384c0258dc700de1c443c8804f1c2a0d8c1d9804b1b8e006c700804d1bd20e5ca4a81091c49068e10689b2822f384c0258dc70226038c0278e150ab2119466f80f281e3068c0788de700d6007c0ca40f18096371c08a804f1c2a01346f48035039236c407881170e2d068e0d182930096371c6d8806f0e2e1e2c3898033022a006c700804f1c2a01346f4801f283e2fc471281a91bce0ab40de86f1039602d414c8e1305361564232889c8537007c0358196853315a4aae41bd809e38540108beb07660edc7098e1f112a4dc20d4c2930096371c6d8806f0e2e00cc08a804f1c2a01346f481c9022f212470e40b3809a37a40278e150096371c0898bf11c4a006c0d48e00803701340258dc71392006c059829b1b6102ce00f806b052650ac0ca8de68037006c0258dc7009a27246f481cd022e0a643b682f6803702cc14982ed003e1a3400d8e1306ee3052059c1bd0096371c0268de905321db40594299809e385470e83b5009a012c4e488291b8e1204711847f1c3e37a40e68117283e21248c58ddb0a6a2304218842b11920abc45c41bd9c3a013c70a804b009a0bb46e384811c4611fc70f8de9039a045c05982e70eda09fc41381bc80373874025804d1b8e013c70a84811c4611fc70f8de9039a045c01b801b01661db40dec8491bb614d4465401b80960bb402682e7003600840de82990832379a0dece09285606f46f3429ba6620412084c47f021106a623081098d12387a078c2a300dd031e0229284816b031c7b284231dea0424078902d02b237e406a8e7d016a06a4230960b205506a60638f6508463bd408480f1205a05646fc8e7d01c602d40ad901311663ffca09823f1fc20b0c08b8bbb043605046b880f30e221c6c38e873f0f0204140d48479090213e427f8575203e13b48d687e881e30bd414d901f018e3d942118ef5016a39f481383b501e237e4a6a902b08fe1184294948481e30a6c80f80c71eca108c77a8e7d028235c481383f711e240640a1900902260bd408480b5191a055c3bf95092026118437f902b0e2a582c3f180f128d20a4c7ff898100f10bd606384b71ec90a6e0638f65096e031c7b285c9082a37e473e829b08c240ac247876e8537031c7b284231dea044c38f4109818e3d942118ef5021240ac08c84b71cfa0a6c81682f508fe407c2308141082a35c46fc871f8efe409a17ace7d018e3d94084902b084631ac77a429b9cfa042481580c71eca108c17a41098536031c7b280b50e3e04223b7c0c71eca02d422b8d7d0f7d1c7e81380c71eca0a6c05a90f307ee031c7b280d50edd0a6e7ff871f2012031c7b284231dea02d473e829b1786577c4dc8717057a2a8c7f08701204e1e246b880d92c151e2604d85672a1201c462f8df88e3f031c0a18f64821335c406c90f2818f031c05a810913d11936149871d060e0af4a3344b788463bd40718e7c884739f409380b5191a1e24a0f8df9096e30ec06c885f204e35c47ff811d245a0b845dd8423117e40aa25bc4b70b43049c91644b7816a2f840a08143096e433c80480b5191a1acc35688a7238912de143918f064204ec9cb8256884702fc018920b2a1108a63c98b2c816b02d477a82292056108ca518540884708a48158535016a3bd42118493109a1072211c0b517c23bd2114c4a70a8a129c29d80b51dea142c5f0421f84521cc205ac21f1cfa409c05a8df90e3e044c0718810816b1c7c813851b028235c43268e7d0226038c05a901f076a103e1fb84332bee03ca05ac0d51cfa038c08981411ae2108c38f89112032010c20a840f205a287c87380b50c9a) (ReplayFast.packedGroup 6 0x32d40ed83c50b2e1f943b882f681f315342a4846306f100de07c81071956077c24c844d194e00dc06280cb17be171c5e241df85be077a07cc2df176203e401b8ca70796160207ccbb11956033c6278c34806f016465783b7008e0e7c16c8c8f00be153c2a48037194631fc628803517f21bc414f80f8806f016465783b7008e017c2a68549006e01943c7837908c62fe202cc05905c2319c1cfc2d9191e4bec0e9949918a10b8602c81cd039e323c3448cb480b3524c15e854f0a96016463381a70e8e1e642a6847909260e7c653405980b230d45f082df091a077e5d88668823b077c063411b8926329c023805f00c20ee4a7d405985c2328416c92fb191e2fe415e811d00b2328ca49849119660554bb8872d0e621e443b5889f18a2018408d405980b211945fc411d819e32aa02cc2d9191e4bec16f8bf9176201644cd812b091a314a08dd6851969016615e913300b23142030c54d0a9611e42498ca707720e6a02fc05f186a046c5fc405f80be1684030405f80be32bc08f8bf880bf017c030cc1302262fe202fc0e7057a018402f854f0a9a152ca0293b308f2329c1cd87970e8a069c63382d9191e04745fc485793d2279c26e89f090a7415478081591c05213e58b8503166d210e3528a5704690a2e145866890670e24469482986a2113c9f644a18896127445684a08c831b4c66683f118521902413c5ff0fed000e06780028e07033c542400d8086074c14f8c8300de1c0c38b800d18ed2046229802e84570d1411547e98bf61fa2134c6170bf609a490b47e9a852464a3e5c8ef0fd255643e547e99626136459b47cb96920f662708b1287af0f5c1ec86e68c7f0dcc85f444988920a3c3344559a0021b1c802401f803e0cccb5b8b0e803f007c46b8b0a842718fc517401f84262c4c51786270da605b4132801f14b9084e3e58b070ab228bc2c68b0d160e13cc4f187e910421d4c109888515e51fa64f1917526022ae44558a5c8427162c34f87e904a229740fe82128fd31804304869f07b6084ca5288e303e6067c52e834d044d179619995488ab313cc2f288110fe61fbc3e290bb2dda5b3c19c87e90ab22c12408c60927b218bc5798601145e09441ed88e314b91fde1ed88e28fd328bc9848a908f97008458447bf89e614044f44371ac860d141b8479b87b6445c2f046438b52190a311c6230da61e6c57147b7889604e400d479b8f3613a456d479b8db6188a382c47111aa11da2c8c591016e25bc87e8c208d97137c26d8b088abb1c1403f855c8c47188c365851500762b6426d8ada8f27110c16e93928e33433c59043638e320d8a1f1c4ef07ce281a125c24b07c616223c4c345185d1e0633f87b713e50ba60ee82e88edf06d41ae476d84ea2c0a362c5d50d8a44aa1f8c6d30d650eb628583f10a160eb220cc26501690eb61d684188ecf0f041e290a08ec340747e78b911b111c7e0958c5286c71844b7a405d864a017200dc01b06c5040600d81008167006c059471580362f8a130c01b04c11c1600d8bf68dff006c50646a7803625322d2c01b0b49193600d8bee8c1f006c60045db80362de22aec01b0ab916e600d85b8802b006c00a418b8036062a12fc01b04bd109600d842480fb006c03e45d7803621ca2e4c01b17d1165600d8b708407006c101413d803604f2050c01b0141164600d89ac8b13006c4ce45878036265a2bac01b132515a600d898c8ab3006c4c54555803625aa28ec01b130513fe00d897e89db006c4be44b7803625e2245c01b11c9113e00d8976886b006c8c8429b803625ca125c01b12e1072600d89648343006c4b14199803625820cac01b12bd031e00d895c8127006c3fb408380362542017c01b005d01b600d808280d728444fc406980360cbc472406785620522027c9090a3101360a78dd08097598c227404989ba303201fcfeb058640d200dc0690036247c033804f009a0124035826d016a2ed4681402186661fe200fc2510169006e010806d0036007ca62804f00925a2c1f2809303320684419401faeb623b200dc02100d23a6c00f8293004201a4843804f21020ed4024801b018a012c78b806d0c4e01bc38b87a5086e13a421a401f804201a4843804f2102012400d80c5009a3fbc0258f1700da189c01f801f00d63a6c0198113018e2d440e481951f89031e0279081076a012400d80c50c4e092c06387a309d210da063c04b1e2e044c019804d1fde031c2d49090849748f47e2804d1fde072401a804f2102012400d804b1e2e00fc74d80c50226391c2748b5083430d3443e40c383ea183a010c04f00920084277841c804300840368049009e5a2c1f2975b0186254c0ccc4e31321030ebad8049009e01b4353968b07ca030c287819880db5b444934021aeb6013c309833900d20084024806d179a5a2c2c585a907ca0e3412581a1244a06620d0c967034224e427089308343138c4ac40698916068402780491116030c361806909161a9cbac819880d312dc034891f0916243436984ed125e0a6c06184ef00ce013c026804900d618241368bb51a0637c47ee88ed2d121fbc85d96cf232e5bb4111888922ca220a276c42911da0a6e024804f120255240a2937480d312dc24580c3136e267c27686c70d8613fc421806900ce01240258171053513fe027804908525d5c4a744ed89161b9225bc48b009e)) (q (ReplayFast.packedGroup 6 0x108c4f44003a0de11e40869075076e03847bd812300c241e429284b30f661e441ce839706c2230c83087b90f4a0e548938cbf019e000c21b84330b1e0fb483d83cf10e20e2a086c0e11ef6018483c8521020e03847bd806120f232fc4f48155117e4162083c06101c2150207cc0e11ef60184290907881c3038483a8e91023e41bc1e0806120f2148c5f0847909661ed48ea8141109a3604a848e0881c32f84249906701c211e4837851b02821e0c6c040e18b42018483c80e113d2147c83740e197c212340309079197e2134704815d05ba4162066d26d140d0186066903500c22f84a51847920ea049474881411b02213470480bf08c241d48378c3907ee2e02066ccbf115901867bd8061294614ac83a406180c25cf407c9067082a528c83a80cd1ef60164a0f80e081f3528c83a83b71ef6011c03080592e7a038674880331ef641d409180e12c5647a405cd03503a602e2070cf7b0246087c0b540b981723f0a030c49120ea126c8338f7b00b214ac7489075076e3dec091847900c103361e0906e818f40d41499227018e41640be871d0e5a01640b240c784360484a4c8feb05860734390873102ca03340609009269a3822062c2bd0586317c7f540b9a06a07340ed8feb18fe41ea050c41520cd00ae05094a30055028683783c301231a2483d402b9e1a3a441e680651ef60164015848f20ce11e408980e300860bb401a8185079a32f465f80130fe21a24137907b2a0a075442c8361148e1ba460f872308b6119c3c88103073605342bb8579058d019608980e30086061429a8093016a050435981d11b0201c40648ce10dee13ac2728a4480573a4483783cd00a63dec08a8043006a061402c8cbf00be1a2483d846d03aa216438195050cd21c5c0a6806f20b20a4c4c0831d0055017e7488185206a489c9bf89b080b3033c83740538a6a20ea022c3c90a6a123c41d404187860f0483d80a120e900de0f280c68027016400980450291004e0098091008a30d40298ca3006e304c5d880d30082053405d8ca104821d3a020ccab008a30d40298ca30a5a01046578bf9006e304c07180cf00be2d94a3d872f0e66115c39b87a5018a329c1b294e307da2d7caf28063196a4dc434480b88027011461a8cab006e304c5ef814b17f2038c0098087178a00dc60980e3008a30d45ef814b1956033c0298ca300be2ec42968b6528f61cb439784570f221c74389944900de11e41498065194e46b4a71942926ae545420994a507fe457c2b740c59956011461a805f16ca1cb43c880658a9a152c1da8398808b01046578bf9006632ac01b8c130086017c2a5854902822f1465c80cb0d0e1a0c0328c8e808300dc60980411956011461a8bf900be05045e280cb078214a4230840e8027031401b8c130086153c2a68012808b32ac1e080371826033c2978bf9008a32cc23e814f23a10116019804508c200dca608c12808b00dc609814b008a2f7c3cc80e1082a329a070c54d0a9611fc1cd405380a632aa05ccc8f031a3142029cbf900a615342a484650171019665a81db2a19014e5fc878f0e3600dc609805f1379011601b8c130086017c0a5814d17be32849a68c7d019a01940eb81cb03b207446478c67196a31440bb82d5047e4a7a020c0e317f100de01b85a1186a00dc0209481195d0106022803717f20104651805f077a118c07c87870f6a12bc23c9176808b00dc5fc80411946152c0228caf077a149423180f919661e143c787910e3655940709177123611e44348ca6808b00dc5d889c6808300dc5fc8033008231f465580d100be1684947948122ee30d46478caf08f214bc0eb83c100a61eec3dc873d0f8e21248c5818d020e329c0228c51196a319c0bb94ee80b300cc5fc405380be286a020c0530082016423c8c35195632bc29783c1019e32bc61a805f17f201868f58a1a80b300dc8bb404180a630d402c8c8f195600dc5d8812b079a010465a81ed049210d45ef80db178a018447b810c80c3153423c8491092632cc65382f90e1e5362020c12b019e00dc02f854f0a9a076c1e1806118a2079403680af01b62f7c5e2804100624e6c043811b0dce0384086406183b600dc01a811b25a1014e02c8c8f006e014c65783cd0142031c08e8cb516b6079462892d1006a152c2a4806102361cd43cb405381ba049c02c8c8f1956017c2a7854b0782043c029806d18ce071c0f681e5008a32d46288107006a1f7c3f287c700ca1cfc44d80c5034a2f145ef821b28c5043e1e08127006e15342a583cf078e32d465381070fbe1e441cd8479021d0166094922d006f017c02c8caf006e319c0ef812905ae32840d58ca3034e071c0e781cb196a31f421a80dd01ae036c6558c3517be2f142978151044624620d3c059195e069c1e08caa834f0af42a7854b006e319c0d3854903be1d1c3f2874517f200cc0d58ca30252011402f86f3017a16542cb8cb483572fe402c8caf077a077c16b8ca1006e319c15e854f0a9603e43c68745034e06ac0e5821b044631f4a9d8bde83bf00dc6338059195e0af42a7854b191e07340d387410f0e2fe40ef8ca3077a03e20efcc8f006e319c0e682bd0a9e152c0d387410e6e2fe40c68c5125f6016465787470fca041c62d8cb4831b153c2a4829f0319041e2a5854903b60f142cb403785b2323c02c8caf057a017c2a58549006e) (q (ReplayFast.packedGroup 6 0x179c33686790c9204ec41a4125a7ea141c462957528525c14a9f840b02825194069853d032a04860d896dc81df4fd4283808b87ca1a8c2ff92b5232623142039575011603bc1c2893b0b0e54540fd9464823f4abc5aa873a823b31841c9411b84865234122410fa0023b941628fda82134b9c1dd909c820b04144fd8b6081c7038c2cc410595ea140c27e89f481431b8c08496cb021e041408486e3012604b405041058236041437186468237042426081158dc61512088c123239d043e08486e32dc904260878109122a2bcc08884e3160e48a408a96292add045608786e30b46191a087c10f02230424b688b10821f042448a8af309c62c1c37189850c2e141c19889892aea0f441d741098212131c371810f0222175c2d886468223245422b96d10dc6558c3f0410f82121324263825f122a115cb6887e12a7655ba086d05308c23a12084c98908ae5b4448a8c46820f27c427589e0820b16bc2d885d6820713445ab40c981a203246c840f99052248a079c2670c8605e4aa540e184ca0422001c3370005033e4f38abd01fe2c52001d1c50005032e19c8038818f1a8c25040c58d3a2f4205cc6a30f6d02ce3328b1c814301ec0594091868a09e2037c30923c90196142842480c707744e64061876e1d9a02fc6a5089101661ed88a4808b1a6c20040418fe20ff201fc55b033900ce041820280575be432a4013826e00ba006c369071d000e001811d000605046c080cb20dd000e0068c39001a41d40018f0d1d22038c02180130056525c837402b80063c3474880e30226004c079871b0f7a003483a80630969004e006810720e900360018f0d1d22038c0898cbd002600dc28d800d1ef60164015803328f6059c396872f0e3a1c4c400946700de10f433a827105de500c81a875b0d120a940ea907a806700cc837802b006e00347bd80590a36000c7868e9102260ed41e1906720f6059c396871d1002519c23c803e806700ac01b800d1ef6016428d80031e1a3a440898033142900ae01b800d1ef6016428d80031e1a3a4408980330086197c0a6814f20b241e49a6906f016a01040228c0f0dea291c81a87a308ae11940989061079a00ac3448fc320f6079c21c87ed021d01160068f7b00063c34837814f20f2197c1da80a08083072c0eb81d11fd640d429f8fc2801b00dc28d80031e1a3a440898033008604bc29a906f20f20104b0c815b01aa4164a098141269a08fc6c080b51fd6032c1fb80010396567483083b50786419c83d9395297640d47e180710019010601b853520f241bc09780031e1a3a4408980330086011438887170e3a1c04400848120ce0f240b785d7038e05046c080cb0ace462c1e18041080a41ea022c0031e1a3a44071811301e626f422b9061079a00dc29a906f02823604ba18e09282618945ca927707b6100a01bc03720f241bc0018f0d008a3dec0a78526808b535401b907920de000cb0c851f13d100de01b906f00063c3474880e30226011402f9413028238243bf8d8080bf011401b906f00063c3474880e3022600cc7bd805f0cbe0534a9d9059016a105407990670e2e21240e581d703a23fac81a8fc305aa4f3a02fd06f1ef6033c01b80031e1a3a4407181132991011602281411b02000c7868e9101c6044c01b80f30e2e1e2c83780cb025e010c3bf8e0901aa105483383b519221bdc83081c7079a01b2022c03720de000c7868e9101c6044c7bd80cf008a197ca64404580063c347488f7b019e086c0718113008603cca6487170e2605343ab872f20b205ac119823f016a3fac0e596ad085e096a01bd06f0006024401b865f008a034c0a4404580063c347bd814d20b2197c9a680b5029e41e4748811300664a4420a823f20ce3fac0e588490e6614b45f64037812201142528036808b000ca6a9618806f115c748846520c20f3441d847920de000c78680e3022600cc0229067076a00dc082896d0e46038405c4037a0de115c0229067076a3a442329061079a20ec24484790122000c78681411b0200dc7e1806500bd00de1da83cd00063c3474881130066010c01b80b5018a41641a382c1082e0182062c2bd079a32fc062868903ce26bc92440c580063c347488113206a02e4062846f1c1102467488091079a0452048c45720de000c7868e9101c6044c048883b08f2040c39180e1018e3292070c0031e1a3a4408980330086024c34480b520f603441e1867c818f0a4c0018f0d1d22044c0198043206a489c01b80b501a2075c8c595030786418462d907a8123115c83780031e1a3a440898f7b019e2d94396871d100211e4608903500063c3474880e3298e059491380c70e5a1c74a3382bd05864f3c7f54061812240d201fc2bd00063c3434490fd007d000e08f8e9101c23dec0869075024603e408d806120f2000c704842311261c1ca3d400380c241e4070811b01f20434001854316125d3407396d702225554503411f81c2047602c8f7a8237041c0869074822b1194830410788c23a42001c10d000658ac001906120de018483c80e11ef6043483a85250246033c23c83f31701000e030907901c23dec08690750a4a11e400183ed20de048c0678c1a8007000c8338365078e03847bd810d20ea048c03090790a4a11e41c5845720de033c5c081071cba043e1fb8d80820f0184083907901c23dec08690750a4a) (ReplayFast.packedGroup 6 0x9cc138899b023a2b7c55a849724c25cb434291ba8547167c2c5867501ca084430486990496235c2fe8021010613bc35786b50d0a0c8c35f8821103e20743ee87af218a092433c8bf5087a2b6c56f857d2af64b7c8b9819f04de573c55a424995ae590c51842118496235c07282932da228fc57285eb0d3a09cc19281f727ae1de43bb874d054601f458982dd0422452c2cf824884232c4c33a875d147e0a4c0c28211054a26d4176826b16860bd45908bff093e1a4216ec0210526235c151807d162617f435a86af049628fc57293d70eee09cc34e80e50d3e003c61e88d30d062c841e6914b05ea30b464b910f168501f62fe86af0d3e111409c813500fa4f1c50186830aae452a151c021166e146459684d909b62c4c581883311cd092e46b80e500420a4c1258b3705462cb426c804f16250a8e28885fd0526039446b824b010619fc19e8ac72a4e2d0c51f8ae503ee0c94139869d0d3e2c8462c8625174204d4188807d0eee0bd4589424b8042020c33f83390bfa13bc04b83452a4e2b6c56f919710421f4412586b505b60a8c9ec858b2296433c5cd8c59192e223417494930d210b6ea0b8c59096d092e0108083068a2b6c04b867f0bfa1a7c28c8ad90c4a2e8426d82a304960f6c0fd85e081cb039446b80e50526020cb688a3b168e13bc570930f2c86468441282d991222cfc4a086050d7d039604196d1147624745a38b390a9219cc2f8818705b22b849878273064a07dcb2192050ef21ddc0eb8bd70e9a1d744d290bf24b25bf431c82a701ca11741df81d905e21bda16cc021166604ec2f28b2905af136c57f41d7830e17c433981f7064a09cc3bc877717ae1d343ae90bf24b25bf431c82a7077e075c42242c7867e555c86387c8858b152c30685c2858713d427d8b2c8557213c27c84fb16410a7e3e286fc8517152440f87fd0f81096e5408ad8837b00840de424996860bd438c4241a19e2b5a010c03b13761b7caac802109821c12010c9bb2ab20924120825b11de1b7c5478afb004209d45168ad309761a4c13cc3450105096e12484cd0f96096c00f8ad5176e194c041425b89be0922110c6190441092612489e7049226ec01096d10dbe5a84aac824d965a2c9454a8ad914662ca457b81abac8606ac3bc424984921b7c60e42498a0e1b7c2a042418dbe5a8211dc265181a02d2119c50501da2ffa0dbd6712cc206dc4c3402384fe32b485c81bb0046202210fc5eb06461d343e8830b0421085e3b782e6842722ac5864203868a1b020f7c7c5261103b6333828901da15a20f6c62314a907a60ef8b2883cb001454541df800a2a52040c08103be0b6c3159039029a3bf20efcee3029a3fd20eecc0d09c649aa0a8cbaf02a205740aa8dca82a337d40a88f6083b7084c58741d3891a31520e7c2ab0cd107361a6888e8397197453641ab8e9a2f5c2a481f7064a42fc9849259042e18a41f79680834f08dc62941a58ba259b20c6c3eb005d05f68648a3682e718cc31b85e082cf2be426f8b2282cb309c58f414b860a4b12093c1ef03d104960f5890e820f16e415a40ef8f3e10ca045c13b1645020e04189ef011603bcb68885681df020c05089ee8107020c04589e700ba20c441680ef098227a408389e5003227cc304877309b62784aa4883313d6001419989d3137e450c4ed4107810612e402e40ef8106017407784c113d103be28d81068107017404189f101de203400289d3219226fa077d0bb024a022c4f3812713ca592c0774127a5920172092c083020f022c42b4083937e017400289d30116279c418882d020e4984aa495590bca111c369832313d2276c4f982730f7e0d0c9fc89c513ae020c40e9143218a27ac9eb8389219649c42d689fd06722522041c05d0c021a7cb67919713ca27b422188e10b120a2c30f808303fe1782083c05d020e27a44dd86df0e09041e2c9808b80da5ccc02e406d80da04ec4ed406d80ba439c4f4806d13de27cc86789e52d9e2074862808b04e60492045c00513a501b6b6889f100ba185c22286a3011627842fd8b5d2e064f445d081f306fa0e0c4f5813d0bda276c2e7847113a6226426284ed2e7e1f0c036408b80ba439c27489e880bb278c045805d020d022e04585fd024e08ec4f441298da64a6a045c08b13d2049e02e89e109ca278a045c05d13c2278c04589f30dae1bea045c05d13c2278c4f58375137e022c4f2843d0cf21b7cb5089d30b36276c09d86fa81171b7c02e89e113c627ac1ba89bf2d42274c25880210ff20bb44ed83230ebd017602e813b011609344f44125a57e26fa02ec9e3011627a4092805d2da227ba02ec9db011627a44f1812713e6182409489e50cf213dc27396cf13e2207c30087af21c60e5435a83230cf210f434e955f137e274cb2c805d0cea09cc4eb89c52af642e44f64129811627a44f1817313c6022c4f4812507be276c4f1808b024e04a44e9827313e61804baf86b509de0c8c1b189c5137e07dc0a2831108121de48d0837317ae209485f919713d609ac4f6412993e6276c4f4812913ce08dc4eb833d2e3a2ffc40e90c509ce27c430085bf03ee26fa094c4d913d1049e4f1808b280227a4092c4e713e1022e04580ef807627ca045c9e32ab227c4555808b0a0e03bc425408b81165c1c07794290661022e9fa89e513c6049409384ef0115049e4f7860913e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f634d804f007a1b4c930801f15e62bec5698675087e0ccc0b688552aaa296c57f8259156d007e266804b02ce137c00f404f825200f2025c021146a00f436996d107e24a6c3a48b33066630a459783390d262b6a01ec0210096020c027807d01f600f426696d101ca04d4040808b16662be40d58b2e826b11140c940818106013c27d804b00fa00f407295750722020435a85cb09ae112c3b684e5007a5b4409d8b0f03c62b52040c08309f6050c0a282bf141602c413a403d81f6013c0108083007a49842f286dd01022c8c5948c4915b10206aa4832324c21b742f280fb00fa013c04185010ca606f45708add09b2092456a825b05ba2ad413688211212020201ec04f004200f40eb813515f2137c584890901e22c5a0f1c0fb00fa013c04181ef2c8504d6041804f03ae140401e860901f60dc425581d709b6020c027807d01f600f40eb8501026a09d20ebc03d0c4e01f4027802101060a4c5918af7049a13ec0eb882122ea30bc55e960d12a9075e0108083009e2c8c27d80fb00fa2c941248b270552182402582930d3e2f5c3e892ef2d122c1cbb789092c1a06c447580cf033a3b6201ec0fb00fa013c010808303ae2c8c48188ff16522c9427d885513862b6401e8b2683af0084b6882d7166503ee027808301f6075c51940fb8042020c0278a3509f601f4025829302765b445158a3b03de03ec19189572d1e28b42728a2e80fb013c01080832da201f451a8a3b09f6075c519813b2a4a28ac191827301bd075e0108a3509b628b42f2954911b228aa03ec04f010601f42f295490646075c0de86530515075e03e85e52da2013c010808303ae01f4072d549028a286203ed6d10bfa013c01080830096039403e8b2301162ccc27f81f72c86182494d95250ef2087c62c880280fb039403e821111ae078a108c083009e13ec14996d1068a590c8d088250f120b6203ec2932da2013c010808311ae01f40ebcb2315b20b0c6218b2881cb013c04188d72a4a0c8c0de86530955013e0278b2d0f9600840278b2d166e03940108b37009e2cb42418b3d0ce615240278b2d147e24b404185e52a922b94191827303ee08441888b210ef208e45eb81d72611013e02582930276013c222807d0325013e38c802102762b941398a3f03ee0c9459b8b1306221ddc3d787790e9a2f5cb688b470bd61a74496808305260bd42a88b43009e2cf40c381d714110a2e93c8166811700840458ada84db061c5eb874d261221942c5938114a9096e33d82710ce61a6493085e50dba2b54570828b22e9092e26f8afa849319dc5fd92370fd5059e26c8ad481cb136c93c8b02809f28fc4e1859f04d62d1c8a587db14d9012e010804b009e28fc59e816715ca09cc0fb8325049214640728445053e5a6a072c0210492013c590804b02ce2b9459e86730a9228fc59b80e501062c4c21e88e907c22b1c5a183a50f4e1a7c300910f2cde092c3348bc72325092e1448575040a0ea485c4249809e012c0b38ae5042214445964211947e0c940fb8273167a1f2c18884430e85059e010813b0a322cb448487ca809f012c0728021010613bc027813b0a32242400f8167146a136451941678bca04ec0108167026b179409d8135164a136c57d41358bca0ccc09d8673030e04d44108bd726122fec2c5930b164e136c57e41358c12008487596ed232e0ce414d828711762b04b00855e809f0394304804b107e020c277804f026a28ac56e8673030e084441090eb2dda465c55a83390cfe0b7408093810fe6162c9f5421181ca020c025804f026a2b745158bd72612162c9858886826b13bc0f78511026907be30480210eee468441290eb0f12242c51a8b2f03ae07ba09ac34505260084b21825b146a196419189570819013e02580e5010613bc0408821103e20745eb87af218a09240278679087a04d4b2188f3146d04d60108adb14562b748719309072a162cafa8886810300840408adb2d9e2b5a040c60900420d143c4972b162d013e010851901ca1824025808309de020412484450cf204e409a804f0d66552435a93c70d0609d42e286b9100e20843e8821105ba092cb218a350bd21f4a125c02115b6221c9ec42118af6160a027c021064611d41b980fb15b61f3402740fb84e60d14186404f945642fc56e404b81ca0a4c010808309de235c12582110096312c16e8891103a4314040807d009d020656a9643145d012e10888d701ca020c27782930096312c16e404b809602040589524810313bc125821111222074862881f0f5e1eac33b804b094e19d422b869911ae17f407282930042020cb6885190ed20a8c8728c3d049243548a5826d192e10f417a84850d5e0dcc5cd846b01f61a1c1ae82950101012e108824b11ae17f40728021010613bc14982a5030a526402585190546529416e86b511220c8c410881d0e9a43141248bf515b628ac27288650eda0b6c52a404b85260a9410886990496235c2fe80e50042020c277804b05ba152c33b8891103e0b7c137827317fe2b6c26c8ad885bf19d4149869f23c210ec334817b093e1ad44468690809752649f18a5900950b7630482de854b115c07282110c12092c46b808309de452cb02858b0b3e0a8c15282dd05bf2b7c1b88a3885bb19d434c869f0a9619dc448881f23c210ec636866308b6116474b42a58b56167c2c5869f04de) (ReplayFast.packedGroup 6 0x1a1c342831f16122acca8283c72caa1a1c5bd847b162d047628a80c481c75ccc062c01f0112031487386e4818b007c04486e5007e04ec8e286a30d0e031403d8b8504662dec07181198a0e14f2071c537028213fc907835d0f024a446bb90511c06214cba140c5803e0224372803f0276471434280c50a6e0fec0a0816f012654140cc8571237e0d6c03a40c5803e022437286a30d0e04a400f80890dca199c866403f83ce4aa400f8089007e1b9428d86a303ce04ec8e286870d0a19a44038bff08a213542688b7b16da031408c8b8306ba4e0432b811d076204d4a53853d15661aec0a0934d2b862bcc1fa89cb141616740ec8043027a47340718a16827b41a41fb8d7a826b007c343808903ce00fc37286a30cd2134408e807b09aa2e9a094c66909a214f208ec5d70a7904665c291bf06b6542c8298e8508c2046201fc515003e1a1c9e3813b238a1a8c34284ff16da05ec3348bff09aa2dec36d81e7023a0c7c0a48b0913d22acc4d0948d007d0476ae886db21e622cc03d873a8233007c23d82eb16422ddc5548ae718622b2a072c01f0a2a433437240c5818a3c1c0898e8a818b046460c40898112020a056c25f0409022600f80ad01121b8c36c868701ca04748e286870db21b8c31a863b01ca04748fd83010d46031409482d30aea04d41f48c22826b47ec7b9867f04be00541d080c682531a1c094411d92464fb4228813c81cb47ec1678128815b007c34386e301121a145bf813b238a0c0435180e521e632c4459807b10a24f1c08e844b015a1c3208ec2ff0db21a14334898105a24aa440782670f020e4c03a40e58dc61b6434390cf0029022609d808881530f0c1e28a0081131a8c553811d011202a409a80e50c762e6a072c6190c864ee4122940d03c231bc072411d8db20d6a072c6e30db21a1c5ff8183299a04b400a4089803e04d40548c570c3247145c286d90d461a141488669100e047422880e50ada00bc2f094330c760d6c8d98089237e01d2054c01f026a47145c286d90c4e1a8c343868506b22ecc828905720a6059c80080d101520a443348bff08a22fcc78080430232185c5b58643071a251c1fc904e81532e1403c802d004a185c5b5864301520e34a06807482cf01e4ada413580f21a145bf81eb02ce310409a41678d462a9a09ac1eb00f21a8c148866908a200bc0ff826282532ffc00a40fb803e1f6409d91c481cb0dbc229818c81c3007c59a40bf803e2caa04fc2892869021e04380bf04ba027a065c13b14c1031631a863b1741030e00f88ae812f007c6348b488007007c0014085803e2c7a040c01f01022eac27c8b968103007c27d85031725012e00f8878808b01140258d63040e355a025c20d04163ea2022cfbb200208246bb403d803e1b9407040218bf6185c90b87a904d1007e025803d0042007c0228a912d4a2c3a022d6d112122c72010c04b007a011401080812bae001458386cb15e5020600f8a9312122a42025c04b2bae0204aeb84d9008a007c54a404b809601140108af709ca2c8a025c4df0042136457c403d808a008401e8b230102575c57c83352d6e2ccc00286ca807b007c022803d00962a5426c8a90809700f4aeb8479008a5a8436988850ed900f600f8045007a07a4b528a94807b00f4042804b003e008436a86411539021600296a12d4a1b4c5a3403d8cf213c400f8479007a136c13a95492bae0c8c1998a2715161af40fb881d218a0c3a01ec01f007a0214525834d0105021619c80052d4a548c042403d8d6e11e401e84db0ed900f635b801f0c02575c3fb803c811717d406140818042007c54b407d876614a428f9028809f07340e5403d845e00f4025c01f1541011604090cf003e008409d8045152e2a845498a27151651bc0fb804b15225b4454e96cf103a4314b3488068097007c022813b1516433c036802115262a5c22b8a2703ee2a84b688a9d00965b3c3b6881d2a92431419196f0808b04ec86795d72abe5ac43b685f9008a01f40278b47000a1394589404fa19e013c09d96b12d42557c2fc804500fa0d6c19a80e90b9a1714aeb876d00da13bc04b84e501164f1c002868715c22b0c15682bb2b2629a2045cb05161e2ae421480ff1e2101f60108b1715b62cdc5978b33046a2afc33c8549000a4544584881f087a19c4062404f8276433c010806d0556013c3c0835d07ca468c867801f00425b44132901103b65a5c40189b509ca575c13a404f87ca135c33391a3219e007c010862509fe31640fd85f90bfa18043b6804b2d420cd4022835b2b2643dc15986870029012e0108a9709ca2a42022c335262900f61a28a8a807303fc2438161072a02ac5ba401f807a1b4c930929b0096007c57d84db00f9007e01e86d3003e012c93097330dda00f4369801f2e661d2419c86b30666012c93080390959007e01e86d3009e007c022807d2c3a58e40658a3280fb1b4cb0e8b24808b013c025804509b22c2a022c01f007a1b4c9309639067200e403e401f803e011203eca2d09be28ba022c03d01021b4c022807d01690206369961c80fb2b640b68855181901160228ad902da215413240458da6498409d96d115a6188c132401f809e00f43699261003e092c585401f807a1b4c930804b00fa020495784ef0c361524339801f15e62b4c9888ab7010609c45df8af509520112040c4d91619)) (q (ReplayFast.packedGroup 6 0x1a24343812f234a191c0138cb1289653543b48119006e0c1c002801f043a29a200fc17f100e03d400f4037801e1a1c097876900621a248d28647004e00dc30e858505a201d201bd4d50ed22f2c20e818f10f500c634380270d62050c3438037043604bc8d280b5001e1a2401380312afa0bf465894d50ed246fc6c18e11000a25a484840318d0e00dc018951d04b500c609791a5004e00c4a6a8242806304bca66400f8d121a1c09791a50c8e009c65881712896535405e813f016a507c007821b264a06944ec80b1006e08cc17e91bf138e421c8488d831e2e0f0c0ec803104160264008cac301fa1d62007c12f234a1a1c09f8cb10d12191c013800f034602c409791a529aa32c401b8087002203640278082810f02d48488d831c220764105808683471a8436784890e122d5c033811f006d003e05a800f0132283c01b820b05fa122c0418a41145104fe09781710d0e009c03c80b1000603662aa93ec80c7123c20f405381f6139407040278d0e009c0a18036804f1a1c87980d901ba01ec12788b305fa1a2432380630d42014c8828aa7054604f40d18005027e009c11742a3a20a191c08f81a3048f0014136411f95c20ca451d40538c8e047c1408b572c261a845a980530fc603d405a8ccf1599018e06e832311660d6c1af86a516ae0a040fe8aa7026e43dc312824700c60db4787424f8d0e093cb0580dd0169093e1278689064622ccb0580790c8e0b3c12d86a5008254743b48075900e01d214fc0dd01aa2f02086c14302190a5619481688443002496441ff83f607fc00d4219a5ce14cc29a8f9883e31894285924524ee02dc1ca83a30afe067c0cc82e2837b0a2434785a9040906d61a78137101206d435341b98d421b64a6285fb07b6088200fc265003e02d20d7c0050005069e287853a831f1a8c2228c551246000a0a6cbe703e1044625d850b0a7a48042eb410b8d460bec0d340f983c628b42718a3281ef245434a856d04ce16a492d83cd16e61a342fb92b1135d02a62db881d064e12548ce90bc80eb019c11d826500ea02d203fc4f309ee06f2016c02d007604dc08581b50c1e01fa030c0f701520184855402d852a00b401d845700ff04ec136404795da0382016d4110d8600b41a8828700761a8409b813b2946011c60280f90c1e2dec5c19317063606e40d7869100fe1e6c125404796122c1c26e80fa805b0d44a5c88f9052a1a1c47c803b052a1a8414386690d0a00941a8912905fe0a1c175949904ca04dc099818f17b258ec0168143028a115422b8477235a0444023814d0093200c024820c829b22dc599411184ca27a43f388b6808f0cb441c826500a208e445b80e3008e390c7af87b11d75011e023814d2016403c10c8e6e808f3bcc7778ed11dd607540238110852b0d44b1c429189ba139c583428b8d5648ac3378a8c85131a44012868a84eb0e0425b41ddacde161a0e7c32f262905de19c8473108504666aa8d5a820b169c3128105172a333a063ca4903c1031645881cc817304ec12d4089932a2da4440819280eb13744014067841a1062026c159009900fe1af92ec803f007c56640258d0e4f1c012402986b631141af40258052009401f82fd0d0e019c36c80752aea04ec05c80150562099c0a2835b237e57fc2988391018a2c2203ac13b007e019c36c82fd06b61a1c01f80250052019c36c86a30d0a01d426881ce80eb0bf48df86a3002a134406389af2b3250a40628b0901861762033c687005200fc10280250a2a04ec351830505fa0c0c27f93af235618841ab81fb173601d4158819100ce047462682bf16120974559407583f646ac0c1823f0d75006e3518811003500a63438119004b1a8c01f830506061a1403a802d004a4ebc00d880701120c140b8807b004a00a4658804b01cb102c28e8bc6811300fc03a813b01120c1418193af100e00b43518025003600a417e86870db61b8c29b816f237e050c87b81411e1e05e40c896db2b2202ec072938d248903965a780c503b9022603a803f060a0c0c9d782fd02760d6c1ab86db03f646944598a1302ee43da03ac03f05fa02245ab8075067246ac8df40758d461a1c01f8275278e02240e789af16ae13fc182817100f64694658868501ca0074aff8267072601d406280c284eb14dc27f41dd95e6030c86d401f803e07720b2c01f02c9042600f810884db007c3564269803e1a02131c01f13a1097600f886280df007c037425b803e471212cc01f1865095e00f8316849b007c213424b803e095a124c01f0fc108e600f842c846b007c5584233803e20d2117c01f1699087e00f93548423007c92b420d803e49aa104c01f1759081e00f91dc840b007c37241ef803e2cea0f4c01f1241078e00f8a3c83c3007c58041d7803e24920e6c01f1589072e00f8a6a837b007c5c641ab803e2d020c9c01f1755063600f8b9282f7007c571416d803e2bc20b3c01f169104f600f8b44826b007c5d1412d803e0cda094c01f153d047600f860281f7007c588403f8276007c19b803e81c740341668f5c818b2abc22f84611d25022622884b6807f007c04486a30d0e1a1409d91c5007e031436d80e3023a55d4094812d234a32c4879944b09fe01ec03c93af241e54145ff85711566102c62780fb15e616744e5813d08fa02ca094c01f023a55d435180e3018a1b6c01f813b238a) (q (ReplayFast.packedGroup 6 0xce323804e805b196c869937480170f6c46295c328ca108430e91ad2b4d0026004803b005a298c0e5800b09d2296a016c06d0076092c005c13b010601045ac8621005a45dc027801906a600cc01d961304da07f43fb85ff2b260fb4352804f08ae017c0a18319028a04dc005832d08ee20e42ed838310ee2f3c3ce9269035a2d2c3cd805100c228d402284330f461e848ef91d5173e1d84845862b270e07547d7404581c6211c028825323d22a92005c05f08ae07f43fb85ff2b260fb4352804f02860c640a28137065a11dc41c85db070621dc5e7806b0f3a49a40d68b4b0b661e6c45b805100c2277c0ec862b19c21bc4552800b070d010601d80091146072a019c04f2b9200cc09d941b25060a3c09b802f049609b40d48446806700b4ae48009009e28740e58a6300660cac525800509ce2972019c04f2b920024529826528361884368803302060a04245971901d208e408740338da2072c5298a1d2836292c138866f219220544098bd70eba00cc0cd8a65030e2fec31c8fbb054e299c16086512832039c48d40338d4a2a9c0e5803314b6138c065400984360994027800900921b6c10d813b0471004e09d824a801300b400985a100120c54027804901060394004801304361b6c3638041008a1b1c19c86db1dca03f42ac815900ee4a446f6404580fa011a020c6db0d8e0064a6a8041051a0a3c13040418d4a0102009c04900121b1c041821b0026015418a94650291004e01680490d4a013c009822111d5004e09d8044801300b404180490db6002403c815100e624cc8bb922d251e04ec136813701ce028c016821b2836004c0178c9b28fa0e04a17407980120394016808300921b6c10d804f0156519494894b90c42523c20a8411003204ec022814900f604dc027860b06360c643aa8079116e11dc2f186a70d2215942c589dd0c5e067c3f78751044a0d1c55f404580921b6c13640098436504c024804f0276011400481370266050ca0d917b08ee00bc19083650baa1bfa022c0e5005a020c02486db026e04cc0a185a10282506c0178105008a0dacae1822e808b506c10d9419038a08bc1ee8b8f033601144a2815704463b72082d41b0cce07241b483210b9a102411740e5805a020c02486db0436013c5ab8281065e04ec00286c501ca0a6ca0d813322ee4c7408294130dfd0416082807281cb0124027800502762d5c01680830db6086c35286c7017a2ff40728055020b5194948807b045e003420540e5817a05c4658807b026e04ccb5f868501ca08ba07ed0051dca273c0ac94d6809300ec02491b4816b2c8c27180e0809301240278b5709a2091a024c21b01fa02d409d804881fb58e41a881f9009e145c00c868e81eb185c1e8405d87b6017206ec6db034d01360ad804c817b0cbc0a540878db6143203ac5bb01c101762fd85c0809f01745a3804f027a13740434013a83650641d5801280bb0174587808300ea013c05e865315c102f603a811f027901d603a804f027a02f440e84e30dd62bfc93c8b3924560c8c51d90c9262a2a7205ec0750106013c2809301232e02f2068c5ff03220772049d2ed283604dc2c38c7280eb024c4848074802704cc0094075809e04f403a804f027a034456180dd009e2b845b18b1c81bb49e40418ac30cf6013c280813d260e207437580dd01ea110454e86eb0d2e24dc0be40f5827a2ab48648a4281bb020c027850115864c1c4108bd7027a0a0419782b9030a2ce406cc56306e64892068c4e315fd032634b90c92806203203ac4dd1665013e027813b165101b628a92f0809f01745878377165201b403a8b1d009e0af41ad80c913aa2ca403a80ff22ee0174873850718c62e1a064c04f057a2754594835b00da081403a804f163a02ce15e895a813312e49e3404f80ba02645948ac3161e02cc28995c1005a144c351804f291d02ce0418237027a301454e8b4715c211a48738b3281332ca458e8093158602640368b470a06111435180b3050e201a05ecb3f115629a2059c13d15c24c3c0548c5515390266222813d126a2a74403826f050e2b848f8813d0cde05a451d4093961e017609e84e700b901d68678b2880bb01d409d8ae1010e2d1c049867900ba140c1a2813d1476231c35e4093963a04f486781c2810f00ec5994075838604f202ec45700b9013e3c9835680872d5c21d84ce806f09fc62a82fd08762f5417340358696057c39587270b7a55c2018c2810565009e60284c1036a11c200fd12925f2074c4e040118f962cb2007c1771989001e007800703ce009a003c00f097600c400f800f0a6a14e401a8031001e04bc263816f1296175c34480930982007c29a803b179e0d7c27f81b10cae05042eb81c70a6a169c10d93370a72191c29a8163016a041406490b50432001c79a87cf1b2a0f0c0088508806b44141ad401f803e00c600782ff004f131c2eb401f801e007c06e81eb0329007e00780a1003e086c0078539004e3f1474d80b503a200d484380d1198e1a245f9809921223c5c1e18043022649f2013c00f2b9214d429c812f02c646fc99281fd02761a245c294cd276e046c12289f709824e3492e810507261f3c084401f9fae003cae485350a72007c05a908f01420f5405985030fcd007e7eb800f2b9214e45d9813b04521a2432384c1003e1384033401f83b602d2007c031001e) (ReplayFast.packedGroup 6 0x42a20c1c4fd02b905be3b9815d800202fa0acc07900e62cb405f8b230106056440e815d15b20d1442d8a3282bb01e459680731646020c0ac881d0dd6057454a80bf0d4a0a04992801d09ce2c1c43896bf0a321a1c15f415d817e4324519415989f64c1c8cb8abd01fa2c9a0a8c151027607e4125415181fa06ac0bd815104f2459a0a8c81d218a590c041414f81c206ac9ea80be818f031c0b34139a54a170a063c03b018e5ccc0254121810a12a407d40c7817e004c01d80c681af0384069c4db017d031e26d80e0802707840098b030076092c06380132e662c0a063caf309c22bdc054c0010095004e06380a1002602a2063c1e10152031c19c80830696300c9928a8f156e19bca8e88ab064604ec57e8af70cee14044d540c7810602a409d80d72dda207437580c715e600140f08a8f14a221ba063c1e1015213843eb40a98106034c56980a915ee194c1919315018d02a600080a881af140457b40a990ce048406b8af501a602a411b824a8153078456980a9151d048657c80f989f6020a06bc0d70a06020a06bcad303c219e435e881d10b628b2069cab715a607840698c31151d034e55b80d70142034a06bc0d3000a000412440d395a6012c0f08a2d06520b1c277974d049502ee0c8815080e301c407c40918122524a003d17700fa001c0b4404180820f7c28a96e32722433c05d81452b8502ee28a939107be5b8c9c780bb28ca570a05dc515236a009431086d101de00649c7823f047a02ec95a8667056902ee1ef86a3256a199c2288691096e15ac0c1404181de5ccc06980410175005e56d801714c5010607787d5003214541f296e307524abc0048139096e00949f180d70082154c62c864a81af03bc004812d01de002428a97330faa096c00c83e52dc6538c55940d3ad46145407783e52dc6112c228801929ca0a2205dcb0908522bca02dd38d2b8900de2ef85cd2c8a1772011c0830422008a006c14b00f60e544668288800f020c1af953b006d000686686670276141c1fd808302720f9400091f70076439c35195630a7a0094039871f0d06131c632800718ea02dc06b80d305ca016c0058a87001a02ec09086c92d32206a090c14f108218ac77340bb9e22053c7be4007974e065409080ba800300ec1f290e70a0e146c09d90cd02de47dc0a1814117c2199c0ac835b237e001c5d382b51346096c828904f1aee000474241598076141c09d85c901da001c10b82e4800f0094003853a8207061c57440218092040c010415580f600ca0a9c1130a2e01e40ac81b9004105360a9814d007658e418483570372073427184dd1591054e01d8b552c720c241ab81b915ea138c26d818c808b0744022817c829b110404191b509de58e419c8277260a1d8c3d6931327be2372077c515022500de01b80ee826b04a40d582f5010903368d6841b02b61ce2026c4ef019900de01b804d1b7e054c760410b8cce0532077c0ef163103c625181ee81df233c40c409183a6271a033c6c700f90166867822e806f01340aa815d1b65008e0c984f50269007e033880503c6059c304801f0252000c1a78287115604ec04181ab017e19dc28086b910422f5c3ee8bfb03de008c042977301f6137c0f081f104d9008e078882703c1007e0418067100a059c304801f035622ac0d78022803f019c4028167006e007c9928262803f331c00f403783c6019c402816703ae07a419c834f02f606bc07d8037017e459c40e90c52de6019c31281e30a960d3c0bd880502ce182419c916710425a041e9827f06462f9408590c1047e10c201bc54b0c12459c41096810fa207dc40e86770bd60b1404884d917ca09f413d87ff159e5a1c1eb83b504aa03ba011c80502ce05ec1a29381217206ec01180370d46016201bc39502ce05ec1a28059046e0214b9585030cf2207c3d7803680b30f2c0bd827f02ce02fc329826d04920c8c17d8127127e0eb463a80a700b1008e6638022841b0abc56d420b89c22b52102c0bf09be07820fec44b2c9e12720fcc0490fed037633c84fd0cde26aa027c6db0d42143c08f801901b900b6016804e8013189c004403d8c4e00f20f3c7e9009d077614f804e837306e40274115822a013a0edd70d009d00a6014804e81ef03dc02740678c4e019a056c0ad009d0086010804e83b3189c11d417382e6013a050c0a1009d03ce079804e83ab157402741d18b22013a0e4c42b009d071e415804e838b245402741c38ba6013a07ac0f5009d06d6aff804e836330fc02741ad97a6013a0d3cbc1009d0696ba9804e834720f4027419b95de013a0c7c70d009d05fe483804e80bb0174027417d84be013a032c065009d05de44c804e82d3196c0274163ae06013a0afcb7d009d056e454804e82b32284027415784ce013a00ec01d009d0546a87804e8297184c0274149adee013a09fd185009d04f6660804e823f30dc027411dac2a013a08dd5f9009d04665b5804e8227460c027410f96ba013a084c86d009d04169e8804e8207502c027405780ae013a07ed21b009d03a6313820c81cf15b402740e5a98a013a071d247009d032e90b804e81571a5402740a38b52013a03ec627040901ee2d1804e80f31b6402740738dc6013a036c63d009d01ae31b804e80c318cc027405f8c32013a02ac617009d014630a804e809317ec02740458b5e013a020c6270239)))) (q (q (ReplayFast.packedGroup 6 0x5b84b998ae4801700f404380df00162b6c013804f15c9009e043800b003e082c043800b004e242456b40278216007c3048087001602a42f3867909c2192456a800504b5002e0058909010600ac00f80270c12179c28084e117b62a44517832b2ad61924ab68a5d0cee084c55c402b804e002c266803d000a0cbc245808306721404b76826d103a12ec8ad804307a600aa013c009004e001401e80df166e002c25d811080575a542858194804f002451f801f154243240048aa1004e00f406f8b37001620545eb8aa1147e1a9426684bb104e2cf400890bf10e20dcc64a4027801200f451f801f065619bc536978903ea4324ab48817102a065c59e400b8012133400f802b004e002c01c808b14622a4c33790c906562054406874d2176191401e801f07b626ac8cb867b16362aec0d983a51156175c52f8c79042a026c02d408b803e1824270877309fa1104410881f103a1bac0458a91144e0314041408b8dd6007c8648a2f01b2020a01cc01f01be2c5c02380dd152d002e00f802b01be00145b3832f0502001401e83db00b6029c0058625028214f4ba88106804f0024590800901be2cdc2208027007100ae004802b164211042668519003e009c1ec403980121f2a013c03d001228fc00f800524f22a843778b3d0a9255a40648a6d004e2b1a015c03d0012133428c808309de007c2f3802b1462022c582800524f22a4c377832b2ad655b40478027157500ae00f8609007a00242668519010613bc33c84e10ee61104410881f103a208c3d786eb0e52036451790c915220cbc01581cf157204cc01c40d98dd62f5c33c801f007a1a5c00292790dde26ac0628a27146e21d414b80d8818b007c33c8005007a49e437789ab06461ebc30486a50d2e432454c854910fe47842c5837b04de529430e84c10b0619a43488395089e121c19080ff05aa031206fc4dd003d02a600f866d0cde079456a408b89c2007a043c4cd010e00141368087000a0c2400f808b09c2030a045c03d010e001400f804f0106194c1ec408781060c2401e801f04b61374043866f04e6022c0278653052a28fa045c083003e1374043801f09ba09cc33782951469021e54b803d003e289c0278aa10c1208aa027c621010e013a01ec01f0026138c045803d015200ec59140a9809a007a045c08b0105027659186f91629022e00f809d0c12022c01e801309c62c1c0ef8a33219208ac4068ad921761d2cb708abd180a2c5204ec03d00262cb4271801e8117007c033c4eb0025014e2738b12807b02a400090cf003e00f458b804d89d2004a01ec03d2e66087a01ec6790276007c30486b7000a02e422285e701060134324864f0cde037c545401f80ce059c01e808501160384b67881d218a007c009805301a60014041813b04c6064a00fc03d010a019c0b3808b01c25b3c40f86790d32027405f844101d2001493c812903de128c00f81cc81d3022c136409d807a0214033816701160384b67881f0f5e13dc33c809d01f645cc041801f02c90276033808b00fa0014049c13b0005022e0ae806702ce00f4304808b000a03ec04e818d065e020c042844102ce060c33c81cf039a09a48758133103e208c3d78729007300e41af8092813b022c041803d010a019c0b386790c1205ec3be8b6306464c540e6408b80ce059c01e80850c1205bc04e806702ce00f4042812903c6020c101817b0c1220845eb8753011606ac455861d039603a41a681f5044e067ca52959f0b164c240f7408b90421d4c5eb809d00ce059c01e80850252078c041820302f62fec0f7808b01f603ac26f834d0026209c0e540eb81f6019c0b38083007a0214094820302f61a9404e82871336078c266860909be004c4138c0b282e17fc0e580e908aa4dd40fa822701d6029c0cf819905cd022e01392790396022c009409d83c604a4041803d010a110403381670306146c33c86090d3207a40eb81cd04d205945cc90eb04e2129c410881f0e9a1d943d780f10592121c17682ef23620edc9f181ab026a55ec07d91cd05420a7493c825500260274107403d80ce059c01e80f901c2000405f810b8a02020a07cc03d00ce03e40b3403d8106078c085801f035205ec0fb8001017e12ec01e85eb00ce059c30496ed0ca6208440e832304b62f5c862800505fa57bc97b813901f64f242c581850026282406881ee803f019c03e801e8353042c60280fb0976000405f84df0026044628581a88217078c03381670c120734875881d218a06e405f8ad102f6031c07081bb097602f45ab810b022106ee0dc80bf018e038425d92c9039a04a413881b9017e019c0b3860921d6207c33d869901f610fc33a80f125c60cec0d541b980ce00f4000807d02760d6c288908e807b019c0b3803d017e000403e8083003e09a201ec06702ce182401e86b9232e19ec0d581cd0106098c1a688ab039500f601e80e10976242428580fb09be004c0d4c3db2d2a06560a0805a807b207c19c806702ce1a6428d890900fa00f407d801f087e137c0e68207002619ec413932501e204a20c9c17b0252096c940418d89be004a063c0c7121203ea063c4cd0469019e01d80c700ce09b2063c00902f6078c0fb800504b604a413981a90d6e031c93c81ef06221de45eb863f08ed019eb99800101c21adc06380832c46021427c801900820484b0e91ab00ce) (q (ReplayFast.packedGroup 6 0x9aa019c6a3105d003e10380450065000e001800e8013000c00440238006008a02fc0030111016e00181bc8023000c008403f800600fa029c003165901460018096809f000c8df404b80062812023c00307c50116001806e802b000c00a4043800631c2020c003158d00f6001835e8077000c1ad40398006146201ac00315c900ce001816c8063000c0b3402b80062a82014c003147d009e0018b3c8043000c589401fa252012402f818a802f1374006c005002e000c59b8083001a0d14013400d803e04ec006401f80062cdc00f80050cf619dc55f80fd16610036001800d152e2b6c139825901c219bc2da8b36801b433c0108b09003e1a8c070800500be003462a845103fe0464033400d800600845848b17087a2cdc33c808305560384336813b15b60d143518697000a2afc1ad80ff04ee4b8c598800d11d61eb460b87fa8043000c00f813b15b62cdc041834505261a8c0028457088a4f1c23a83cd012213144848c5502fa2c5c55f835b01fe09dc01a8e3305e63b9a00fc00314c62cdc070801f0276008456d402782762b6a010cca91469007e002801796460084070802709c2000c010801f161228d40238017289614645038a97016a004c0828b2f033a061c7df81470239009e001801f002e146405e8171234a03540c7401f803e020c5918adb068a2c5c3bd825d0cb100864848b090a8e038200fcb370007001408985170005007600280730096001e0028163000a01cc00f80e302b605dc3b480030d060f34265812b003a001c11894a6803f00140bb8c3d000613bc28c8021004d007600e8005000605dc1ed8073187a439402a81ad003e01245ce8a572252217408480f3004e146200fc005009200a45c4835d0cc225ea000c00121ca30f40028003003a020c040801f002605dc01080270a32056c66d800e804f0f6c002804900aa1a8c45e81632e825692010c3db02ee012461e8055003a039c0ab8c0b06fe132c095800f0a3235540d881b5031202340bc801a801f038c084933d001d007e00083ed0095000600281c50002081200ec687000a1a2401981eb034a00740ed8013199e036c326804a8007000c072401d800a04c41e684cb038a03dcb0340038042000c00f801d06ad0086001800500f2007c028802103aa1a2c03b804480430014077807922c6086c0a9801303da05340288021160e13ac00280ef017d008626284c302fa01140194003800a01e401091630005008600f8005007601e40778357002e512c0a9813d033a56e40a0814300e1007600280ef003a005a00fc005007603bc1aa80790042092a00bc00b000a04540158005002e009c00f80b5002500ae01380171612001428c815300e9009e00b8256803f012435280e302121fdca32819a802f002c238800b002e1464002844f0236004c15f80b4802f001403c813d02a61c12005c6a5000a002c072801f0982005a00fc00b000a028407286a50a3207241174019928602fa005c6a5000a002c0398079002f14640e4824a8017002c00280550d4a057c00b8113023e03d40098541140e006450580551cba59f40d3401980aa06fc0a580cc802f001405080050a32054c00c8e5d026e1d3cadb801721c900660ba800b800a04bc00585350ed24694a6a801782aa2f2c0e1400b800a0774050960a80132cb426e8166800b005c004800b007a007c2f38083000a006403e802b050e00c45968a33152a18248648815101a1f743e890bb2dc22c54013833912aa04040f88b26804f002c018801f0106005c0048b2d1466001454a90c9101a42ecb708b150cde00ac013892b22ce13bc1f38b26806304ec00b402b802e002400c807d0002007c0058005002e00240138083165a2a5455e89ff1351009e05c89428033005c09d80050106005c004800b007a007c5968a33152a07648648815101a2f5c85d874b157a22ac5938bfb104e2c92002c083002e0024005803d003e179c002813b05020cbc5838b2d146619b43048019157a27fc3a594db026604dc410826d0fa200ac01380310ae621fc592851d01a2049c93990f7014e0682018c58b23b500ae04180170012002c09d8b2d003e006455e874b10461ca440f87af0eca20843e8800513fe2c1c12b867b0c1228cc47f89030bce2c5432280cf087a1cac243848502c2048c1db80c102d647a4399829904a60b2c5f88ace804f005c004800b007a04ec5968609003e0014583866d14661c54100803f004e2c9443f858b0b1a06dc5934027865e064428e8685006100660e78017803e00e401581af002e01045174017803e005c3048019004d010627380011469005e00b8041166e00e400f81af00a50106000802a807300ac00b800100f900ae00b80270016007c5968609146600661158082802f002c00b8027003e179c00c81df278621845194019802e09b4027803c802f009c00f80010082020c00b9733003229741a08a2f0c16179c128885b0c61006600f803d145e14548d584ff067231643fa85ff1615005e0138017003e000427393431469005e00f866d0106000401388150fa2139c00b8abf233e28d200bc0830002007c00c8a972c42005a00cc03d2c4600640008041003e179caf7858b0c5a181c3058b31022e298a013c02700162b6400f80010419009e0058ad90482007c2f3800b15b200f446d800501720a2c40690bb0106) (ReplayFast.packedGroup 5 0x34274808502760054008801b006603ea00dc00900221a8c0078021103a431407d84450cd209bc0bd831303c5005609d80090106098c010881d218a064a008c001003a0044004800d0276096c04184fb004e00a400a80250d4603b427f8aeb0d061c7c334809f08d900560028029004e000422b802509a6006c02a805b002a50a40a081b5083e0e4ca0980b72ddd00a609d80110259009e09d8011025a004409d825b08ae006c55940218f2a003200ec0110276096c22b8001009e00ec00e810d08ae000400e800d0076013c0e0401b803a0002008c457001a008401b800500020094351804907be04ecb37802918aa11440da801b004e1c2c0bf80108053001409d8001001a013c01d801d023a05040e04027979256943484021800a039c05180bb0042004c1bf84b6804313940064011ab4e23ea004c00d001200c4008866f004200aa008c00500aa1a8c0188011005600b4009810f02c604ec028802901e60dcc0818026805b00c4274800c802300c4006804d000a000409d80350d46020c0188049219e043c0b1811d00a200a40f980a70be61b848cf881500821d340198c55005a007400885a480430014018866b0cda009c01080e702ae064413a4001801a0004021800500aa13a400981190196058c0a4822d03f65d0425b4043800a0004006824d052224240a4813f07b6058c03d91ad0085000600280ab0002014c09f811f00ba028c01c890928520112029c24b000300140298031001a04a402f80fb219e02140908001087a068c97c81ab039a18345cc808280bf014c094813b0d46111462a81cd001e02640428083007602ca029c293012500de2728012805f0014039800d00120014039800d0d0a01ec05186830b1600dc029805f03de06ac0a7860d0cee208440e8bd70fba202c0cf802f04ae11dc15b837303c606142f88560805f00143ee807b0356028c0f782090d0601b4030806b0b161984137827f05060a140e69235039602540178ccb01f611dc0328367002605cc2f781f30b85014e0028159017e2c945938a6119322af413f8c2a806f001403d80a30b16014c0028073006d017e0028073002d00de00684dd006d014e0028073001a056405f8b25152a2c9c3778a610bda183433b883719322b6455e86a5050e250c04e864910e2139cb48403783de078c09486a9029d004600890cf006d01160028162806f014c00684dd0061004602f8005008a01dc02a804907b6004435195fd023204ec47d8157006d0116006803100be011403384dd00a5019e002804917490116002805f00920114afe814500290116002805f07b6010c0f3800501ce028c8d68691060a))) (q (ReplayFast.packedGroup 4 0x3e11b82fd04fe00bc36682b48007001400080070016003c00a801b097e433c0178169097a02c4343804900aa008c6c38003024a19845dc4003800a0f6c02a80af00c6000a00dc0050002001c867802f02d20034348805723f6070200ac00712120162009cbff0a220a0c25b83a703f9002e041825b002a004c006800909f6001c000800b004a2a2c337801b10d60aba00dc005014601ec56e8adf0bda1c92005c01500162b6200ac013001a002427d834504b61dd2009c00b017e004686780068017005c0bd800904b6194a003c009002a002c0418011000e00ec042817b0406194c09483232629001e002800d002a002c004808304c6004400d8007007201fc662808502f6034c1018b63002604a400f81cc8037001400380390036071c009401b802a001c06b4011800e005405f400b800a0054003800b0d4a003400880d300260124087966f04021a9a00ac00500220004003802f0012003400b80150016012c58a815914c228cc33c86110d72207437590c9152a57bc5ab844f007d0056006804d002e001c49e8005002200040828017000e0024002815914c22b649198b24802309b4003c13b000a000400a8013003600440068007023a030c0a281410bb1006e00286a3088a4f1c08e813b02ee043c26284c30cd202940c080ac802b) (q (ReplayFast.packedGroup 2 0x19bc86492ab0692203433b8abd21762c9c02392fc801f005c006c00d002202fc06380068017020c00280090006001c00581e3067201a4094834d04d205440e5400b80020024008800d01061374002815912a9000e003800b001e004c006800700062424148400f8016001c00780008007002c00380010006) (ReplayFast.packedGroup 1 0xa028400280010022001c001800f02b200241978069262a00f2004c00500120044007800102b22984308800d146617cc0058a950032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34949 : (runProg 6 (evenMask 217) (s34949,get4 s34949 0) p34949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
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
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h74 h77 h78 h79 h86 h96 h103 h104 h110 h122 h123 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3840,Z7643,(R u1 Z4 1)⟩,⟨(R u117 Z1067 117),(R Z5014 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6142 u74 74),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u117 Z2787 117),(R Z6991 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z173 68),Z4216,(R Z7781 u64 64),(R u68 Z173 68)⟩,⟨(R u121 Z1268 121),Z5309,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6462,Z2207,Z2207⟩,⟨(R u57 Z3015 57),(R (R Z7122 u74 74) u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z514,(R (R Z4438 u32 32) u96 96),Z514,Z514⟩,⟨(R u124 Z1430 124),(R (R Z5596 u32 32) u96 96),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2417,(R Z6710 u64 64),Z2417,Z2417⟩,⟨Z3376,Z7248,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),Z4624,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z5770,Z1746,Z1746⟩,⟨Z2649,(R Z6847 u64 64),Z2649,Z2649⟩,⟨Z3613,Z7458,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R Z7673 u104 104),(R u65 Z27 65)⟩,⟨Z1137,(R Z5069 u86 86),Z1137,Z1137⟩,⟨(R (R u103 Z2027 103) u104 104),Z6213,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7034,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4286,(R Z7821 u104 104),(R Z250 u14 14)⟩,⟨Z1303,(R (R Z5351 u32 32) u96 96),Z1303,Z1303⟩,⟨(R Z2239 u123 123),Z6533,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7152 u74 74) u104 104),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4461 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R (R Z5624 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u46 Z2458 46),(R Z6736 u74 74),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3425,(R Z7272 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z935,Z4669,Z935,Z935⟩,⟨Z1793,Z5831,Z1793,Z1793⟩,⟨Z2696,(R Z6889 u74 74),Z2696,Z2696⟩,⟨Z3690,(R Z7487 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4102 u79 79),(R Z7712 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1175,(R Z5130 u86 86),Z1175,Z1175⟩,⟨(R u57 Z2095 57),(R Z6328 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2907,(R Z7069 u74 74),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z339 4),Z4344,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1347,(R (R Z5438 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u124 Z2280 124),Z6570,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3237,Z7193,Z3237,Z3237⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z4491,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨Z1567,(R (R Z5645 u32 32) u96 96),Z1567,Z1567⟩,⟨(R (R Z2504 u104 104) u110 110),Z6779,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3500,Z7403,Z3500,Z3500⟩⟩,⟨⟨Z967,(R Z4921 u79 79),Z967,Z967⟩,⟨(R u4 Z1836 4),Z5984,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),(R Z6911 u104 104),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3739,Z7529,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4167 u86 86),(R Z7747 u64 64),(R u4 Z156 4)⟩,⟨Z1218,(R (R Z5239 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u46 Z2149 46),Z6394,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2941 121),(R Z7093 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4400,Z387,Z387⟩,⟨Z1384,(R (R Z5517 u32 32) u96 96),Z1384,Z1384⟩,⟨(R u46 Z2354 46),(R Z6652 u64 64),(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3304,Z7224,Z3304,Z3304⟩⟩,⟨⟨(R Z731 u13 13),Z4572,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1659,Z5686,Z1659,Z1659⟩,⟨Z2583,Z6818,Z2583,Z2583⟩,⟨Z3570,Z7431,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6070,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2752 117),Z6949,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3795,(R Z7577 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R Z7651 u64 64),(R u1 Z11 1)⟩,⟨Z1088,(R Z5028 u79 79),Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R Z6164 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2808 53),(R Z7000 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4236,Z7788,(R u65 Z202 65)⟩,⟨(R u121 Z1276 121),Z5322,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6486,Z2216,Z2216⟩,⟨(R u124 Z3098 124),(R (R Z7131 u74 74) u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4442 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1447,(R (R Z5610 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2430,Z6716,Z2430,Z2430⟩,⟨Z3384,Z7254,Z3384,Z3384⟩⟩,⟨⟨Z885,Z4632,Z885,Z885⟩,⟨Z1755,Z5789,Z1755,Z1755⟩,⟨(R Z2665 u123 123),Z6864,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3635,(R Z7462 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3914,Z7679,(R u65 Z31 65)⟩,⟨Z1154,(R (R (R Z5089 u32 32) u86 86) u96 96),Z1154,Z1154⟩,⟨Z2044,Z6226,Z2044,Z2044⟩,⟨Z2866,(R Z7039 u74 74),Z2866,Z2866⟩⟩,⟨⟨(R Z277 u86 86),Z4298,(R Z7834 u104 104),(R Z277 u86 86)⟩,⟨Z1314,Z5373,Z1314,Z1314⟩,⟨Z2243,Z6542,Z2243,Z2243⟩,⟨(R u46 Z3177 46),(R (R Z7160 u74 74) u104 104),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4465 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1509,(R (R Z5628 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u46 Z2465 46),(R Z6746 u74 74),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3465,(R Z7280 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z942,Z4678,Z942,Z942⟩,⟨(R u103 Z1803 103),Z5848,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2703 124),(R (R Z6895 u74 74) u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3707,Z7503,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4124 u86 86),Z7730,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1179,(R Z5188 u86 86),Z1179,Z1179⟩,⟨(R u121 Z2119 121),(R Z6346 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2911 u104 104),(R Z7073 u74 74),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u4 Z346 4),Z4356,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1364,Z5447,Z1364,Z1364⟩,⟨(R u124 Z2287 124),Z6602,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3257,Z7197,Z3257,Z3257⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4499,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1571,(R (R Z5652 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6785,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3527,Z7412,Z3527,Z3527⟩⟩,⟨⟨(R u4 Z973 4),(R Z4931 u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5998,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2739 117),Z6933,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3762,Z7544,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4174 u86 86),(R Z7754 u104 104),(R u68 Z161 68)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5243 u32 32) u96 96),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7105 u74 74),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4422 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u123 123),Z5544,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u46 Z2362 46),(R Z6666 u104 104),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨Z3319,Z7230,Z3319,Z3319⟩⟩,⟨⟨(R Z783 u32 32),Z4586,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1694 65),Z5692,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6823 u104 104),Z2602,Z2602⟩,⟨Z3582,Z7435,Z3582,Z3582⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1914 117),(R Z6098 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2756 53),(R Z6970 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3801,Z7595,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,Z7657,(R u1 Z15 1)⟩,⟨Z1098,(R Z5035 u79 79),Z1098,Z1098⟩,⟨(R u103 Z2018 103),Z6186,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z4261 u32 32) u96 96),(R Z7796 u64 64),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1282,(R (R Z5342 u32 32) u96 96),Z1282,Z1282⟩,⟨Z2222,Z6494,Z2222,Z2222⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7136 u64 64) u74 74),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4446 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1472 u13 13),(R (R Z5615 u32 32) u96 96),(R Z1472 u13 13),(R Z1472 u13 13)⟩,⟨(R u103 Z2438 103),Z6722,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3412,(R Z7259 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z899,Z4648,Z899,Z899⟩,⟨Z1763,Z5796,Z1763,Z1763⟩,⟨Z2678,(R (R Z6873 u64 64) u104 104),Z2678,Z2678⟩,⟨Z3642,Z7472,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R Z7691 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1161,(R (R (R Z5118 u32 32) u86 86) u96 96),Z1161,Z1161⟩,⟨Z2050,Z6302,Z2050,Z2050⟩,⟨(R Z2883 u64 64),(R Z7043 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4317 u32 32) u96 96),(R (R Z7842 u64 64) u104 104),(R Z304 u39 39)⟩,⟨Z1325,Z5401,Z1325,Z1325⟩,⟨(R Z2266 u60 60),Z6550,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3206 u122 122),(R Z7170 u74 74),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u68 Z592 68),Z4476,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R (R Z5633 u32 32) u96 96),Z1533,Z1533⟩,⟨(R Z2479 u64 64),Z6752,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,(R Z7286 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z950,Z4694,Z950,Z950⟩,⟨Z1818,Z5914,Z1818,Z1818⟩,⟨(R u124 Z2710 124),(R (R Z6900 u64 64) u74 74),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3722,Z7509,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4142 u86 86),(R Z7735 u104 104),(R u4 Z144 4)⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6361,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2920 57),(R Z7077 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4372 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1369,Z5494,Z1369,Z1369⟩,⟨(R u77 Z2334 77),Z6622,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R Z3263 u123 123),Z7203,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z713,Z4510,Z713,Z713⟩,⟨Z1592,Z5666,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6791,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,Z7421,Z3536,Z3536⟩⟩,⟨⟨(R u4 Z982 4),(R Z4938 u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1864 68),Z6018,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2743 117),Z6937,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3778,Z7550,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4184 u86 86),Z7760,(R u68 Z165 68)⟩,⟨(R u57 Z1239 57),Z5283,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6422,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z2954 57),(R Z7110 u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4430 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1397,Z5586,Z1397,Z1397⟩,⟨Z2402,Z6678,Z2402,Z2402⟩,⟨Z3351,Z7235,Z3351,Z3351⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4596,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1706,Z5755,Z1706,Z1706⟩,⟨(R Z2610 u122 122),(R Z6828 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3587,(R Z7443 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z1018,(R (R (R Z4989 u32 32) u79 79) u96 96),Z1018,Z1018⟩,⟨(R u46 Z1933 46),(R Z6114 u74 74),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2760 53),(R Z6976 u104 104),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3827,(R Z7621 u104 104),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R Z7666 u64 64),(R u65 Z22 65)⟩,⟨Z1102,(R Z5053 u79 79),Z1102,Z1102⟩,⟨(R u103 Z2023 103),Z6198,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u117 Z2836 117),(R Z7024 u104 104),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z4266,(R Z7806 u104 104),(R u77 (R u65 Z219 65) 77)⟩,⟨Z1299,(R (R Z5346 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2230,(R Z6510 u104 104),Z2230,Z2230⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7143 u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4453 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u77 Z1479 77),(R (R Z5619 u32 32) u96 96),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R Z2450 u79 79),(R Z6731 u74 74),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3418,(R Z7266 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z914,Z4656,Z914,Z914⟩,⟨(R Z1788 u39 39),Z5817,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2691 u60 60),(R Z6884 u74 74),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3651,(R (R Z7478 u64 64) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4088 u79 79),Z7703,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1166,(R (R (R Z5122 u32 32) u86 86) u96 96),Z1166,Z1166⟩,⟨Z2056,Z6314,Z2056,Z2056⟩,⟨Z2898,(R Z7050 u74 74),Z2898,Z2898⟩⟩,⟨⟨(R u103 Z323 103),Z4324,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R (R Z1339 u74 74) u122 122),(R (R Z5433 u32 32) u96 96),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u124 Z2271 124),(R Z6565 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z3232 u64 64),Z7189,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z4484,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨Z1553,(R (R Z5639 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2499,Z6756,Z2499,Z2499⟩,⟨Z3491,Z7398,Z3491,Z3491⟩⟩,⟨⟨Z958,Z4718,Z958,Z958⟩,⟨(R u4 Z1828 4),Z5970,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z6905,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3729,Z7520,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4154 u86 86),(R Z7740 u64 64),(R u4 Z152 4)⟩,⟨Z1205,Z5234,Z1205,Z1205⟩,⟨(R u46 Z2137 46),Z6370,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2928 57),(R Z7083 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4386,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1375,(R (R Z5513 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u46 Z2349 46),Z6634,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3295 124),Z7212,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z723,Z4560,Z723,Z723⟩,⟨(R Z1601 u96 96),Z5680,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,(R Z6800 u104 104),Z2560,Z2560⟩,⟨Z3550,Z7426,Z3550,Z3550⟩⟩,⟨⟨(R u4 Z989 4),(R Z4959 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1891 53),(R Z6030 u74 74),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2748 117),Z6944,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3784,Z7567,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4200,(R Z7767 u64 64),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),Z5299,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2189,(R Z6446 u64 64),Z2189,Z2189⟩,⟨(R u57 Z3011 57),(R Z7115 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4434 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5591 u32 32) u96 96),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2408,(R Z6688 u64 64),Z2408,Z2408⟩,⟨Z3357,(R Z7242 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z843 65),Z4608,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1736,Z5761,Z1736,Z1736⟩,⟨Z2623,(R Z6842 u104 104),Z2623,Z2623⟩,⟨Z3594,Z7450,Z3594,Z3594⟩⟩,⟨⟨(R u53 Z1038 53),(R Z5000 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u46 Z1942 46),(R Z6129 u74 74),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2781 117),(R Z6981 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3833,(R Z7637 u104 104),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R Z7646 u104 104),(R u1 Z7 1)⟩,⟨(R u117 Z1069 117),(R Z5019 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R Z6146 u74 74) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2805 u86 86),Z6992,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u68 Z174 68),Z4220,(R Z7782 u104 104),(R u68 Z174 68)⟩,⟨(R u121 Z1270 121),Z5312,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6463,Z2210,Z2210⟩,⟨(R u124 Z3095 124),(R Z7126 u74 74),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z515,(R (R Z4439 u32 32) u96 96),Z515,Z515⟩,⟨(R u124 Z1435 124),(R (R Z5597 u32 32) u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2420,(R Z6712 u64 64),Z2420,Z2420⟩,⟨Z3378,Z7250,Z3378,Z3378⟩⟩,⟨⟨Z859,Z4626,Z859,Z859⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨(R Z2660 u123 123),(R Z6855 u64 64),(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3620,Z7459,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7675 u104 104),(R u65 Z28 65)⟩,⟨Z1146,(R Z5071 u86 86),Z1146,Z1146⟩,⟨(R (R u103 Z2028 103) u104 104),Z6214,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u117 Z2847 117),(R Z7035 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4287,(R (R Z7822 u64 64) u104 104),(R Z254 u14 14)⟩,⟨Z1305,Z5355,Z1305,Z1305⟩,⟨(R Z2240 u123 123),Z6537,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7153 u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4462 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1500,(R (R Z5625 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2459,(R Z6737 u74 74),Z2459,Z2459⟩,⟨Z3427,Z7273,Z3427,Z3427⟩⟩,⟨⟨Z938,Z4670,Z938,Z938⟩,⟨(R u103 Z1796 103),Z5837,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 Z2697 124),(R Z6890 u74 74),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3691,(R Z7488 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4116 u79 79),(R Z7720 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1176,(R Z5161 u86 86),Z1176,Z1176⟩,⟨(R u121 Z2112 121),Z6330,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2908 u104 104),(R Z7070 u74 74),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u4 Z340 4),Z4346,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R (R Z5439 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u124 Z2282 124),(R Z6578 u104 104),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3245,Z7194,Z3245,Z3245⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z4494,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1568,(R (R Z5646 u32 32) u96 96),Z1568,Z1568⟩,⟨(R Z2505 u104 104),Z6780,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3501,(R Z7405 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z968,(R Z4923 u79 79),Z968,Z968⟩,⟨(R u4 Z1837 4),Z5986,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6914,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3741,(R Z7530 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4168 u86 86),Z7749,(R u4 Z157 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5240 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2151,(R Z6398 u64 64),Z2151,Z2151⟩,⟨(R u121 Z2942 121),(R Z7095 u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4408,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u123 123),(R (R Z5519 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u46 Z2356 46),(R Z6654 u104 104),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3307 124),Z7227,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z758,Z4576,Z758,Z758⟩,⟨(R u1 Z1663 1),Z5687,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,Z6820,Z2585,Z2585⟩,⟨Z3574,Z7432,Z3574,Z3574⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6078 u104 104),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2753,Z6950,Z2753,Z2753⟩,⟨Z3797,(R Z7582 u104 104),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,Z7653,(R u1 Z12 1)⟩,⟨Z1090,(R Z5029 u79 79),Z1090,Z1090⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z6166 u64 64) u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2810 53),(R Z7003 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z4240,Z7789,(R u77 (R u65 Z206 65) 77)⟩,⟨(R u121 Z1277 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2217,(R Z6490 u64 64),Z2217,Z2217⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z7132 u74 74),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4443 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1469,(R (R Z5611 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u103 Z2432 103),Z6717,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3385,Z7255,Z3385,Z3385⟩⟩,⟨⟨Z887,Z4634,Z887,Z887⟩,⟨Z1760,Z5790,Z1760,Z1760⟩,⟨Z2666,(R Z6869 u104 104),Z2666,Z2666⟩,⟨Z3637,Z7463,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3922 u32 32) u96 96),(R Z7681 u64 64),(R u65 Z32 65)⟩,⟨Z1157,(R (R (R Z5102 u32 32) u86 86) u96 96),Z1157,Z1157⟩,⟨Z2045,(R Z6232 u64 64),Z2045,Z2045⟩,⟨Z2878,(R Z7040 u74 74),Z2878,Z2878⟩⟩,⟨⟨Z281,Z4300,(R Z7835 u104 104),Z281⟩,⟨Z1315,Z5383,Z1315,Z1315⟩,⟨Z2247,(R Z6545 u104 104),Z2247,Z2247⟩,⟨(R Z3180 u64 64),(R (R Z7161 u74 74) u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4466 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1518,(R (R Z5630 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u46 Z2467 46),(R (R Z6747 u64 64) u74 74),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3467,(R Z7281 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z943,Z4679,Z943,Z943⟩,⟨Z1805,Z5852,Z1805,Z1805⟩,⟨(R u124 Z2706 124),(R Z6896 u74 74),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3710,Z7504,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4137 u32 32) u86 86) u96 96),(R Z7731 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1180,(R (R Z5195 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2121 121),(R Z6348 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2914 57),(R Z7074 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4362,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1366,Z5464,Z1366,Z1366⟩,⟨Z2290,(R Z6606 u104 104),Z2290,Z2290⟩,⟨(R Z3258 u123 123),Z7199,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z710,Z4500,Z710,Z710⟩,⟨Z1572,Z5663,Z1572,Z1572⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6787 u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3530,Z7415,Z3530,Z3530⟩⟩,⟨⟨(R u4 Z976 4),(R Z4935 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z6002,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2740 117),Z6934,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3763,(R Z7545 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4175 u86 86),(R Z7756 u104 104),(R u68 Z162 68)⟩,⟨(R Z1233 u96 96),(R (R Z5245 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2160,Z6414,Z2160,Z2160⟩,⟨(R u57 Z2951 57),(R Z7107 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4423 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1393 u123 123),Z5549,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u46 Z2365 46),(R Z6668 u104 104),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3331,Z7231,Z3331,Z3331⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4590,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1698 65),Z5703,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z6824,Z2605,Z2605⟩,⟨Z3583,(R Z7438 u104 104),Z3583,Z3583⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1917 117),(R Z6100 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2757 53),Z6971,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3806,(R Z7596 u64 64),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R Z7659 u64 64),(R u1 Z18 1)⟩,⟨Z1099,(R Z5036 u79 79),Z1099,Z1099⟩,⟨(R u103 Z2020 103),Z6193,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u117 Z2833 117),(R Z7015 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4262 u32 32) u96 96),(R Z7797 u104 104),(R u65 Z213 65)⟩,⟨Z1288,(R (R Z5343 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2224,Z6498,Z2224,Z2224⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7137 u74 74),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4449 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1473 u13 13),(R (R Z5616 u32 32) u96 96),(R Z1473 u13 13),(R Z1473 u13 13)⟩,⟨Z2439,(R Z6725 u104 104),Z2439,Z2439⟩,⟨Z3413,Z7262,Z3413,Z3413⟩⟩,⟨⟨Z905,Z4650,Z905,Z905⟩,⟨Z1764,Z5800,Z1764,Z1764⟩,⟨Z2679,Z6876,Z2679,Z2679⟩,⟨Z3645,(R Z7474 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),Z7695,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1163,(R (R (R Z5119 u32 32) u86 86) u96 96),Z1163,Z1163⟩,⟨(R Z2052 u39 39),Z6306,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2890,(R Z7044 u74 74),Z2890,Z2890⟩⟩,⟨⟨(R Z306 u39 39),(R (R Z4318 u32 32) u96 96),(R Z7847 u64 64),(R Z306 u39 39)⟩,⟨(R Z1336 u122 122),Z5403,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2267 u60 60),Z6557,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3207 u110 110) u122 122),(R (R Z7171 u64 64) u74 74),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z4478,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u78 Z1536 78),(R (R Z5634 u32 32) u96 96),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2486,Z6753,Z2486,Z2486⟩,⟨Z3472,Z7290,Z3472,Z3472⟩⟩,⟨⟨Z952,Z4704,Z952,Z952⟩,⟨(R u4 Z1822 4),Z5954,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2715,Z6902,Z2715,Z2715⟩,⟨Z3725,Z7510,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4143 u86 86),Z7736,(R u4 Z146 4)⟩,⟨Z1195,(R (R Z5209 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6362,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2921 57),(R Z7079 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4374,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1370,(R (R Z5509 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u77 Z2336 77),(R Z6626 u64 64),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u124 Z3291 124),Z7204,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z714,Z4512,Z714,Z714⟩,⟨Z1594,Z5668,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6792 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3540,Z7423,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1871,Z6022,Z1871,Z1871⟩,⟨(R u117 Z2744 117),(R Z6940 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3780,(R Z7555 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4186 u86 86),Z7761,(R u68 Z166 68)⟩,⟨(R u57 Z1242 57),Z5288,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z6426 u104 104),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2955 57),(R Z7111 u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4431 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1415 u32 32),(R (R Z5588 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2404,Z6680,Z2404,Z2404⟩,⟨Z3352,Z7236,Z3352,Z3352⟩⟩,⟨⟨Z811,Z4598,Z811,Z811⟩,⟨Z1712,Z5756,Z1712,Z1712⟩,⟨(R Z2611 u122 122),(R Z6833 u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3589,Z7444,Z3589,Z3589⟩⟩,⟨⟨Z1023,(R (R (R Z4990 u32 32) u79 79) u96 96),Z1023,Z1023⟩,⟨(R u46 Z1935 46),(R Z6118 u74 74),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2762 53),Z6977,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3828,Z7633,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3881,(R Z7667 u104 104),(R u65 Z24 65)⟩,⟨Z1129,(R Z5057 u86 86),Z1129,Z1129⟩,⟨(R (R u103 Z2024 103) u104 104),Z6202,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u117 Z2843 117),(R Z7025 u104 104),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,Z4274,(R (R Z7807 u64 64) u104 104),Z228⟩,⟨Z1300,(R (R Z5347 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2233,Z6526,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7144 u64 64) u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4454 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u77 Z1481 77),(R (R Z5620 u32 32) u96 96),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2454,(R Z6733 u74 74),Z2454,Z2454⟩,⟨Z3420,Z7267,Z3420,Z3420⟩⟩,⟨⟨(R Z915 u86 86),Z4658,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1789,Z5819,Z1789,Z1789⟩,⟨(R Z2692 u60 60),(R Z6886 u74 74),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3675,Z7480,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4092 u79 79),(R Z7704 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,(R (R (R Z5123 u32 32) u86 86) u96 96),Z1167,Z1167⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z2900,(R Z7051 u74 74),Z2900,Z2900⟩⟩,⟨⟨(R Z328 u79 79),Z4334,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z5434 u32 32) u96 96),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u124 Z2274 124),(R Z6566 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3233 u64 64),Z7190,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z4486,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨Z1564,(R (R Z5641 u32 32) u96 96),Z1564,Z1564⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6758 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3493,Z7399,Z3493,Z3493⟩⟩,⟨⟨Z961,Z4730,Z961,Z961⟩,⟨(R u4 Z1831 4),Z5974,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),Z6906,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3730,Z7522,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4158 u86 86),Z7743,(R u4 Z153 4)⟩,⟨(R Z1207 u32 32),(R (R Z5235 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u46 Z2143 46),Z6374,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z2929 57),(R Z7084 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4390,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1378,(R (R Z5514 u32 32) u96 96),Z1378,Z1378⟩,⟨(R u46 Z2350 46),Z6642,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3296 124),Z7213,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R (R Z1602 u79 79) u96 96),Z5681,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,Z6803,Z2576,Z2576⟩,⟨Z3563,Z7427,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6042,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2749 117),(R Z6945 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3787,Z7568,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4202 u32 32) u96 96),(R Z7768 u64 64),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),Z5302,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2194,Z6450,Z2194,Z2194⟩,⟨(R u57 Z3012 57),(R Z7116 u74 74),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z493,(R (R Z4435 u32 32) u96 96),Z493,Z493⟩,⟨Z1423,(R (R Z5592 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2411,Z6702,Z2411,Z2411⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),Z4614,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨Z2634,Z6843,Z2634,Z2634⟩,⟨Z3595,(R Z7452 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R u117 Z1062 117),(R Z5001 u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1947,(R Z6130 u74 74),Z1947,Z1947⟩,⟨(R u117 Z2782 117),(R Z6986 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3835,Z7640,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3854,Z7649,(R u1 Z8 1)⟩,⟨(R Z1070 u86 86),(R Z5021 u79 79),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1973 u104 104),(R Z6150 u74 74),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2806,(R Z6995 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z175,Z4228,(R Z7784 u104 104),Z175⟩,⟨(R u121 Z1271 121),(R (R Z5314 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z6470 u104 104),Z2212,Z2212⟩,⟨(R u124 Z3096 124),(R Z7128 u74 74),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z517,(R (R Z4440 u32 32) u96 96),Z517,Z517⟩,⟨(R u124 Z1436 124),(R (R Z5608 u32 32) u96 96),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2428,(R Z6713 u74 74),Z2428,Z2428⟩,⟨Z3380,(R Z7251 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z864,Z4628,Z864,Z864⟩,⟨Z1750,Z5773,Z1750,Z1750⟩,⟨(R Z2661 u123 123),Z6860,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3632,(R Z7460 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R Z7676 u104 104),(R u65 Z29 65)⟩,⟨Z1150,(R Z5072 u86 86),Z1150,Z1150⟩,⟨(R u103 Z2029 103),Z6222,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7036 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4288,Z7825,(R u78 Z263 78)⟩,⟨Z1310,Z5356,Z1310,Z1310⟩,⟨(R Z2241 u123 123),Z6538,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7156 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4463 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1505,(R (R Z5626 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2461,(R Z6740 u74 74),Z2461,Z2461⟩,⟨Z3430,Z7275,Z3430,Z3430⟩⟩,⟨⟨Z940,Z4672,Z940,Z940⟩,⟨(R u103 Z1797 103),Z5843,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u124 Z2700 124),(R Z6892 u74 74),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3692,Z7501,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4118 u79 79),(R Z7721 u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1177,(R Z5176 u86 86),Z1177,Z1177⟩,⟨(R u121 Z2115 121),Z6340,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2909 u104 104),(R Z7071 u74 74),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u4 Z341 4),Z4350,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1358,(R (R Z5441 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u124 Z2284 124),Z6592,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3246,Z7195,Z3246,Z3246⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z4496,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1569,(R (R Z5648 u32 32) u96 96),Z1569,Z1569⟩,⟨(R (R Z2506 u104 104) u110 110),Z6781,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3505,Z7409,Z3505,Z3505⟩⟩,⟨⟨Z969,(R (R (R Z4924 u32 32) u79 79) u96 96),Z969,Z969⟩,⟨(R u4 Z1838 4),Z5989,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6915,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3749,(R Z7538 u64 64),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4170 u86 86),Z7751,(R u4 Z158 4)⟩,⟨(R (R Z1230 u86 86) u96 96),(R (R Z5241 u32 32) u96 96),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R u46 Z2154 46),Z6402,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2943 121),(R Z7097 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4416,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1390 u123 123),(R (R Z5520 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u46 Z2359 46),(R Z6662 u104 104),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R Z3314 u96 96),Z7228,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4582,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u65 Z1689 65),Z5688,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z6821,Z2598,Z2598⟩,⟨Z3575,(R Z7433 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6082,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2754 53),Z6957,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3799,Z7586,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3873,(R Z7654 u104 104),(R u1 Z13 1)⟩,⟨Z1093,(R Z5030 u79 79),Z1093,Z1093⟩,⟨(R u103 Z2014 103),(R (R Z6168 u64 64) u74 74),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u53 Z2817 53),Z7004,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4248,Z7794,(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5334,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z6492 u64 64),Z2219,Z2219⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z7134 u74 74),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z543,(R (R Z4444 u32 32) u96 96),Z543,Z543⟩,⟨(R Z1470 u13 13),(R (R Z5612 u32 32) u96 96),(R Z1470 u13 13),(R Z1470 u13 13)⟩,⟨Z2433,Z6719,Z2433,Z2433⟩,⟨Z3386,(R Z7256 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z888,Z4642,Z888,Z888⟩,⟨Z1761,Z5794,Z1761,Z1761⟩,⟨Z2667,(R Z6871 u104 104),Z2667,Z2667⟩,⟨Z3639,Z7466,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4069 u32 32) u79 79) u96 96),(R Z7686 u64 64),(R u65 Z33 65)⟩,⟨Z1158,(R (R (R Z5115 u32 32) u86 86) u96 96),Z1158,Z1158⟩,⟨Z2046,Z6294,Z2046,Z2046⟩,⟨(R Z2880 u64 64),(R Z7041 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z302,Z4310,(R (R Z7836 u64 64) u104 104),Z302⟩,⟨Z1316,Z5386,Z1316,Z1316⟩,⟨Z2249,(R Z6546 u104 104),Z2249,Z2249⟩,⟨Z3199,(R (R (R Z7162 u64 64) u74 74) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4467 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5631 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 Z2469 46),Z6749,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3469,(R (R Z7282 u64 64) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z944,Z4680,Z944,Z944⟩,⟨(R u103 Z1808 103),Z5855,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 Z2707 124),(R Z6898 u74 74),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3718,(R Z7506 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4138 u32 32) u86 86) u96 96),(R Z7732 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1181,Z5206,Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6350,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2917 57),(R Z7075 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4369 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1367,Z5476,Z1367,Z1367⟩,⟨Z2295,Z6610,Z2295,Z2295⟩,⟨(R Z3259 u123 123),Z7200,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z711,Z4506,Z711,Z711⟩,⟨Z1573,Z5664,Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6788,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3531,Z7416,Z3531,Z3531⟩⟩,⟨⟨(R u4 Z978 4),(R Z4936 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),(R Z6006 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2741 117),Z6935,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3775,(R Z7546 u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4176 u86 86),(R Z7757 u104 104),(R u68 Z163 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R Z5246 u32 32) u96 96),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2164,Z6416,Z2164,Z2164⟩,⟨(R u57 Z2952 57),(R Z7108 u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R (R Z4424 u32 32) u96 96),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1394,Z5566,Z1394,Z1394⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z6670 u64 64) u104 104),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨Z3337,(R Z7232 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z797 78),Z4592,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1700 65),Z5753,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u122 122),Z6826,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3585,Z7441,Z3585,Z3585⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1924,(R Z6102 u74 74),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6972,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3823,(R Z7599 u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R Z7661 u104 104),(R u65 Z20 65)⟩,⟨Z1100,(R Z5040 u79 79),Z1100,Z1100⟩,⟨(R u103 Z2021 103),Z6194,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2834 117),(R Z7021 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4263 u32 32) u96 96),Z7801,(R u65 Z214 65)⟩,⟨Z1291,(R (R Z5344 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2226,Z6502,Z2226,Z2226⟩,⟨Z3105,(R (R Z7139 u74 74) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4450 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u77 Z1476 77),(R (R Z5617 u32 32) u96 96),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u103 Z2441 103),Z6728,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3415,Z7263,Z3415,Z3415⟩⟩,⟨⟨(R Z911 u86 86),Z4652,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1765,Z5801,Z1765,Z1765⟩,⟨Z2689,(R Z6882 u64 64),Z2689,Z2689⟩,⟨Z3647,(R Z7476 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4084 u79 79),(R Z7696 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1164,(R (R (R Z5120 u32 32) u86 86) u96 96),Z1164,Z1164⟩,⟨(R Z2053 u39 39),Z6309,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2894,(R (R Z7047 u74 74) u104 104),Z2894,Z2894⟩⟩,⟨⟨Z310,(R (R Z4320 u32 32) u96 96),(R Z7852 u64 64),Z310⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R Z5418 u32 32) u96 96),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R Z2268 u60 60),Z6561,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R (R Z3209 u110 110) u122 122),(R (R Z7172 u64 64) u74 74),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z4480,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u78 Z1545 78),(R (R Z5636 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2487,Z6754,Z2487,Z2487⟩,⟨Z3475,(R Z7291 u64 64),Z3475,Z3475⟩⟩,⟨⟨Z954,Z4708,Z954,Z954⟩,⟨(R u4 Z1825 4),(R Z5958 u74 74),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6903,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3726,(R Z7511 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4150 u86 86),Z7738,(R u4 Z147 4)⟩,⟨Z1198,(R (R Z5222 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2131,Z6364,Z2131,Z2131⟩,⟨(R u57 Z2922 57),(R Z7080 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4376,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1372,(R (R Z5511 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u77 Z2339 77),(R Z6628 u64 64),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3292,Z7205,Z3292,Z3292⟩⟩,⟨⟨Z715,Z4554,Z715,Z715⟩,⟨Z1597,Z5670,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6794,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3546,Z7424,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z986 4),(R Z4951 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z6026 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2745 117),Z6941,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3782,(R (R Z7556 u64 64) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4187 u86 86),(R Z7762 u64 64),(R u68 Z167 68)⟩,⟨(R u57 Z1245 57),Z5290,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6430,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z2956 57),(R (R Z7112 u74 74) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z464,(R (R Z4432 u32 32) u96 96),Z464,Z464⟩,⟨(R Z1418 u60 60),(R (R Z5589 u32 32) u96 96),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2405,Z6682,Z2405,Z2405⟩,⟨Z3353,(R Z7237 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),Z4600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z5757,Z1729,Z1729⟩,⟨Z2613,Z6837,Z2613,Z2613⟩,⟨Z3591,(R Z7447 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u53 Z1027 53),(R Z4994 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1937,(R Z6122 u74 74),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6979,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3829,Z7634,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3882,Z7668,(R u65 Z25 65)⟩,⟨Z1134,(R (R (R Z5060 u32 32) u86 86) u96 96),Z1134,Z1134⟩,⟨(R (R u103 Z2025 103) u104 104),Z6206,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R Z7026 u64 64) u104 104),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z244,Z4278,(R Z7816 u64 64),Z244⟩,⟨Z1301,(R (R Z5348 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2236 u123 123),Z6528,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7146 u74 74) u104 104),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4455 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u77 Z1485 77),(R (R Z5621 u32 32) u96 96),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u46 Z2455 46),(R Z6734 u74 74),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3422,Z7269,Z3422,Z3422⟩⟩,⟨⟨(R Z916 u86 86),Z4660,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R Z1790 u39 39),Z5821,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2693,(R Z6887 u74 74),Z2693,Z2693⟩,⟨Z3677,Z7481,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4094 u79 79),(R Z7706 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1169,(R (R (R Z5125 u32 32) u86 86) u96 96),Z1169,Z1169⟩,⟨(R u57 Z2086 57),Z6322,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2903,(R (R Z7052 u64 64) u74 74),Z2903,Z2903⟩⟩,⟨⟨Z334,Z4338,Z334,Z334⟩,⟨Z1341,(R (R Z5435 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u124 Z2276 124),(R Z6567 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3234 u64 64),Z7191,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u77 Z644 77),Z4488,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1565,(R (R Z5642 u32 32) u96 96),Z1565,Z1565⟩,⟨(R (R Z2502 u104 104) u110 110),Z6761,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3495,Z7400,Z3495,Z3495⟩⟩,⟨⟨Z964,(R (R Z4904 u79 79) u86 86),Z964,Z964⟩,⟨(R u4 Z1833 4),Z5978,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z6907,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3732,(R Z7525 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4164 u86 86),Z7745,(R u4 Z154 4)⟩,⟨(R Z1208 u32 32),(R (R Z5237 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2145,(R Z6378 u104 104),Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R Z7087 u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4394,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,(R (R Z5515 u32 32) u96 96),Z1379,Z1379⟩,⟨(R u46 Z2351 46),Z6646,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3301 124),Z7215,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z725,Z4566,Z725,Z725⟩,⟨(R (R Z1603 u79 79) u96 96),Z5683,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2581,Z6804,Z2581,Z2581⟩,⟨Z3566,(R Z7428 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u68 Z999 68),(R Z4975 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1903 117),Z6050,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2750 117),Z6947,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3789,(R Z7572 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4204 u32 32) u96 96),(R Z7770 u104 104),(R u68 Z171 68)⟩,⟨(R u57 Z1254 57),Z5305,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,Z6453,Z2196,Z2196⟩,⟨(R u57 Z3013 57),(R (R Z7117 u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z499,(R (R Z4436 u32 32) u96 96),Z499,Z499⟩,⟨(R u124 Z1424 124),(R (R Z5593 u32 32) u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2413,(R Z6706 u64 64),Z2413,Z2413⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),Z4620,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5768,Z1743,Z1743⟩,⟨Z2635,Z6845,Z2635,Z2635⟩,⟨Z3596,(R Z7455 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u117 Z1064 117),(R Z5012 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1957,(R Z6134 u74 74),Z1957,Z1957⟩,⟨(R u117 Z2784 117),Z6989,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3837,Z7641,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3861,Z7650,(R u1 Z9 1)⟩,⟨Z1087,(R Z5022 u79 79),Z1087,Z1087⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6162 u74 74),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u53 Z2807 53),Z6998,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z176 1),Z4232,(R (R Z7786 u64 64) u104 104),(R u1 Z176 1)⟩,⟨(R u121 Z1274 121),Z5317,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,Z6482,Z2215,Z2215⟩,⟨(R u124 Z3097 124),(R Z7129 u74 74),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z535,(R (R Z4441 u32 32) u96 96),Z535,Z535⟩,⟨(R Z1441 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u103 Z2429 103),Z6714,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3382,Z7252,Z3382,Z3382⟩⟩,⟨⟨Z882,Z4630,Z882,Z882⟩,⟨Z1752,Z5785,Z1752,Z1752⟩,⟨(R Z2663 u123 123),(R Z6862 u64 64),(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3633,Z7461,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3910,(R (R Z7677 u64 64) u104 104),(R u65 Z30 65)⟩,⟨Z1151,(R (R (R Z5075 u32 32) u86 86) u96 96),Z1151,Z1151⟩,⟨Z2042,Z6224,Z2042,Z2042⟩,⟨Z2859,(R Z7038 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R u78 Z269 78),Z4290,(R Z7831 u64 64),(R u78 Z269 78)⟩,⟨Z1313,Z5361,Z1313,Z1313⟩,⟨Z2242,Z6541,Z2242,Z2242⟩,⟨Z3158,(R (R Z7158 u74 74) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4464 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,(R (R Z5627 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2463,(R (R Z6742 u74 74) u104 104),Z2463,Z2463⟩,⟨Z3462,(R Z7278 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨(R u103 Z1802 103),Z5846,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2701 124),(R Z6893 u74 74),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3696,Z7502,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4120 u79 79),(R (R Z7722 u64 64) u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1178,(R Z5179 u86 86),Z1178,Z1178⟩,⟨(R u121 Z2117 121),Z6342,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2910 u104 104),(R Z7072 u74 74),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u4 Z345 4),Z4354,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1363,(R (R Z5442 u32 32) u96 96),Z1363,Z1363⟩,⟨(R u124 Z2285 124),(R Z6600 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3247,(R Z7196 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z692 78),Z4498,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1570,(R (R Z5649 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2507,Z6782,Z2507,Z2507⟩,⟨Z3506,Z7411,Z3506,Z3506⟩⟩,⟨⟨Z970,(R Z4929 u79 79),Z970,Z970⟩,⟨(R u68 Z1848 68),Z5994,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),(R Z6916 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3756,(R Z7540 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4171 u86 86),(R Z7753 u64 64),(R u68 Z160 68)⟩,⟨(R Z1231 u86 86),(R (R Z5242 u32 32) u96 96),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u46 Z2155 46),Z6409,(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u121 Z2944 121),(R (R Z7101 u74 74) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z4421 u32 32) u96 96),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R Z1391 u123 123),Z5542,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u46 Z2360 46),(R Z6664 u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨(R Z780 u14 14),Z4584,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),Z5691,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2599,Z6822,Z2599,Z2599⟩,⟨Z3581,Z7434,Z3581,Z3581⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6094,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2755 53),(R Z6958 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3800,(R Z7587 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3874,Z7655,(R u1 Z14 1)⟩,⟨Z1097,(R Z5034 u79 79),Z1097,Z1097⟩,⟨(R u103 Z2016 103),Z6174,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2819 53),Z7006,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4250,(R Z7795 u64 64),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R (R Z5340 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2220,Z6493,Z2220,Z2220⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7135 u74 74),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4445 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1471 u13 13),(R (R Z5613 u32 32) u96 96),(R Z1471 u13 13),(R Z1471 u13 13)⟩,⟨(R u103 Z2435 103),Z6721,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3390,Z7257,Z3390,Z3390⟩⟩,⟨⟨Z892,Z4644,Z892,Z892⟩,⟨Z1762,Z5795,Z1762,Z1762⟩,⟨Z2673,(R Z6872 u104 104),Z2673,Z2673⟩,⟨Z3641,(R Z7468 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4070 u32 32) u79 79) u96 96),(R Z7687 u64 64),(R u65 Z34 65)⟩,⟨Z1160,(R (R (R Z5117 u32 32) u86 86) u96 96),Z1160,Z1160⟩,⟨Z2047,Z6298,Z2047,Z2047⟩,⟨(R Z2881 u64 64),(R Z7042 u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z303 u39 39),Z4312,(R (R Z7841 u64 64) u104 104),(R Z303 u39 39)⟩,⟨Z1319,Z5398,Z1319,Z1319⟩,⟨Z2264,Z6549,Z2264,Z2264⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7165 u74 74),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4468 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),(R (R Z5632 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2472,Z6750,Z2472,Z2472⟩,⟨Z3470,Z7285,Z3470,Z3470⟩⟩,⟨⟨Z945,Z4688,Z945,Z945⟩,⟨Z1815,Z5899,Z1815,Z1815⟩,⟨(R u124 Z2709 124),(R Z6899 u74 74),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3719,Z7507,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4140 u32 32) u86 86) u96 96),Z7733,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1182,Z5207,Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6358,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2918 57),(R (R Z7076 u74 74) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4370 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1368,Z5488,Z1368,Z1368⟩,⟨(R Z2321 u13 13),Z6618,(R Z2321 u13 13),(R Z2321 u13 13)⟩,⟨(R Z3260 u123 123),(R Z7201 u64 64),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z712,Z4508,Z712,Z712⟩,⟨Z1590,Z5665,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6790,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3534,(R Z7417 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u4 Z980 4),(R Z4937 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z6010,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2742 117),Z6936,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3776,Z7547,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4182 u86 86),(R (R Z7758 u64 64) u104 104),(R u68 Z164 68)⟩,⟨Z1235,Z5277,Z1235,Z1235⟩,⟨(R (R Z2183 u110 110) u122 122),Z6418,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2953 57),(R Z7109 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4429 u32 32) u96 96),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1396,Z5583,Z1396,Z1396⟩,⟨Z2401,(R (R Z6672 u64 64) u104 104),Z2401,Z2401⟩,⟨Z3341,Z7233,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z799 78),Z4594,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),Z6827,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3586,Z7442,Z3586,Z3586⟩⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1931,(R Z6110 u74 74),Z1931,Z1931⟩,⟨(R u53 Z2759 53),Z6973,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3826,(R Z7604 u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7665,(R u65 Z21 65)⟩,⟨Z1101,(R Z5041 u79 79),Z1101,Z1101⟩,⟨(R u103 Z2022 103),Z6197,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7022 u104 104),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),(R (R Z4264 u32 32) u96 96),(R Z7805 u104 104),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1293,(R (R Z5345 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2228,Z6506,Z2228,Z2228⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7140 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4452 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1478,(R (R Z5618 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u103 Z2444 103),(R Z6730 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3417,(R Z7264 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z913 u86 86),Z4654,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1787 u39 39),Z5816,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2690 u60 60),(R Z6883 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3649,(R Z7477 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4086 u79 79),(R Z7699 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,(R (R (R Z5121 u32 32) u86 86) u96 96),Z1165,Z1165⟩,⟨(R Z2055 u39 39),Z6310,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2896,(R Z7048 u74 74),Z2896,Z2896⟩⟩,⟨⟨(R u103 Z317 103),Z4322,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R (R Z1338 u74 74) u122 122),(R (R Z5431 u32 32) u96 96),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨Z2269,Z6562,Z2269,Z2269⟩,⟨Z3211,Z7188,Z3211,Z3211⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z4482,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5637 u32 32) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2490,Z6755,Z2490,Z2490⟩,⟨Z3489,(R Z7292 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z956,Z4716,Z956,Z956⟩,⟨(R u4 Z1827 4),Z5962,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6904,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3727,(R Z7516 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4152 u86 86),Z7739,(R u4 Z148 4)⟩,⟨(R Z1203 u32 32),Z5233,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2136,Z6366,Z2136,Z2136⟩,⟨(R u57 Z2927 57),(R (R Z7081 u64 64) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4384,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1373,(R (R Z5512 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2342 u110 110),(R Z6630 u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3293,(R Z7209 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z722,Z4556,Z722,Z722⟩,⟨(R (R Z1600 u79 79) u96 96),Z5671,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6797,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3548,Z7425,Z3548,Z3548⟩⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4953 u32 32) u79 79) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1888 53),(R Z6028 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2747 117),Z6943,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3783,(R Z7565 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4192,Z7766,(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5291,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z6442,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u57 Z3010 57),(R Z7113 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4433 u32 32) u96 96),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5590 u32 32) u96 96),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2407,(R Z6686 u64 64),Z2407,Z2407⟩,⟨Z3355,Z7239,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5759,Z1734,Z1734⟩,⟨Z2621,Z6839,Z2621,Z2621⟩,⟨Z3593,Z7448,Z3593,Z3593⟩⟩,⟨⟨(R u53 Z1032 53),(R Z4995 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u46 Z1939 46),(R Z6126 u74 74),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2780 117),Z6980,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3830,Z7635,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3883,(R Z7672 u64 64),(R u65 Z26 65)⟩,⟨Z1135,(R Z5065 u86 86),Z1135,Z1135⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6210 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u117 Z2845 117),(R Z7030 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4282,(R Z7818 u104 104),(R Z249 u14 14)⟩,⟨Z1302,(R (R Z5350 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2238 u123 123),(R Z6532 u64 64),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7150 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4456 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u77 Z1487 77),(R (R Z5623 u32 32) u96 96),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u46 Z2456 46),(R Z6735 u74 74),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3424,Z7270,Z3424,Z3424⟩⟩,⟨⟨Z917,Z4668,Z917,Z917⟩,⟨(R Z1791 u39 39),Z5822,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2694 124),(R Z6888 u74 74),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3689,(R Z7482 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R Z4096 u79 79),Z7710,Z88⟩,⟨Z1172,(R (R (R Z5126 u32 32) u86 86) u96 96),Z1172,Z1172⟩,⟨(R u57 Z2089 57),(R Z6326 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2906 u104 104),(R Z7068 u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u4 Z335 4),Z4342,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1346,(R (R Z5436 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u124 Z2278 124),(R Z6568 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3235 u64 64),Z7192,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),Z4490,(R (R u77 Z651 77) u79 79),(R (R u77 Z651 77) u79 79)⟩,⟨Z1566,(R (R Z5643 u32 32) u96 96),Z1566,Z1566⟩,⟨(R Z2503 u110 110),Z6762,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3498,Z7401,Z3498,Z3498⟩⟩,⟨⟨Z966,(R (R (R (R Z4908 u32 32) u79 79) u86 86) u96 96),Z966,Z966⟩,⟨(R u4 Z1834 4),Z5982,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2732 53),Z6908,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3735,Z7528,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4166 u86 86),Z7746,(R u4 Z155 4)⟩,⟨Z1215,(R (R Z5238 u32 32) u96 96),Z1215,Z1215⟩,⟨(R u46 Z2147 46),Z6382,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2940 121),(R (R Z7089 u74 74) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z384 u104 104),Z4396,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1381,(R (R Z5516 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u46 Z2353 46),(R Z6650 u64 64),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3302 124),(R Z7221 u104 104),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z728 u13 13),Z4570,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5685,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2582,(R Z6805 u64 64),Z2582,Z2582⟩,⟨Z3568,Z7429,Z3568,Z3568⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4977 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1905 117),Z6061,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2751 117),Z6948,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3793,Z7576,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4208,Z7771,(R u68 Z172 68)⟩,⟨(R u121 Z1265 121),Z5308,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6454,Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R Z7118 u74 74),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z512,(R (R Z4437 u32 32) u96 96),Z512,Z512⟩,⟨(R u124 Z1429 124),(R (R Z5594 u32 32) u96 96),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2414,(R Z6708 u64 64),Z2414,Z2414⟩,⟨Z3375,(R Z7247 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),Z4622,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5769,Z1744,Z1744⟩,⟨Z2639,Z6846,Z2639,Z2639⟩,⟨Z3603,Z7456,Z3603,Z3603⟩⟩,⟨⟨(R u117 Z1065 117),(R Z5013 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,(R Z6138 u74 74),Z1969,Z1969⟩,⟨(R u117 Z2785 117),Z6990,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3839,(R Z7642 u64 64),Z3839,Z3839⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34949 ok34949)
